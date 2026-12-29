// The host of the browser version of the game: a Cloudflare Worker, for example a ChatGPT Site.
//
// The game is one file, made by `browser/pack.mjs`, in the R2 bucket `BUCKET`. The updater at `/_updates`
// or a manual upload at `/_upload` puts it there. So a new version of the game needs no new deployment of this Worker.
//
// Lean runs in the browser with several threads and more than 4 GB of address space. Browsers allow
// that only if every response has the two Cross-Origin headers below.

const HEADERS = {
  "Cross-Origin-Opener-Policy": "same-origin",
  "Cross-Origin-Embedder-Policy": "require-corp",
  "Cross-Origin-Resource-Policy": "same-origin",
  "Content-Security-Policy": "connect-src 'self' blob: data:",
  "X-Content-Type-Options": "nosniff",
};
// Files whose name changes with their content
const IMMUTABLE = /^\/(assets\/.*[-.][\w-]{8}\.\w+|runtime\/chunks\/.*|snapshots\/.*\.snapz|profiles\/.*\.part-\d+)$/;

const reply = (body, status = 200, headers = {}) =>
  new Response(body, { status, headers: { ...HEADERS, "Cache-Control": "no-store", ...headers } });
const json = (value, status = 200) => reply(JSON.stringify(value), status, { "Content-Type": "application/json" });

export default {
  async fetch(request, env) {
    try {
      const { pathname, searchParams } = new URL(request.url);
      if (pathname === "/_updates") return await updates(request, env.BUCKET);
      if (request.method === "GET" && (pathname === "/" || pathname === "/index.html")
          && !searchParams.has("playInstalled")) {
        const page = await updates(request, env.BUCKET, true);
        if (page) return page;
      }
      if (pathname === "/_upload" && request.method === "GET") return await uploadPage(env.BUCKET);
      if (pathname.startsWith("/_upload/")) return await upload(request, env.BUCKET, pathname, searchParams);
      if (request.method !== "GET" && request.method !== "HEAD") return reply("Method not allowed", 405, { Allow: "GET, HEAD" });
      if (!env.BUCKET) return await uploadPage(env.BUCKET); // it says what is missing
      return await serve(request, env.BUCKET, decodeURIComponent(pathname));
    } catch (error) {
      console.error(error);
      return reply(`Error: ${error.message}`, 500);
    }
  },
};

// ---------------------------------------------------------------- the game

/** The stored game: `{ key, files }`. Cache the index only while the pointer still names the same object. */
let game = null;

async function currentGame(bucket) {
  const current = await bucket.get("current");
  if (!current) return (game = null);
  const { key } = await current.json();
  if (game?.key !== key) game = { key, files: await readIndex(bucket, key) };
  return game;
}

async function readIndex(bucket, key) {
  const { size } = (await bucket.head(key)) ?? {};
  if (!size || size <= 16) throw new Error("The stored game is missing");
  const length = Number(await (await bucket.get(key, { range: { offset: size - 16, length: 16 } })).text());
  if (!Number.isSafeInteger(length) || length < 1 || length > Math.min(size - 16, 16 * 1024 ** 2)) throw new Error("This is not a file made by pack.mjs");
  const index = await (await bucket.get(key, { range: { offset: size - 16 - length, length } })).json();
  if (index.format !== "static-pack/v1" || !index.files["/index.html"]) throw new Error("This is not a file made by pack.mjs");
  for (const entry of Object.values(index.files)) {
    if (!Array.isArray(entry) || !Number.isSafeInteger(entry[0]) || !Number.isSafeInteger(entry[1]) ||
        entry[0] < 0 || entry[1] < 0 || entry[0] + entry[1] > size - 16 - length)
      throw new Error("Invalid file range in pack index");
  }
  return index.files;
}

async function serve(request, bucket, path) {
  const current = await currentGame(bucket);
  if (!current) return path === "/" ? await uploadPage(bucket) : reply("No game has been uploaded yet", 404);
  if (path === "/") path = "/index.html";
  if (!Object.hasOwn(current.files, path)) return reply("Not found", 404);

  const [offset, size, type, tag, gzip] = current.files[path];
  const etag = `"${tag}"`;
  const headers = {
    "Content-Type": type,
    "ETag": etag,
    "Cache-Control": `${IMMUTABLE.test(path) ? "public, max-age=31536000, immutable" : "no-cache"}, no-transform`,
    ...(gzip ? { "Content-Encoding": "gzip" } : { "Accept-Ranges": "bytes" }),
  };
  if (request.headers.get("If-None-Match")?.replace(/W\//g, "").split(/,\s*/).includes(etag)) return reply(null, 304, headers);

  // One range, so that a big download which was interrupted can go on
  let start = 0, end = size - 1, status = 200;
  const range = /^bytes=(\d*)-(\d*)$/.exec(request.headers.get("Range") ?? "");
  const condition = request.headers.get("If-Range");
  if (range && (range[1] || range[2]) && !gzip && (!condition || condition === etag)) {
    if (range[1]) { start = Number(range[1]); if (range[2]) end = Math.min(end, Number(range[2])); }
    else start = Math.max(0, size - Number(range[2]));
    if (start > end) return reply(null, 416, { ...headers, "Content-Range": `bytes */${size}` });
    status = 206;
    headers["Content-Range"] = `bytes ${start}-${end}/${size}`;
  }
  const length = end - start + 1;
  headers["Content-Length"] = String(size === 0 ? 0 : length);
  let body = null;
  if (request.method === "GET" && size > 0) {
    const object = await bucket.get(current.key, { range: { offset: offset + start, length } });
    if (!object) { game = null; throw new Error("The stored game is missing, please reload"); }
    body = object.body;
  }
  // `manual`: the file is already compressed
  return new Response(body, { status, headers: { ...HEADERS, ...headers }, encodeBody: gzip ? "manual" : "automatic" });
}

// ---------------------------------------------------------------- the upload

const hash = async (text) =>
  [...new Uint8Array(await crypto.subtle.digest("SHA-256", new TextEncoder().encode(text)))].map((byte) => byte.toString(16).padStart(2, "0")).join("");

/** The browser that uploads first makes up a password and keeps it; only that password works later. */
async function isOwner(request, bucket) {
  const password = request.headers.get("X-Upload-Password") ?? "";
  if (password.length < 20) return false;
  const hashed = await hash(password);
  const owner = await bucket.get("owner");
  if (owner) return (await owner.text()) === hashed;
  await bucket.put("owner", hashed, { onlyIf: { etagDoesNotMatch: "*" } });
  return (await (await bucket.get("owner")).text()) === hashed;
}

async function upload(request, bucket, path, query) {
  if (request.method !== "POST") return reply("Method not allowed", 405, { Allow: "POST" });
  if (!(await isOwner(request, bucket))) return json({ error: "Only the browser that uploaded the first game can upload another one." }, 403);

  if (path === "/_upload/start") {
    const key = `game-${crypto.randomUUID()}`;
    const { uploadId } = await bucket.createMultipartUpload(key);
    return json({ key, uploadId });
  }
  const key = query.get("key") ?? "", uploadId = query.get("uploadId") ?? "";
  if (!/^game-[0-9a-f-]{36}$/.test(key) || !uploadId) return json({ error: "Bad request" }, 400);
  const multipart = bucket.resumeMultipartUpload(key, uploadId);
  if (path === "/_upload/part") return json(await multipart.uploadPart(Number(query.get("part")), request.body));
  if (path === "/_upload/finish") {
    await multipart.complete(await request.json());
    let files;
    try { files = await readIndex(bucket, key); }
    catch (error) { await bucket.delete(key); return json({ error: error.message }, 400); }
    const old = await bucket.get("current");
    const oldKey = old && (await old.json()).key;
    const saved = await bucket.put("current", JSON.stringify({ key }), {
      onlyIf: old ? { etagMatches: old.etag } : { etagDoesNotMatch: "*" },
      customMetadata: { source: "manual" }
    });
    if (!saved) {
      await bucket.delete(key);
      return json({ error: "Another update finished. Reload before retrying." }, 409);
    }
    if (oldKey && oldKey !== key) await bucket.delete(oldKey).catch(() => {});
    game = null;
    return json({ files: Object.keys(files).length });
  }
  return json({ error: "Not found" }, 404);
}

async function uploadPage(bucket) {
  let storage = "";
  try { await bucket.head("current"); } catch (error) { storage = bucket ? String(error.message) : "there is no R2 bucket with the binding BUCKET"; }
  return reply(`<!DOCTYPE html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Upload the game</title>
<style>
  :root { color-scheme: light dark; font: 1.1rem/1.5 system-ui, sans-serif }
  body { max-width: 34rem; margin: 12vh auto; padding: 0 1rem }
  ul { list-style: none; padding: 0 }
  input { font: inherit }
  progress { width: 100%; height: 1.5rem }
</style>
<h1>Upload the game</h1>
<p>Uploading pauses <a href="/_updates">automatic updates</a>.</p>
<ul id="checks"></ul>
<p>Choose the file <b>geometric-anatomy.game</b>. Keep this page open until it is done.</p>
<p><input type="file" id="file"></p>
<p><progress id="progress" value="0" hidden></progress></p>
<p id="status" role="status"></p>
<script type="module">
  const PART = 8 * 1024 * 1024; // all parts of an upload to R2 must have the same size
  const $ = (id) => document.getElementById(id);

  // Can this site and this browser run the game?
  const storage = ${JSON.stringify(storage).replace(/</g, "\\u003c")};
  // Lean's threads: a worker writes into a shared 64-bit memory, and the page has to see it
  const threads = () => new Promise((resolve, reject) => {
    setTimeout(() => reject(new Error("the worker thread doesn't answer")), 10000);
    const memory = new WebAssembly.Memory({ address: "i64", initial: 1n, maximum: 1n, shared: true });
    const code = "onmessage = ({ data }) => { Atomics.store(new Int32Array(data.buffer), 0, 42); postMessage('done') }";
    const worker = new Worker(URL.createObjectURL(new Blob([code], { type: "text/javascript" })));
    worker.onerror = () => reject(new Error("the worker thread doesn't start"));
    worker.onmessage = () => {
      worker.terminate();
      if (Atomics.load(new Int32Array(memory.buffer), 0) === 42) resolve(); else reject(new Error("the threads don't share their memory"));
    };
    worker.postMessage(memory);
  });
  const problem = await threads().then(() => "", (error) => error.message.replace(/\\.$/, ""));
  for (const [works, yes, no] of [
    [crossOriginIsolated, "The site sends the headers that Lean needs.", "The page is not cross-origin isolated: the Cross-Origin-Opener-Policy and Cross-Origin-Embedder-Policy headers don't arrive, a Permissions-Policy forbids it, or the page is shown inside another page."],
    [!problem, "This browser can run Lean here.", "Lean can't run here: " + problem + ". It needs the headers above, and Chrome or Edge on a computer."],
    [!storage, "The site has a file storage.", "The file storage doesn't work: " + storage],
  ]) {
    const item = document.createElement("li");
    item.textContent = works ? "✅ " + yes : "❌ " + no;
    $("checks").append(item);
  }

  let password = localStorage.getItem("upload-password");
  if (!password) localStorage.setItem("upload-password", password = crypto.randomUUID() + crypto.randomUUID());

  async function post(path, body) {
    for (let attempt = 1; ; attempt++) {
      try {
        const response = await fetch("/_upload/" + path, { method: "POST", body, headers: { "X-Upload-Password": password } });
        const result = await response.json().catch(() => ({ error: "Error " + response.status }));
        if (response.ok) return result;
        throw Object.assign(new Error(result.error), { final: response.status < 500 });
      } catch (error) {
        if (error.final || attempt === 4) throw error;
        await new Promise((resolve) => setTimeout(resolve, 2000 * attempt));
      }
    }
  }

  $("file").onchange = async () => {
    const file = $("file").files[0];
    if (!file) return;
    $("file").disabled = true;
    $("progress").hidden = false;
    $("progress").value = 0;
    $("status").textContent = "Uploading…";
    try {
      const { key, uploadId } = await post("start");
      const target = "?" + new URLSearchParams({ key, uploadId });
      const count = Math.ceil(file.size / PART), parts = [];
      let next = 0, done = 0;
      await Promise.all([1, 2, 3].map(async () => {
        while (next < count) {
          const n = next++;
          parts[n] = await post("part" + target + "&part=" + (n + 1), file.slice(n * PART, (n + 1) * PART));
          $("progress").value = ++done / count;
          $("status").textContent = "Uploading… " + Math.round(100 * done / count) + " %";
        }
      }));
      await post("finish" + target, JSON.stringify(parts));
      $("status").innerHTML = 'Done. <a href="/">Play the game</a>';
    } catch (error) {
      $("status").textContent = "The upload failed: " + error.message;
      $("file").disabled = false;
    }
  };
</script>`, 200, { "Content-Type": "text/html; charset=utf-8" });
}

// -------- browser release (no account credentials or caller-provided URLs)
const project = "wyqtor/anatomy-of-theoretical-physics";
const bundle = "geometric-anatomy.game";
const interval = 10 * 60 * 1000;

async function publishedBundle() {
  const page = await fetch(`https://api.github.com/repos/${project}/releases/tags/browser`, {
    redirect: "error", headers: { "User-Agent": "LeanGameUpdater", "Cache-Control": "no-cache" },
    signal: AbortSignal.timeout(20000)
  });
  if (!page.ok) throw new Error("Cannot read the release");
  const release = await page.json();
  const file = release.assets?.find(item => item.state === "uploaded" && item.name === bundle);
  if (release.tag_name !== "browser" || release.draft || !file ||
      !Number.isSafeInteger(file.size) || file.size <= 16 || file.size > 2 ** 31 ||
      !/^sha256:[0-9a-f]{64}$/.test(file.digest)) throw new Error("No verifiable release");
  return { size: file.size, digest: file.digest.slice(7), published: file.updated_at, id: file.id };
}

// Use a fixed public asset URL. R2 verifies the digest from the API, including
// when a newer release overtakes us between the lookup and the transfer.
async function transfer(bucket, key, file) {
  const options = { headers: { "User-Agent": "LeanGameUpdater", "Accept-Encoding": "identity" },
    signal: AbortSignal.timeout(300000), redirect: "manual" };
  const entry = await fetch(`https://github.com/${project}/releases/download/browser/${bundle}`, options);
  let stream = entry;
  if ([301, 302, 307, 308].includes(entry.status)) {
    await entry.body?.cancel();
    const location = new URL(entry.headers.get("location"));
    if (!["https://release-assets.githubusercontent.com", "https://objects.githubusercontent.com"].includes(location.origin)
        || location.username || location.password) throw new Error("Unexpected release host");
    stream = await fetch(location, { ...options, redirect: "error" });
  }
  const bytes = stream.headers.get("content-length");
  if (stream.status !== 200 || !stream.body || (bytes !== null && Number(bytes) !== file.size)) {
    await stream.body?.cancel();
    throw new Error("Incomplete download");
  }
  // A Workers response stream with a Content-Length can go straight into R2.
  // For chunked responses, tell R2 the expected size without buffering the game.
  const sink = body => bucket.put(key, body, { sha256: file.digest });
  if (bytes !== null) return sink(stream.body);
  const fixed = new FixedLengthStream(file.size);
  const [stored] = await Promise.all([sink(fixed.readable), stream.body.pipeTo(fixed.writable)]);
  return stored;
}

async function installRelease(bucket, explicit) {
  const snapshot = await bucket.get("current");
  const active = snapshot && await snapshot.json();
  if (!explicit && active && (!active.digest || Date.now() - active.checked < interval)) return false;
  const file = await publishedBundle();
  let key = active?.key;
  const replace = file.digest !== active?.digest || (await bucket.head(key))?.size !== file.size;
  if (replace) {
    key = "game-" + crypto.randomUUID();
    try {
      const stored = await transfer(bucket, key, file);
      if (stored?.size !== file.size) throw new Error("Incomplete upload");
      await readIndex(bucket, key);
    } catch (error) {
      await bucket.delete(key).catch(() => {});
      throw error;
    }
  }
  const checked = Date.now();
  // Never remove a candidate after an ambiguous pointer write. It may be live.
  const changed = await bucket.put("current", JSON.stringify({ ...file, key, checked,
    installed: replace ? checked : active.installed }), {
    onlyIf: snapshot ? { etagMatches: snapshot.etag } : { etagDoesNotMatch: "*" },
    customMetadata: { source: "github", checked: String(checked) }
  });
  if (!changed) {
    if (replace) await bucket.delete(key).catch(() => {});
    throw new Error("A different installation won");
  }
  if (replace && active) await bucket.delete(active.key).catch(() => {});
  return replace;
}

async function updates(request, bucket, automatic = false) {
  if (!bucket) return reply("Bind an R2 bucket named BUCKET to run updates.", 503);
  if (request.method === "POST") {
    if (request.headers.get("Origin") !== new URL(request.url).origin ||
        !["check", "launch"].includes(request.headers.get("X-Game-Update"))) return reply(null, 403);
    try {
      const changed = await installRelease(bucket, request.headers.get("X-Game-Update") === "check");
      return json({ changed });
    } catch {
      return json({ error: "Update failed. Try again when the release is available." }, 502);
    }
  }
  if (request.method !== "GET") return reply(null, 405, { Allow: "GET, POST" });
  const pointer = await bucket.get("current");
  const record = pointer && await pointer.json();
  const manual = record && !record.digest;
  if (automatic && record && (manual || Date.now() - record.checked < interval)) return null;
  const message = !record ? "Install the browser release to start playing." :
    manual ? "A manual upload is installed. Switching to GitHub will resume automatic updates." :
    "The game checks for new releases on launch, at most once every ten minutes.";
  return reply(`<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Geometric Anatomy · Updates</title>
<style>
  :root { color-scheme: light dark; font: 1.1rem/1.55 system-ui }
  body { max-width: 32rem; margin: 14vh auto; padding: 0 1.2rem }
  h1 { line-height: 1.15 } button { font: inherit; padding: .5rem 1rem; cursor: pointer }
  nav { display:flex; gap:1.2rem; flex-wrap:wrap; margin-top:1.5rem }
</style>
<main><h1>Geometric Anatomy</h1>
<p role="status">${message}</p>
<button>${manual ? "Switch to GitHub" : record ? "Check for updates" : "Install game"}</button>
<nav><a href="/?playInstalled=1" id="play" ${record ? "" : "hidden"}>Play installed game</a>
<a href="/_upload">Upload manually</a></nav></main>
<script type="module">
const action = document.querySelector("button");
const info = document.querySelector("p");
const play = document.getElementById("play");
async function run(launch) {
  action.disabled = true;
  info.textContent = "Checking GitHub and installing any new release. Keep this page open.";
  try {
    const response = await fetch("/_updates", { method:"POST", redirect:"error",
      headers:{ "X-Game-Update": launch ? "launch" : "check" } });
    if (!response.ok) throw new Error();
    const result = await response.json();
    if (launch) return location.replace("/?playInstalled=1" + location.hash);
    info.textContent = result.changed ? "Update installed." : "Your game is up to date.";
    play.hidden = false;
    action.textContent = "Check for updates";
  } catch {
    info.textContent = "Could not complete the update. Try again or use the manual upload.";
  } finally { action.disabled = false; }
}
action.onclick = () => run(false);
if (${automatic}) run(true);
</script></html>`, 200, { "Content-Type": "text/html; charset=utf-8" });
}
