import assert from "node:assert/strict";
import { test } from "node:test";
import { createHash } from "node:crypto";
import { execFileSync } from "node:child_process";
import { mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import host from "./worker.js";

// Make a tiny genuine pack. Exercise the same end-of-file index as a full game.
function pack() {
  const dir = mkdtempSync(join(tmpdir(), "lean-site-"));
  try {
    mkdirSync(join(dir, "client"));
    writeFileSync(join(dir, "client/index.html"), "<h1>Logic</h1>");
    execFileSync(process.execPath, [fileURLToPath(new URL("../pack.mjs", import.meta.url)), "client", "game"], { cwd: dir });
    return readFileSync(join(dir, "game"));
  } finally { rmSync(dir, { recursive: true, force: true }); }
}
const bytes = pack();
const digest = value => createHash("sha256").update(value).digest("hex");
const origin = "https://game.example";

class Storage extends Map {
  async head(k) { return super.get(k); }
  async get(k, { range } = {}) {
    const obj = super.get(k);
    if (!obj) return null;
    const body = range ? obj.body.subarray(range.offset, range.offset + range.length) : obj.body;
    return { ...obj, body, text: async () => body.toString(), json: async () => JSON.parse(body) };
  }
  async put(k, source, { onlyIf, sha256 } = {}) {
    const body = Buffer.from(await new Response(source).arrayBuffer());
    if (sha256 && digest(body) !== sha256) throw Error("Checksum mismatch");
    if (onlyIf?.etagDoesNotMatch === "*" && this.has(k)) return null;
    if (onlyIf?.etagMatches && onlyIf.etagMatches !== super.get(k)?.etag) return null;
    const obj = { body, size: body.length, etag: crypto.randomUUID() };
    this.set(k, obj);
    return obj;
  }
  async delete(k) { return super.delete(k); }
}

function setup(t, { data = bytes, sha = digest(data), redirect, beforeDownload } = {}) {
  const BUCKET = new Storage();
  const network = t.mock.method(globalThis, "fetch", async url => {
    const path = new URL(url).pathname;
    if (path.endsWith("/releases/tags/browser")) {
      return Response.json({ tag_name:"browser", assets:[{ name:"geometric-anatomy.game", state:"uploaded",
        size:data.length, digest:"sha256:" + sha, id:1 }] });
    }
    if (path.endsWith("/releases/download/browser/geometric-anatomy.game")) {
      return Response.redirect(redirect ?? "https://release-assets.githubusercontent.com/download", 302);
    }
    assert.equal(new URL(url).hostname, "release-assets.githubusercontent.com");
    await beforeDownload?.(BUCKET);
    return new Response(data, { headers:{ "Content-Length":String(data.length) } });
  });
  const call = (path, init) => host.fetch(new Request(origin + path, init), { BUCKET });
  const check = (mode = "check", from = origin) => call("/_updates", {
    method:"POST", headers:{ Origin:from, "X-Game-Update":mode }
  });
  return { BUCKET, call, check, requests: () => network.mock.callCount() };
}

test("first launch, explicit checks, cooldown and range serving", async t => {
  const { call, check, requests, BUCKET } = setup(t);
  assert.match(await (await call("/")).text(), /run\(true\)/);
  assert.equal((await check("launch")).status, 200);
  assert.equal(requests(), 3);
  assert.equal(await (await call("/")).text(), "<h1>Logic</h1>");
  assert.equal((await check("launch")).status, 200);
  assert.equal(requests(), 3);
  assert.deepEqual(await (await check()).json(), { changed:false });
  assert.equal(requests(), 4);
  assert.equal(BUCKET.size, 2);
  const range = await call("/index.html", { headers:{ Range:"bytes=4-8" } });
  assert.equal(range.status, 206);
  assert.equal(await range.text(), "Logic");
  assert.equal(range.headers.get("Cross-Origin-Embedder-Policy"), "require-corp");
  const current = await (await BUCKET.get("current")).json();
  await BUCKET.put("current", JSON.stringify({ ...current, checked: Date.now() - 610000 }));
  assert.match(await (await call("/")).text(), /run\(true\)/);
  assert.equal(await (await call("/?playInstalled=1")).text(), "<h1>Logic</h1>");
});

test("cross-origin or unrecognised requests cannot initiate downloads", async t => {
  const { check, call, requests } = setup(t);
  assert.equal((await check("check","https://unrelated.example")).status, 403);
  assert.equal((await check("custom-url")).status, 403);
  const page = await call("/_updates");
  assert.equal(page.headers.get("Cross-Origin-Opener-Policy"), "same-origin");
  assert.match(await page.text(), /Install game/);
  assert.equal(requests(), 0);
});

async function pin(bucket) {
  await bucket.put("manual", bytes);
  await bucket.put("current", JSON.stringify({ key:"manual" }));
}
test("a manual pin survives launch until the owner explicitly requests a release", async t => {
  const { BUCKET, call, check, requests } = setup(t);
  await pin(BUCKET);
  assert.equal(await (await call("/")).text(), "<h1>Logic</h1>");
  assert.match(await (await call("/_updates")).text(), /Switch to GitHub/);
  await check("launch");
  assert.equal(requests(), 0);
  assert.deepEqual(await (await check()).json(), { changed:true });
  assert.ok(!BUCKET.has("manual"));
});
for (const [label, opts] of [
  ["checksum mismatch", { sha:"a".repeat(64) }],
  ["missing digest", { sha:"" }],
  ["invalid index", { data:Buffer.alloc(64) }],
  ["unrecognised host", { redirect:"https://other.example/file" }],
  ["concurrent manual install", { beforeDownload:pin }]
]) {
  test(label + " leaves the installed game playable", async t => {
    const { BUCKET, check, call } = setup(t, opts);
    await pin(BUCKET);
    const result = await check();
    assert.equal(result.status, 502);
    assert.deepEqual([...BUCKET.keys()].sort(), ["current","manual"]);
    assert.equal(await (await call("/?playInstalled=1")).text(), "<h1>Logic</h1>");
  });
}
