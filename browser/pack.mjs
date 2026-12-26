#!/usr/bin/env node
// Packs the folder of static files that lean4game builds into one file, which the upload page of
// `browser/site` stores and `browser/site/worker.js` serves.
//
// Usage: node browser/pack.mjs <lean4game checkout>/client/dist <output file>
//
// Format: the contents of all files, one after the other; then the index as JSON; then the length
// of the index in bytes, as 16 decimal digits.
// The index is { format: "static-pack/v1", id, files: { path: [offset, size, type, tag, gzip] } }.
import { createHash } from "node:crypto";
import { closeSync, openSync, readFileSync, readdirSync, writeSync } from "node:fs";
import { extname, join, relative } from "node:path";
import { gzipSync } from "node:zlib";

const [dist, output] = process.argv.slice(2);
if (!output) throw new Error("usage: pack.mjs <dist folder> <output file>");

const TYPES = {
  ".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8", ".mjs": "text/javascript; charset=utf-8",
  ".css": "text/css; charset=utf-8", ".json": "application/json", ".svg": "image/svg+xml", ".txt": "text/plain; charset=utf-8",
  ".wasm": "application/wasm", ".ttf": "font/ttf", ".woff": "font/woff", ".woff2": "font/woff2", ".png": "image/png",
  ".jpg": "image/jpeg", ".gif": "image/gif", ".webp": "image/webp", ".ico": "image/x-icon",
};
const COMPRESS = new Set([".html", ".js", ".mjs", ".css", ".json", ".svg", ".txt", ".ttf", ".wasm"]);
// The page checks the digests of these files itself, so they are sent as they are.
const AS_IS = /^\/(runtime|profiles|snapshots)\//;

const files = {};
const out = openSync(output, "w");
let offset = 0;
const write = (bytes) => { for (let done = 0; done < bytes.length;) done += writeSync(out, bytes, done); };

const paths = readdirSync(dist, { recursive: true, withFileTypes: true })
  .filter((entry) => entry.isFile()).map((entry) => join(entry.parentPath, entry.name)).sort();
for (const file of paths) {
  const path = "/" + relative(dist, file).split("\\").join("/");
  if (path === "/_headers") continue; // `worker.js` sets the headers
  let bytes = readFileSync(file);
  const extension = extname(file);
  // the API and the translations are JSON files without an extension
  const type = TYPES[extension] ?? (/^\/(api|i18n)\//.test(path) ? "application/json" : "application/octet-stream");
  let gzip = 0;
  if (bytes.length > 1000 && !AS_IS.test(path) && (COMPRESS.has(extension) || type === "application/json")) {
    const small = gzipSync(bytes, { level: 9 });
    if (small.length < bytes.length * 0.9) { bytes = small; gzip = 1; }
  }
  const tag = createHash("sha256").update(bytes).digest("hex").slice(0, 16);
  write(bytes);
  files[path] = [offset, bytes.length, type, tag, gzip];
  offset += bytes.length;
}
if (!files["/index.html"]) throw new Error(`${dist} has no index.html`);

const id = createHash("sha256").update(JSON.stringify(files)).digest("hex").slice(0, 16);
const index = Buffer.from(JSON.stringify({ format: "static-pack/v1", id, files }));
write(index);
write(Buffer.from(String(index.length).padStart(16, "0")));
closeSync(out);
console.log(`${output}: ${Object.keys(files).length} files, ${((offset + index.length) / 1e6).toFixed(0)} MB, id ${id}`);
