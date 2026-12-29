// The server records where a theorem was proved only within its own world. Add the
// place for theorems from earlier worlds, so that the inventory can link to them.
// Run on staged level JSON before the client and service worker are built.
import { readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { worlds } from "./logic-worlds.mjs";

const folder = process.argv[2];
const levels = readdirSync(folder).flatMap(file => {
  const [, world, level] = file.match(/^level__(.+)__(\d+)\.json$/) ?? [];
  if (!world || !Object.hasOwn(worlds, world)) return [];
  const path = join(folder, file);
  return [{ world, level: Number(level), path, info: JSON.parse(readFileSync(path, "utf8")) }];
});
const expected = Object.values(worlds).reduce((sum, [size]) => sum + size, 0);
if (levels.length !== expected) throw new Error("Found " + levels.length + " of " + expected + " levels.");

const origins = new Map(levels.filter(({ info }) => info.statementName)
  .map(({ world, level, info }) => [info.statementName, { world, level, proven: true }]));
let restored = 0;
for (const { world, path, info } of levels) {
  let changed = false;
  for (const tile of info.lemmas) {
    const source = origins.get(tile.name);
    if (!source || source.world === world) continue;
    if (tile.locked || tile.proven || tile.world || tile.level) continue;
    Object.assign(tile, source);
    changed = true;
    ++restored;
  }
  if (changed) writeFileSync(path, JSON.stringify(info));
}
console.log("Restored " + restored + " proof links.");
