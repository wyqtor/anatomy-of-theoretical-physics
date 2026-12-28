// The server records where a theorem was proved only within its own world.
// Keep the original Logic inventory links when a proof spans chapter boundaries.
// Run on staged level JSON before the client and service worker are built.
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { chapters, locate } from "./logic-worlds.mjs";

const origins = new Map();
let restored = 0;
for (let n = 1; n <= chapters.at(-1)[1]; ++n) {
  const [world, level] = locate(n);
  const path = join(process.argv[2], "level__" + world + "__" + level + ".json");
  const info = JSON.parse(readFileSync(path, "utf8"));
  let changed = false;
  for (const tile of info.lemmas) {
    const source = origins.get(tile.name);
    if (!source || tile.locked || tile.proven || tile.world || tile.level) continue;
    Object.assign(tile, source);
    changed = true;
    ++restored;
  }
  if (changed) writeFileSync(path, JSON.stringify(info));
  if (info.statementName) origins.set(info.statementName, { world, level, proven: true });
}
console.log("Restored " + restored + " Logic proof links.");
