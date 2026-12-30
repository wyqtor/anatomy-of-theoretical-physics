// Which version of the game this is: the last commit, its date and the number of levels.
// `prepare-client.mjs` shows it next to the map. The workflow puts the same code on the
// release page (`node browser/version.mjs`), so that the two can be compared.
import { execFileSync } from "node:child_process";
import { readdirSync } from "node:fs";
import { fileURLToPath } from "node:url";

const repo = fileURLToPath(new URL("..", import.meta.url));
const last = format =>
  execFileSync("git", ["-C", repo, "log", "-1", "--abbrev=7", "--format=" + format], { encoding: "utf8" }).trim();

export const version = {
  id: last("%h").slice(0, 7),
  changed: new Date(last("%cI")).toISOString(),
  levels: readdirSync(repo + "Game/Levels", { recursive: true }).filter(file => /\bL\d+_[^/\\]*\.lean$/.test(file)).length,
};

export const day = (date, timeZone) =>
  new Intl.DateTimeFormat("en-GB", { dateStyle: "long", timeStyle: "short", timeZone }).format(new Date(date));

if (process.argv[1] === fileURLToPath(import.meta.url))
  console.log(`**Newest version: ${version.id}**, last changed on ${day(version.changed, "UTC")} UTC, ${version.levels} levels.

Last change: ${last("%s")}. [All changes with code and date](https://github.com/wyqtor/anatomy-of-theoretical-physics/commits/browser-version)

The game shows its own version to the left of the map, above the introduction. If the code there is ${version.id}, you are playing this version. If not, open the address \`/_updates\` of your site and press the button.

To install the file by hand, upload it at the address \`/_upload\` of the site.`);
