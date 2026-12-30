// Adapt the pinned lean4game checkout before Vite hashes its assets.
// Fail early if the upstream code changes and a patch needs review.
import { copyFileSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { version } from "./version.mjs";

const port = process.argv[2];
const store = join(port, "client/src/store");
function edit(file, before, after) {
  const text = readFileSync(file, "utf8");
  if (text.includes(after)) return;
  if (text.split(before).length !== 2) throw new Error("Check upstream source in " + file);
  writeFileSync(file, text.replace(before, () => after));
}

copyFileSync(new URL("./logic-worlds.mjs", import.meta.url), join(store, "logic-worlds.mjs"));
const progress = join(store, "progress-atoms.ts");
edit(progress, 'import { atom } from "jotai";',
  'import { atom } from "jotai";\nimport { logicProgress } from "./logic-worlds.mjs";');
edit(progress, "return allProgress.games[gameId] ?? defaultGameProgress",
  "return logicProgress(gameId, allProgress.games[gameId] ?? defaultGameProgress)");
const location = join(store, "location-atoms.ts");
edit(location, "const locationAtom = atomWithLocation()",
  'import { logicRoute } from "./logic-worlds.mjs";\n\nconst locationAtom = atomWithLocation()');
edit(location, 'return clean?.split("/").filter(Boolean) ?? []',
  'return logicRoute(clean?.split("/").filter(Boolean) ?? [])');

// Index zero is the world intro. The final numbered level must also be
// checked, and each edge asks for completion of its source, not its target.
const tree = join(store, "world-tree-atoms.ts");
edit(tree, "Array.from(Array(worldSize).keys())", "Array.from(Array((worldSize ?? 0) + 1).keys())");
edit(tree, "return get(worldCompletedAtom(worldId)) ?? false",
  "return get(worldCompletedAtom(it[0])) ?? false");

// The Site's compatibility shim was keyed to the old Vite chunk name.
// Use Monaco's own browser flag here, so its path and URI modules agree on
// Windows in the new bundle (including in offline and local play).
const pathModule = join(port, "node_modules/vscode/vscode/src/vs/base/common/path.js");
edit(pathModule, "const platformIsWin32 = (platform === 'win32');",
  "import { isWindows } from './platform.js';\nconst platformIsWin32 = isWindows || (platform === 'win32');");

// Add proof origins after every staging pass, including the client's prebuild.
for (const file of ["logic-worlds.mjs", "link-logic.mjs"]) {
  copyFileSync(new URL("./" + file, import.meta.url), join(port, "scripts", file));
}
const stage = join(port, "scripts/stage-game-assets.sh");
const copy = '    cp "$SRC"/.lake/gamedata/*.json "$PUB/data/$id/"';
edit(stage, copy, copy + '\n    node "$HERE/scripts/link-logic.mjs" "$PUB/data/$id"');
const list = join(port, "client/src/components/inventory/inventory_list.tsx");
edit(list, 'import React from "react"',
  'import React from "react"\nimport { previousProof } from "../../store/logic-worlds.mjs"');
edit(list, "x.world == worldId && x.level == levelId - 1",
  "previousProof(worldId, levelId, x)");

// Say above the introduction which version this is. The date is shown in the player's own time zone.
// The site's security policy forbids the page to ask GitHub, so a link leads to the newest version.
writeFileSync(join(store, "version.ts"), "export const version = " + JSON.stringify(version) + ";\n");
const welcome = join(port, "client/src/components/welcome.tsx");
edit(welcome, "import { mobileAtom } from '../store/preferences-atoms'",
  `import { mobileAtom } from '../store/preferences-atoms'
import { version } from '../store/version'`);
edit(welcome, `    <div className="chat">
      {text?.map(`, `    <div className="chat">
      <p className="game-version" style={{ margin: ".7rem .6rem", fontSize: ".85rem", opacity: .8 }}>
        Version <b>{version.id}</b>, last changed on {new Intl.DateTimeFormat("en-GB",
          { dateStyle: "long", timeStyle: "short" }).format(new Date(version.changed))}.{" "}
        <a href="https://github.com/wyqtor/anatomy-of-theoretical-physics/releases/tag/browser"
          target="_blank" rel="noopener noreferrer">Is this the newest?</a>
      </p>
      {text?.map(`);
