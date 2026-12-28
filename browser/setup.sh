#!/usr/bin/env bash
# Puts this game, as the only one, into a checkout of the browser version of lean4game
# (https://github.com/FawadHa1der/lean4game, branch `wasm64-port`), whose
# `wasm/build-from-source.sh` then builds it. `.github/workflows/browser.yml` runs both.
#
# Usage: browser/setup.sh <lean4game checkout>
set -euo pipefail

port="$(cd "$1" && pwd)"
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
node "$repo/browser/prepare-client.mjs" "$port"
src="$port/games-src/anatomy-of-theoretical-physics-lab"

rm -rf "$src"
mkdir -p "$src/.lake/gamedata"
cp -R "$repo/Game" "$repo/Game.lean" "$repo/images" "$repo/.i18n" "$src/"

# The browser version has the older layout of the game server, with one module to import, and
# doesn't know the texts that a click on a tactic inserts.
grep -rlE '^import GameApi$' "$src/Game" "$src/Game.lean" | while read -r file; do
  sed -i 's/^import GameApi$/import GameServer/' "$file"
done
sed -i -E 's/^(TacticDoc .*) insert ".*"$/\1/' "$src/Game/Doc/Tactics.lean"

# The build only creates this folder's subfolder
mkdir -p "$port/wasm/out/pot-templates"

# Only this game
cp "$repo/browser/catalog.json" "$port/wasm/catalog.json"
rm -rf "$port/client/public/data/g" "$port/client/public/i18n/g"
echo '{ "schema": "qed64.snapshot-index/v1", "snapshots": [] }' > "$port/client/public/snapshots/index.json"
# Open Logic Lab from the root and from old bookmarks. Level numbers changed,
# so send old deep links to the map. Leave current game links alone.
sed -i 's|<title>.*</title>|<title>Geometric Anatomy · Logic Lab</title>|' "$port/client/index.html"
sed -i "0,/<head>/s||<head><script>if (['', '#', '#/', '#/g/wyqtor/anatomy-of-theoretical-physics'].includes(location.hash.split('/').slice(0, 4).join('/'))) location.replace('#/g/wyqtor/anatomy-of-theoretical-physics-lab')</script>|" "$port/client/index.html"
grep -q "location.replace('#/g/wyqtor" "$port/client/index.html"
(cd "$port" && node scripts/game-roots.mjs && node scripts/games-manifest.mjs --check)
