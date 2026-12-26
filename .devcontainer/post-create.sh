#!/usr/bin/env bash
# Builds the game once the devcontainer is created. A codespace downloads a ready-built copy of
# the game first, so that only the levels which have changed since then are compiled. Without it,
# at least the prebuilt mathlib is downloaded, building it from scratch would take hours.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."

# Unpacks `.lake` from the release `prebuilt`, see `.github/workflows/build_non_main.yml`.
# GitHub Codespaces sets the variables. The repository can be private, so it needs the token.
download_prebuilt() {
  [ -n "${GITHUB_TOKEN:-}" ] && [ -n "${GITHUB_REPOSITORY:-}" ] || return 1
  local release="https://api.github.com/repos/$GITHUB_REPOSITORY/releases/tags/prebuilt"
  local auth="Authorization: Bearer $GITHUB_TOKEN" asset
  asset="$(curl -sSf -H "$auth" "$release" | node -p \
    'JSON.parse(fs.readFileSync(0)).assets.find(asset => asset.name === "game.tar.zst").url')" || return 1
  curl -sSfL -H "$auth" -H "Accept: application/octet-stream" "$asset" | tar --extract --zstd
}

# Without a `lake-manifest.json`, lake resolves the dependencies first, which runs mathlib's
# post-update hook. That hook would download all of mathlib instead of the part the game needs.
export MATHLIB_NO_CACHE_ON_UPDATE=1

if [ ! -d .lake/packages ]; then
  echo "Downloading Lean and the ready-built game..."
  # the first call of `lean` downloads the toolchain
  lean --version &
  if download_prebuilt; then
    echo "Unpacked the ready-built game."
  else
    echo "There is no ready-built game, compiling all levels. This takes about 10 minutes."
    rm -rf .lake
  fi
  wait
fi

# Downloads only the mathlib files that `Game/Defs.lean` imports. Not `lake exe cache get Game`: that
# doesn't look into the game's own modules, so it would download nothing, and `lake build` would
# compile mathlib from source.
# Fails if the game doesn't depend on mathlib, which has the executable `cache`.
if [ ! -d .lake/build ] && ! lake exe cache get Game/Defs.lean; then
  # the dependencies have been fetched by now
  if [ -d .lake/packages/mathlib ]; then
    echo "Downloading the prebuilt mathlib failed, not building it from scratch." >&2
    echo "Run \`lake exe cache get Game/Defs.lean\` and then \`lake build\` to try again." >&2
    exit 1
  fi
  echo "The game doesn't depend on mathlib, nothing to download."
fi

lake build
