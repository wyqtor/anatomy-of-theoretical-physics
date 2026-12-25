#!/usr/bin/env bash
# Starts the game server (leangame), which the Dockerfile installs in `/opt/lean/leangame`, at
# port 3000. Runs when VS Code connects to the devcontainer. Stop it with Ctrl+C and start it
# again with `.devcontainer/start-server.sh`.
set -euo pipefail

GAME_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
GAME="$(basename "$GAME_DIR" | tr '[:upper:]' '[:lower:]')"

# In GitHub Codespaces, port 3000 has its own web address, which the server has to accept.
if [ -n "${CODESPACE_NAME:-}" ]; then
  HOST="$CODESPACE_NAME-3000.${GITHUB_CODESPACES_PORT_FORWARDING_DOMAIN:-app.github.dev}"
  URL="https://$HOST/g/local/$GAME"
  export __VITE_ADDITIONAL_SERVER_ALLOWED_HOSTS="$HOST"
else
  URL="http://localhost:3000/g/local/$GAME"
fi

# e.g. after reloading the window, the server may still be running
if curl --silent --fail --max-time 2 --output /dev/null http://localhost:3000; then
  echo "The game server is already running: $URL"
  exit 0
fi

# The server finds the games in the folders next to its own. Its start page skips a folder that
# is itself a link, so this is a real folder with links to everything in the game. `.lake` has to
# be there already, in case the first build is still running.
LINKS="/opt/lean/$(basename "$GAME_DIR")"
mkdir -p "$GAME_DIR/.lake"
rm -rf "$LINKS"
mkdir "$LINKS"
find "$GAME_DIR" -mindepth 1 -maxdepth 1 -exec ln --symbolic --target-directory="$LINKS" {} +

echo "Starting the game server, the game will be at $URL"
echo "After changing the game, run \`lake build\` and reload the page."
cd /opt/lean/leangame
exec npm start
