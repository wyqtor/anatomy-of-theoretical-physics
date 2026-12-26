FROM mcr.microsoft.com/devcontainers/javascript-node:26-bookworm

# to unpack the ready-built game, see `post-create.sh`
RUN apt-get update && apt-get install -y --no-install-recommends zstd && rm -rf /var/lib/apt/lists/*

# The game server (leangame) in the version of the game, e.g. `v4.35.0` for
# `leanprover/lean4:v4.35.0`. It is not in `/workspaces`, because GitHub Codespaces mounts a
# volume there which hides the files of the image. The server finds the game as a sibling
# folder, so `start-server.sh` links the game into `/opt/lean`. Docker caches this step: after
# a tag has moved, rebuild without cache.
COPY lean-toolchain /tmp/lean-toolchain
RUN mkdir -p /opt/lean && chown node:node /opt/lean

USER node

RUN version="$(sed -E 's/.*:(v[0-9.]+).*/\1/' /tmp/lean-toolchain)" \
  && git clone --depth 1 --branch "$version" https://github.com/leanprover-community/lean4game.git /opt/lean/leangame

# the browser for the tests of the game server is not needed
RUN cd /opt/lean/leangame && CYPRESS_INSTALL_BINARY=0 npm ci && npm cache clean --force

# install elan and the Lean toolchain of the game
RUN curl https://elan.lean-lang.org/elan-init.sh -sSf \
  | sh -s -- -y --default-toolchain "$(cat /tmp/lean-toolchain)"
ENV PATH="/home/node/.elan/bin:${PATH}"
