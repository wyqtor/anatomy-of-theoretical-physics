# Host of the game "Geometric Anatomy"

A finished Cloudflare Worker, made for a private ChatGPT Site. It has no dependencies.

- `npm run build` copies `worker.js` to `dist/server/index.js`. There are no static files and no database.
- It needs one R2 bucket with the binding `BUCKET` (`.openai/hosting.json`).
- The Worker must answer every path itself, and its response headers must arrive unchanged:
  the game needs `Cross-Origin-Opener-Policy: same-origin` and `Cross-Origin-Embedder-Policy: require-corp`.
- The game itself is one file of a few hundred MB, `geometric-anatomy.game`. The owner uploads it on the
  start page, in parts of 32 MB. The first browser that uploads a game is the only one that can replace it.
