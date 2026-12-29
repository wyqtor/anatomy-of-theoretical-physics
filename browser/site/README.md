# Geometric Anatomy browser host

This folder builds a private, owner-only Cloudflare Worker. Put the entire
host behind authenticated access, including the update and upload routes.
The Worker relies on that access gate. It needs one private R2 bucket bound
as `BUCKET`, no database, no GitHub token and no npm dependencies.

## Build and run

1. From this directory in a checkout, use Node 24 and run
   `node --test updater.test.mjs`, then `npm run build`. The tests use
   `../pack.mjs` and local fixtures for GitHub and R2.
2. Keep the hidden `.openai/hosting.json` binding declaration. For ChatGPT
   Sites, use the destination Site's own project ID. Deploy
   `dist/server/index.js` as the Worker for every route. The host must pass
   through the cross-origin isolation headers for Lean's worker threads.
3. Visit the root to install the public
   [browser release](https://github.com/wyqtor/anatomy-of-theoretical-physics/releases/tag/browser).
   Keep the page open during the download. Use `/_updates` to check manually.

## Updates

The root and `/index.html` check on launch if ten minutes have elapsed since
the last successful check. The Worker streams `geometric-anatomy.game` to R2,
checks the release digest and package index, then switches the active pointer
only if no other installation took its place. An unchanged release needs no
new download. Open `/?playInstalled=1` to skip the check if GitHub is down.

At `/_upload` the original multipart installer still accepts a local file.
Only the browser that first uploaded a file can replace it manually. A manual
install pauses automatic updates until you choose **Switch to GitHub** at
`/_updates`. Browser progress stays in local storage on the same origin.
