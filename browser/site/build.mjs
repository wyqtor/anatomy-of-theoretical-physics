// The layout that ChatGPT Sites deploys: the Worker, static files (there are none), the settings
import { cpSync, mkdirSync, rmSync } from "node:fs";
rmSync("dist", { recursive: true, force: true });
mkdirSync("dist/server", { recursive: true });
mkdirSync("dist/client", { recursive: true });
cpSync("worker.js", "dist/server/index.js");
cpSync(".openai", "dist/.openai", { recursive: true });
