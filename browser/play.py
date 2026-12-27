"""Serve the unpacked Logic Lab artifact on this computer. Python 3.9+, no packages."""

import json
import re
import sys
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import unquote, urlsplit

PACK = Path(__file__).with_name("geometric-anatomy-lab.game")
ADDRESS = ("127.0.0.1", 8765)  # Keep the origin stable so proofs persist between sessions.


def read_index(pack):
    """Read only the directory of the static-pack/v1 file written by pack.mjs."""
    with pack.open("rb") as stream:
        end = stream.seek(-16, 2)
        length = int(stream.read(16))
        if not 0 < length <= min(end, 16 * 1024 * 1024):
            raise ValueError("Invalid game index length")
        stream.seek(end - length)
        index = json.loads(stream.read(length))
    if index["format"] != "static-pack/v1" or "/index.html" not in index["files"]:
        raise ValueError("Unrecognised game file")
    for offset, size, mime, tag, _ in index["files"].values():
        if min(offset, size) < 0 or offset + size > end - length or re.search(r"[\r\n]", mime + tag):
            raise ValueError("Invalid game index entry")
    return index["files"]


class Game(BaseHTTPRequestHandler):
    def do_HEAD(self):
        self.do_GET()

    def do_GET(self):
        if self.headers.get("Host") != "%s:%d" % self.server.server_address:
            return self.send_error(403)
        path = unquote(urlsplit(self.path).path)
        entry = self.server.files.get("/index.html" if path == "/" else path)
        if entry is None:
            return self.send_error(404)
        offset, size, mime, tag, zipped = entry
        etag = '"' + tag + '"'
        start, stop, status = 0, size, 200
        span = re.fullmatch(r"bytes=(\d*)-(\d*)", self.headers.get("Range", ""))
        if self.headers.get("If-None-Match") == etag:
            status = 304
        elif span and any(span.groups()) and not zipped and self.headers.get("If-Range", etag) == etag:
            first, last = span.groups()
            start = int(first) if first else max(0, size - int(last))
            if first and last:
                stop = min(size, int(last) + 1)
            status = 206 if start < stop else 416
        self.send_response(status)
        self.send_header("Cross-Origin-Opener-Policy", "same-origin")
        self.send_header("Cross-Origin-Embedder-Policy", "require-corp")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")
        self.send_header("Content-Security-Policy", "connect-src 'self' blob: data:")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cache-Control", "no-cache, no-transform")
        self.send_header("ETag", etag)
        self.send_header("Content-Type", mime)
        if zipped:
            self.send_header("Content-Encoding", "gzip")
        else:
            self.send_header("Accept-Ranges", "bytes")
        if status == 416:
            self.send_header("Content-Range", f"bytes */{size}")
            self.send_header("Content-Length", "0")
        elif status != 304:
            if status == 206:
                self.send_header("Content-Range", f"bytes {start}-{stop - 1}/{size}")
            self.send_header("Content-Length", str(stop - start))
        self.end_headers()
        if self.command == "GET" and status in (200, 206):
            try:
                with self.server.pack.open("rb") as stream:
                    stream.seek(offset + start)
                    remaining = stop - start
                    while remaining:
                        data = stream.read(min(remaining, 1024 * 1024))
                        if not data:
                            break
                        self.wfile.write(data)
                        remaining -= len(data)
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError):
                pass  # The browser cancelled a download.

    def log_request(self, code="-", size="-"):
        if code not in (200, 206, 304):
            super().log_request(code, size)


def main():
    if not PACK.is_file():
        sys.exit(f"Extract the entire zip first. Keep {PACK.name} beside play.py.")
    files = read_index(PACK)
    with ThreadingHTTPServer(ADDRESS, Game) as server:
        server.files, server.pack = files, PACK
        url = "http://%s:%d/" % ADDRESS
        print(f"Logic Lab is running at {url}\nUse desktop Edge or Chrome. Press Ctrl+C to stop.")
        webbrowser.open(url)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    main()
