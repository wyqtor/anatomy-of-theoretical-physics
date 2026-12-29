#!/usr/bin/env python3
"""Replay the sample solution of every level under the normal rules.

The build and the browser sweep accept a solution that uses a tactic or theorem the
player has not unlocked yet. Here that is an error. Run from the root after `lake build`:

    python3 Test/unlocked.py               every level
    python3 Test/unlocked.py Order Sets    only these worlds
    python3 Test/unlocked.py --print       show the Lean file, don't run it
"""
import pathlib
import re
import subprocess
import sys

LEVELS = pathlib.Path(__file__).resolve().parent.parent / "Game" / "Levels"


def solution(text):
    """The main line of a proof, one move after the other, as a player enters it:
    without comments, hints, `Branch` blocks and bullets."""
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    body = re.search(r"^Statement\b.*?:=\s*by\b(.*?)(?=^(?:Conclusion|New\w+|end)\b|\Z)", text, re.S | re.M)[1]
    # The text of a hint may span lines and contain any symbol, but quotes in it are escaped.
    body = re.sub(r'\bHint\b[^"\n]*"(?:[^"\\]|\\.)*"', "Hint", body)
    lines, skip, bullets = [], None, []
    for line in body.split("\n"):
        code = line.split("--")[0].rstrip()
        indent = len(code) - len(code.lstrip())
        code = code.strip()
        if not code or skip is not None and indent > skip:
            continue
        skip = None
        bullets = [b for b in bullets if indent >= b]
        while code.startswith("·"):
            rest = code[1:].lstrip()
            indent += len(code) - len(rest)
            bullets.append(indent)
            code = rest
        if code == "Branch":
            skip = indent
        elif code != "Hint":
            lines.append(" " * (indent - 2 * len(bullets)) + code)
    return "\n".join(lines)


def main():
    show = "--print" in sys.argv
    wanted = [name for name in sys.argv[1:] if name != "--print"]
    out = ["import Game", "import GameServer.Runner", "set_option linter.all false",
           "set_option tactic.hygienic false"]
    count = 0
    for file in sorted(LEVELS.glob("*/L*.lean")):
        text = file.read_text(encoding="utf-8")
        world, level = re.search(r'^World "(.*?)"', text, re.M)[1], re.search(r"^Level (\d+)", text, re.M)[1]
        if wanted and world not in wanted:
            continue
        count += 1
        opens = "\n".join(re.findall(r"^open .*", text, re.M))
        out.append(f'section\n{opens}\nRunner "MyGame" "{world}" {level} (difficulty := 2) (inventory := []) := by\n'
                   f"{solution(text)}\nend")
    source = "\n".join(out) + "\n"
    if show:
        print(source)
        return 0
    done = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True, capture_output=True)
    print(done.stdout + done.stderr)
    bad = "error" in done.stdout or done.returncode != 0
    print(f"{count} levels:", "see above" if bad else "every sample solution uses only what is unlocked")
    return int(bad)


if __name__ == "__main__":
    sys.exit(main())
