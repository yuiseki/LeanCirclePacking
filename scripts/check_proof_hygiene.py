#!/usr/bin/env python3
"""Check Palomar module headers and reject proof escapes outside Challenge.lean."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN = re.compile(r"\b(?:sorry|admit|native_decide|axiom)\b|Lean\.ofReduceBool")
EXPECTED_CHALLENGE_HOLES = 19


def mask_comments_and_strings(text: str) -> str:
    """Replace comments and strings with spaces while preserving newlines."""
    out = list(text)
    i = 0
    depth = 0
    in_string = False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                out[i] = out[i + 1] = " "
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                out[i] = out[i + 1] = " "
                depth -= 1
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif in_string:
            if text[i] == "\\":
                if text[i] != "\n":
                    out[i] = " "
                if i + 1 < len(text):
                    if text[i + 1] != "\n":
                        out[i + 1] = " "
                    i += 2
                else:
                    i += 1
            elif text[i] == '"':
                out[i] = " "
                in_string = False
                i += 1
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif text.startswith("/-", i):
            out[i] = out[i + 1] = " "
            depth = 1
            i += 2
        elif text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                out[i] = " "
                i += 1
        elif text[i] == '"':
            out[i] = " "
            in_string = True
            i += 1
        else:
            i += 1
    return "".join(out)


def lean_files():
    for path in ROOT.rglob("*.lean"):
        if any(part in {".git", ".lake"} for part in path.parts):
            continue
        yield path


def main() -> int:
    failures = []
    challenge_holes = 0
    paths = list(lean_files())
    for path in paths:
        if path.is_symlink():
            failures.append(f"Lean symlink is not allowed: {path.relative_to(ROOT)}")
            continue
        text = path.read_text(encoding="utf-8")
        code = mask_comments_and_strings(text)
        if not re.search(r"(?m)^\s*module\s*$", code):
            failures.append(f"missing module header: {path.relative_to(ROOT)}")
        if len(text.splitlines()) > 10_000:
            failures.append(f"source exceeds 10,000 lines: {path.relative_to(ROOT)}")
        tokens = list(FORBIDDEN.finditer(code))
        if path == ROOT / "Challenge.lean":
            sorry_count = len(re.findall(r"\bsorry\b", code))
            challenge_holes = sorry_count
            other = [m.group(0) for m in tokens if m.group(0) != "sorry"]
            if other:
                failures.append(f"forbidden proof escape in Challenge.lean: {other}")
        elif tokens:
            failures.append(
                f"forbidden proof escape in {path.relative_to(ROOT)}: "
                f"{[m.group(0) for m in tokens]}"
            )
    if challenge_holes != EXPECTED_CHALLENGE_HOLES:
        failures.append(
            f"Challenge.lean must contain exactly {EXPECTED_CHALLENGE_HOLES} intentional holes; "
            f"found {challenge_holes}"
        )
    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    print(f"checked {len(paths)} Lean files; {challenge_holes} Challenge holes; no proof escapes")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
