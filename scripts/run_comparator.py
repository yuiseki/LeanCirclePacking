#!/usr/bin/env python3
"""Run the Comparator bundled with the pinned Lake toolchain."""

import subprocess
import sys


def main(args: list[str]) -> int:
    if args not in ([], ["--paranoid"]):
        print("usage: python3 scripts/run_comparator.py [--paranoid]", file=sys.stderr)
        return 2
    command = ["lake", "comparator", "--config=comparator.json", *args]
    return subprocess.run(command, check=False).returncode


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
