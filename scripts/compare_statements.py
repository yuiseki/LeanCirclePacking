#!/usr/bin/env python3
"""Check that Challenge and Solution declare the same types for every compared name.

A local check in the spirit of Comparator, which needs a Linux sandbox: for
each name in `comparator.json`, Lean prints the elaborated type of the
declaration once with only `Challenge` imported and once with only `Solution`
imported, and the two printouts must be identical. The printout is the raw
expression (`Expr.dbgToString`, with full constant names and universe levels),
not pretty-printed notation. Run after `lake build`.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]

PROGRAM = """import {module}
open Lean Elab Command
#eval show CommandElabM Unit from do
  let env ← getEnv
  for n in [{names}] do
    match env.find? n with
    | some c => IO.println s!"{{n}}\\t{{c.type.hash}}\\t{{c.type.dbgToString}}"
    | none => IO.println s!"{{n}}\\tMISSING"
"""


def types(module: str, names: list[str]) -> dict[str, str]:
    source = PROGRAM.format(module=module, names=", ".join(f"`{n}" for n in names))
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Types.lean"
        path.write_text(source)
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                capture_output=True, text=True, check=False)
    if result.returncode != 0:
        raise RuntimeError(f"lean failed for {module}:\n{result.stdout}{result.stderr}")
    out = {}
    for line in result.stdout.splitlines():
        name, _, rest = line.partition("\t")
        if name in names:
            out[name] = rest
    return out


def main(args: list[str]) -> int:
    if args:
        print("usage: python3 scripts/compare_statements.py", file=sys.stderr)
        return 2
    config = json.loads((ROOT / "comparator.json").read_text())
    names = config["theorem_names"] + config.get("definition_names", [])
    challenge = types(config["challenge_module"], names)
    solution = types(config["solution_module"], names)
    failures = []
    for name in names:
        c, s = challenge.get(name), solution.get(name)
        if c is None or s is None or c.endswith("MISSING") or s.endswith("MISSING"):
            failures.append(f"{name}: missing")
        elif c != s:
            failures.append(f"{name}: types differ")
    for failure in failures:
        print(failure, file=sys.stderr)
    if failures:
        return 1
    print(f"{len(names)} declarations have identical types in "
          f"{config['challenge_module']} and {config['solution_module']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
