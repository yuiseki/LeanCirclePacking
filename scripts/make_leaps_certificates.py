#!/usr/bin/env python3
"""Write the fifteen Leaps in Bounds certificate candidates for n = 22..36.

The proofs are too large to keep in Leaps in Bounds (over 500 kB with their
dependencies) and use Lean 4.35.0, so each certificate is an attested Lean
proof: `lean.url` links to Challenge.lean at a public commit of this
repository, and `attestation` names who checked it.

Until those facts exist, run without options: the files get the literal
marker PENDING where the commit and the attestation go, so that they cannot
pass Leaps in Bounds' checks by accident. Once they exist, run

  scripts/make_leaps_certificates.py --commit SHA \
      --palomar-id PALOMAR-YYYY-MM-DD-NNNNNN --palomar-version 1 \
      --workflow-commit SHA --date YYYY-MM-DD

or, for a Comparator run in this repository's CI instead of Palomar,

  scripts/make_leaps_certificates.py --commit SHA --ci-run URL --date YYYY-MM-DD
"""
import argparse
from fractions import Fraction
from pathlib import Path
import importlib.util
import re

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("gen_statements", ROOT / "scripts" / "gen_statements.py")
GEN = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(GEN)

REPO = "https://github.com/yuiseki/LeanCirclePacking"
OUT = ROOT / "certificates" / "leaps-in-bounds" / "circle-in-circle"
SHA = re.compile(r"[0-9a-f]{40}")


def file_value(value: str) -> str:
    return value.replace(".", "p")


def notes(n: int, value: str) -> str:
    q = Fraction(value)
    text = (
        f"Oler's inequality (Oler 1961, in the form of Folkman and Graham 1969) for n unit disks "
        f"in a disk of radius R: n <= π(R-1)^2/(2√3) + π(R-1)/2 + 1, with no general-position "
        f"assumption; this inequality is itself proved and compared in the same configuration as "
        f"`LeanCirclePacking.unit_disk_packing_count_bound`. With π < 63/20 and √3 > 17/10, the right side at R = {value} is less than "
        f"{1 + Fraction(63, 68) * (q - 1) ** 2 + Fraction(63, 40) * (q - 1)} < {n}, so R({n}) > {value}. "
        f"The bound is not new mathematics beyond Oler's inequality; the contribution is the Lean proof. "
        f"The theorem `LeanCirclePacking.packing{n}_lower` (Challenge.lean and Solution.lean, Lean and "
        f"Mathlib v4.35.0) states RadicalLowerBound {n} with the definitions of IsPacking, LowerBound and "
        f"radical unfolded into Mathlib's, so it matches the statement here by Iff.rfl. The proof modules, "
        f"ported from LeanComputationalGeometry, take about 1.36 MB, over the 500 kB limit, and use Lean "
        f"v4.35.0, hence the attestation. Proved in Lean by an AI agent, GPT-6 Luna Medium, directed by yuiseki, in LeanComputationalGeometry; ported here with Claude Code."
    )
    if n in (22, 23):
        text += (f" R(n) is nondecreasing, so the 2026 computer-assisted lower bound R(20) >= 5.122 "
                 f"(nor-2026, not peer reviewed) gives a stronger bound for n = {n}; this one does not "
                 f"depend on it.")
    return text


def yaml(n: int, value: str, args) -> str:
    commit = args.commit or "PENDING"
    lines = [
        f"constant: circle-in-circle-{n}",
        "bound: lower",
        f"value: '{value}'",
        "kind: lean",
        "lean:",
        f"  url: {REPO}/blob/{commit}/Challenge.lean",
        f"  theorem: LeanCirclePacking.packing{n}_lower",
        "attestation:",
    ]
    if args.palomar_id:
        lines += [
            "  by: Palomar",
            "  checker: https://github.com/PalomarRegistry/PalomarSubmission/blob/"
            f"{args.workflow_commit}/.github/workflows/submission.yml",
            "  command: Palomar's submission workflow (Comparator, with the Lean kernel, nanoda and con-ron)",
            "  notes: Registered as https://palomar-registry.org/entry?id="
            f"{args.palomar_id}&version={args.palomar_version}",
        ]
    elif args.ci_run:
        lines += [
            "  by: yuiseki",
            f"  checker: {REPO}/blob/{commit}/comparator.json",
            "  command: lake comparator --config=comparator.json and --paranoid (Lean 4.35.0 Lake)",
            f"  notes: GitHub Actions run {args.ci_run}",
        ]
    else:
        lines += [
            "  by: PENDING",
            "  checker: PENDING",
            "  command: PENDING",
        ]
    lines += [
        "submitted_by: yuiseki",
        f"date: {args.date or 'PENDING'}",
        "notes: >-",
        "  " + notes(n, value),
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--commit")
    parser.add_argument("--palomar-id")
    parser.add_argument("--palomar-version", default="1")
    parser.add_argument("--workflow-commit")
    parser.add_argument("--ci-run")
    parser.add_argument("--date")
    args = parser.parse_args()
    if args.commit and not SHA.fullmatch(args.commit):
        parser.error("--commit must be a full 40-character commit hash")
    if args.palomar_id and not (args.workflow_commit and SHA.fullmatch(args.workflow_commit)):
        parser.error("--palomar-id needs --workflow-commit, a full commit hash")
    if args.palomar_id and args.ci_run:
        parser.error("give either --palomar-id or --ci-run")
    OUT.mkdir(parents=True, exist_ok=True)
    for n, value in GEN.BOUNDS.items():
        (OUT / f"circle-in-circle-{n}-lower-{file_value(value)}.yml").write_text(yaml(n, value, args))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
