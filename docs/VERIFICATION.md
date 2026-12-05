# Verification record

All local runs on 2026-12-05, on the author's Linux machine, each under
`systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 -p CPUQuota=400%`,
with Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Lake
`5.0.0-src+eb6cafb`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Nothing here is a Palomar verification or an independent review.

## Nineteen compared theorems (commit `2393a04` and later)

Local runs after adding the four general theorems:

| Check | Result |
|---|---|
| `lake build` (all default targets) | `Build completed successfully (3011 jobs)`; the only warnings are the 19 intentional `sorry` holes in `Challenge.lean` |
| `lake build LeanCirclePackingAudit` | success; the 31 audited theorems, including the 19 compared ones, each depend on exactly `propext`, `Classical.choice`, `Quot.sound` |
| `scripts/check_proof_hygiene.py` | 73 Lean files, all with `module` headers, 19 Challenge holes, no proof escapes elsewhere |
| `scripts/gen_statements.py --check` | `Challenge.lean`, `Solution.lean`, `comparator.json`, `ExternalStatementMatch.lean`, `StatementSanity.lean` and the external check are up to date |
| `scripts/compare_statements.py` | `19 declarations have identical types in Challenge and Solution` (raw elaborated types, each module imported alone) |
| `StatementSanity.lean` (built by `lake build`) | the unit edge satisfies every hypothesis of `folkman_graham_oler_inequality` and attains equality; one point or one unit disk satisfies the other three, each bound equal to 1 |
| `python3 -m unittest discover -s tests` | 21 tests OK, including 11 one-change mutations of the general statements, each rejected by the proof |
| `lake env leanchecker M` for `Solution`, `StatementSanity`, `LeanCirclePacking.Oler`, `LeanCirclePacking` | each exit 0, 9 to 16 s, at most 5.2 GB |
| `git diff --check` | clean |

The 64 ported modules are unchanged since the per-module `leanchecker` run
below.

Leaps in Bounds `formal/` at `cbc48d5282a51b9dcf0d0cab440239f67dcbf9cc`
(Lean and Mathlib v4.36.0; the circle-in-circle statements are unchanged at
`main` = `24de565069f4b826fc3807fa44330567146a90ed`):
`lake env lean research/leaps-external/StatementMatch.lean` exits 0 with no
warnings: the fifteen bounds are `Iff.rfl` to `RadicalLowerBound`, and the
hypothesis of `unit_disk_packing_count_bound` and
`unit_disk_packing_radius_lower_bound` is `Iff.rfl` to `IsPacking R c`. A copy
with the ball radius changed from 1 to 2 in those two statements fails with 2
errors.

### GitHub Actions, commit `54041aa5e45f8cc4a03d832e023d9657f5ffa1c9`

[Run 47486692413](https://github.com/yuiseki/LeanCirclePacking/actions/runs/47486692413),
Ubuntu runner, Lean 4.35.0's bundled Lake Comparator, all steps successful:

| Step | Result |
|---|---|
| hygiene, generated files, `lake build` (3011 jobs), axiom audit | success |
| `scripts/compare_statements.py` | `19 declarations have identical types in Challenge and Solution` |
| unit and Lean rejection tests | `Ran 21 tests`, OK |
| `leanchecker LeanCirclePacking.Oler LeanCirclePacking Solution StatementSanity` | success |
| `lake comparator --config=comparator.json` | the four general theorems and the fifteen bounds exported from Challenge and Solution; `Lean default kernel accepts the solution`; `Your solution is okay!` |
| `lake comparator --config=comparator.json --paranoid` | accepted by the Lean paranoid kernel, lean4lean (`checked 51738 declarations`), nanoda, con-leche and con-ron (`accepted 51741 declarations (--verified)`) and the Lean default kernel; `Your solution is okay!` |

Later commits change only documents; each has its own CI run on the
repository's Actions page. This is the project's own CI, not a Palomar
verification or an independent review.

## Fifteen compared theorems (commits up to `83a726f`)

| Check | Result |
|---|---|
| Clean clone of commit `a3a3e0a`, pinned dependencies, `lake exe cache get` | success, 32 s |
| `lake build` (all default targets) | `Build completed successfully (3009 jobs)`, 185 s; the only warnings are the 15 intentional `sorry` holes in `Challenge.lean` |
| `lake build LeanCirclePackingAudit` | success; the 27 audited theorems each depend on exactly `propext`, `Classical.choice`, `Quot.sound` |
| `scripts/check_proof_hygiene.py` | 72 Lean files, all with `module` headers, at most 10,000 lines, 15 Challenge holes, no `sorry`, `admit`, `native_decide`, `axiom` or `Lean.ofReduceBool` elsewhere |
| `scripts/gen_statements.py --check` | generated files up to date |
| `python3 -m unittest discover -s tests` | 14 tests OK (in the clean clone; a 15th, on the candidates, was added afterwards and passes) |
| `lake env leanchecker LeanCirclePacking.Oler LeanCirclePacking Solution` | exit 0, 37 s |
| `lake env leanchecker M`, separately for each of the 64 ported modules, the bridge, the root module and `Solution` | 67 of 67 exit 0; 538 s in total; at most 5.3 GB |
| `git status` in the clean clone afterwards | clean |

The full build of the ported library takes about 70 s of wall time with four
cores once Mathlib is unpacked; the largest module, `OlerComplex.lean`
(5,567 lines), builds in about 23 s.

### Comparator (GitHub Actions), fifteen-theorem version

Locally, `python3 scripts/run_comparator.py` and `--paranoid` stop before
checking, with `bwrap: setting up uid map: Permission denied`: this machine
does not allow the unprivileged user namespace that Lake's sandbox needs. No
host setting was changed and the unsandboxed mode was not used.

[GitHub Actions run 47453807685](https://github.com/yuiseki/LeanCirclePacking/actions/runs/47453807685), commit `349b1d3238d8d567e6bdb8dff501899da308a653`, Ubuntu runner, Lean
4.35.0's bundled Lake Comparator, all steps successful:

| Step | Result |
|---|---|
| hygiene, generated files, `lake build`, axiom audit, 14 tests, `leanchecker` | success |
| `lake comparator --config=comparator.json` | the 15 theorems exported from Challenge and Solution; `Lean default kernel accepts the solution`; `Your solution is okay!` |
| `lake comparator --config=comparator.json --paranoid` | accepted by the Lean paranoid kernel, lean4lean (`checked 51730 declarations`), nanoda, con-leche and con-ron (`accepted 51733 declarations (--verified)`) and the Lean default kernel; `Your solution is okay!` |

This is the project's own CI, not a Palomar verification or an independent
review.

### Leaps in Bounds, commit `cbc48d5282a51b9dcf0d0cab440239f67dcbf9cc`

In a disposable worktree of that commit, with its `formal/` project (Lean and
Mathlib v4.36.0):

| Check | Result |
|---|---|
| `lake env lean research/leaps-external/StatementMatch.lean` | exit 0: the fifteen statements are `Iff.rfl` to the trusted `RadicalLowerBound` |
| the same with the numerator, the number of disks, the ball radius or `≤` changed in one statement | each rejected with a type error |
| `scripts/verify_leaps_direct.sh` (N = 4, 6, 7) | `check_certificates.py`: three new lower bounds; `verify_certificates.py --dry-run --base HEAD`: `Lean: 3 of 3 ok (25.8s)`, `3 of 3 certificates passed` (`docs/logs/leaps-direct-cbc48d5.log`) |
| the same checker on a copy claiming R(6) ≥ 3.1 and on one naming the wrong theorem | `0 of 2 certificates passed`, each with the expected type mismatch |
