# Submission to Leaps in Bounds and Palomar

Status on 2026-12-05: nothing has been submitted. The repository is public at
<https://github.com/yuiseki/LeanCirclePacking>. The proof commit
`349b1d3238d8d567e6bdb8dff501899da308a653` passed [CI run 47453807685](https://github.com/yuiseki/LeanCirclePacking/actions/runs/47453807685), including both Comparator modes. No
Palomar entry or attestation exists, so the attested certificates still say
`PENDING`; use that commit for `--commit`.

Leaps in Bounds was checked at `main` =
`cbc48d5282a51b9dcf0d0cab440239f67dcbf9cc` (2026-12-04). Its circle-in-circle
statement files and checker scripts are unchanged from the snapshot
`a6ae5665c5c18bafae09da57a4693987a29082e7` that the source repository used.

## Eighteen candidates

| Constant | Bound | Route | Theorem | Status |
|---|---|---|---|---|
| circle-in-circle-4 | R ≥ 1 + √2 | direct | `LeapsInBounds.Proofs.CircleInCircleLeanCertificate.radicalLowerBound_four` | passes Leaps' own checker at `cbc48d5` |
| circle-in-circle-6 | R ≥ 3 | direct | `...radicalLowerBound_six` | passes |
| circle-in-circle-7 | R ≥ 3 | direct | `...radicalLowerBound_seven` | passes |
| circle-in-circle-22 to 36 | R ≥ 4.9 to 6.3 | attested | `LeanCirclePacking.packing{n}_lower` | proved here; needs a public commit and an attestation |

### Where they stand in Leaps in Bounds

- N = 4, 6, 7: the bounds are classical (Graham 1968, in
  `literature/bounds/circle-in-circle.csv`) and optimal, matching the
  certified upper bounds. No lower certificate exists for them yet, so these
  would make the literature bounds verified. They take no discovery credit;
  the site credits the literature.
- N = 22 to 36: the literature file records no lower bound, and the coverage
  notes say why: R(n) is nondecreasing, so R(21) ≥ 4.8535 (Pirl 1969) bounds
  them, but no source states it. Leaps' check treats a first certificate with
  no stronger source as the bound's discovery. These bounds are corollaries
  of Oler's 1961 inequality, so the notes say plainly that they are not new
  mathematics. Two caveats are in the YAML notes:
  - n = 22 and 23 (4.9 and 5): monotonicity with the 2026 computer-assisted
    R(20) ≥ 5.122 (nor-2026, not peer reviewed) gives more.
  - All fifteen are far below the best packings (5.44 to 6.75), and the notes
    file `notes/circle-in-circle.md` already declines to certify another weak
    general bound beyond n = 3. A maintainer may judge these not worth adding.
    Asking in a GitHub Discussion before the pull request would settle that.

### Why N = 22 to 36 cannot be direct

- Size: the proof needs the 64 ported modules plus the bridge, about
  1.36 MB of Lean source. The limit is 500 kB per certificate.
- Version: the proof is checked with Lean and Mathlib v4.35.0; Leaps'
  `formal/` project is v4.36.0, and adding 64 library modules under
  `formal/LeapsInBounds/Proofs/` is outside what a certificate pull request
  should add.

So these use an attested Lean proof, as the certificates README allows for a
proof "built on its own library or another version of Lean or Mathlib". The
proof was not shrunk to fit.

## Statements

The fifteen Challenge theorems are `RadicalLowerBound n [(a, 1)] d` with
`IsPacking`, `LowerBound` and `radical` unfolded into Mathlib definitions.
`a / d` is the reduced fraction that Leaps' checker writes for the value
(`parse_radical(value).lean_args()`), for example `[(26, 1)] 5` for 5.2 and
`[(5, 1)] 1` for 5, not `[(52, 1)] 10`. The checks:

- `ExternalStatementMatch.lean` (built by `lake build`): each Challenge type,
  taken with `type_of%`, is `Iff.rfl` to a snapshot of the trusted
  definitions, in this project's Lean 4.35.0. This is a snapshot check.
- `research/leaps-external/StatementMatch.lean`: the same statements, written
  out, are `Iff.rfl` to the real `LeapsInBounds.CircleInCircle.RadicalLowerBound`
  inside Leaps' `formal/` project at `cbc48d5`, Lean 4.36.0. Run on
  2026-12-05: exit 0. Four mutated copies (numerator, number of disks, ball
  radius, `<` for `≤`) were each rejected with a type error. This is the
  external check.
- `tests/test_lean_rejects.py`: a threshold above the certified one is not
  provable by the same proof (`linarith failed`), and other numbers fail the
  statement match (`Type mismatch`).

## Direct route: N = 4, 6, 7

Files: `certificates/leaps-in-bounds/formal/LeapsInBounds/Proofs/CircleInCircleLeanCertificate.lean`
(48 kB) and `certificates/leaps-in-bounds/circle-in-circle/circle-in-circle-{4-lower-1-sqrt2,6-lower-3,7-lower-3}.yml`.

Reproduce, with a Leaps in Bounds checkout at `cbc48d5` whose `formal/` has
run `lake exe cache get` and whose Python requirements are installed:

```bash
LEAPS_PYTHON=/path/to/leaps/.venv/bin/python \
  systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  bash scripts/verify_leaps_direct.sh /path/to/leaps-in-bounds
```

Result on 2026-12-05 (`docs/logs/leaps-direct-cbc48d5.log`):
`check_certificates.py` recognized three new lower bounds and
`verify_certificates.py --dry-run --base HEAD` reported `Lean: 3 of 3 ok
(25.8s)` and `3 of 3 certificates passed`. The same checker rejected a copy
claiming R(6) ≥ 3.1 and one naming the wrong theorem.

For the pull request: copy the proof module to `formal/LeapsInBounds/Proofs/`
and the three YAML files to `certificates/circle-in-circle/`, set `date` to
the UTC day of submission, and run the script again on the then-current
`main`.

## Attested route: N = 22 to 36

### Option 1: Palomar

Checked on 2026-12-05 against the Palomar policy
(`PalomarPolicy/CONTRIBUTING.md`) and `submit.palomar-registry.org/llms.txt`:

| Requirement | This repository |
|---|---|
| `module` header in every `.lean` file | yes, checked by `scripts/check_proof_hygiene.py` (72 files) |
| at most 10,000 lines per file | largest is `OlerComplex.lean`, 5,567 lines |
| Challenge at most 1,000 lines and 100 KiB | 206 lines, 8,191 bytes (below the 300-line and 32 KiB warnings) |
| Challenge imports only Mathlib | yes (`trust.level` should be `high`) |
| `comparator.json`: four required keys, axioms only the three standard ones | yes, plus `definition_names: []` |
| one `LICENSE`, SPDX matching `formalization.yaml` | Apache-2.0 |
| `lake-manifest.json` committed, Git deps pinned to full SHAs on github.com | yes |
| no compiled artifacts outside `.lake`, repository under 500 MiB | yes |
| human authors only in `formalization.yaml` | yes |

The main risk is research interest. Palomar registers only results that
"could plausibly warrant a research paper or a serious research note", and
the Leaps README warns that it "may reject one that follows easily from a
known bound". The fifteen numbers follow from Oler's inequality by
arithmetic. What could be of interest is the formal proof of Oler's
inequality itself, for arbitrary finite separated sets without general
position (`PlanarSimplicialComplex.oler_global_bound`, `oler_bound_in_disk`).
Whether Palomar accepts that framing is unknown; a rejection is permanent for
that submission.

Steps (the repository is public and its CI has passed):

1. Run Palomar's reusable workflow
   `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml`, at a
   full commit, with `mode: full`, `execution_profile: palomar-standard-v1`
   and a 12-character lowercase `request_id`; continue only on `status: pass`.
2. Submit through `https://submit.palomar-registry.org/` with the public
   commit and `comparator.json`. The authorization answer is recorded
   permanently and must be the author's own.
3. Once registered, check the entry JSON as the certificates README lists
   (status `registered`, `source.commit`, `verification.workflow_commit`,
   theorem names, empty `definition_names`, three axioms, trust `high`), then
   write the certificates:

```bash
python3 scripts/make_leaps_certificates.py --commit <public commit> \
  --palomar-id PALOMAR-YYYY-MM-DD-NNNNNN --palomar-version 1 \
  --workflow-commit <verification.workflow_commit> --date <UTC date>
```

### Option 2: this repository's Comparator run

If Palomar declines, the certificates README accepts "a Comparator
configuration as its checker". The CI workflow runs
`lake comparator --config=comparator.json` and `--paranoid` on an Ubuntu
runner. It is the authors' own check, which counts for less than an
independent one.

```bash
python3 scripts/make_leaps_certificates.py --commit <public commit> \
  --ci-run <Actions run URL> --date <UTC date>
```

## Comparator and kernel checks

| Check | Where | Result |
|---|---|---|
| `lake build` (library, Challenge, Solution, statement match, audit) | local | success, no warnings except the 15 intentional Challenge holes |
| axiom audit (`LeanCirclePacking/Axioms.lean`, 27 theorems) | local | each depends on exactly `propext`, `Classical.choice`, `Quot.sound` |
| Lean kernel replay (`leanchecker`) of all 64 ported modules, the bridge, the root and `Solution` | local | see `docs/VERIFICATION.md` |
| `lake comparator` regular and `--paranoid` | local | not run: Lake's sandbox stops at `bwrap: setting up uid map: Permission denied`. No host setting was changed and the unsandboxed mode was not used |
| `lake comparator` regular and `--paranoid` (Lean kernels, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) | CI, [run 47453807685](https://github.com/yuiseki/LeanCirclePacking/actions/runs/47453807685) | both passed: `Your solution is okay!` |

## Before submitting

- The source proofs in LeanComputationalGeometry were written by GPT-6 Luna
  Medium, directed by yuiseki (stated by the author on 2026-12-05; the source
  history does not record it). The YAML notes and `formalization.yaml` say
  so; this port was prepared with Claude Code.
- Check the bibliographic details of Oler (1961), Folkman and Graham (1969)
  and Graham (1968).
- Recheck Leaps in Bounds `main` for changes to the statements, the checker
  or existing circle-in-circle lower certificates, and Palomar's policy.
