# Submission to Palomar and Leaps in Bounds

## Status on 2026-12-05

- An earlier Palomar submission of commit
  `83a726f8790a69d6baf3d94886202c391317f190` compared only the fifteen
  numerical bounds. It passed mechanical verification and the Challenge
  rendering check, and was rejected in editorial review on research interest:
  "The fifteen selected bounds are direct numerical corollaries of Oler's
  inequality and do not establish a contribution that could plausibly warrant
  a research paper or serious research note." The review suggested comparing
  "a result of independent mathematical interest ..., such as a general packing
  theorem". Because the research-interest check failed, the metadata,
  statement alignment, definition fidelity and proof account checks were not
  run; none of them has been passed.
- The present version adds the general theorems that were already proved to
  the compared statements (below). Palomar registered it as
  [PALOMAR-2026-12-05-000031 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-05-000031&version=1)
  at source commit `c248772fad11ccbcf2fcbd3831b79c707833018a`, with workflow
  commit `c24b5f1d249c7ada417b13c4875b126a40b693eb` (nanoda and con-ron
  kernels), status `registered`, empty `definition_names` and trust level
  `high`. The automated review found no blocking problem; its one note, on how
  the abstract and step 7 of `docs/PROOF.md` described the disk perimeter bound,
  is addressed in `fe53f2bc767b48e4ae92f2c3c7876cd0a029abab`, which changes only
  documents. The entry's abstract is the one at `c248772`.
- The attested Leaps in Bounds certificates for N = 22 to 36 in
  `certificates/leaps-in-bounds/circle-in-circle/` point at that entry.

## What is compared

`comparator.json` selects nineteen theorems, with `definition_names: []` and
the three standard axioms:

| Theorem | Statement |
|---|---|
| `LeanCirclePacking.folkman_graham_oler_inequality` | Folkman–Graham: `|V| ≤ (2/√3) A + P/2 + χ` for a finite planar simplicial complex with vertices pairwise at least 1 apart |
| `LeanCirclePacking.oler_inequality_in_disk` | Oler in a disk: `n ≤ (2π/√3) ρ² + πρ + 1` for any `n` points pairwise at least 1 apart in a disk of radius `ρ` |
| `LeanCirclePacking.unit_disk_packing_count_bound` | `n ≤ π(R-1)²/(2√3) + π(R-1)/2 + 1` for `n ≥ 1` unit disks packed in a disk of radius `R` |
| `LeanCirclePacking.unit_disk_packing_radius_lower_bound` | `R ≥ 1 - √3/2 + √(3/4 + (2√3/π)(n-1))` for the same |
| `LeanCirclePacking.packing22_lower` to `packing36_lower` | `R(n) ≥ 4.9, 5, 5.2, ..., 6.3`, Leaps in Bounds' `RadicalLowerBound` unfolded |

The general theorems are the result; the fifteen bounds are applications. All
are formalizations of known theorems (Oler 1961; Folkman and Graham 1969).
What could interest a reader is the formal proof of the Folkman–Graham
inequality for arbitrary finite complexes (holes, isolated vertices and edges,
several components) and of Oler's disk inequality without a general-position
assumption. Whether Palomar judges that to meet its research-interest bar is
not known; no claim of novelty is made, and the Leaps in Bounds README warns
that Palomar "may reject one that follows easily from a known bound or repeats
known work".

What is not compared and not proved is listed in `formalization.yaml`
(`status.scope`) and `docs/PROOF.md`: Oler's inequality with the area and
perimeter of the convex hull of an arbitrary finite set, including collinear
sets, as a direct statement, and Oler's inequality for convex regions other
than disks.

### How the complex theorem is stated

The library states the Folkman–Graham inequality for its own structure
`PlanarSimplicialComplex` and the definitions `area`, `perimeter`,
`eulerCharacteristic` and `olerFunctional`. Two ways to compare it were
considered:

1. Copy those definitions into the Challenge and list them in
   `definition_names`. Palomar's definition comparison is for definitions
   whose value the Solution supplies; the Solution would also have to declare
   the same names, which collide with the library's unless renamed and
   bridged. And Leaps in Bounds accepts a Palomar attestation only when
   `definition_names` is empty, so the fifteen bounds would need a second
   configuration and a second Palomar entry.
2. State the theorem with Mathlib definitions only: the faces are a
   `Finset (Finset (Fin n))`, the seven conditions of a planar simplicial
   complex are hypotheses, and the quantities are written out with `let`.

The second was chosen. It needs no new definitions in the Challenge, as
Palomar's policy prefers ("Prefer theorem statements to new definitions"),
keeps `definition_names` empty, and keeps one configuration that satisfies
both Palomar and Leaps in Bounds. The correspondence with the library is
checked by the Solution itself: it builds a `PlanarSimplicialComplex` from the
hypotheses, one field per hypothesis, and applies `oler_global_bound` by
`exact`, so the Challenge statement is the library's statement by definition.
The meaning of each quantity is explained in the theorem's docstring.
`StatementSanity.lean` checks, from the Challenge types alone, that a single
edge of length 1 satisfies all the hypotheses and attains equality
(`|V| = 2`, `A = 0`, `P = 2`, `χ = 1`), and that one point or one unit disk
satisfies the other three theorems' hypotheses with each bound equal to 1.
`tests/test_lean_rejects.py` changes one constant or hypothesis at a time in
the general statements (the factor `2/√3`, the separation, the weight `2 - k`,
the intersection condition, the face size, the Euler term, the disk term, the
ball radius, `2√3`) and checks that the proof no longer goes through.

## Palomar requirements

Checked on 2026-12-05 against `PalomarPolicy/CONTRIBUTING.md` at
`bd389d234fd153cc8b94b1721055cc11df37d4ce` and
`submit.palomar-registry.org/llms.txt`:

| Requirement | This repository |
|---|---|
| `module` header in every `.lean` file | yes, checked by `scripts/check_proof_hygiene.py` (73 files) |
| at most 10,000 lines per file | largest is `OlerComplex.lean`, 5,567 lines |
| Challenge at most 1,000 lines and 100 KiB | 299 lines, 13,725 bytes (below the 300-line and 32 KiB warnings) |
| Challenge imports only Mathlib | yes, five Mathlib modules (`trust.level` should be `high`) |
| `comparator.json`: four required keys, axioms only the three standard ones | yes, plus `definition_names: []`; generated by `scripts/gen_statements.py` |
| one configuration per entry | one configuration, `comparator.json`, with all nineteen theorems |
| one `LICENSE`, SPDX matching `formalization.yaml` | Apache-2.0 |
| `lake-manifest.json` committed, Git deps pinned to full SHAs on github.com | yes |
| `project.authors`, `responsible_maintainers` as strings, humans only | yes (v0.4 string form) |
| `sources` source-based (`formalizes`) | Oler 1961 and Folkman–Graham 1969, with DOIs checked against Crossref |
| arXiv and MSC2020 codes in Palomar's taxonomy snapshots | `math.MG`; `52C15`, `52C05` |
| no compiled artifacts outside `.lake`, repository under 500 MiB | yes |

Mechanical checks passed for the earlier commit; editorial review of the new
commit is the open question.

## Palomar steps (for the author)

1. Run Palomar's reusable workflow
   `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml` at the
   candidate commit, with `mode: full`, `execution_profile: palomar-standard-v1`
   and a 12-character lowercase `request_id`; continue only on `status: pass`.
2. Submit through `https://submit.palomar-registry.org/` with the repository
   `yuiseki/LeanCirclePacking`, the full candidate commit SHA and the
   configuration path `comparator.json`. The authorization answer is recorded
   permanently and must be the author's own.
3. Once registered, check the entry JSON as the Leaps in Bounds certificates
   README lists, then write the attested certificates (next section).

## Leaps in Bounds

Leaps in Bounds was checked at `main` =
`24de565069f4b826fc3807fa44330567146a90ed` (2026-12-05). The only change since
`cbc48d5282a51b9dcf0d0cab440239f67dcbf9cc`, where the checks below were run,
adds rectilinear-crossing certificates and literature; the circle-in-circle
statement files, the checker scripts and the circle-in-circle certificates are
unchanged (lower certificates exist for N = 1, 2, 3 only).

### Direct route: N = 4, 6, 7

| Constant | Bound | Theorem |
|---|---|---|
| circle-in-circle-4 | R ≥ 1 + √2 | `LeapsInBounds.Proofs.CircleInCircleLeanCertificate.radicalLowerBound_four` |
| circle-in-circle-6 | R ≥ 3 | `...radicalLowerBound_six` |
| circle-in-circle-7 | R ≥ 3 | `...radicalLowerBound_seven` |

Files: `certificates/leaps-in-bounds/formal/LeapsInBounds/Proofs/CircleInCircleLeanCertificate.lean`
(48 kB) and `certificates/leaps-in-bounds/circle-in-circle/circle-in-circle-{4-lower-1-sqrt2,6-lower-3,7-lower-3}.yml`.
These bounds are classical (Graham 1968) and optimal; no lower certificate
exists for them yet. They are independent of Palomar.

Reproduce, with a Leaps in Bounds checkout whose `formal/` has run
`lake exe cache get` and whose Python requirements are installed:

```bash
LEAPS_PYTHON=/path/to/leaps/.venv/bin/python \
  systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 -p CPUQuota=400% -- \
  bash scripts/verify_leaps_direct.sh /path/to/leaps-in-bounds
```

Result at `cbc48d5` (`docs/logs/leaps-direct-cbc48d5.log`):
`check_certificates.py` recognized three new lower bounds and
`verify_certificates.py --dry-run --base HEAD` reported `Lean: 3 of 3 ok
(25.8s)`. The same checker rejected a copy claiming R(6) ≥ 3.1 and one naming
the wrong theorem. For the pull request: copy the module to
`formal/LeapsInBounds/Proofs/` and the three YAML files to
`certificates/circle-in-circle/`, set `date` to the UTC day of submission, and
run the script again on the then-current `main`.

### Attested route: N = 22 to 36

The proof needs the 64 ported modules (about 1.36 MB of Lean, over the 500 kB
limit) and Lean v4.35.0 rather than Leaps' v4.36.0, so it uses an attested
Lean proof. The certificates README asks of a Palomar attestation that the
entry be `registered`, that `formalization.theorem_names` include the
certificate's theorem, that `formalization.definition_names` be empty, that
only the three standard axioms be permitted, that `trust.level` be `high`, and
that the Challenge theorem match the statement by `Iff.rfl`. The single
configuration meets each of these: the fifteen theorems are among its
nineteen, `definition_names` is empty, and the Challenge imports only Mathlib.
Each `packing{n}_lower` is `Iff.rfl` to `RadicalLowerBound n [(a, 1)] d`,
checked against a snapshot (`ExternalStatementMatch.lean`) and inside Leaps'
`formal/` project (`research/leaps-external/StatementMatch.lean`, run at
`cbc48d5`; mutated copies are rejected). The four added general theorems do
not affect these certificates; the YAML files name only `packing{n}_lower`.

Leaps in Bounds treats a first certificate with no stronger source as the
bound's discovery. The YAML notes say plainly that these bounds are not new
mathematics, that n = 22 and 23 are weaker than monotonicity with the 2026
R(20) ≥ 5.122, and that a maintainer may judge them not worth adding;
`notes/circle-in-circle.md` already declines further weak general bounds
beyond n = 3. Asking in a GitHub Discussion first would settle that.

Once Palomar has registered the entry:

```bash
python3 scripts/make_leaps_certificates.py --commit <registered commit> \
  --palomar-id PALOMAR-YYYY-MM-DD-NNNNNN --palomar-version 1 \
  --workflow-commit <verification.workflow_commit> --date <UTC date>
```

If Palomar declines, the certificates README also accepts "a Comparator
configuration as its checker", run by the authors (which counts for less):

```bash
python3 scripts/make_leaps_certificates.py --commit <public commit> \
  --ci-run <Actions run URL> --date <UTC date>
```

## Before submitting

- The source proofs in LeanComputationalGeometry were written by GPT-6 Luna
  Medium, directed by yuiseki (stated by the author on 2026-12-05; the source
  history does not record it). The port, the public statements and their
  bridging proofs were prepared with Claude Code. `formalization.yaml` and
  the YAML notes say so.
- The bibliographic data of Oler (1961) and Folkman and Graham (1969) were
  checked against Crossref; Graham (1968), cited in the N = 4, 6, 7 notes, was
  not rechecked here.
- Recheck Leaps in Bounds `main` and Palomar's policy for changes.
