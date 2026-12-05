# LeanCirclePacking

A standalone Lean 4 and Mathlib formalization of Oler's inequality for
finite planar point sets and simplicial complexes, with its consequences for
packing unit circles in a circle, prepared for independent checking, for
Palomar and for [Leaps in Bounds](https://leapsinbounds.org). The proofs are ported from
[LeanComputationalGeometry](https://github.com/yuiseki/LeanComputationalGeometry)
at commit `4b1c929238ea582d956a5de8214277f9c467db0a`, where GPT-6 Luna Medium
wrote them under the direction of yuiseki.

## Results

The main result is Oler's inequality (Oler 1961) in the form of Folkman and
Graham (1969), and its specializations. `Challenge.lean` states them with
Mathlib's definitions only; `Solution.lean` proves them.

- `LeanCirclePacking.folkman_graham_oler_inequality`: for a finite planar
  simplicial complex whose vertices are pairwise at least 1 apart,
  `|V| ≤ (2/√3) A + P/2 + χ`, where `A` is the total area of the triangles,
  `P` counts each edge `2 - k` times its length with `k` the number of
  triangles containing it, and `χ` is the Euler characteristic. Holes,
  isolated vertices and edges, and several components are allowed.
- `LeanCirclePacking.oler_inequality_in_disk`: any `n` points pairwise at least
  1 apart in a disk of radius `ρ`, in any position, satisfy
  `n ≤ (2π/√3) ρ² + πρ + 1`.
- `LeanCirclePacking.unit_disk_packing_count_bound`: `n ≥ 1` unit disks packed
  in a disk of radius `R` satisfy `n ≤ π(R - 1)²/(2√3) + π(R - 1)/2 + 1`.
- `LeanCirclePacking.unit_disk_packing_radius_lower_bound`: the same solved for
  `R`: `R ≥ 1 - √3/2 + √(3/4 + (2√3/π)(n - 1))`.

These are formalizations of known theorems, not new mathematics.
`docs/PROOF.md` describes the Lean proof step by step. Not done: Oler's
inequality with the area and perimeter of the convex hull of an arbitrary
finite set, including collinear sets, as a direct statement (it is proved only
for points with no three collinear, and the arbitrary-position result is given
in the disk form), and Oler's inequality for convex regions other than disks.

As applications, writing `R(n)` for the radius of the smallest circle that
holds `n` closed unit disks with pairwise disjoint interiors, fifteen rational
lower bounds, each a theorem `LeanCirclePacking.packing{n}_lower`:

| n | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| R(n) ≥ | 4.9 | 5 | 5.2 | 5.3 | 5.4 | 5.5 | 5.6 | 5.7 | 5.8 | 5.9 | 5.9 | 6 | 6.1 | 6.2 | 6.3 |

They are far below the best known packings (about 5.44 to 6.75) and are not
optimal. For n = 22 and 23, monotonicity with the 2026 computer-assisted bound
R(20) ≥ 5.122 gives more.

The lower bounds R(4) ≥ 1 + √2, R(6) ≥ 3 and R(7) ≥ 3, which are optimal
(Graham 1968), are proved twice: in the ported library
(`LeapsInBoundsCompat.radicalLowerBound_four`, `_six`, `_seven`, against a
snapshot of the statement), and by the angular argument in a self-contained
module written for Leaps in Bounds' own Lean project
(`certificates/leaps-in-bounds/formal/`). That module is not part of this
build, because it imports Leaps' statement files; it is checked there.

## Ported theorems

In namespace `ComputationalGeometry`:

- `PlanarSimplicialComplex.oler_global_bound`: the Folkman–Graham form of
  Oler's inequality for a finite planar simplicial complex whose vertices are
  pairwise at least 1 apart.
- `PlanarSimplicialComplex.oler_bound_in_disk`: for any `n` points pairwise at
  least 1 apart in a disk of radius `ρ`,
  `n ≤ (2/√3) π ρ² + π ρ + 1`.
- `PlanarSimplicialComplex.oler_unit_circle_packing_bound`: the same for unit
  disk centers pairwise at least 2 apart within `R - 1` of the origin.
- `oler_unit_disk_container_radius_lower_bound`: the closed-form radius bound.
- `oler_rational_center_threshold_lt` and
  `PlanarSimplicialComplex.oler_unit_circle_packing_radius_gt_rational_threshold`:
  the rational thresholds for 22 ≤ n ≤ 36, from `π < 63/20` and `√3 > 17/10`.

`LeanCirclePacking/Oler.lean` connects them to Leaps in Bounds' packing
predicate, written in Mathlib terms.

## Statements

The four general theorems use only Mathlib definitions: the simplicial
complex is a `Finset` of faces with its conditions as hypotheses, and its
area, perimeter and Euler characteristic are written out with `let`. The
Solution builds the library's `PlanarSimplicialComplex` from those hypotheses
and applies the library theorem by `exact`, so the statement is the library's
by definition. `StatementSanity.lean` checks that the hypotheses are
satisfiable and the bounds sharp in small cases (one edge of length 1 attains
equality in the complex inequality; one point or one unit disk in the other
three), and the hypothesis of the two packing theorems is checked by `Iff.rfl`
to be Leaps in Bounds' `IsPacking R c`.

Each of the fifteen numerical theorems is Leaps in Bounds'
`LeapsInBounds.CircleInCircle.RadicalLowerBound n [(a, 1)] d` with its
definitions unfolded to Mathlib's, where `a / d` is the reduced fraction that
Leaps' checker writes for the value (5.2 is `[(26, 1)] 5`). The match is
checked by `Iff.rfl` against a snapshot of the definitions
(`ExternalStatementMatch.lean`) and against the real definitions inside Leaps
in Bounds at commit `cbc48d5` (`research/leaps-external/StatementMatch.lean`).
`scripts/gen_statements.py` generates these files.

## Build and check

```sh
lake exe cache get
lake build
lake build LeanCirclePackingAudit
python3 scripts/check_proof_hygiene.py
python3 scripts/gen_statements.py --check
python3 scripts/compare_statements.py
python3 -m unittest discover -s tests -v
lake env leanchecker LeanCirclePacking.Oler LeanCirclePacking Solution StatementSanity
python3 scripts/run_comparator.py
python3 scripts/run_comparator.py --paranoid
```

`Challenge.lean` deliberately has nineteen `sorry` holes, the Comparator
challenge; `Solution.lean` proves the same declarations. Comparator is the
one bundled with Lake in Lean 4.35.0 and needs `bubblewrap`.

## Verification results

See `docs/VERIFICATION.md` for what was run, where, and with what result,
and `docs/SUBMISSION.md` for the submission routes and the remaining steps.

## Provenance and license

`docs/MIGRATION.md` maps every ported file to its source. The port adds Lean
module headers and public imports and removes `private` from three
declarations; no statement or proof changed. Apache-2.0 (`LICENSE`). The
source repository has no license file; its author is the author here. The port,
the Mathlib-only public statements and their bridging proofs were prepared
with Claude Code under the author's direction. No independent
human review or third-party attestation has been received.
