# How the Lean proof goes

This is an account of the proof that is in this repository, with the Lean
names of its main steps, so that it can be compared with the source. It
describes the formalization of known theorems (Oler 1961; Folkman and Graham
1969). It does not claim a new inequality, and it makes no claim about how the
proof's route compares with the literature beyond what is said below; that
comparison has not been made.

File names are relative to `LeanComputationalGeometry/`. All results are in
namespace `ComputationalGeometry` (most in `PlanarSimplicialComplex`), except
the bridge in `LeanCirclePacking/Oler.lean` and the public statements in
`Challenge.lean` and `Solution.lean`.

## The public statements

`Challenge.lean` states nineteen theorems with Mathlib's definitions only.
The four general ones are the subject of this account:

| Challenge theorem | Library theorem it applies |
|---|---|
| `folkman_graham_oler_inequality` | `PlanarSimplicialComplex.oler_global_bound` |
| `oler_inequality_in_disk` | `PlanarSimplicialComplex.oler_bound_in_disk` |
| `unit_disk_packing_count_bound` | `PlanarSimplicialComplex.oler_unit_circle_packing_bound` |
| `unit_disk_packing_radius_lower_bound` | `LeanCirclePacking.oler_packing_radius_lower_bound` |

For the first, the Solution builds a `PlanarSimplicialComplex` from the
hypotheses (its seven fields are exactly the hypotheses `h_injective` to
`h_meet`) and applies `oler_global_bound` with `h_sep`, by `exact`. The
quantities written with `let` in the Challenge are the library's `vertices`,
`edges`, `triangles`, `area`, `edgeLength`, `perimeter` and
`eulerCharacteristic` unfolded, so the Challenge statement is the library's
statement by definition. The fifteen bounds `packing{n}_lower` apply
`LeanCirclePacking.oler_packing_radius_gt_rational_threshold` and evaluate a
rational threshold (step 9).

## 1. Finite planar simplicial complexes

`Extremal/Packing/SimplicialComplex.lean`. A complex on points
`x : Fin n → ℝ²` is a finite set of faces, each a nonempty set of at most three
indices with affinely independent points, closed under nonempty subsets, such
that the convex hulls of two faces meet exactly in the convex hull of their
common face (`geometric_intersection`). Nothing more is assumed: isolated
vertices and edges, holes and several components are allowed. The
realization is the union of the face hulls.

`incidentTriangles_card_le_two`: an edge lies in at most two triangles. The
third vertices of the triangles on an edge are labelled by the side of the
edge's line they lie on; the intersection condition forces any two labels to
have opposite signs, and three pairwise opposite nonzero signs are impossible.
So the perimeter weight `2 - k` is 2, 1 or 0.

The functional is `olerFunctional K = (2/√3) area + perimeter / 2 + χ`.

## 2. A longest edge and its three incidence cases

`Extremal/Packing/OlerComplex.lean`, `exists_longest_edge_incidence_cases`: a
complex with an edge has a longest edge `e`, contained in 0, 1 or 2
triangles. In each case a smaller complex `D` is formed and the functional
does not increase by more than the change in the vertex count:

- 0 triangles: `e` is an isolated edge; delete it
  (`olerFunctional_deleteLongestEdge_of_zero_incidence`). Its weight 2 and
  length at least 1 pay for the change in `χ`.
- 1 triangle: delete that triangle and `e`
  (`olerFunctional_deleteBoundaryTriangle_of_longestEdge`). The local
  estimate `boundaryTriangle_localEstimate_of_longestEdge` compares the
  triangle's area, through `2/√3`, with its other two sides, using that all
  sides are at least 1 and `e` is longest.
- 2 triangles `abc` and `abd`: delete `e` and both triangles
  (`olerFunctional_deleteLongestEdge_of_two_incident_of_minimality`). The local
  estimate (`twoIncidentTriangles_localEstimate_of_minimality`) needs the
  other diagonal `cd` to be at least as long as `e`; steps 3 and 4 supply it.

## 3. The edge flip

Because `e = ab` is a longest edge, the quadrilateral `adbc` formed by its
two triangles is strictly convex
(`exists_strictlyConvex_incidentQuadrilateral`, `Extremal/Packing/OlerPolygon.lean`),
and its other diagonal `cd` is not an edge of the complex
(`otherDiagonal_not_edge_of_strictlyConvex`). Then
`flipInteriorEdgePairComplex` replaces `ab` and its two triangles by `cd` and
the triangles `acd`, `bcd`. Proving that the result is again a planar simplicial complex is the
longest part of the file: the new triangles and diagonal are affinely
independent, they meet each other in the diagonal
(`newFlipTriangles_inter_eq_diagonal`), and every retained face meets them in
a common face (`retainedFace_intersects_firstFlipTriangle`,
`..._secondFlipTriangle`, `..._newFlipDiagonal`). The flip preserves the vertex
indices, the realization, the number of edges, the area, the perimeter and the
Euler characteristic (`vertexIndices_`, `realization_`,
`card_edges_`, `area_`, `perimeter_`, `eulerCharacteristic_flipInteriorEdgePairComplex`).

## 4. Minimizing the total edge length with the invariants fixed

`exists_min_edgeLengthSum_with_invariants` (`SimplicialComplex.lean`): for a
fixed point configuration there are finitely many complexes, so among those
with the same vertex indices, realization, number of edges, area, perimeter
and Euler characteristic as `K` one, `M`, has the least total edge length. `M`
has the same functional and vertex count as `K`. In `M`, the flip of step 3 is
an admissible competitor, so its diagonal is not shorter than the one it
replaces (`flipDiagonal_length_ge_of_minimalComplex_with_invariants`). This is
the inequality the two-triangle case needs.

## 5. Strong induction on the number of edges

`oler_global_bound` proves `|V(L)| ≤ olerFunctional L` for every complex `L`
with unit-separated vertices by strong induction on the number of edges. With
no edges, there are no triangles, and both sides are the number of vertices.
Otherwise it passes to the minimizer `M` of step 4, takes a longest edge of
`M`, and in each case of step 2 applies the induction hypothesis to the
smaller complex `D`.

## 6. A triangulation of the convex hull

For `n ≥ 3` points with no three collinear, `exists_triangulation_full`
(`Extremal/TriangulationFaces.lean`, from the Graham-scan fan triangulation of
`Extremal/Triangulation.lean`) gives triangles that meet edge to edge, and
`exists_planarComplex_of_generalPositionTriangulation` turns them into a
complex whose vertices are all `n` points and whose realization is the convex
hull, with `χ = 1`. Its perimeter is the sum of the hull's side lengths
(`perimeter_eq_hullChain_sideLengthSum`), because hull sides lie in one
triangle and other edges in two. With step 5 this gives
`generalPosition_oler_bound_by_hull_sides`: Oler's inequality with the hull's
area and perimeter, for points with no three collinear.

## 7. The perimeter bound by averaging bounding rectangles

`Extremal/Width.lean`. Let a strictly convex polygon lie in the disk of radius
`ρ`. For each angle `θ`, take the bounding rectangle of the polygon with sides
along the directions `θ` and `θ + π/2`. Going once around the polygon, the
total variation of each coordinate is twice the polygon's width in that
direction (`sum_abs_lf_eq_two_width`). So the sum, over the edges, of the L1
lengths of the edge vectors in the rotated coordinates equals the rectangle's
perimeter (`rect_perimeter_eq`). Each width is at most `2ρ`
(`rotated_widthFn_le_two_mul_radius`), so this sum is at most `8ρ` for every
`θ`. Averaged over a quarter turn `θ ∈ [0, π/2]`, the L1 length of a vector is
`4/π` times its Euclidean length: the integral is `2‖v‖`
(`integral_rotated_l1_vector`, summed over the edges in
`integral_rotated_l1_sum`). Integrating the bound `8ρ` over the quarter turn
gives `2 · perimeter ≤ 4πρ`, that is, perimeter at most `2πρ`
(`strictlyConvexSeq_perimeter_le_two_pi_mul_radius`, applied to the hull in
`perimeter_le_two_pi_mul_radius_of_hull_in_disk`). The hull's area is at most
`πρ²` (`convexHull_volume_le_disk`). Together,
`generalPosition_oler_area_bound_in_disk`: `n ≤ (2/√3) πρ² + πρ + 1` for
points with no three collinear.

As mathematical context, this is the averaging argument behind Cauchy's
perimeter formula. The library also proves that formula
(`strictlyConvexSeq_perimeter_eq_integral_width`), but the proofs of the
compared statements do not use it.

## 8. Removing general position

`oler_bound_in_disk_of_three_le`: given any `n ≥ 3` unit-separated points in
the disk of radius `ρ`, scale them by `1 + 2ε` and move each by at most `ε`
to points with no three collinear (`exists_close_generalPosition_configuration`,
which avoids the finitely many lines through earlier points). The new points
are still unit-separated and lie in the disk of radius `(1 + 2ε)ρ + ε`, so
step 7 applies to them; letting `ε = 1/(k+1) → 0` and using continuity of the
right side gives the bound for the original points. `oler_bound_in_disk`
adds `n = 0, 1, 2` directly.

What is not done: the version of step 6 with the convex hull's own area and
perimeter for an arbitrary finite set, including collinear sets, is not
proved; the perturbation argument is carried out only for the disk bound.

## 9. Packings of unit disks, and the rational bounds

`LeanCirclePacking/Oler.lean`: the packing hypothesis (closed unit disks in
the closed disk of radius `R`, open unit disks pairwise disjoint) gives
centers pairwise at least 2 apart within distance `R - 1` of the origin, and
`R ≥ 1` when `n ≥ 1` (`circleInCircle_of_unfoldedPacking`, through
`isBallPacking_iff_isCircleInCirclePacking`). Halving the centers,
`oler_unit_circle_packing_bound` applies step 8 with `ρ = (R - 1)/2`.
`oler_unit_disk_container_radius_lower_bound` (`Extremal/Packing/Oler.lean`)
solves the quadratic for `R`. For `22 ≤ n ≤ 36`,
`oler_unit_disk_container_radius_gt_rational_threshold` uses `π < 63/20` and
`√3 > 17/10` to show `R > 1 + olerRationalCenterThreshold n`, a rational
number for each `n`; each `packing{n}_lower` evaluates it with `norm_num`.
