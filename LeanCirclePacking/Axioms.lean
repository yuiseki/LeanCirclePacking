module

public import Solution

@[expose] public section

/-! Imports `Solution` only, never `Challenge`: Lean accepts the same name from
both and keeps whichever is imported first, so importing both could audit a
`sorry` hole or hide one. Every public theorem is pinned to Lean's three
standard axioms; a new axiom, `sorry` or `native_decide` anywhere in its proof
fails this build. -/

/-- info: 'LeanCirclePacking.folkman_graham_oler_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.folkman_graham_oler_inequality

/-- info: 'LeanCirclePacking.oler_inequality_in_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.oler_inequality_in_disk

/-- info: 'LeanCirclePacking.unit_disk_packing_count_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.unit_disk_packing_count_bound

/-- info: 'LeanCirclePacking.unit_disk_packing_radius_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.unit_disk_packing_radius_lower_bound

/-- info: 'LeanCirclePacking.packing22_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing22_lower

/-- info: 'LeanCirclePacking.packing23_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing23_lower

/-- info: 'LeanCirclePacking.packing24_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing24_lower

/-- info: 'LeanCirclePacking.packing25_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing25_lower

/-- info: 'LeanCirclePacking.packing26_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing26_lower

/-- info: 'LeanCirclePacking.packing27_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing27_lower

/-- info: 'LeanCirclePacking.packing28_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing28_lower

/-- info: 'LeanCirclePacking.packing29_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing29_lower

/-- info: 'LeanCirclePacking.packing30_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing30_lower

/-- info: 'LeanCirclePacking.packing31_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing31_lower

/-- info: 'LeanCirclePacking.packing32_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing32_lower

/-- info: 'LeanCirclePacking.packing33_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing33_lower

/-- info: 'LeanCirclePacking.packing34_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing34_lower

/-- info: 'LeanCirclePacking.packing35_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing35_lower

/-- info: 'LeanCirclePacking.packing36_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.packing36_lower

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.oler_global_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.oler_global_bound

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.oler_bound_in_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.oler_bound_in_disk

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.oler_unit_circle_packing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.oler_unit_circle_packing_bound

/-- info: 'ComputationalGeometry.oler_unit_disk_container_radius_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_unit_disk_container_radius_lower_bound

/-- info: 'ComputationalGeometry.oler_rational_center_threshold_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.oler_rational_center_threshold_lt

/-- info: 'ComputationalGeometry.PlanarSimplicialComplex.oler_unit_circle_packing_radius_gt_rational_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ComputationalGeometry.PlanarSimplicialComplex.oler_unit_circle_packing_radius_gt_rational_threshold

/-- info: 'LeanCirclePacking.oler_packing_radius_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.oler_packing_radius_lower_bound

/-- info: 'LeanCirclePacking.oler_packing_radius_gt_rational_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCirclePacking.oler_packing_radius_gt_rational_threshold

/-- info: 'LeapsInBoundsCompat.radicalLowerBound_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeapsInBoundsCompat.radicalLowerBound_four

/-- info: 'LeapsInBoundsCompat.radicalLowerBound_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeapsInBoundsCompat.radicalLowerBound_six

/-- info: 'LeapsInBoundsCompat.radicalLowerBound_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeapsInBoundsCompat.radicalLowerBound_seven

/-- info: 'LeapsInBoundsCompat.isPacking_iff_internal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeapsInBoundsCompat.isPacking_iff_internal
