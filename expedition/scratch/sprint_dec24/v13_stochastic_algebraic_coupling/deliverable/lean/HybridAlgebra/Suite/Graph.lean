import HybridAlgebra.Checker
/- Written by verify_hybrid_algebra.py. The kernel recomputes every verdict. -/
namespace HybridAlgebra.Suite

/-! ### Genuine certificates -/

def potential_signs : PotentialCert 4 4 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (1, 2, (z 2 0)), (2, 3, (z 2 1)), (0, 3, (z 2 0))]⟩,
   #v[(z 2 0), (z 2 1), (z 2 1), (z 2 0)]⟩
theorem potential_signs_verdict : potential_signs.faults = [] := by decide +kernel
theorem potential_signs_claim : potential_signs.graph.toGraph.Sat potential_signs.potential.get :=
  potential_signs.sound potential_signs_verdict

def potential_offsets : PotentialCert 4 6 (Z 5) :=
  ⟨⟨#v[(0, 1, (z 5 3)), (0, 2, (z 5 1)), (0, 3, (z 5 4)), (1, 2, (z 5 3)), (1, 3, (z 5 1)), (2, 3, (z 5 3))]⟩,
   #v[(z 5 0), (z 5 3), (z 5 1), (z 5 4)]⟩
theorem potential_offsets_verdict : potential_offsets.faults = [] := by decide +kernel
theorem potential_offsets_claim : potential_offsets.graph.toGraph.Sat potential_offsets.potential.get :=
  potential_offsets.sound potential_offsets_verdict

def potential_perms : PotentialCert 4 5 S3 :=
  ⟨⟨#v[(0, 1, .p210), (1, 2, .p102), (3, 2, .p210), (3, 0, .p021), (0, 2, .p201)]⟩,
   #v[.p102, .p120, .p021, .p201]⟩
theorem potential_perms_verdict : potential_perms.faults = [] := by decide +kernel
theorem potential_perms_claim : potential_perms.graph.toGraph.Sat potential_perms.potential.get :=
  potential_perms.sound potential_perms_verdict

def frustrated_triangle : FrustratedCert 3 3 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (1, 2, (z 2 1)), (0, 2, (z 2 1))]⟩,
   0,
   [(0, true), (1, true), (2, false)],
   (z 2 1)⟩
theorem frustrated_triangle_verdict : frustrated_triangle.faults = [] := by decide +kernel
theorem frustrated_triangle_claim : ¬ frustrated_triangle.graph.toGraph.Satisfiable :=
  (frustrated_triangle.sound frustrated_triangle_verdict).1

def frustrated_offsets : FrustratedCert 5 5 (Z 7) :=
  ⟨⟨#v[(0, 1, (z 7 3)), (1, 2, (z 7 5)), (3, 2, (z 7 2)), (3, 4, (z 7 6)), (4, 0, (z 7 1))]⟩,
   0,
   [(0, true), (1, true), (2, false), (3, true), (4, true)],
   (z 7 6)⟩
theorem frustrated_offsets_verdict : frustrated_offsets.faults = [] := by decide +kernel
theorem frustrated_offsets_claim : ¬ frustrated_offsets.graph.toGraph.Satisfiable :=
  (frustrated_offsets.sound frustrated_offsets_verdict).1

def frustrated_commutator : FrustratedCert 1 2 S3 :=
  ⟨⟨#v[(0, 0, .p021), (0, 0, .p102)]⟩,
   0,
   [(0, true), (1, true), (0, false), (1, false)],
   .p201⟩
theorem frustrated_commutator_verdict : frustrated_commutator.faults = [] := by decide +kernel
theorem frustrated_commutator_claim : ¬ frustrated_commutator.graph.toGraph.Satisfiable :=
  (frustrated_commutator.sound frustrated_commutator_verdict).1

def frustrated_perms : FrustratedCert 4 4 S3 :=
  ⟨⟨#v[(0, 1, .p120), (2, 1, .p102), (2, 3, .p021), (3, 0, .p120)]⟩,
   2,
   [(2, true), (3, true), (0, true), (1, false)],
   .p201⟩
theorem frustrated_perms_verdict : frustrated_perms.faults = [] := by decide +kernel
theorem frustrated_perms_claim : ¬ frustrated_perms.graph.toGraph.Satisfiable :=
  (frustrated_perms.sound frustrated_perms_verdict).1

def packing_windmill3 : PackingCert 7 9 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 0)), (1, 2, (z 2 0)), (2, 0, (z 2 1)), (0, 3, (z 2 0)), (3, 4, (z 2 0)), (4, 0, (z 2 1)), (0, 5, (z 2 0)), (5, 6, (z 2 0)), (6, 0, (z 2 1))]⟩,
   #v[1, 1, 1, 1, 1, 1, 1, 1, 1],
   [(1, 0, [(0, true), (1, true), (2, true)]), (1, 0, [(3, true), (4, true), (5, true)]), (1, 0, [(6, true), (7, true), (8, true)])],
   3,
   #v[(z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0)],
   3⟩
theorem packing_windmill3_verdict : packing_windmill3.faults = [] := by decide +kernel
theorem packing_windmill3_claim : (∀ φ, packing_windmill3.minimum ≤ packing_windmill3.graph.toGraph.violation packing_windmill3.cost.get φ) ∧
    packing_windmill3.graph.toGraph.violation packing_windmill3.cost.get packing_windmill3.witness.get = packing_windmill3.minimum :=
  packing_windmill3.sound packing_windmill3_verdict

def packing_windmill4_perms : PackingCert 9 12 S3 :=
  ⟨⟨#v[(0, 1, .p012), (1, 2, .p012), (2, 0, .p120), (0, 3, .p012), (3, 4, .p012), (4, 0, .p120), (0, 5, .p012), (5, 6, .p012), (6, 0, .p120), (0, 7, .p012), (7, 8, .p012), (8, 0, .p120)]⟩,
   #v[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [(1, 0, [(0, true), (1, true), (2, true)]), (1, 0, [(3, true), (4, true), (5, true)]), (1, 0, [(6, true), (7, true), (8, true)]), (1, 0, [(9, true), (10, true), (11, true)])],
   4,
   #v[.p012, .p012, .p012, .p012, .p012, .p012, .p012, .p012, .p012],
   4⟩
theorem packing_windmill4_perms_verdict : packing_windmill4_perms.faults = [] := by decide +kernel
theorem packing_windmill4_perms_claim : (∀ φ, packing_windmill4_perms.minimum ≤ packing_windmill4_perms.graph.toGraph.violation packing_windmill4_perms.cost.get φ) ∧
    packing_windmill4_perms.graph.toGraph.violation packing_windmill4_perms.cost.get packing_windmill4_perms.witness.get = packing_windmill4_perms.minimum :=
  packing_windmill4_perms.sound packing_windmill4_perms_verdict

def packing_odd_k4 : PackingCert 4 6 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (0, 2, (z 2 1)), (0, 3, (z 2 1)), (1, 2, (z 2 1)), (1, 3, (z 2 1)), (2, 3, (z 2 1))]⟩,
   #v[1, 1, 1, 1, 1, 1],
   [(1/2, 0, [(0, true), (3, true), (1, false)]), (1/2, 0, [(0, true), (4, true), (2, false)]), (1/2, 0, [(1, true), (5, true), (2, false)]), (1/2, 1, [(3, true), (5, true), (4, false)])],
   2,
   #v[(z 2 0), (z 2 0), (z 2 1), (z 2 1)],
   2⟩
theorem packing_odd_k4_verdict : packing_odd_k4.faults = [] := by decide +kernel
theorem packing_odd_k4_claim : (∀ φ, packing_odd_k4.minimum ≤ packing_odd_k4.graph.toGraph.violation packing_odd_k4.cost.get φ) ∧
    packing_odd_k4.graph.toGraph.violation packing_odd_k4.cost.get packing_odd_k4.witness.get = packing_odd_k4.minimum :=
  packing_odd_k4.sound packing_odd_k4_verdict

def packing_odd_k5 : PackingCert 5 10 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (0, 2, (z 2 1)), (0, 3, (z 2 1)), (0, 4, (z 2 1)), (1, 2, (z 2 1)), (1, 3, (z 2 1)), (1, 4, (z 2 1)), (2, 3, (z 2 1)), (2, 4, (z 2 1)), (3, 4, (z 2 1))]⟩,
   #v[1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [(1/3, 0, [(0, true), (4, true), (1, false)]), (1/3, 0, [(0, true), (5, true), (2, false)]), (1/3, 0, [(0, true), (6, true), (3, false)]), (1/3, 0, [(1, true), (7, true), (2, false)]), (1/3, 0, [(1, true), (8, true), (3, false)]), (1/3, 0, [(2, true), (9, true), (3, false)]), (1/3, 1, [(4, true), (7, true), (5, false)]), (1/3, 1, [(4, true), (8, true), (6, false)]), (1/3, 1, [(5, true), (9, true), (6, false)]), (1/3, 2, [(7, true), (9, true), (8, false)])],
   10/3,
   #v[(z 2 0), (z 2 0), (z 2 1), (z 2 1), (z 2 1)],
   4⟩
theorem packing_odd_k5_verdict : packing_odd_k5.faults = [] := by decide +kernel
theorem packing_odd_k5_claim : (∀ φ, packing_odd_k5.minimum ≤ packing_odd_k5.graph.toGraph.violation packing_odd_k5.cost.get φ) ∧
    packing_odd_k5.graph.toGraph.violation packing_odd_k5.cost.get packing_odd_k5.witness.get = packing_odd_k5.minimum :=
  packing_odd_k5.sound packing_odd_k5_verdict

def packing_costs : PackingCert 4 5 (Z 3) :=
  ⟨⟨#v[(0, 1, (z 3 1)), (1, 2, (z 3 1)), (2, 0, (z 3 0)), (2, 3, (z 3 2)), (3, 0, (z 3 0))]⟩,
   #v[5/2, 3, 2/3, 7/4, 3/5],
   [(2/3, 0, [(0, true), (1, true), (2, true)]), (3/5, 0, [(0, true), (1, true), (3, true), (4, true)])],
   19/15,
   #v[(z 3 0), (z 3 1), (z 3 2), (z 3 1)],
   19/15⟩
theorem packing_costs_verdict : packing_costs.faults = [] := by decide +kernel
theorem packing_costs_claim : (∀ φ, packing_costs.minimum ≤ packing_costs.graph.toGraph.violation packing_costs.cost.get φ) ∧
    packing_costs.graph.toGraph.violation packing_costs.cost.get packing_costs.witness.get = packing_costs.minimum :=
  packing_costs.sound packing_costs_verdict

/-! ### Tampered certificates -/

def potential_signs__vertex_flipped : PotentialCert 4 4 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (1, 2, (z 2 0)), (2, 3, (z 2 1)), (0, 3, (z 2 0))]⟩,
   #v[(z 2 0), (z 2 1), (z 2 0), (z 2 0)]⟩
theorem potential_signs__vertex_flipped_verdict : potential_signs__vertex_flipped.faults = [.edgeViolated] := by decide +kernel

def potential_offsets__label_shifted : PotentialCert 4 6 (Z 5) :=
  ⟨⟨#v[(0, 1, (z 5 3)), (0, 2, (z 5 1)), (0, 3, (z 5 4)), (1, 2, (z 5 3)), (1, 3, (z 5 2)), (2, 3, (z 5 3))]⟩,
   #v[(z 5 0), (z 5 3), (z 5 1), (z 5 4)]⟩
theorem potential_offsets__label_shifted_verdict : potential_offsets__label_shifted.faults = [.edgeViolated] := by decide +kernel

def potential_perms__wrong_side : PotentialCert 4 5 S3 :=
  ⟨⟨#v[(0, 1, .p210), (1, 2, .p102), (3, 2, .p210), (3, 0, .p021), (0, 2, .p201)]⟩,
   #v[.p120, .p120, .p021, .p201]⟩
theorem potential_perms__wrong_side_verdict : potential_perms__wrong_side.faults = [.edgeViolated] := by decide +kernel

def potential_odd_triangle__claimed_consistent : PotentialCert 3 3 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (1, 2, (z 2 1)), (0, 2, (z 2 1))]⟩,
   #v[(z 2 0), (z 2 1), (z 2 0)]⟩
theorem potential_odd_triangle__claimed_consistent_verdict : potential_odd_triangle__claimed_consistent.faults = [.edgeViolated] := by decide +kernel

def frustrated_triangle__wrong_direction : FrustratedCert 3 3 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (1, 2, (z 2 1)), (0, 2, (z 2 1))]⟩,
   0,
   [(0, true), (1, true), (2, true)],
   (z 2 1)⟩
theorem frustrated_triangle__wrong_direction_verdict : frustrated_triangle__wrong_direction.faults = [.walkBroken] := by decide +kernel

def frustrated_triangle__left_open : FrustratedCert 3 3 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (1, 2, (z 2 1)), (0, 2, (z 2 1))]⟩,
   0,
   [(0, true), (1, true)],
   (z 2 1)⟩
theorem frustrated_triangle__left_open_verdict : frustrated_triangle__left_open.faults = [.walkOpen, .holonomyMismatch, .holonomyTrivial] := by decide +kernel

def frustrated_triangle__label_repaired : FrustratedCert 3 3 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 0)), (1, 2, (z 2 1)), (0, 2, (z 2 1))]⟩,
   0,
   [(0, true), (1, true), (2, false)],
   (z 2 1)⟩
theorem frustrated_triangle__label_repaired_verdict : frustrated_triangle__label_repaired.faults = [.holonomyMismatch, .holonomyTrivial] := by decide +kernel

def frustrated_triangle__empty_walk : FrustratedCert 3 3 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (1, 2, (z 2 1)), (0, 2, (z 2 1))]⟩,
   0,
   [],
   (z 2 1)⟩
theorem frustrated_triangle__empty_walk_verdict : frustrated_triangle__empty_walk.faults = [.holonomyMismatch, .holonomyTrivial] := by decide +kernel

def frustrated_offsets__residue_misread : FrustratedCert 5 5 (Z 7) :=
  ⟨⟨#v[(0, 1, (z 7 3)), (1, 2, (z 7 5)), (3, 2, (z 7 2)), (3, 4, (z 7 6)), (4, 0, (z 7 1))]⟩,
   0,
   [(0, true), (1, true), (2, false), (3, true), (4, true)],
   (z 7 4)⟩
theorem frustrated_offsets__residue_misread_verdict : frustrated_offsets__residue_misread.faults = [.holonomyMismatch] := by decide +kernel

def frustrated_commutator__order_ignored : FrustratedCert 1 2 S3 :=
  ⟨⟨#v[(0, 0, .p021), (0, 0, .p102)]⟩,
   0,
   [(0, true), (0, false), (1, true), (1, false)],
   .p201⟩
theorem frustrated_commutator__order_ignored_verdict : frustrated_commutator__order_ignored.faults = [.holonomyMismatch, .holonomyTrivial] := by decide +kernel

def frustrated_perms__opposite_rotation : FrustratedCert 4 4 S3 :=
  ⟨⟨#v[(0, 1, .p120), (2, 1, .p102), (2, 3, .p021), (3, 0, .p120)]⟩,
   2,
   [(2, true), (3, true), (0, true), (1, false)],
   .p210⟩
theorem frustrated_perms__opposite_rotation_verdict : frustrated_perms__opposite_rotation.faults = [.holonomyMismatch] := by decide +kernel

def packing_windmill3__blade_counted_twice : PackingCert 7 9 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 0)), (1, 2, (z 2 0)), (2, 0, (z 2 1)), (0, 3, (z 2 0)), (3, 4, (z 2 0)), (4, 0, (z 2 1)), (0, 5, (z 2 0)), (5, 6, (z 2 0)), (6, 0, (z 2 1))]⟩,
   #v[1, 1, 1, 1, 1, 1, 1, 1, 1],
   [(1, 0, [(0, true), (1, true), (2, true)]), (1, 0, [(0, true), (1, true), (2, true)]), (1, 0, [(6, true), (7, true), (8, true)])],
   4,
   #v[(z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0)],
   3⟩
theorem packing_windmill3__blade_counted_twice_verdict : packing_windmill3__blade_counted_twice.faults = [.edgeOverloaded, .floorMismatch] := by decide +kernel

def packing_windmill3__floor_inflated : PackingCert 7 9 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 0)), (1, 2, (z 2 0)), (2, 0, (z 2 1)), (0, 3, (z 2 0)), (3, 4, (z 2 0)), (4, 0, (z 2 1)), (0, 5, (z 2 0)), (5, 6, (z 2 0)), (6, 0, (z 2 1))]⟩,
   #v[1, 1, 1, 1, 1, 1, 1, 1, 1],
   [(1, 0, [(0, true), (1, true), (2, true)]), (1, 0, [(3, true), (4, true), (5, true)]), (1, 0, [(6, true), (7, true), (8, true)])],
   5,
   #v[(z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0)],
   3⟩
theorem packing_windmill3__floor_inflated_verdict : packing_windmill3__floor_inflated.faults = [.floorMismatch] := by decide +kernel

def packing_windmill3__witness_worse : PackingCert 7 9 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 0)), (1, 2, (z 2 0)), (2, 0, (z 2 1)), (0, 3, (z 2 0)), (3, 4, (z 2 0)), (4, 0, (z 2 1)), (0, 5, (z 2 0)), (5, 6, (z 2 0)), (6, 0, (z 2 1))]⟩,
   #v[1, 1, 1, 1, 1, 1, 1, 1, 1],
   [(1, 0, [(0, true), (1, true), (2, true)]), (1, 0, [(3, true), (4, true), (5, true)]), (1, 0, [(6, true), (7, true), (8, true)])],
   3,
   #v[(z 2 0), (z 2 1), (z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0)],
   3⟩
theorem packing_windmill3__witness_worse_verdict : packing_windmill3__witness_worse.faults = [.witnessMismatch] := by decide +kernel

def packing_windmill3__blade_missing : PackingCert 7 9 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 0)), (1, 2, (z 2 0)), (2, 0, (z 2 1)), (0, 3, (z 2 0)), (3, 4, (z 2 0)), (4, 0, (z 2 1)), (0, 5, (z 2 0)), (5, 6, (z 2 0)), (6, 0, (z 2 1))]⟩,
   #v[1, 1, 1, 1, 1, 1, 1, 1, 1],
   [(1, 0, [(0, true), (1, true), (2, true)]), (1, 0, [(3, true), (4, true), (5, true)])],
   3,
   #v[(z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0)],
   3⟩
theorem packing_windmill3__blade_missing_verdict : packing_windmill3__blade_missing.faults = [.floorMismatch] := by decide +kernel

def packing_windmill3__floor_too_low : PackingCert 7 9 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 0)), (1, 2, (z 2 0)), (2, 0, (z 2 1)), (0, 3, (z 2 0)), (3, 4, (z 2 0)), (4, 0, (z 2 1)), (0, 5, (z 2 0)), (5, 6, (z 2 0)), (6, 0, (z 2 1))]⟩,
   #v[1, 1, 1, 1, 1, 1, 1, 1, 1],
   [(1, 0, [(0, true), (1, true), (2, true)]), (1, 0, [(3, true), (4, true), (5, true)])],
   2,
   #v[(z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0), (z 2 0)],
   3⟩
theorem packing_windmill3__floor_too_low_verdict : packing_windmill3__floor_too_low.faults = [.notOptimal] := by decide +kernel

def packing_windmill4_perms__trivial_blade : PackingCert 9 12 S3 :=
  ⟨⟨#v[(0, 1, .p012), (1, 2, .p012), (2, 0, .p012), (0, 3, .p012), (3, 4, .p012), (4, 0, .p120), (0, 5, .p012), (5, 6, .p012), (6, 0, .p120), (0, 7, .p012), (7, 8, .p012), (8, 0, .p120)]⟩,
   #v[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [(1, 0, [(0, true), (1, true), (2, true)]), (1, 0, [(3, true), (4, true), (5, true)]), (1, 0, [(6, true), (7, true), (8, true)]), (1, 0, [(9, true), (10, true), (11, true)])],
   4,
   #v[.p012, .p012, .p012, .p012, .p012, .p012, .p012, .p012, .p012],
   4⟩
theorem packing_windmill4_perms__trivial_blade_verdict : packing_windmill4_perms__trivial_blade.faults = [.holonomyTrivial, .witnessMismatch] := by decide +kernel

def packing_odd_k4__negative_weight : PackingCert 4 6 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (0, 2, (z 2 1)), (0, 3, (z 2 1)), (1, 2, (z 2 1)), (1, 3, (z 2 1)), (2, 3, (z 2 1))]⟩,
   #v[1, 1, 1, 1, 1, 1],
   [(-(1/2), 0, [(0, true), (3, true), (1, false)]), (3/2, 0, [(0, true), (4, true), (2, false)]), (1/2, 0, [(1, true), (5, true), (2, false)]), (1/2, 1, [(3, true), (5, true), (4, false)])],
   2,
   #v[(z 2 0), (z 2 0), (z 2 1), (z 2 1)],
   2⟩
theorem packing_odd_k4__negative_weight_verdict : packing_odd_k4__negative_weight.faults = [.weightNegative, .edgeOverloaded] := by decide +kernel

def packing_odd_k4__path_not_cycle : PackingCert 4 6 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (0, 2, (z 2 1)), (0, 3, (z 2 1)), (1, 2, (z 2 1)), (1, 3, (z 2 1)), (2, 3, (z 2 1))]⟩,
   #v[1, 1, 1, 1, 1, 1],
   [(1/2, 0, [(0, true), (3, true)]), (1/2, 0, [(0, true), (4, true), (2, false)]), (1/2, 0, [(1, true), (5, true), (2, false)]), (1/2, 1, [(3, true), (5, true), (4, false)])],
   2,
   #v[(z 2 0), (z 2 0), (z 2 1), (z 2 1)],
   2⟩
theorem packing_odd_k4__path_not_cycle_verdict : packing_odd_k4__path_not_cycle.faults = [.walkOpen, .holonomyTrivial] := by decide +kernel

def packing_odd_k4__jump : PackingCert 4 6 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (0, 2, (z 2 1)), (0, 3, (z 2 1)), (1, 2, (z 2 1)), (1, 3, (z 2 1)), (2, 3, (z 2 1))]⟩,
   #v[1, 1, 1, 1, 1, 1],
   [(1/2, 0, [(0, true), (5, true), (1, false)]), (1/2, 0, [(0, true), (4, true), (2, false)]), (1/2, 0, [(1, true), (5, true), (2, false)]), (1/2, 1, [(3, true), (5, true), (4, false)])],
   2,
   #v[(z 2 0), (z 2 0), (z 2 1), (z 2 1)],
   2⟩
theorem packing_odd_k4__jump_verdict : packing_odd_k4__jump.faults = [.walkBroken, .edgeOverloaded] := by decide +kernel

def packing_odd_k5__too_optimistic : PackingCert 5 10 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (0, 2, (z 2 1)), (0, 3, (z 2 1)), (0, 4, (z 2 1)), (1, 2, (z 2 1)), (1, 3, (z 2 1)), (1, 4, (z 2 1)), (2, 3, (z 2 1)), (2, 4, (z 2 1)), (3, 4, (z 2 1))]⟩,
   #v[1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [(1/2, 0, [(0, true), (4, true), (1, false)]), (1/3, 0, [(0, true), (5, true), (2, false)]), (1/3, 0, [(0, true), (6, true), (3, false)]), (1/3, 0, [(1, true), (7, true), (2, false)]), (1/3, 0, [(1, true), (8, true), (3, false)]), (1/3, 0, [(2, true), (9, true), (3, false)]), (1/3, 1, [(4, true), (7, true), (5, false)]), (1/3, 1, [(4, true), (8, true), (6, false)]), (1/3, 1, [(5, true), (9, true), (6, false)]), (1/3, 2, [(7, true), (9, true), (8, false)])],
   10/3,
   #v[(z 2 0), (z 2 0), (z 2 1), (z 2 1), (z 2 1)],
   4⟩
theorem packing_odd_k5__too_optimistic_verdict : packing_odd_k5__too_optimistic.faults = [.edgeOverloaded, .floorMismatch] := by decide +kernel

def packing_odd_k5__rounding_abused : PackingCert 5 10 (Z 2) :=
  ⟨⟨#v[(0, 1, (z 2 1)), (0, 2, (z 2 1)), (0, 3, (z 2 1)), (0, 4, (z 2 1)), (1, 2, (z 2 1)), (1, 3, (z 2 1)), (1, 4, (z 2 1)), (2, 3, (z 2 1)), (2, 4, (z 2 1)), (3, 4, (z 2 1))]⟩,
   #v[3/2, 1, 1, 1, 1, 1, 1, 1, 1, 1],
   [(1/3, 0, [(0, true), (4, true), (1, false)]), (1/3, 0, [(0, true), (5, true), (2, false)]), (1/3, 0, [(0, true), (6, true), (3, false)]), (1/3, 0, [(1, true), (7, true), (2, false)]), (1/3, 0, [(1, true), (8, true), (3, false)]), (1/3, 0, [(2, true), (9, true), (3, false)]), (1/3, 1, [(4, true), (7, true), (5, false)]), (1/3, 1, [(4, true), (8, true), (6, false)]), (1/3, 1, [(5, true), (9, true), (6, false)]), (1/3, 2, [(7, true), (9, true), (8, false)])],
   10/3,
   #v[(z 2 0), (z 2 0), (z 2 1), (z 2 1), (z 2 1)],
   4⟩
theorem packing_odd_k5__rounding_abused_verdict : packing_odd_k5__rounding_abused.faults = [.witnessMismatch, .notOptimal] := by decide +kernel

def packing_costs__cost_cut : PackingCert 4 5 (Z 3) :=
  ⟨⟨#v[(0, 1, (z 3 1)), (1, 2, (z 3 1)), (2, 0, (z 3 0)), (2, 3, (z 3 2)), (3, 0, (z 3 0))]⟩,
   #v[5/2, 3, 1/3, 7/4, 3/5],
   [(2/3, 0, [(0, true), (1, true), (2, true)]), (3/5, 0, [(0, true), (1, true), (3, true), (4, true)])],
   19/15,
   #v[(z 3 0), (z 3 1), (z 3 2), (z 3 1)],
   19/15⟩
theorem packing_costs__cost_cut_verdict : packing_costs__cost_cut.faults = [.edgeOverloaded, .witnessMismatch] := by decide +kernel

end HybridAlgebra.Suite
