import HybridAlgebra.Checker
/- Written by verify_hybrid_algebra.py. The kernel recomputes every verdict. -/
namespace HybridAlgebra.Suite

/-! ### Genuine certificates -/

def fooling_equality : FoolingCert Nat Nat Bool :=
  ⟨[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7)],
   true,
   8,
   7⟩
theorem fooling_equality_verdict : fooling_equality.faults (eqTask 3) = [] := by decide +kernel
theorem fooling_equality_claim : fooling_equality.Claim (eqTask 3) :=
  fooling_equality.sound (eqTask 3) fooling_equality_verdict

def fooling_disjointness : FoolingCert Nat Nat Bool :=
  ⟨[(0, 7), (1, 6), (2, 5), (3, 4), (4, 3), (5, 2), (6, 1), (7, 0)],
   true,
   8,
   7⟩
theorem fooling_disjointness_verdict : fooling_disjointness.faults (disjTask 3) = [] := by decide +kernel
theorem fooling_disjointness_claim : fooling_disjointness.Claim (disjTask 3) :=
  fooling_disjointness.sound (disjTask 3) fooling_disjointness_verdict

def fooling_disjointness16 : FoolingCert Nat Nat Bool :=
  ⟨[(0, 15), (1, 14), (2, 13), (3, 12), (4, 11), (5, 10), (6, 9), (7, 8), (8, 7), (9, 6), (10, 5), (11, 4), (12, 3), (13, 2), (14, 1), (15, 0)],
   true,
   16,
   15⟩
theorem fooling_disjointness16_verdict : fooling_disjointness16.faults (disjTask 4) = [] := by decide +kernel
theorem fooling_disjointness16_claim : fooling_disjointness16.Claim (disjTask 4) :=
  fooling_disjointness16.sound (disjTask 4) fooling_disjointness16_verdict

def fooling_connectivity : FoolingCert (List (Fin 5 × Fin 5)) (List (Fin 5 × Fin 5)) Bool :=
  ⟨[([], [(2, 1), (3, 1), (4, 1)]), ([(0, 2)], [(3, 1), (4, 1)]), ([(0, 3)], [(2, 1), (4, 1)]), ([(0, 2), (0, 3)], [(4, 1)]), ([(0, 4)], [(2, 1), (3, 1)]), ([(0, 2), (0, 4)], [(3, 1)]), ([(0, 3), (0, 4)], [(2, 1)]), ([(0, 2), (0, 3), (0, 4)], [])],
   false,
   8,
   7⟩
theorem fooling_connectivity_verdict : fooling_connectivity.faults (reachTask 5 0 1) = [] := by decide +kernel
theorem fooling_connectivity_claim : fooling_connectivity.Claim (reachTask 5 0 1) :=
  fooling_connectivity.sound (reachTask 5 0 1) fooling_connectivity_verdict

def fooling_order : FoolingCert (Fin 5) (Fin 5) Nat :=
  ⟨[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)],
   1,
   5,
   4⟩
theorem fooling_order_verdict : fooling_order.faults (tableTask #v[#v[1, 1, 1, 1, 1], #v[0, 1, 1, 1, 1], #v[0, 0, 1, 1, 1], #v[0, 0, 0, 1, 1], #v[0, 0, 0, 0, 1]]) = [] := by decide +kernel
theorem fooling_order_claim : fooling_order.Claim (tableTask #v[#v[1, 1, 1, 1, 1], #v[0, 1, 1, 1, 1], #v[0, 0, 1, 1, 1], #v[0, 0, 0, 1, 1], #v[0, 0, 0, 0, 1]]) :=
  fooling_order.sound (tableTask #v[#v[1, 1, 1, 1, 1], #v[0, 1, 1, 1, 1], #v[0, 0, 1, 1, 1], #v[0, 0, 0, 1, 1], #v[0, 0, 0, 0, 1]]) fooling_order_verdict

def rows_ring5 : RowsCert (Z 5) (Z 5) :=
  ⟨[(z 5 0), (z 5 1), (z 5 2), (z 5 3), (z 5 4)],
   [(z 5 0)],
   5,
   4⟩
theorem rows_ring5_verdict : rows_ring5.faults (productTask (Z 5)) = [] := by decide +kernel
theorem rows_ring5_claim : ∀ (enc : _ → Fin rows_ring5.messages) (dec : Fin rows_ring5.messages → _ → _), ∃ u v,
    (productTask (Z 5)).left u = true ∧ (productTask (Z 5)).right v = true ∧ dec (enc u) v ≠ (productTask (Z 5)).fn u v :=
  rows_ring5.sound (productTask (Z 5)) rows_ring5_verdict

def rows_perm6 : RowsCert S3 S3 :=
  ⟨[.p012, .p021, .p102, .p120, .p201, .p210],
   [.p012],
   6,
   5⟩
theorem rows_perm6_verdict : rows_perm6.faults (productTask S3) = [] := by decide +kernel
theorem rows_perm6_claim : ∀ (enc : _ → Fin rows_perm6.messages) (dec : Fin rows_perm6.messages → _ → _), ∃ u v,
    (productTask S3).left u = true ∧ (productTask S3).right v = true ∧ dec (enc u) v ≠ (productTask S3).fn u v :=
  rows_perm6.sound (productTask S3) rows_perm6_verdict

def rows_partitions3 : RowsCert (List (Fin 5 × Fin 5)) (List (Fin 5 × Fin 5)) :=
  ⟨[[], [(2, 3)], [(2, 4)], [(3, 4)], [(2, 3), (3, 4)]],
   [[(0, 2), (3, 1)], [(0, 2), (4, 1)], [(0, 3), (4, 1)]],
   5,
   4⟩
theorem rows_partitions3_verdict : rows_partitions3.faults (reachTask 5 0 1) = [] := by decide +kernel
theorem rows_partitions3_claim : ∀ (enc : _ → Fin rows_partitions3.messages) (dec : Fin rows_partitions3.messages → _ → _), ∃ u v,
    (reachTask 5 0 1).left u = true ∧ (reachTask 5 0 1).right v = true ∧ dec (enc u) v ≠ (reachTask 5 0 1).fn u v :=
  rows_partitions3.sound (reachTask 5 0 1) rows_partitions3_verdict

def rows_partitions4 : RowsCert (List (Fin 6 × Fin 6)) (List (Fin 6 × Fin 6)) :=
  ⟨[[], [(2, 3)], [(2, 4)], [(2, 5)], [(3, 4)], [(2, 3), (3, 4)], [(2, 5), (3, 4)], [(3, 5)], [(2, 3), (3, 5)], [(2, 4), (3, 5)], [(4, 5)], [(2, 3), (4, 5)], [(2, 4), (4, 5)], [(3, 4), (4, 5)], [(2, 3), (3, 4), (4, 5)]],
   [[(0, 2), (3, 1)], [(0, 2), (4, 1)], [(0, 2), (5, 1)], [(0, 3), (4, 1)], [(0, 3), (5, 1)], [(0, 4), (5, 1)]],
   15,
   14⟩
theorem rows_partitions4_verdict : rows_partitions4.faults (reachTask 6 0 1) = [] := by decide +kernel
theorem rows_partitions4_claim : ∀ (enc : _ → Fin rows_partitions4.messages) (dec : Fin rows_partitions4.messages → _ → _), ∃ u v,
    (reachTask 6 0 1).left u = true ∧ (reachTask 6 0 1).right v = true ∧ dec (enc u) v ≠ (reachTask 6 0 1).fn u v :=
  rows_partitions4.sound (reachTask 6 0 1) rows_partitions4_verdict

def rows_beyond_fooling : RowsCert (Fin 4) (Fin 2) :=
  ⟨[0, 1, 2, 3],
   [0, 1],
   4,
   3⟩
theorem rows_beyond_fooling_verdict : rows_beyond_fooling.faults (tableTask #v[#v[0, 0], #v[0, 1], #v[1, 0], #v[1, 1]]) = [] := by decide +kernel
theorem rows_beyond_fooling_claim : ∀ (enc : _ → Fin rows_beyond_fooling.messages) (dec : Fin rows_beyond_fooling.messages → _ → _), ∃ u v,
    (tableTask #v[#v[0, 0], #v[0, 1], #v[1, 0], #v[1, 1]]).left u = true ∧ (tableTask #v[#v[0, 0], #v[0, 1], #v[1, 0], #v[1, 1]]).right v = true ∧ dec (enc u) v ≠ (tableTask #v[#v[0, 0], #v[0, 1], #v[1, 0], #v[1, 1]]).fn u v :=
  rows_beyond_fooling.sound (tableTask #v[#v[0, 0], #v[0, 1], #v[1, 0], #v[1, 1]]) rows_beyond_fooling_verdict

/-! ### Tampered certificates -/

def fooling_equality__duplicate_input : FoolingCert Nat Nat Bool :=
  ⟨[(0, 0), (1, 1), (2, 2), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7)],
   true,
   8,
   7⟩
theorem fooling_equality__duplicate_input_verdict : fooling_equality__duplicate_input.faults (eqTask 3) = [.crossOpen] := by decide +kernel

def fooling_equality__off_diagonal : FoolingCert Nat Nat Bool :=
  ⟨[(0, 0), (1, 1), (2, 2), (3, 4), (4, 4), (5, 5), (6, 6), (7, 7)],
   true,
   8,
   7⟩
theorem fooling_equality__off_diagonal_verdict : fooling_equality__off_diagonal.faults (eqTask 3) = [.diagonalWrong] := by decide +kernel

def fooling_equality__outside_range : FoolingCert Nat Nat Bool :=
  ⟨[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8)],
   true,
   8,
   7⟩
theorem fooling_equality__outside_range_verdict : fooling_equality__outside_range.faults (eqTask 3) = [.inputRange] := by decide +kernel

def fooling_equality__enough_messages : FoolingCert Nat Nat Bool :=
  ⟨[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7)],
   true,
   8,
   8⟩
theorem fooling_equality__enough_messages_verdict : fooling_equality__enough_messages.faults (eqTask 3) = [.messagesSuffice] := by decide +kernel

def fooling_disjointness__size_inflated : FoolingCert Nat Nat Bool :=
  ⟨[(0, 7), (1, 6), (2, 5), (3, 4), (4, 3), (5, 2), (6, 1), (7, 0)],
   true,
   9,
   7⟩
theorem fooling_disjointness__size_inflated_verdict : fooling_disjointness__size_inflated.faults (disjTask 3) = [.sizeMismatch] := by decide +kernel

def fooling_disjointness__sets_meet : FoolingCert Nat Nat Bool :=
  ⟨[(0, 7), (1, 6), (2, 5), (3, 4), (4, 3), (5, 3), (6, 1), (7, 0)],
   true,
   8,
   7⟩
theorem fooling_disjointness__sets_meet_verdict : fooling_disjointness__sets_meet.faults (disjTask 3) = [.diagonalWrong] := by decide +kernel

def fooling_connectivity__shortcut : FoolingCert (List (Fin 5 × Fin 5)) (List (Fin 5 × Fin 5)) Bool :=
  ⟨[([], [(2, 1), (3, 1), (4, 1)]), ([(0, 2)], [(3, 1), (4, 1)]), ([(0, 3)], [(2, 1), (3, 1), (4, 1)]), ([(0, 2), (0, 3)], [(4, 1)]), ([(0, 4)], [(2, 1), (3, 1)]), ([(0, 2), (0, 4)], [(3, 1)]), ([(0, 3), (0, 4)], [(2, 1)]), ([(0, 2), (0, 3), (0, 4)], [])],
   false,
   8,
   7⟩
theorem fooling_connectivity__shortcut_verdict : fooling_connectivity__shortcut.faults (reachTask 5 0 1) = [.diagonalWrong] := by decide +kernel

def fooling_connectivity__not_fooling : FoolingCert (List (Fin 5 × Fin 5)) (List (Fin 5 × Fin 5)) Bool :=
  ⟨[([], [(2, 1), (3, 1), (4, 1)]), ([(0, 2)], [(3, 1), (4, 1)]), ([(0, 3)], [(2, 1), (4, 1)]), ([(0, 2), (0, 3)], [(4, 1)]), ([(0, 4)], [(2, 1), (3, 1)]), ([(0, 2), (0, 4)], [(3, 1)]), ([(0, 3), (0, 4)], []), ([(0, 2), (0, 3), (0, 4)], [(0, 2)])],
   false,
   8,
   7⟩
theorem fooling_connectivity__not_fooling_verdict : fooling_connectivity__not_fooling.faults (reachTask 5 0 1) = [.crossOpen] := by decide +kernel

def fooling_order__row_repeated : FoolingCert (Fin 5) (Fin 5) Nat :=
  ⟨[(0, 0), (1, 1), (2, 2), (3, 3), (4, 4)],
   1,
   5,
   4⟩
theorem fooling_order__row_repeated_verdict : fooling_order__row_repeated.faults (tableTask #v[#v[1, 1, 1, 1, 1], #v[1, 1, 1, 1, 1], #v[0, 0, 1, 1, 1], #v[0, 0, 0, 1, 1], #v[0, 0, 0, 0, 1]]) = [.crossOpen] := by decide +kernel

def rows_ring5__same_residue : RowsCert (Z 5) (Z 5) :=
  ⟨[(z 5 0), (z 5 1), (z 5 2), (z 5 3), (z 5 0)],
   [(z 5 0)],
   5,
   4⟩
theorem rows_ring5__same_residue_verdict : rows_ring5__same_residue.faults (productTask (Z 5)) = [.rowsEqual] := by decide +kernel

def rows_ring5__no_probe : RowsCert (Z 5) (Z 5) :=
  ⟨[(z 5 0), (z 5 1), (z 5 2), (z 5 3), (z 5 4)],
   [],
   5,
   4⟩
theorem rows_ring5__no_probe_verdict : rows_ring5__no_probe.faults (productTask (Z 5)) = [.rowsEqual] := by decide +kernel

def rows_perm6__enough_messages : RowsCert S3 S3 :=
  ⟨[.p012, .p021, .p102, .p120, .p201, .p210],
   [.p012],
   6,
   6⟩
theorem rows_perm6__enough_messages_verdict : rows_perm6__enough_messages.faults (productTask S3) = [.messagesSuffice] := by decide +kernel

def rows_partitions3__same_components : RowsCert (List (Fin 5 × Fin 5)) (List (Fin 5 × Fin 5)) :=
  ⟨[[], [(4, 2), (2, 3)], [(2, 4)], [(3, 4)], [(2, 3), (3, 4)]],
   [[(0, 2), (3, 1)], [(0, 2), (4, 1)], [(0, 3), (4, 1)]],
   5,
   4⟩
theorem rows_partitions3__same_components_verdict : rows_partitions3__same_components.faults (reachTask 5 0 1) = [.rowsEqual] := by decide +kernel

def rows_partitions4__undercounted : RowsCert (List (Fin 6 × Fin 6)) (List (Fin 6 × Fin 6)) :=
  ⟨[[], [(2, 3)], [(2, 4)], [(2, 5)], [(3, 4)], [(2, 3), (3, 4)], [(2, 5), (3, 4)], [(3, 5)], [(2, 3), (3, 5)], [(2, 4), (3, 5)], [(4, 5)], [(2, 3), (4, 5)], [(2, 4), (4, 5)], [(3, 4), (4, 5)], [(2, 3), (3, 4), (4, 5)]],
   [[(0, 2), (3, 1)], [(0, 2), (4, 1)], [(0, 2), (5, 1)], [(0, 3), (4, 1)], [(0, 3), (5, 1)], [(0, 4), (5, 1)]],
   14,
   14⟩
theorem rows_partitions4__undercounted_verdict : rows_partitions4__undercounted.faults (reachTask 6 0 1) = [.sizeMismatch, .messagesSuffice] := by decide +kernel

end HybridAlgebra.Suite
