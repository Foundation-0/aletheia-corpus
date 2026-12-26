/- Reading edition
Prove that at a point outside the divisor support the local Weil function vanishes at all
but finitely many places. Use a common bound for the finitely many local coordinates.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation
public import P.Arithmetic.C.CommonPlaceBoundForFiniteFamilies

@[expose] public section

namespace ArithmeticCore.Complete2

theorem weil_finite_support_of_places_facts : WeilFiniteSupportReduction := by
  intro hL k _ _ V D l hl F _ _ _ P hP
  obtain ⟨U, f, s, t, hxU, hf, -, hb⟩ := hl P.pt
  obtain ⟨N, hN⟩ := WeilFiniteSupportReduction.exists_common_place_bound fun j => P.value2 (t j)
  obtain ⟨N', hN'⟩ := hb N
  have hD : Variety2.IsUnitAt2 P.pt (D.eqn P.pt) := not_not.1 hP
  have hu : Variety2.IsUnitAt2 P.pt f := by
    simpa [div_mul_cancel₀ _ (D.eqn_ne_zero P.pt)] using (hf P.pt hxU).mul hD
  have hValNe : P.value2 f ≠ 0 := P.value_ne_zero_iff_isUnitAt.2 hu
  have hNNe : ((N' : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N'.ne_zero
  refine (((hL F).2.2.1 _ hValNe).1.union ((hL F).2.2.1 _ hNNe).1).subset fun w hw => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  have hB : w.bound N' = 1 := by simp [IndexSet.bound, hc.2]
  have h := hN' F P w hxU hP fun j => hN w j
  rw [hB, Real.log_one, hc.1, Real.log_one, add_zero] at h
  exact hw (abs_nonpos_iff.1 h)

end ArithmeticCore.Complete2
