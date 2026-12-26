/- Reading edition
Reduces large positive weights to weights at most one by swapping coordinates and
transfers the resulting sparsity or structural alternatives back to the original
polynomial.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

namespace ArithmeticCore.Deduction2.BinaryValues2

open MvPolynomial

namespace ReciprocalEdgeAlternatives

theorem rename_swap_transport_eq_swap (z : ℚ × ℚ) : automorphismPointMap (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) z = z.swap := by
  simp [automorphismPointMap, ev, renameEquiv_apply, Prod.swap]

theorem small (hExceptional8 : ExceptionalRootCases) (hG : SmallEdgeMultiplicityPowerSaving) (hCS : TwoThirdsCasePowerSaving) (hOddLine : OddMultiplicityLineCase) (hEvenCase : EvenCaseReduction)
    (hSE : QuadraticIrrationalEvenCase) (hQF : TrailingZeroQuadraticForm) {f : BinaryPolynomial2} {lam μ : ℚ} {a : ℝ} (htop : IsMaxWeight f lam μ)
    (hLamPos24 : 0 < lam) (hLamLeOne3 : lam ≤ 1) (ha : 0 < a) (hk : 1 ≤ edgeRootMultiplicity f lam μ a)
    (hirr : lam = 1 → Irrational a) (hnum : ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r)) :
    HoldsForPositiveParameters (curveNeighborhood lam a) (HasPowerSavingCount f) ∨ IsCompositeOrQuadraticNorm f ∨ (HasQuadraticNormalForm f ∧ edgeRootMultiplicity f lam μ a = 1) := by
  rcases hExceptional8 f lam μ a htop hLamPos24 hLamLeOne3 ha hk hnum with
    h | ⟨rfl, rfl, h2⟩ | ⟨rfl, hμ, hdeg⟩ | ⟨rfl, hμ, hCond26, hdeg⟩ | ⟨rfl, h1, ht⟩
  · exact Or.inl (hG f lam μ a htop hLamPos24 hLamLeOne3 ha hk h)
  · exact Or.inl (hCS f a htop ha h2)
  · have hi := hirr rfl
    generalize hm : edgeRootMultiplicity f 1 μ a = k at *
    subst hμ
    exact Or.inl (hOddLine f k a htop ha hi hdeg hk hm)
  · have hi := hirr rfl
    generalize hm : edgeRootMultiplicity f 1 μ a = k at *
    subst hμ
    rcases hEvenCase f k a htop hdeg hCond26 hm with h | ⟨b, hb⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl (hSE f k a b hi hdeg hCond26 hb)
  · exact Or.inr (Or.inr ⟨hQF f lam htop hLamPos24 ht, h1⟩)

theorem swap_excludes_rational_power_case {lam : ℚ} {a : ℝ} (hLamPos24 : 0 < lam) (ha : 0 < a)
    (hden : ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r)) :
    ¬ ((1 / lam).num = 1 ∧ ∃ r : ℚ, (a ^ (-(1 / lam : ℝ))) ^ (1 / lam).den = r) := by
  rintro ⟨h1, r, hr⟩
  have hpos : 0 < lam.num := Rat.num_pos.2 hLamPos24
  have hd : lam.den = 1 := by
    rw [one_div, Rat.num_inv, Int.sign_eq_one_of_pos hpos, one_mul] at h1
    exact_mod_cast h1
  have hcast : ((1 / lam).den : ℝ) = lam := by
    simp only [one_div, Rat.den_inv, hpos.ne', ↓reduceIte]
    rw [Rat.cast_def, hd, Nat.cast_one, div_one, Nat.cast_natAbs, Int.cast_abs,
      abs_of_pos (by exact_mod_cast hpos)]
  have hLamRealNeZero : (lam : ℝ) ≠ 0 := by exact_mod_cast hLamPos24.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, hcast,
    show -(1 / (lam : ℝ)) * lam = -1 by field_simp, Real.rpow_neg_one] at hr
  exact hden ⟨hd, r⁻¹, by rw [Rat.cast_inv, ← hr, inv_inv]⟩

theorem transfer_edge_alternatives_from_swap (hPowerSaving2 : PowerSavingClosure) (hT : CoordinateChangeTransport) (hST : SwapCurveNeighborhood) {f : BinaryPolynomial2} {lam : ℚ} {a : ℝ}
    {P : Prop} (hLamPos24 : 0 < lam) (ha : 0 < a)
    (h : HoldsForPositiveParameters (curveNeighborhood (1 / lam) (a ^ (-(1 / lam : ℝ)))) (HasPowerSavingCount (rename (Equiv.swap 0 1) f)) ∨
      IsCompositeOrQuadraticNorm (rename (Equiv.swap 0 1) f) ∨ (HasQuadraticNormalForm (rename (Equiv.swap 0 1) f) ∧ P)) :
    HoldsForPositiveParameters (curveNeighborhood lam a) (HasPowerSavingCount f) ∨ IsCompositeOrQuadraticNorm f ∨ (HasQuadraticNormalForm f ∧ P) := by
  have hRenameEquivEq : renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) f = rename (Equiv.swap 0 1) f :=
    renameEquiv_apply _ _ _
  have h0 : automorphismPointMap (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) 0 = 0 := by
    rw [rename_swap_transport_eq_swap]; rfl
  rcases h with ⟨κ, c, hκ, hc, hS⟩ | h | ⟨h, hP⟩
  · obtain ⟨kappaInit, c₀, hKappaInit, hc₀, hsub⟩ := hST lam a κ c hLamPos24 ha hκ
    refine Or.inl ⟨kappaInit, c₀, hKappaInit, hc₀, ?_⟩
    have hsurj : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, automorphismPointMap (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1))
        ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) :=
      fun z => ⟨z.swap, by rw [rename_swap_transport_eq_swap]; rfl⟩
    have hSurjConsequence := (hT _ f (curveNeighborhood (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c) h0).2.2.2.2.2.2 hsurj
      (by rwa [hRenameEquivEq])
    refine (hPowerSaving2 f).1 (curveNeighborhood lam a kappaInit c₀) _ ?_ hSurjConsequence
    intro z hz
    exact ⟨z.swap, hsub hz, by rw [rename_swap_transport_eq_swap, Prod.swap_swap]⟩
  · exact Or.inr (Or.inl ((hT _ f Set.univ h0).2.2.2.1 (by rwa [hRenameEquivEq])))
  · exact Or.inr (Or.inr ⟨(hT _ f Set.univ h0).2.2.2.2.1 (by rwa [hRenameEquivEq]), hP⟩)

end ReciprocalEdgeAlternatives

theorem assemble_edge_root_alternatives : SingleRootAssembly := by
  intro hPowerSaving2 hT hSM hST hExceptional8 hG hCS hOddLine hEvenCase hSE hQF f lam μ a htop hLamPos24 ha hk hden hnum
  rcases le_or_gt lam 1 with hle | hgt
  · refine ReciprocalEdgeAlternatives.small hExceptional8 hG hCS hOddLine hEvenCase hSE hQF htop hLamPos24 hle ha hk ?_ hnum
    rintro rfl ⟨r, rfl⟩
    exact hden ⟨Rat.den_one, r, rfl⟩
  · obtain ⟨hSwappedMaxWeight, hm⟩ := hSM f lam μ a htop hLamPos24 ha
    have hlt : 1 / lam < 1 := by rw [div_lt_one hLamPos24]; exact hgt
    refine ReciprocalEdgeAlternatives.transfer_edge_alternatives_from_swap hPowerSaving2 hT hST hLamPos24 ha ?_
    rw [← hm]
    refine ReciprocalEdgeAlternatives.small hExceptional8 hG hCS hOddLine hEvenCase hSE hQF hSwappedMaxWeight (by positivity) hlt.le
      (Real.rpow_pos_of_pos ha _) (hm ▸ hk) (fun h => absurd h hlt.ne)
      (ReciprocalEdgeAlternatives.swap_excludes_rational_power_case hLamPos24 ha hden)

end ArithmeticCore.Deduction2.BinaryValues2
