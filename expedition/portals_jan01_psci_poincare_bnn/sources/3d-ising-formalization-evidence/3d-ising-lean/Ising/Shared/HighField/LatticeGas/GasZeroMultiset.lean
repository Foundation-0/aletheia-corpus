import Ising.Shared.Pressure.LeeYang.LeeYangCoeff

/-!
# The zeros of the lattice-gas polynomial lie on the unit circle

For `K ≥ 0` the polynomial `Ξ_Λ` is palindromic with no zero in the open disc, so all its zeros
have modulus one; the coefficients of `log Ξ_Λ` are the power sums of the inverse zeros.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- Complementation `S ↦ Λ \ S` does not change the set of bonds of `Λ` cut by `S`. -/
theorem filter_cut_sdiff (Λ S : Finset Site) :
    ((bonds Λ).filter fun b ↦ ¬(b.1 ∈ Λ \ S ↔ b.1 + unitVec b.2 ∈ Λ \ S)) =
      (bonds Λ).filter fun b ↦ ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S) := by
  refine Finset.filter_congr fun b hb ↦ ?_
  have h := Finset.mem_filter.mp hb
  have h1 : b.1 ∈ Λ := (Finset.mem_product.mp h.1).1
  simp only [Finset.mem_sdiff, h1, h.2, true_and]
  tauto

/-- Palindromy: `Ξ_Λ` is its own reflection at degree `|Λ|` (complement `S ↦ Λ \ S`). -/
theorem reflect_latticeGasPoly (Λ : Finset Site) (K : ℝ) :
    (latticeGasPoly Λ K).reflect Λ.card = latticeGasPoly Λ K := by
  classical
  ext k
  rw [Polynomial.coeff_reflect]
  rcases le_or_gt k Λ.card with hk | hk
  · rw [Polynomial.revAt_le hk, latticeGasPoly, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    refine Finset.sum_nbij' (fun S ↦ Λ \ S) (fun S ↦ Λ \ S) (fun S _ ↦ ?_) (fun S _ ↦ ?_)
      (fun S hS ↦ ?_) (fun S hS ↦ ?_) (fun S hS ↦ ?_)
    · exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
    · exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
    · have hS' := Finset.mem_powerset.mp hS
      have hc := Finset.card_le_card hS'
      rw [Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply, filter_cut_sdiff,
        Finset.card_sdiff_of_subset hS']
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl
  · rw [Polynomial.revAt_eq_self_of_lt hk]

/-- A complex polynomial with constant term `1` is, as a power series, the product of the factors
`1 - ζ⁻¹ X` over its roots `ζ`. -/
theorem coe_eq_prod_one_sub_inv_roots (Q : ℂ[X]) (hQ0 : Q.eval 0 = 1) :
    (Q : ℂ⟦X⟧) = ((Q.roots.map fun ζ ↦ ζ⁻¹).map
      fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod := by
  have hroots : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac : ∀ ζ ∈ Q.roots, (Polynomial.X - Polynomial.C ζ : ℂ[X]) =
      Polynomial.C (-ζ) * (1 - Polynomial.C ζ⁻¹ * Polynomial.X) := by
    intro ζ hζ
    have hne : ζ ≠ 0 := fun h ↦ by
      have h1 := (Polynomial.mem_roots'.mp hζ).2
      rw [Polynomial.IsRoot, h, hQ0] at h1
      exact one_ne_zero h1
    rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hne]
    simp only [map_neg, map_one]
    ring
  set R : ℂ[X] := (Q.roots.map fun ζ ↦ 1 - Polynomial.C ζ⁻¹ * Polynomial.X).prod with hR
  have hR0 : R.eval 0 = 1 := by
    rw [hR, Polynomial.eval_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_one fun x hx ↦ by
      obtain ⟨ζ, -, rfl⟩ := Multiset.mem_map.mp hx
      simp
  have hQR : Q = Polynomial.C (Q.leadingCoeff * (Q.roots.map fun ζ ↦ -ζ).prod) * R := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots]
    rw [Multiset.map_congr rfl hfac, Multiset.prod_map_mul, Polynomial.C_mul, mul_assoc,
      map_multiset_prod, Multiset.map_map]
    rfl
  have ha : Q.leadingCoeff * (Q.roots.map fun ζ ↦ -ζ).prod = 1 := by
    have h := congrArg (Polynomial.eval 0) hQR
    rwa [hQ0, Polynomial.eval_mul, Polynomial.eval_C, hR0, mul_one, eq_comm] at h
  rw [ha, Polynomial.C_1, one_mul] at hQR
  have hQR' : (Q : ℂ⟦X⟧) = (R : ℂ⟦X⟧) := congrArg _ hQR
  rw [hQR', hR, ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod,
    Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun ζ _ ↦ ?_
  simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]

/-- The (inverse) zeros of `Ξ_Λ` as a multiset of points of the unit circle, closed under
inversion, whose power sums give the coefficients of `log Ξ_Λ`. -/
theorem exists_multiset_circle_gasLogCoeff (Λ : Finset Site) (K : ℝ) (hK : 0 ≤ K) :
    ∃ s : Multiset Circle, Multiset.card s = Λ.card ∧ (s.map fun c ↦ c⁻¹) = s ∧
      ∀ n : ℕ, 1 ≤ n →
        gasLogCoeff Λ K n = -(s.map fun c : Circle ↦ ((c : ℂ) ^ n).re).sum / n := by
  set Q : ℂ[X] := (latticeGasPoly Λ K).map (algebraMap ℝ ℂ) with hQ
  have hpal := reflect_latticeGasPoly Λ K
  have hdeg : (latticeGasPoly Λ K).natDegree = Λ.card := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (natDegree_latticeGasPoly_le Λ K) ?_
    rw [← hpal, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self,
      latticeGasPoly_coeff_zero]
    exact one_ne_zero
  have hcard : Multiset.card Q.roots = Λ.card := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hQ, Polynomial.natDegree_map, hdeg]
  have hQ0 : Q.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.coeff_map,
      latticeGasPoly_coeff_zero, map_one]
  have hroot : ∀ ζ ∈ Q.roots, Polynomial.aeval ζ (latticeGasPoly Λ K) = 0 := fun ζ hζ ↦ by
    have h1 := (Polynomial.mem_roots'.mp hζ).2
    rwa [Polynomial.IsRoot, hQ, Polynomial.eval_map_algebraMap] at h1
  have hne : ∀ ζ ∈ Q.roots, ζ ≠ 0 := fun ζ hζ h ↦ by
    have h1 := (Polynomial.mem_roots'.mp hζ).2
    rw [Polynomial.IsRoot, h, hQ0] at h1
    exact one_ne_zero h1
  have hnorm : ∀ ζ ∈ Q.roots, ‖ζ‖ = 1 := by
    intro ζ hζ
    have h1 : 1 ≤ ‖ζ‖ :=
      not_lt.mp fun h ↦ latticeGasPoly_aeval_ne_zero Λ K hK ζ h (hroot ζ hζ)
    have h2 : Polynomial.aeval ζ⁻¹ (latticeGasPoly Λ K) = 0 := by
      let _ : Invertible ζ := invertibleOfNonzero (hne ζ hζ)
      have h3 := (Polynomial.eval₂_reflect_eq_zero_iff (algebraMap ℝ ℂ) ζ Λ.card
        (latticeGasPoly Λ K) hdeg.le).mpr (by rw [← Polynomial.aeval_def]; exact hroot ζ hζ)
      rwa [hpal, invOf_eq_inv, ← Polynomial.aeval_def] at h3
    have h3 : 1 ≤ ‖ζ⁻¹‖ :=
      not_lt.mp fun h ↦ latticeGasPoly_aeval_ne_zero Λ K hK ζ⁻¹ h h2
    rw [norm_inv, one_le_inv₀ (norm_pos_iff.mpr (hne ζ hζ))] at h3
    exact le_antisymm h3 h1
  have hconj : Q.roots.map (starRingEnd ℂ) = Q.roots := by
    have h : Q.map (starRingEnd ℂ) = Q := by
      rw [hQ, Polynomial.map_map,
        show (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ from
          RingHom.ext fun x ↦ Complex.conj_ofReal x]
    calc Q.roots.map (starRingEnd ℂ) = (Q.map (starRingEnd ℂ)).roots :=
          ((IsAlgClosed.splits Q).roots_map _).symm
      _ = Q.roots := by rw [h]
  have hinv : (Q.roots.map fun ζ ↦ ζ⁻¹) = Q.roots := by
    conv_rhs => rw [← hconj]
    refine Multiset.map_congr rfl fun ζ hζ ↦ ?_
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm ζ hζ]
    simp
  have hP1 : PowerSeries.HasSubst (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1) := by
    refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, latticeGasPoly_coeff_zero, sub_self]
  have hc : PowerSeries.map (algebraMap ℝ ℂ) (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1) =
      (Q : ℂ⟦X⟧) - 1 := by
    ext m
    simp [hQ, Polynomial.coeff_coe, PowerSeries.coeff_map, PowerSeries.coeff_one]
  have hmap : ∀ n : ℕ, 1 ≤ n →
      ((gasLogCoeff Λ K n : ℝ) : ℂ) = -(Q.roots.map fun c ↦ c ^ n).sum / n := by
    intro n hn
    have h1 : PowerSeries.map (algebraMap ℝ ℂ) ((PowerSeries.log ℝ).subst
        (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1)) = (PowerSeries.log ℂ).subst
          (PowerSeries.map (algebraMap ℝ ℂ) (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1)) := by
      rw [← PowerSeries.map_log (algebraMap ℝ ℂ)]
      exact PowerSeries.map_subst hP1 _
    have h2 := congrArg (PowerSeries.coeff n) h1
    rw [PowerSeries.coeff_map, hc] at h2
    rw [← coeff_logOf_multiset_prod Q.roots n hn, ← hinv, ← coe_eq_prod_one_sub_inv_roots Q hQ0,
      PowerSeries.logOf_eq, ← h2]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : Multiset Circle, s.map (fun c : Circle ↦ (c : ℂ)) = Q.roots :=
    ⟨Q.roots.pmap (fun z hz ↦ (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Circle)) hnorm,
      (Multiset.map_pmap _ _ _ _).trans
        ((Multiset.pmap_eq_map _ _ _ _).trans (Multiset.map_id _))⟩
  refine ⟨s, ?_, ?_, fun n hn ↦ ?_⟩
  · rw [← hcard, ← hs, Multiset.card_map]
  · refine Multiset.map_injective Circle.coe_injective ?_
    show (s.map fun c ↦ c⁻¹).map (fun c : Circle ↦ (c : ℂ)) = s.map fun c : Circle ↦ (c : ℂ)
    rw [Multiset.map_map, hs]
    conv_rhs => rw [← hinv, ← hs, Multiset.map_map]
    rfl
  · have h1 : (s.map fun c : Circle ↦ ((c : ℂ) ^ n).re) =
        (Q.roots.map fun c ↦ c ^ n).map Complex.reAddGroupHom := by
      rw [← hs, Multiset.map_map, Multiset.map_map]
      rfl
    rw [h1, ← map_multiset_sum, Complex.coe_reAddGroupHom, ← Complex.neg_re,
      ← Complex.div_natCast_re, ← hmap n hn, Complex.ofReal_re]

end Ising3D
