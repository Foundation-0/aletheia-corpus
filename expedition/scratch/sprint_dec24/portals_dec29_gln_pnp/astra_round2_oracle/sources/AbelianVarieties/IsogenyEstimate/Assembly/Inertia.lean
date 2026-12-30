import Mathlib
import AbelianVarieties.IsogenyEstimate.Assembly.AuxiliaryStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open NumberField IsDedekindDomain

namespace IsogenyEstimate.F.InertiaRamificationTransfer

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ramIdx_eq_one_of_inertia_le (F0 : IntermediateField ℚ L)
    (P : Ideal (𝓞 F0)) [P.IsMaximal] (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver P]
    (h : ∀ τ ∈ Ideal.inertia Gal(L/ℚ) Q, ∀ x ∈ F0, τ x = x) :
    P.ramificationIdx ℤ = 1 := by
  let H := _root_.fixingSubgroup Gal(L/ℚ) (F0 : Set L)
  have : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing Gal(L/ℚ) ℤ (𝓞 L) ℚ L
  have : IsGaloisGroup H (𝓞 F0) (𝓞 L) := IsGaloisGroup.of_isFractionRing H (𝓞 F0) (𝓞 L) F0 L
  have hle : Ideal.inertia Gal(L/ℚ) Q ≤ H := fun τ hτ =>
    (mem_fixingSubgroup_iff _).2 (fun y hy => h τ hτ y hy)
  have : PerfectField (Q.under ℤ).ResidueField := inferInstance
  have : PerfectField P.ResidueField := inferInstance
  have e1 : Nat.card (Ideal.inertia Gal(L/ℚ) Q) = Q.ramificationIdx ℤ := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (Q.under ℤ) Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under ℤ) Q Gal(L/ℚ)]
  have e2 : Nat.card (Ideal.inertia H Q) = Q.ramificationIdx (𝓞 F0) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn P Q, Ideal.ramificationIdxIn_eq_ramificationIdx P Q H]
  have e3 : Nat.card (Ideal.inertia H Q) = Nat.card (Ideal.inertia Gal(L/ℚ) Q) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have ht := Ideal.ramificationIdx_tower (R := ℤ) P Q
  have hpos : 0 < Q.ramificationIdx (𝓞 F0) := Ideal.ramificationIdx_pos Q (𝓞 F0)
  rw [← e1, ← e3, e2] at ht
  have := ht
  nlinarith [Ideal.ramificationIdx_pos P ℤ]


theorem exists_inertia_moving (μ : L) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ discr (IntermediateField.adjoin ℚ {μ})) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ (p : 𝓞 L) ∈ Q ∧
      ∃ τ ∈ Ideal.inertia Gal(L/ℚ) Q, τ μ ≠ μ := by
  set F0 := IntermediateField.adjoin ℚ {μ}
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hnot : ¬ ∀ (P : Ideal (𝓞 F0)) (_ : P.IsPrime), ((p : ℤ) : 𝓞 F0) ∈ P →
      Algebra.IsUnramifiedAt ℤ P := fun hall => (not_dvd_discr_iff_forall_mem F0 (𝓞 F0) hp').2 hall hd
  simp only [not_forall] at hnot
  obtain ⟨P, hPp, hpP, hram⟩ := hnot
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpP
    have : ((p : ℤ) : 𝓞 F0) ≠ 0 := by
      exact_mod_cast hp.ne_zero
    exact this hpP
  have : P.IsMaximal := hPp.isMaximal hP0
  obtain ⟨Q, hQm, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  refine ⟨Q, hQm, ?_, ?_⟩
  · have h1 : ((p : ℤ) : 𝓞 F0) ∈ Q.under (𝓞 F0) := hQ.over ▸ hpP
    rw [Ideal.under, Ideal.mem_comap, map_intCast] at h1
    exact_mod_cast h1
  · by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    apply hram
    rw [← Ideal.ramificationIdx_eq_one_iff]
    apply ramIdx_eq_one_of_inertia_le F0 P Q
    intro τ hτ x hx
    have hmem : μ ∈ IntermediateField.fixedField (Subgroup.zpowers τ) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro f hf
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      have hst : τ ∈ MulAction.stabilizer Gal(L/ℚ) μ := by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
        exact hno τ hτ
      have := (MulAction.stabilizer Gal(L/ℚ) μ).zpow_mem hst n
      rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    have := (IntermediateField.adjoin_simple_le_iff.2 hmem) hx
    rw [IntermediateField.mem_fixedField_iff] at this
    exact this τ (Subgroup.mem_zpowers τ)


section Abs

variable {L : Type} [Field L] [NumberField L]

theorem finitePlaceAbs_coe_lt_one_iff (w : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) :
    Core.finitePlaceAbs w (r : L) < 1 ↔ r ∈ w.asIdeal :=
  w.adicAbv_coe_lt_one_iff (K := L) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) r

theorem finitePlaceAbs_coe_eq_one_iff (w : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) :
    Core.finitePlaceAbs w (r : L) = 1 ↔ r ∉ w.asIdeal :=
  w.adicAbv_coe_eq_one_iff (K := L) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) r

theorem finitePlaceAbs_le_one_iff (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    Core.finitePlaceAbs w x ≤ 1 ↔ w.valuation L x ≤ 1 := by
  rw [Core.finitePlaceAbs, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem finitePlaceAbs_mul (w : HeightOneSpectrum (𝓞 L)) (x y : L) :
    Core.finitePlaceAbs w (x * y) = Core.finitePlaceAbs w x * Core.finitePlaceAbs w y := map_mul _ _ _

theorem inertia_abs (w : HeightOneSpectrum (𝓞 L)) (σ : Gal(L/ℚ))
    (hσ : σ ∈ Ideal.inertia Gal(L/ℚ) w.asIdeal) (a : L) (ha : Core.finitePlaceAbs w a ≤ 1) :
    Core.finitePlaceAbs w (σ a - a) < 1 := by
  have hv : w.valuation L a ≤ 1 := (finitePlaceAbs_le_one_iff w a).1 ha
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (v := w) (x := a) hv
  have hin : ∀ x : 𝓞 L, σ • x - x ∈ w.asIdeal := hσ
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.prop
  have hsd : σ • (d : 𝓞 L) ∉ w.asIdeal := by
    intro h
    apply hd
    have := w.asIdeal.sub_mem h (hin d)
    simpa using this
  have hnum : (σ • n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L)) ∈ w.asIdeal := by
    have e : (σ • n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L)) =
        (σ • n - n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L) - d) := by ring
    rw [e]
    exact w.asIdeal.sub_mem (w.asIdeal.mul_mem_right _ (hin n)) (w.asIdeal.mul_mem_left _ (hin d))
  have hnd' : a * ((d : 𝓞 L) : L) = ((n : 𝓞 L) : L) := hnd
  have hsnd : σ a * σ ((d : 𝓞 L) : L) = σ ((n : 𝓞 L) : L) := by
    rw [← map_mul, hnd']
  have key : (σ a - a) * (((σ • (d : 𝓞 L) : 𝓞 L) : L) * ((d : 𝓞 L) : L)) =
      (((σ • n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L)) : 𝓞 L) : L) := by
    push_cast
    simp only [AlgEquiv.smul_def]
    linear_combination ((d : 𝓞 L) : L) * hsnd - σ ((d : 𝓞 L) : L) * hnd'
  have h1 := congrArg (Core.finitePlaceAbs w) key
  rw [finitePlaceAbs_mul, finitePlaceAbs_mul, (finitePlaceAbs_coe_eq_one_iff w _).2 hsd, (finitePlaceAbs_coe_eq_one_iff w _).2 hd,
    mul_one, mul_one] at h1
  rw [h1]
  exact (finitePlaceAbs_coe_lt_one_iff w _).2 hnum

end Abs

theorem discr_dvd_transfer {E : Type} [Field E] [NumberField E] (lam : E) {L : Type} [Field L]
    [NumberField L] (ι : E →+* L) (p : ℤ) (h : p ∣ discr (RatAdjoinSimple lam)) :
    p ∣ discr (IntermediateField.adjoin ℚ {ι lam}) := by
  have heq : IntermediateField.map ι.toRatAlgHom (RatAdjoinSimple lam) = IntermediateField.adjoin ℚ {ι lam} := by
    rw [RatAdjoinSimple, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have e : RatAdjoinSimple lam ≃ₐ[ℚ] IntermediateField.adjoin ℚ {ι lam} :=
    ((RatAdjoinSimple lam).equivMap ι.toRatAlgHom).trans (IntermediateField.equivOfEq heq)
  rwa [← discr_eq_discr_of_algEquiv _ e]

end IsogenyEstimate.F.InertiaRamificationTransfer

namespace IsogenyEstimate.F

open NumberField IsDedekindDomain

theorem F2L_holds : F2L := by
  intro E _ _ lam L _ _ _ ι p hp hp2 hdvd
  have hd' := InertiaRamificationTransfer.discr_dvd_transfer lam ι (p : ℤ) hdvd
  by_cases h1 : ∃ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal ∧
      (Core.finitePlaceAbs v (ι lam) ≠ 1 ∨ Core.finitePlaceAbs v (1 - ι lam) ≠ 1)
  · exact Or.inl h1
  right
  simp only [not_exists, not_and, not_or, not_not] at h1
  obtain ⟨Q, hQm, hpQ, τ, hτ, hne⟩ := InertiaRamificationTransfer.exists_inertia_moving (ι lam) p hp hd'
  have hp0 : (p : 𝓞 L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hQ0 : Q ≠ ⊥ := fun h => hp0 (by rw [h, Ideal.mem_bot] at hpQ; exact hpQ)
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQm.isPrime, hQ0⟩
  have h2 : Core.finitePlaceAbs w (2 : L) = 1 := by
    have e2 : ((2 : 𝓞 L) : L) = (2 : L) := rfl
    rw [← e2, InertiaRamificationTransfer.finitePlaceAbs_coe_eq_one_iff]
    intro h2Q
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hpk : ((p : ℕ) : 𝓞 L) = 2 * (k : 𝓞 L) + 1 := by rw [hk]; push_cast; ring
    have h1Q : (1 : 𝓞 L) ∈ Q := by
      have := Q.sub_mem hpQ (Q.mul_mem_right (k : 𝓞 L) h2Q)
      rwa [hpk, add_sub_cancel_left] at this
    exact hQm.ne_top ((Ideal.eq_top_iff_one Q).2 h1Q)
  refine ⟨τ.toRingEquiv, hne, w, hpQ, ⟨h2, (h1 w hpQ).1, (h1 w hpQ).2, ?_⟩, fun a ha => ?_⟩
  · exact InertiaRamificationTransfer.inertia_abs w τ hτ (ι lam) (h1 w hpQ).1.le
  · exact InertiaRamificationTransfer.inertia_abs w τ hτ a ha

end IsogenyEstimate.F
