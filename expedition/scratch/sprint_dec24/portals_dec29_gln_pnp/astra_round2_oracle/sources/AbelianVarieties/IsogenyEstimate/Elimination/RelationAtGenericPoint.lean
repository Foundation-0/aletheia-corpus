import Mathlib
import AbelianVarieties.IsogenyEstimate.Elimination.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms
import AbelianVarieties.IsogenyEstimate.Elimination.RamificationBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E

namespace RamificationBound

open MvPolynomial IsogenyEstimate.G

section Kap

variable {Kf : Type} [Field Kf] [CharZero Kf]

theorem kap_charZero (z : ℕ) (η : Fin 10 → Kf) : CharZero (initialCoordinateField z η) := inferInstance

noncomputable def toKap (z : ℕ) (η : Fin 10 → Kf) (w : Fin 10) :
    Fin 10 → Polynomial (initialCoordinateField z η) := fun i =>
  if i = w then Polynomial.X else
    if h : i.val + 1 < z then
      Polynomial.C ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem toKap_natDegree (z : ℕ) (η : Fin 10 → Kf) (w : Fin 10) (i : Fin 10) :
    (toKap z η w i).natDegree ≤ 1 := by
  unfold toKap
  split_ifs <;> simp

theorem aeval_toKap (z : ℕ) (η : Fin 10 → Kf) (w : Fin 10) (hw : w.val + 1 = z)
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ sVars z) :
    Polynomial.aeval (η w) (aeval (toKap z η w) b) = aeval η b := by
  have := hom_congr_vars (f₁ := (Polynomial.aeval (η w)).toRingHom.comp
      (aeval (toKap z η w)).toRingHom) (f₂ := (aeval η).toRingHom) (p₁ := b) (p₂ := b)
    (RingHom.ext_int _ _) ?_ rfl
  · simpa using this
  · intro i hi _
    have hi' : i.val < z := by
      have := hb hi
      simpa [sVars] using this
    simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
      aeval_X]
    unfold toKap
    by_cases hiw : i = w
    · subst hiw; simp
    · rw [if_neg hiw, dif_pos (by
        have : i.val ≠ w.val := fun h => hiw (Fin.ext h)
        omega)]
      simp

theorem natDegree_aeval_toKap (z : ℕ) (η : Fin 10 → Kf) (w : Fin 10)
    (b : MvPolynomial (Fin 10) ℤ) :
    (aeval (toKap z η w) b).natDegree ≤ b.totalDegree := by
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  rw [show (algebraMap ℤ (Polynomial (initialCoordinateField z η))) (b.coeff d) =
      Polynomial.C (algebraMap ℤ (initialCoordinateField z η) (b.coeff d)) from rfl, Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le) ?_
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left (d i) (toKap_natDegree z η w i)) ?_
  simp only [mul_one]
  exact le_totalDegree hd

theorem aeval_ne_zero_of_indep (z : ℕ) (η : Fin 10 → Kf)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1))
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ sVars z) (hb0 : b ≠ 0) : aeval η b ≠ 0 := by
  obtain ⟨b', rfl⟩ := exists_rename_eq_of_vars_subset_range b
    (Subtype.val : {i : Fin 10 // i.val < z} → Fin 10) Subtype.val_injective (by
      intro i hi
      have := hb hi
      simp only [sVars, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨i, this⟩, rfl⟩)
  rw [aeval_rename, ← aeval_map_algebraMap ℚ]
  intro h0
  have h1 : MvPolynomial.map (algebraMap ℤ ℚ) b' = 0 := by
    apply hind
    rw [map_zero]
    exact h0
  have h2 : b' = 0 := by
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [h1, map_zero]
  exact hb0 (by rw [h2, map_zero])

theorem kap_transc (z : ℕ) (η : Fin 10 → Kf) (w : Fin 10) (hw : w.val + 1 = z)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1)) :
    Transcendental (initialCoordinateField z η) (η w) := by
  have h := hind.transcendental_adjoin (s := {i | i.1.val + 1 < z}) (i := ⟨w, by omega⟩)
    (by simp [hw])
  have himg : ((fun i : {i : Fin 10 // i.val < z} => η i.1) '' {i | i.1.val + 1 < z}) =
      η '' {i : Fin 10 | i.val + 1 < z} := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.1, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by simp at hi; omega⟩, hi, rfl⟩
  rw [himg] at h
  exact (IntermediateField.transcendental_adjoin_iff).mpr h

theorem kap_adjoin_eq (z : ℕ) (η : Fin 10 → Kf) (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (initialCoordinateField z η) {η w}).restrictScalars ℚ = sField z η := by
  unfold initialCoordinateField
  refine (IntermediateField.adjoin_adjoin_left (F := ℚ) (S := η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  unfold sField
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, sSet]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i.val + 1 < z
    · exact Or.inl ⟨i, h, rfl⟩
    · right
      have : i = w := Fin.ext (by omega)
      rw [this]

theorem kap_finrank (z : ℕ) (η : Fin 10 → Kf) (w : Fin 10) (hw : w.val + 1 = z) :
    Module.finrank (IntermediateField.adjoin (initialCoordinateField z η) {η w}) Kf =
      Module.finrank (sField z η) Kf := by
  rw [← kap_adjoin_eq z η w hw]
  rfl

end Kap

end RamificationBound


open MvPolynomial IsogenyEstimate.G RamificationBound in
theorem E5b_of_E5a (h5 : E5a) : E5b := by
  classical
  intro F _ _ Kf _ _ z δ γ β ξ m η v hz hδ hγ hβ htri hgen hdv hnv hv0
  obtain ⟨b, ⟨i1, hi1⟩, hb, A, -, hrel⟩ := h5 z δ γ β m 1 v hz hδ hγ hβ htri (by simp) hdv
    (le_trans PolynomialNormAndLatticeGenerators.mvNorm_one_le (Nat.one_le_two_pow)) hnv
  have hex : ∃ n, ∃ h : n < kRel δ + 1, b ⟨n, h⟩ ≠ 0 := ⟨i1, i1.2, hi1⟩
  obtain ⟨hyp421, hbi0⟩ := Nat.find_spec hex
  have hlow : ∀ n (h : n < kRel δ + 1), n < Nat.find hex → b ⟨n, h⟩ = 0 := fun n h hn => by
    by_contra hc
    exact Nat.find_min hex hn ⟨h, hc⟩
  let bN : ℕ → MvPolynomial (Fin 10) ℤ := fun n => if h : n < kRel δ + 1 then b ⟨n, h⟩ else 0
  let x := aeval η v
  let c : ℕ → Kf := fun n => aeval η (bN n)
  refine ⟨fun i => bN (i.val + Nat.find hex), ?_, ?_, ?_⟩
  · simp only [bN, Fin.val_zero, zero_add, dif_pos hyp421]
    exact hbi0
  · intro i
    by_cases h : i.val + Nat.find hex < kRel δ + 1
    · simp only [bN, dif_pos h]; exact hb _
    · simp only [bN, dif_neg h]
      refine ⟨by simp, by simp, fun mon => by simp⟩
  · have hS : ∑ n ∈ Finset.range (kRel δ + 1), c n * x ^ n = 0 := by
      have h1 := congrArg (aeval η) hrel
      rw [map_sum, map_sum] at h1
      simp only [map_mul, map_pow, one_pow, mul_one] at h1
      have hR : ∑ j ∈ upSet z, aeval η (A j) * aeval η (m j) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          rw [hgen.2.2.2.1 j (Finset.mem_filter.mp hj).2, mul_zero])
      rw [hR] at h1
      rw [← h1, ← Fin.sum_univ_eq_sum_range (fun n => c n * x ^ n)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c, bN, x, dif_pos i.2, Fin.eta]
    have hlow' : ∑ n ∈ Finset.range (Nat.find hex), c n * x ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have hn' := Finset.mem_range.mp hn
        simp only [c, bN, dif_pos (show n < kRel δ + 1 by omega), hlow n (by omega) hn', map_zero,
          zero_mul]
    have hhigh : ∑ n ∈ Finset.range (Nat.find hex),
        c (kRel δ + 1 + n) * x ^ (kRel δ + 1 + n) = 0 :=
      Finset.sum_eq_zero fun n _ => by
        simp only [c, bN, dif_neg (show ¬ (kRel δ + 1 + n < kRel δ + 1) by omega), map_zero,
          zero_mul]
    have s1 := Finset.sum_range_add (fun n => c n * x ^ n) (Nat.find hex) (kRel δ + 1)
    have s2 := Finset.sum_range_add (fun n => c n * x ^ n) (kRel δ + 1) (Nat.find hex)
    rw [add_comm (Nat.find hex) (kRel δ + 1)] at s1
    have hT : ∑ n ∈ Finset.range (kRel δ + 1),
        c (Nat.find hex + n) * x ^ (Nat.find hex + n) = 0 := by
      linear_combination s2 - s1 - hlow' + hS + hhigh
    have e3 : x ^ Nat.find hex *
        ∑ n ∈ Finset.range (kRel δ + 1), c (n + Nat.find hex) * x ^ n = 0 := by
      rw [Finset.mul_sum, ← hT]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [add_comm (Nat.find hex) n, pow_add]
      ring
    have e4 := (mul_eq_zero.mp e3).resolve_left (pow_ne_zero _ hv0)
    rw [← e4, ← Fin.sum_univ_eq_sum_range (fun n => c (n + Nat.find hex) * x ^ n)]

open MvPolynomial IsogenyEstimate.G RamificationBound in
theorem E5c_of_E5b (h5 : E5b) : E5c := by
  classical
  intro F _ _ Kf _ _ z δ γ ξ m η v w hw hδ hγ htri hgen hdv hv0 nu π hpv
  have hz : z ≤ 10 := by have := w.2; omega
  obtain ⟨b, hb0, hb, hsum⟩ := h5 F Kf z δ γ (mvNorm v + 1) ξ m η v hz hδ hγ (by omega) htri hgen
    hdv (le_of_lt (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))) hv0
  set x := aeval η v with hx
  by_cases hneg : nu x ≤ 0
  · exact le_trans hneg (by exact_mod_cast (Nat.zero_le _))
  have hpos : 0 ≤ nu x := le_of_lt (not_le.mp hneg)
  have : CharZero (initialCoordinateField z η) := kap_charZero z η
  have htr := kap_transc z η w hw hgen.2.1
  have hfr := kap_finrank z η w hw
  have : FiniteDimensional (IntermediateField.adjoin (initialCoordinateField z η) {η w}) Kf := by
    have := hgen.2.2.2.2.1
    exact Module.finite_of_finrank_pos (by rw [hfr]; exact Module.finrank_pos)
  have hrep : ∀ i, Polynomial.aeval (η w) (aeval (toKap z η w) (b i)) = aeval η (b i) :=
    fun i => aeval_toKap z η w hw (b i) (hb i).1
  have hA : nu x ≤ nu (aeval η (b 0)) := by
    rw [Fin.sum_univ_succ] at hsum
    have h0 : aeval η (b 0) = -∑ i : Fin (kRel δ), aeval η (b i.succ) * x ^ (i.succ : ℕ) := by
      rw [eq_neg_iff_add_eq_zero, ← hsum]
      simp
    rw [h0, nu.map_neg]
    refine nu.map_le_sum fun i _ => ?_
    rw [nu.map_mul, nu.map_pow, ← hrep]
    refine le_trans ?_ (le_add_of_nonneg_left (val_aeval_nonneg hpv _))
    rw [Fin.val_succ, succ_nsmul]
    exact le_add_of_nonneg_left (nsmul_nonneg hpos _)
  have hne : aeval η (b 0) ≠ 0 := aeval_ne_zero_of_indep z η hgen.2.1 (b 0) (hb 0).1 hb0
  have hf0 : aeval (toKap z η w) (b 0) ≠ 0 := by
    intro h; apply hne; rw [← hrep, h, map_zero]
  have hB := val_le_deg_mul htr hpv _ hf0
  rw [hrep] at hB
  refine le_trans hA (le_trans hB ?_)
  rw [WithTop.coe_le_coe, Nat.cast_le, hfr]
  have hd : (aeval (toKap z η w) (b 0)).natDegree ≤ δ ^ 14 * γ :=
    le_trans (natDegree_aeval_toKap z η w _) (hb 0).2.1
  have hr : Module.finrank (sField z η) Kf ≤ δ ^ 10 := hgen.2.2.2.2.2.1
  calc (aeval (toKap z η w) (b 0)).natDegree * Module.finrank (sField z η) Kf
      ≤ δ ^ 14 * γ * δ ^ 10 := Nat.mul_le_mul hd hr
    _ = δ ^ 24 * γ := by ring

end IsogenyEstimate.E
