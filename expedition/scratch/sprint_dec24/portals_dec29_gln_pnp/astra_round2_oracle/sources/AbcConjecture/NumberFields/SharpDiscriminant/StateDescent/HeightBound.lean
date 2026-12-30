module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open Polynomial NumberField Height Module

theorem norm_le_max_of_pow_add_sum_eq_zero {K : Type*} [NormedField K] {n : ℕ} (c : Fin n → K) {z : K}
    (h : z ^ n + ∑ k : Fin n, c k * z ^ (k : ℕ) = 0) : ‖z‖ ≤ max 1 (∑ k : Fin n, ‖c k‖) := by
  by_contra hlt
  push_neg at hlt
  have h1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hlt
  have hS : ∑ k : Fin n, ‖c k‖ < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hlt
  cases n with
  | zero => simp at h
  | succ m =>
    have heq : z ^ (m + 1) = -∑ k : Fin (m + 1), c k * z ^ (k : ℕ) := eq_neg_of_add_eq_zero_left h
    have hle : ‖z‖ ^ (m + 1) ≤ (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m := by
      calc ‖z‖ ^ (m + 1) = ‖∑ k : Fin (m + 1), c k * z ^ (k : ℕ)‖ := by rw [← norm_pow, heq, norm_neg]
        _ ≤ ∑ k : Fin (m + 1), ‖c k * z ^ (k : ℕ)‖ := norm_sum_le _ _
        _ = ∑ k : Fin (m + 1), ‖c k‖ * ‖z‖ ^ (k : ℕ) := by simp [norm_mul, norm_pow]
        _ ≤ ∑ k : Fin (m + 1), ‖c k‖ * ‖z‖ ^ m := by
            apply Finset.sum_le_sum
            intro k _
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp k.isLt))
              (norm_nonneg _)
        _ = (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m := by rw [Finset.sum_mul]
    have hpos : 0 < ‖z‖ ^ m := pow_pos (lt_trans zero_lt_one h1) _
    have hlt' : (∑ k : Fin (m + 1), ‖c k‖) * ‖z‖ ^ m < ‖z‖ ^ (m + 1) := by
      rw [pow_succ']
      exact mul_lt_mul_of_pos_right hS hpos
    linarith

theorem eval_eq_pow_add_sum_of_monic {R : Type*} [CommRing R] {p : R[X]} (hp : p.Monic) {n : ℕ}
    (hn : p.natDegree = n) (x : R) : p.eval x = x ^ n + ∑ k : Fin n, p.coeff k * x ^ (k : ℕ) := by
  subst hn
  conv_lhs => rw [hp.as_sum]
  simp [eval_finset_sum, Finset.sum_range]

theorem natAbs_constantCoeff_le_l1Norm {σ : Type} (P : MvPolynomial σ ℤ) :
    (MvPolynomial.constantCoeff P).natAbs ≤ l1Norm P := by
  rw [MvPolynomial.constantCoeff_eq]
  unfold l1Norm
  by_cases h : P.coeff 0 = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h)

theorem algebraMap_comp_constantCoeff_fin_zero (f : Fin 0 → ℚ) :
    (algebraMap ℤ ℚ).comp MvPolynomial.constantCoeff = (MvPolynomial.aeval f).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => i.elim0)
  simp

theorem abs_intCast_le_of_natAbs_le {z : ℤ} {N : ℕ} (h : z.natAbs ≤ N) : |(z : ℝ)| ≤ N := by
  have h' : |z| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  exact_mod_cast h'

theorem aeval_charpoly_lmul {F : Type} [Field F] [NumberField F] (x : F) :
    aeval x (Algebra.lmul ℚ F x).charpoly = 0 := by
  have h := LinearMap.aeval_self_charpoly (Algebra.lmul ℚ F x)
  rw [aeval_algHom_apply] at h
  have h1 := LinearMap.congr_fun h 1
  simpa using h1

theorem logHeight₁_le_of_isIntegral {F : Type} [Field F] [NumberField F] {y : F} (hy : IsIntegral ℤ y)
    {R : ℝ} (hR : 1 ≤ R) (h : ∀ v : InfinitePlace F, v y ≤ R) :
    logHeight₁ y ≤ finrank ℚ F * Real.log R := by
  have h2 : ∀ w : FinitePlace F, max (w y) 1 = 1 := fun w => by
    refine max_eq_right ?_
    rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one F w.maximalIdeal ⟨y, hy⟩
  have hm : mulHeight₁ y ≤ R ^ finrank ℚ F := by
    rw [NumberField.mulHeight₁_eq]
    simp only [h2, finprod_one, mul_one]
    calc ∏ v : InfinitePlace F, max (v y) 1 ^ v.mult ≤ ∏ v : InfinitePlace F, R ^ v.mult := by
          gcongr with v _
          exact max_le (h v) hR
      _ = R ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  calc logHeight₁ y = Real.log (mulHeight₁ y) := rfl
    _ ≤ Real.log (R ^ finrank ℚ F) := Real.log_le_log (zero_lt_one.trans_le (one_le_mulHeight₁ y)) hm
    _ = finrank ℚ F * Real.log R := Real.log_pow _ _

def stateZeroBound (b : ℕ) : ℕ := b * (b + 6) + 1

theorem ht_lt_of_state_zero (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
    (hd : finrank ℚ F = d) (hX : 2 ≤ X) (hb : d ≤ b) (S : State X b 0 d (charCoeff d x₀)) :
    AbcVojtaHyperbolicity.ht x₀ < (stateZeroBound b : ℝ) * Real.log X := by
  classical
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  set E : ℝ := (X : ℝ) ^ b with hEdef
  have hE1 : 1 ≤ E := one_le_pow₀ hX1
  have hE0 : 0 ≤ E := zero_le_one.trans hE1
  have hXE : ∀ {z : ℤ}, z.natAbs ≤ X ^ b → |(z : ℝ)| ≤ E := fun h => by
    rw [hEdef]; exact_mod_cast abs_intCast_le_of_natAbs_le h
  have hbE : (b : ℝ) ≤ E := by
    rw [hEdef]; exact_mod_cast (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b))
  have hdE : (d : ℝ) ≤ E := (Nat.cast_le.mpr hb).trans hbE
  have hm : ∀ i : Fin d, ∃ m : ℤ,
      (S.scale : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * charCoeff d x₀ l = m ∧ |(m : ℝ)| ≤ E * E := by
    intro i
    obtain ⟨hmon, ⟨hdeg, hsmall⟩, hroot⟩ := S.eqn_spec i
    rw [← algebraMap_comp_constantCoeff_fin_zero, ← eval₂_map, ← aeval_def] at hroot
    have hpmon : ((S.eqn i).map MvPolynomial.constantCoeff).Monic := hmon.map _
    obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic hpmon hroot
    refine ⟨m, by rw [← hm]; simp, ?_⟩
    have hroot' := hroot
    rw [← hm, aeval_def, ← eval_map,
      eval_eq_pow_add_sum_of_monic (hpmon.map (algebraMap ℤ ℚ)) rfl] at hroot'
    set n := (((S.eqn i).map MvPolynomial.constantCoeff).map (algebraMap ℤ ℚ)).natDegree with hn
    have hnb : n ≤ b := by
      rw [hn, hpmon.natDegree_map, hmon.natDegree_map]; exact hdeg
    have hR : (m : ℝ) ^ n + ∑ k : Fin n,
        ((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ) * (m : ℝ) ^ (k : ℕ) = 0 := by
      have h := congrArg (fun r : ℚ => (r : ℝ)) hroot'
      simpa [coeff_map] using h
    have hc := norm_le_max_of_pow_add_sum_eq_zero _ hR
    simp only [Real.norm_eq_abs] at hc
    have hsum : ∑ k : Fin n, |((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ)| ≤ E * E := by
      calc ∑ k : Fin n, |((MvPolynomial.constantCoeff ((S.eqn i).coeff k) : ℤ) : ℝ)|
          ≤ ∑ _k : Fin n, E :=
            Finset.sum_le_sum fun k _ => hXE ((natAbs_constantCoeff_le_l1Norm _).trans (hsmall k).2)
        _ = n * E := by simp
        _ ≤ E * E := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hnb).trans hbE) hE0
    exact hc.trans (max_le (one_le_mul_of_one_le_of_one_le hE1 hE1) hsum)
  choose m hmq hmb using hm
  have hRL := S.inv.2.1
  set c : Fin d → ℤ := fun l => ∑ i, S.right l (.inr i) * m i with hcdef
  have hc : ∀ l, (S.scale : ℚ) * charCoeff d x₀ l = (c l : ℚ) := by
    intro l
    have e : ∀ l', ((S.right * S.left) l l' : ℚ) = if l = l' then 1 else 0 := by
      intro l'; rw [hRL, Matrix.one_apply]; split_ifs <;> simp
    have h1 : charCoeff d x₀ l =
        ∑ j, (S.right l j : ℚ) * ∑ l', (S.left j l' : ℚ) * charCoeff d x₀ l' := by
      calc charCoeff d x₀ l = ∑ l', (if l = l' then (1 : ℚ) else 0) * charCoeff d x₀ l' := by simp
        _ = ∑ l', ((S.right * S.left) l l' : ℚ) * charCoeff d x₀ l' := by simp only [e]
        _ = _ := by
          simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum,
            mul_assoc]
          exact Finset.sum_comm
    rw [h1, Finset.mul_sum, Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, hcdef, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hmq i]
    ring
  have hcb : ∀ l, |(c l : ℝ)| ≤ E * (E * (E * E)) := by
    intro l
    calc |(c l : ℝ)| = |∑ i, (S.right l (.inr i) : ℝ) * (m i : ℝ)| := by simp [hcdef]
      _ ≤ ∑ i, |(S.right l (.inr i) : ℝ) * (m i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, E * (E * E) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hXE (S.inv.2.2.2 l (.inr i))) (hmb i) (abs_nonneg _) hE0
      _ = d * (E * (E * E)) := by simp
      _ ≤ E * (E * (E * E)) := mul_le_mul_of_nonneg_right hdE (by positivity)
  have hχmon : (Algebra.lmul ℚ F x₀).charpoly.Monic := LinearMap.charpoly_monic _
  have hχx : x₀ ^ d + ∑ k : Fin d, algebraMap ℚ F (charCoeff d x₀ k) * x₀ ^ (k : ℕ) = 0 := by
    have h0 := aeval_charpoly_lmul x₀
    rw [aeval_def, ← eval_map, eval_eq_pow_add_sum_of_monic (hχmon.map (algebraMap ℚ F))
      (by rw [hχmon.natDegree_map, LinearMap.charpoly_natDegree, hd])] at h0
    simpa [coeff_map, charCoeff] using h0
  have hg0 : (S.scale : F) ≠ 0 := Int.cast_ne_zero.mpr S.scale_spec.1
  set c' : Fin d → ℤ := fun i => S.scale ^ (d - 1 - (i : ℕ)) * c i with hc'def
  have hcF : ∀ l, (c l : F) = (S.scale : F) * algebraMap ℚ F (charCoeff d x₀ l) := by
    intro l
    rw [← map_intCast (algebraMap ℚ F), ← hc l, map_mul, map_intCast]
  have hz : ((S.scale : F) * x₀) ^ d + ∑ i : Fin d, (c' i : F) * ((S.scale : F) * x₀) ^ (i : ℕ) = 0 := by
    have key : ∀ i : Fin d, (c' i : F) * ((S.scale : F) * x₀) ^ (i : ℕ) =
        (S.scale : F) ^ d * (algebraMap ℚ F (charCoeff d x₀ i) * x₀ ^ (i : ℕ)) := by
      intro i
      have hi : d - 1 - (i : ℕ) + 1 + (i : ℕ) = d := by have := i.isLt; omega
      calc (c' i : F) * ((S.scale : F) * x₀) ^ (i : ℕ)
          = (S.scale : F) ^ (d - 1 - (i : ℕ) + 1 + (i : ℕ)) *
              (algebraMap ℚ F (charCoeff d x₀ i) * x₀ ^ (i : ℕ)) := by
            simp only [hc'def, Int.cast_mul, Int.cast_pow, hcF]
            ring
        _ = _ := by rw [hi]
    rw [Finset.sum_congr rfl (fun i _ => key i), ← Finset.mul_sum, mul_pow, ← mul_add, hχx, mul_zero]
  have hzint : IsIntegral ℤ ((S.scale : F) * x₀) := by
    refine ⟨Polynomial.X ^ d + ∑ i : Fin d, C (c' i) * Polynomial.X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    simp only [eval₂_add, eval₂_X_pow, eval₂_finset_sum, eval₂_mul, eval₂_C]
    simpa using hz
  set B : ℝ := E * (E ^ b * (E * (E * (E * E)))) with hBdef
  have hB1 : 1 ≤ B := by
    rw [hBdef]
    exact one_le_mul_of_one_le_of_one_le hE1 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1)
      (one_le_mul_of_one_le_of_one_le hE1 (one_le_mul_of_one_le_of_one_le hE1
        (one_le_mul_of_one_le_of_one_le hE1 hE1))))
  have hc'b : ∀ i, ‖((c' i : ℤ) : ℂ)‖ ≤ E ^ b * (E * (E * (E * E))) := by
    intro i
    rw [Complex.norm_intCast]
    simp only [hc'def, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
    refine mul_le_mul ?_ (hcb i) (abs_nonneg _) (pow_nonneg hE0 _)
    calc |(S.scale : ℝ)| ^ (d - 1 - (i : ℕ)) ≤ E ^ (d - 1 - (i : ℕ)) :=
          pow_le_pow_left₀ (abs_nonneg _) (hXE S.scale_spec.2) _
      _ ≤ E ^ b := pow_le_pow_right₀ hE1 (by omega)
  have hzv : ∀ v : InfinitePlace F, v ((S.scale : F) * x₀) ≤ B := by
    intro v
    rw [← v.norm_embedding_eq]
    have hroot : (v.embedding ((S.scale : F) * x₀)) ^ d +
        ∑ i : Fin d, ((c' i : ℤ) : ℂ) * (v.embedding ((S.scale : F) * x₀)) ^ (i : ℕ) = 0 := by
      have h := congrArg v.embedding hz
      simpa using h
    refine (norm_le_max_of_pow_add_sum_eq_zero _ hroot).trans (max_le hB1 ?_)
    calc ∑ i : Fin d, ‖((c' i : ℤ) : ℂ)‖ ≤ ∑ _i : Fin d, E ^ b * (E * (E * (E * E))) :=
          Finset.sum_le_sum fun i _ => hc'b i
      _ = d * (E ^ b * (E * (E * (E * E)))) := by simp
      _ ≤ B := by rw [hBdef]; exact mul_le_mul_of_nonneg_right hdE (by positivity)
  have hgv : ∀ v : InfinitePlace F, v (S.scale : F) ≤ E := by
    intro v
    rw [← v.norm_embedding_eq, map_intCast, Complex.norm_intCast]
    exact hXE S.scale_spec.2
  have hgint : IsIntegral ℤ (S.scale : F) := by
    simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F S.scale))
  have hhz := logHeight₁_le_of_isIntegral hzint hB1 hzv
  have hhg := logHeight₁_le_of_isIntegral hgint hE1 hgv
  rw [hd] at hhz hhg
  have hx : x₀ = ((S.scale : F) * x₀) * (S.scale : F)⁻¹ := by field_simp
  have hhx : logHeight₁ x₀ ≤ d * (Real.log B + Real.log E) := by
    calc logHeight₁ x₀ = logHeight₁ (((S.scale : F) * x₀) * (S.scale : F)⁻¹) := by rw [← hx]
      _ ≤ logHeight₁ ((S.scale : F) * x₀) + logHeight₁ (S.scale : F)⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ ((S.scale : F) * x₀) + logHeight₁ (S.scale : F) := by rw [logHeight₁_inv]
      _ ≤ d * Real.log B + d * Real.log E := add_le_add hhz hhg
      _ = d * (Real.log B + Real.log E) := by ring
  have hdpos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hlogX : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlogE : Real.log E = b * Real.log X := by rw [hEdef, Real.log_pow]
  have hlogB : Real.log B = (b + 5) * Real.log E := by
    have hBE : B = E ^ (b + 5) := by rw [hBdef]; ring
    rw [hBE, Real.log_pow]; push_cast; ring
  have hht : AbcVojtaHyperbolicity.ht x₀ ≤ Real.log B + Real.log E := by
    unfold AbcVojtaHyperbolicity.ht
    rw [hd, div_le_iff₀ hdpos]
    linarith
  have hfin : Real.log B + Real.log E = (b * (b + 6) : ℝ) * Real.log X := by
    rw [hlogB, hlogE]; ring
  unfold stateZeroBound
  push_cast
  linarith

theorem stateZero_holdsAbove : HoldsAbove StateZero := by
  refine ⟨stateZeroBound, fun G _ hG X b d F _ _ x₀ hd hX hb S => ?_⟩
  refine (ht_lt_of_state_zero X b d F x₀ hd hX hb S).trans_le ?_
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) hlog

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas
