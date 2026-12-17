/- Reading edition
Bounds Gram quantities of combinations, showing superadditivity over finite sums, a lower
bound by a triple form for shears, a combined pair estimate, and a norm bound for patched
combinations.
-/

module

public import P.Auxiliary.R.ResiduePointCombinationGram

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.ElementaryShear
open MetricCone PrimeCoordinates Function

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ)
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω δ => E δ ω)
include hE

theorem gram_comb_add_sum_le {ι : Type} (S : Finset ι) (b : σ × Λ × Fin n → ℝ≥0) (P : ι → σ × Λ × Fin n → ℝ≥0) (h : W.M.F) :
    MetricCone.pairing2 h (𝒥.comb E b) + ∑ x ∈ S, MetricCone.pairing2 h (𝒥.comb E (P x)) ≤
      MetricCone.pairing2 h (𝒥.comb E (b + ∑ x ∈ S, P x)) := by
  induction S using Finset.cons_induction generalizing b with
  | empty => simp
  | cons i S hi ih =>
    have step := MetricCone.inner_box_left_of_compatible h (𝒥.comb E b) (𝒥.comb E (P i))
    rw [← 𝒥.weightedGeneratorSum_add E _ _ hE] at step
    have := ih (b + P i)
    rw [Finset.sum_cons, Finset.sum_cons, ← add_assoc b]
    linarith

theorem card_mul_triple_le_gram_combine (hNonzero : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, levelDifference α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * tripleForm η b w ≤ MetricCone.pairing2 (pointCombine T (fun v => 𝒥.comb (joinedRays E α γ v) w) s) (𝒥.comb (joinedRays E α γ s) b) := by
  have hle : ∀ l m, level2 (fun j => b (α, l, j)) m ≤ level2 (fun j => b (γ, l, j)) m := fun l m => by
    have e := hb l m
    rw [levelDifference, sub_eq_zero] at e
    exact NNReal.coe_le_coe.1 e.le
  have key : ∀ t, MetricCone.pairing2 (𝒥.comb (joinedRays E α γ t) w) (𝒥.comb (joinedRays E α γ s) b) = tripleForm η b w :=
    fun t => by
      rw [comb_shear_of_tail_le hE hNonzero 𝒥 s hle, ← comb_shear_of_tail_le hE hNonzero 𝒥 t hle,
        gram_comb_eq_triple_form 𝒥 (nondegenerate_shear hE hNonzero t), triple_form_comm]
  refine le_trans (le_of_eq ?_) (sum_gram_le_point_combine T _ s _)
  simp only [key, Finset.sum_const, nsmul_eq_mul]

theorem decomposed_pair_estimate (hNonzero : α ≠ γ) (hK : 𝒥.SatisfiesFiberIdentity) (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ upperWindow η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, levelDifference α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • squareInterp α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := pointCombine T (fun v => 𝒥.comb (joinedRays E α γ v) w) s
    T.card * tripleForm η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * dyadicScale η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.norm2 h * L) / p) ≤
      MetricCone.pairing2 h (𝒥.comb (joinedRays E α γ s) w) := by
  dsimp only
  obtain ⟨P, hP⟩ : ∃ P : Λ × Fin n → σ × Λ × Fin n → ℝ≥0,
      P = fun x => c x.2 • (lo η x.1).toNNReal • squareInterp α γ x.1 x.2 := ⟨_, rfl⟩
  have hw' : w = b + ∑ x, P x := by rw [hw, hP]
  have part : ∀ x : Λ × Fin n,
      (T.card : ℝ) * tripleForm η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * dyadicScale η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 +
        MetricCone.norm2 (pointCombine T (fun v => 𝒥.comb (joinedRays E α γ v) w) s) * L) / p ≤
      MetricCone.pairing2 (pointCombine T (fun v => 𝒥.comb (joinedRays E α γ v) w) s) (𝒥.comb (joinedRays E α γ s) (P x)) := by
    intro x
    obtain ⟨R, hR⟩ : ∃ R, R = b + ∑ y ∈ Finset.univ.erase x, P y := ⟨_, rfl⟩
    have split : c x.2 • (lo η x.1).toNNReal • squareInterp α γ x.1 x.2 + R = w := by
      rw [hw', hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hP]
      abel
    have hSumErase : ∀ l m, levelDifference α γ R l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [hR, hP, tail_diff_add, tail_diff_finset_sum, tail_diff_smul, tail_diff_pair_weight hNonzero, hb, zero_add]
    have pb := pair_step_lower_bound 𝒥 hE hNonzero hK hη hEtaLtQuarter x.1 x.2 (hl x.1 x.1.2) (hc x.2) (R := R)
      (fun l m => by rw [hSumErase]; exact Finset.sum_nonneg fun y _ => by positivity)
      (by
        rw [hSumErase]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        have hc0 : ¬ (x.1 = y.1 ∧ (x.2 : ℕ) = y.2) := fun e =>
          hyx (Prod.ext e.1.symm (Fin.ext e.2.symm))
        simp only [hc0, ↓reduceIte, mul_zero]) hT s
    dsimp only at pb
    rw [split] at pb
    have hPx : P x = c x.2 • (lo η x.1).toNNReal • squareInterp α γ x.1 x.2 := by rw [hP]
    rw [hPx, triple_form_smul_left, triple_form_smul_left]
    rw [triple_form_smul_left, triple_form_smul_left] at pb
    linarith
  have parts := gram_comb_add_sum_le 𝒥 (nondegenerate_shear hE hNonzero s) Finset.univ b P
    (pointCombine T (fun v => 𝒥.comb (joinedRays E α γ v) w) s)
  rw [← hw'] at parts
  have part2 := card_mul_triple_le_gram_combine 𝒥 hE hNonzero hb w T s
  have tot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => part x
  have hFormAdd : tripleForm η (b + ∑ x, P x) w = tripleForm η b w + ∑ x, tripleForm η (P x) w := by
    rw [triple_form_add_left, triple_form_finset_sum_left]
  rw [← hw'] at hFormAdd
  have cs : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * dyadicScale η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * dyadicScale η) := by
    rw [← Finset.sum_coe_sort Λ, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cs, Finset.sum_const,
    Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul] at tot
  rw [hFormAdd, mul_add]
  push_cast at tot ⊢
  linarith

theorem norm_comb_patch_le (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ upperWindow η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : MetricCone.norm2 (𝒥.comb E (patchState η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (norm_comb_le_total_weight 𝒥 hE (log_nonneg2 hη hEtaLtQuarter) (variance_le_one hη hEtaLtQuarter) _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hlo : ∀ l : Λ, ((lo η l).toNNReal : ℝ) ≤ L := fun l => by
    rw [coe_to_nnreal_lo hEtaLtQuarter (fun x hx => (hl x hx).1)]
    exact (lo_le_upper hη (hl l l.2).1).trans (hl l l.2).2
  calc ∑ q, (patchState η Λ a q : ℝ) ≤ ∑ q : σ × Λ × Fin n, (a (q.1, q.2.2) : ℝ) * L :=
        Finset.sum_le_sum fun q _ => by
          simp only [patchState, NNReal.coe_mul]
          exact mul_le_mul_of_nonneg_left (hlo q.2.1) (a _).2
    _ = (∑ q, (a q : ℝ)) * (Λ.card * L) := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

omit hE

theorem card_mul_bound_nonneg (hη : 0 < η) (hEtaLtQuarter : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ upperWindow η x ≤ L) :
    0 ≤ Λ.card * L := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _)
      ((lo_pos hEtaLtQuarter (hl x hx).1).le.trans ((lo_le_upper hη (hl x hx).1).trans (hl x hx).2))

theorem combined_error_le_geometric {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (hMulNonneg4 : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hL : 0 ≤ L := by
    by_contra hL
    nlinarith
  have h1 : H * L ≤ k * (n * (S * (m * L))) * L := mul_le_mul_of_nonneg_right hH hL
  rw [← mul_div_assoc]
  gcongr ?_ / _
  have key : 0 ≤ (2 * n * k * L ^ 2 : ℝ) * ((2 + 2 * n) * (m ^ 2 + m + 1) + n * S * (2 * m + 1)) :=
    mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hS) (by positivity)))
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hmn]

end AuxiliaryTheory.GrowthScaleModels.ElementaryShear
