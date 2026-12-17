/- Reading edition
Uses nonvanishing of algebraically independent evaluations and growth budget comparisons
to prove a specialization step for families of independent divisorial forms.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
public import P.Vojta.I.IntegerPolynomialBoundProperties
public import P.Vojta.L.LogHeightSubadditivity

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7
open ArithmeticCore.V.Vojta.PolynomialBoundProperties
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds (alg_of_size_mono2 val_eq_phi_of_mem23 val_mul_of_mem aeval_mem_and_val_eq5)

namespace IndependentSpecializationStep

theorem eval_two_option_equiv_left_eq_aeval3 {σ F : Type} [Field F] (w : σ → F) (y : F) (P : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y = aeval (fun o => o.elim y w) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem aeval_ne_zero_of_algebraic_independent6 {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hc
  have h₀ : MvPolynomial.map (algebraMap ℤ ℚ) c = 0 := hy (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h₀.trans (map_zero _).symm)

theorem mul_fourth_iterate_mul_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') {g M n : ℕ} (hn : n ≤ a) (hM : M + 1 ≤ a) :
    (M + 1) * G^[4] g * (n + 1) ≤ G' g := by
  have hG := hS.1
  have a1 : 4 * ((M + 1) * G^[4] g + (M + 1) + G^[4] g + 1) ≤ G^[5] g :=
    hG.arithmetic_bounds_le_next_iterate (by omega) (Nat.le_add_left _ _)
  have hMulLe : (M + 1) * G^[4] g ≤ G^[5] g := by omega
  have h5 : n + 1 ≤ a + G^[5] g := by have := hG.add_le_iterate 5 g; omega
  have a2 : 4 * ((M + 1) * G^[4] g * (n + 1) + (M + 1) * G^[4] g + (n + 1) + 1) ≤ G^[6] g :=
    hG.arithmetic_bounds_le_next_iterate (hMulLe.trans (Nat.le_add_left _ _)) h5
  have a2' : (M + 1) * G^[4] g * (n + 1) ≤ G^[6] g := by omega
  exact a2'.trans (hS.le (by norm_num) le_rfl)

end IndependentSpecializationStep

open IndependentSpecializationStep in
theorem independent_specialization_step : EffectiveTranscendence.IndependentSpecializationStep := by
  intro a G G' hS g P T f hT hP hf hind F _ _ z hz
  classical
  have hG := hS.1
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with hrDef2
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := hG.independence3 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi => hS.le hi le_rfl
  have hgi : ∀ i, g ≤ G^[i] g := fun i => hG.le_growth_iterate i g
  have hgLe : g ≤ G g := by simpa using hgi 1
  have hmem : ∀ i, i ≤ 99 → ∀ x, AlgOfSize2 (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz _ (alg_of_size_mono2 (hle i hi) hx)
  have hInvSize : AlgOfSize2 (G g) (P.x ∘ T) (f 0)⁻¹ := (am g (f 0) (f 0) (hf 0) (hf 0)).2.2.2.1
  have hr : ∀ l, AlgOfSize2 (G^[2] g) (P.x ∘ T) (r l) := fun l => by
    have := (am (G g) (f l.succ) (f 0)⁻¹ (alg_of_size_mono2 hgLe (hf l.succ)) hInvSize).2.1
    simpa [hrDef2, div_eq_mul_inv] using this
  have hbasis : IsTranscendenceBasis ℚ r :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hT.1.cardinalMk_eq_trdeg.symm.le
  have halg : ∀ x : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range r)) x := fun x => by
    haveI := hbasis.isAlgebraic
    exact Algebra.IsAlgebraic.isAlgebraic x
  have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.1
    exact (by omega : P.n ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have hValZero : z.val 0 = 0 := by rw [val_eq_phi_of_mem23 z z.A.zero_mem]; exact map_zero z.φ
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  set w : Fin P.n → F := z.val ∘ r with hwDef
  have hHeightBound : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    intro b
    have hxb : AlgOfSize2 (G^[3] g) r (P.x b) :=
      law.base (G^[2] g) (Fin P.n) r (P.x b) hind hr (alg_of_size_mono2 (hgi 2) (hP.2.2.1 b)) (halg _)
    obtain ⟨H, hHNonneg, hHEval, hHSpec⟩ := hxb
    set R := optionEquivLeft ℤ (Fin P.n) H with hRDef
    have hRb : UnivariateCoefficientBound (G^[3] g) R := univariate_bound_option_equiv_left hHEval
    have hRNe : R ≠ 0 := fun h => hHNonneg ((optionEquivLeft ℤ (Fin P.n)).injective (h.trans (map_zero _).symm))
    obtain ⟨k, hk⟩ : ∃ k, R.coeff k ≠ 0 := by
      by_contra imported_bound_spec
      push_neg at imported_bound_spec
      exact hRNe (Polynomial.ext fun k => by simp [imported_bound_spec k])
    have hq : QuotOfSize2 (G^[3] g) r (aeval r (R.coeff k)) := by
      have hHeightBound63 : Bounded2 (G^[3] g) (1 : MvPolynomial (Fin P.n) ℤ) := by
        have := bounded_c_of_nat_abs_le (σ := Fin P.n) (g := G^[3] g) (m := 1) (by simpa using Nat.one_le_two_pow)
        simpa using this
      exact ⟨R.coeff k, 1, hRb.2 k, hHeightBound63, by simp, by simp⟩
    have hCoeffSize : AlgOfSize2 (G^[4] g) (P.x ∘ T) (aeval r (R.coeff k)) :=
      law.quot (G^[3] g) (Fin P.n) r _ hcard (fun l => alg_of_size_mono2 (hG.iterate_mono_in_count (by norm_num) le_rfl)
        (hr l)) hq
    have hc0 := aeval_ne_zero_of_algebraic_independent6 hind hk
    have hcz := hG.val_inv_of_alg_of_size_ne_zero hT.1.1 (hle 5 (by norm_num)) hz hCoeffSize hc0
    have hrMem : ∀ l, r l ∈ z.A := fun l => hmem 2 (by norm_num) _ (hr l)
    obtain ⟨-, hCoeffEval⟩ := aeval_mem_and_val_eq5 z r hrMem (R.coeff k)
    have hCoeffNe : ∃ k, aeval w (R.coeff k) ≠ 0 := by
      refine ⟨k, ?_⟩
      intro h0
      have : z.val (aeval r (R.coeff k)) = 0 := by rw [hCoeffEval]; exact h0
      rw [this, zero_mul] at hcz
      exact zero_ne_one hcz
    have hElimMem3 : ∀ o : Option (Fin P.n), o.elim (P.x b) r ∈ z.A := by
      rintro (_ | l)
      · exact hmem 0 (by norm_num) _ (hP.2.2.1 b)
      · exact hrMem l
    have hValComp : (fun o : Option (Fin P.n) => z.val (o.elim (P.x b) r)) = fun o => o.elim (z.val (P.x b)) w := by
      funext o
      cases o <;> rfl
    have hEvalZero : R.eval₂ (aeval w).toRingHom (z.val (P.x b)) = 0 := by
      rw [eval_two_option_equiv_left_eq_aeval3, ← hValComp]
      obtain ⟨-, hEvalH⟩ := aeval_mem_and_val_eq5 z (fun o : Option (Fin P.n) => o.elim (P.x b) r) hElimMem3 H
      rw [← hEvalH, hHSpec, hValZero]
    have h := hG.root (G^[3] g) F (Fin P.n) w (z.val (P.x b)) R hRb hCoeffNe hEvalZero
    have hGNonneg11 : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
    simp only [StatementData.ht, ← Finset.sum_div] at h
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ (z.val (P.x b)) ≤ G (G^[3] g) * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
        rw [show G (G^[3] g) = G^[4] g from rfl]
        field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (z.val ∘ f) := fun l => by
    by_cases h0 : f 0 = 0
    · have : w l = 0 := by simp [hwDef, hrDef2, h0, hValZero]
      rw [this, logHeight₁_zero]
      exact logHeight_nonneg _
    · have hFirst := hG.val_inv_of_alg_of_size_ne_zero hT.1.1 (hle 1 (by norm_num)) hz (hf 0) h0
      have hfA : ∀ i, f i ∈ z.A := fun i => hmem 0 (by norm_num) _ (hf i)
      have hInvMem : (f 0)⁻¹ ∈ z.A := hmem 1 (by norm_num) _ hInvSize
      have hq : w l = z.val (f l.succ) / z.val (f 0) := by
        simp only [hwDef, hrDef2, Function.comp_apply, div_eq_mul_inv]
        rw [val_mul_of_mem z (hfA l.succ) hInvMem, eq_inv_of_mul_eq_one_right hFirst]
      rw [hq, logHeight₁_div_eq_logHeight]
      have he : ![z.val (f l.succ), z.val (f 0)] = (z.val ∘ f) ∘ ![l.succ, 0] := by
        funext k
        fin_cases k <;> rfl
      rw [he]
      exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ P.n * logHeight (z.val ∘ f) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin P.n, logHeight (z.val ∘ f) := Finset.sum_le_sum fun l _ => hw l
      _ = P.n * logHeight (z.val ∘ f) := by simp
  set logHeightF := logHeight (z.val ∘ f)
  set d : ℝ := (finrank ℚ F : ℝ)
  have hHeightNonneg : 0 ≤ logHeightF := logHeight_nonneg _
  have hGNonneg11 : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
  have hHeightBound63 : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (d + P.n * logHeightF) := fun b =>
    (hHeightBound b).trans (mul_le_mul_of_nonneg_left (by linarith) hGNonneg11)
  have hHeightLe : logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * logHeightF)) := by
    calc logHeight (z.val ∘ P.x) ≤ ∑ b, logHeight₁ (z.val (P.x b)) := ArithmeticCore.V.Bounded2.log_height_le_sum_log_height_single _
      _ ≤ ∑ _b : Fin (P.M + 1), G^[4] g * (d + P.n * logHeightF) := Finset.sum_le_sum fun b _ => hHeightBound63 b
      _ = (P.M + 1) * (G^[4] g * (d + P.n * logHeightF)) := by simp
  have hConstBound := mul_fourth_iterate_mul_le_forward_growth hS hT.2.1 hT.2.2 (g := g)
  have hC : ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) ≤ G' g := by exact_mod_cast hConstBound
  have hNNonneg : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
  have hMSuccNonneg : (0 : ℝ) ≤ P.M + 1 := by positivity
  have hDJetNonneg : 0 ≤ d + logHeightF := by linarith
  calc logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * logHeightF)) := hHeightLe
    _ ≤ ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) * (d + logHeightF) := by
      have : d + P.n * logHeightF ≤ (P.n + 1) * (d + logHeightF) := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hMSuccNonneg hGNonneg11)
      nlinarith
    _ ≤ G' g * (d + logHeightF) := mul_le_mul_of_nonneg_right hC hDJetNonneg

end ArithmeticCore.EffectiveTranscendence
