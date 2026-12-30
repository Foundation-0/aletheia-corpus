module

public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.LowerError
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.SizesAtPrime
public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging
import AbcConjecture.Foundations.JetTheory.Lifts.LevelZeroCurves

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
open HCone

section Hat
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem exists_hat_off {s : Sc} (B : Box q q') {E₀ : NameSampleSpace → ZMod m} (h₀ : Hat s E₀ (iv B.Y)) :
    ∃ E : NameSampleSpace → ZMod m, Hat s E (iv B.Y) ∧ Indep B.X (pair B.Y E) ∧ ∀ v, variableMap₂ (B.g v) E = E := by
  classical
  have locY : Loc B.Y := ⟨_, dependsOn_coord _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [pr]⟩
  obtain ⟨E, U, hd, hE, -, near, fE⟩ := hat_fresh (V := rs m (iv B.Y))
    (locY.funOf fun _ _ e => by simp only [rs, iv, e]) h₀.1 unit B.I
  have fE' : FunOf E (pair B.Y (CoordinateRestriction₂ U)) := fun _ _ e => fE _ _ <| by
    simp only [pair, rs, iv, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, near.trans h₀.2⟩, ?_, fun v => variable_fixed_of_funOf fE' (funext fun ω => Prod.ext
    (congrFun (B.shiftCoordSnd v) ω) (congrFun (Renaming.varMove_eq_of_disjoint (B.ren v) hd (dependsOn_coordinateRestriction₄ U)) ω))⟩
  refine (indep_of_disjoint (Z' := pair B.Y (CoordinateRestriction₂ U)) (I' := insert (nm q' B.lY) U) (dependsOn_coord _ _)
    (fun ω ω' h => Prod.ext (dependsOn_coord _ _ fun n hn => h n ?_) (dependsOn_coordinateRestriction₄ U fun n hn => h n ?_)) ?_).mono
    funOf_refl (funOf_pair funOf_fst fE')
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩

theorem prob_le_add₂ {A B C : NameSampleSpace → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : pr A ≤ pr B + pr C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem prob_residue_shift_ne_le {X : NameSampleSpace → ZMod q} {Y : NameSampleSpace → ZMod q'} {E : NameSampleSpace → ZMod m} (hX : Unif X) (hi : Indep X Y) (v : ℕ) :
    pr (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((sh X (fun ω => v * iv Y ω) ω).val : ZMod m)) ≤
      pr (fun ω => E ω ≠ rs m (iv Y) ω) + v * q' / q := by
  have wrap := prob_wrap_le (V := fun ω => v * iv Y ω) (m := v * q') hX
    (hi.mono funOf_refl fun _ _ e => by simp only [iv, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [iv, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (prob_le_add₂ fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [iv, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, rs, iv, Int.cast_natCast, cast])
end Hat

theorem ev_hat (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in adm, ∀ (p : PrimeWindow₂ C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.sz n C₀ (k + 1)) (s.sz n C₀ k), ∃ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Hat s E (iv B.Y) ∧
      Indep B.X (pair B.Y E) ∧ (∀ v, variableMap₂ (B.g v) E = E) ∧ ∀ v ≤ s.nS C₀ + 1,
      pr (fun ω => res p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ res p.1 n (sh B.X (fun ω => v * iv B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [eventually_fit_of_unif n (C₀ := C₀) (by omega), Fit.hat, eventually_wrap_share_le n h₀, ev_J_ge 2] with s fit hat wrap hJ p k hk B
  obtain ⟨hX, hY, hi⟩ := unif_pair_iff.1 (B.unif (s.two_le_sz _ _ _) (s.two_le_sz _ _ _))
  obtain ⟨E₀, hE₀⟩ := hat (fit _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, iE, gE⟩ := exists_hat_off B hE₀
  refine ⟨E, hE, iE, gE, fun v hv => (prob_residue_shift_ne_le hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.nS C₀ + 1 : ℕ) * (s.sz n C₀ k : ℝ)) / s.sz n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one] <;> linarith)

theorem ev_mod (n C₀ : ℕ) : ∀ᶠ s : Sc in adm, ∀ (p : PrimeWindow₂ C₀ s.J) (W : ResData p.1) [W.IsDense]
    (T : Tower W n s.lam s.eta), ∀ j < n, ∀ L L', Unif L → Unif L' → pr (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [ev_fano 2, ev_log_pow n C₀, ev_window, ev_lam_ge 8, ev_J_ge 2] with s fano log ⟨_, hi⟩ hl hJ p W _
    T j hj L L' hL hL' h
  have half : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have near := mod_near (T.q_normalPoint j hj).eqv (le_iff.1 (T.q_le j hj)) hL hL' h half
  have cost := fano _ _ (by positivity) le_rfl (log p)
  have small : s.ti 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at near
  refine near.trans (le_trans ?_ (cost.trans small))
  gcongr
  nlinarith

theorem eventually_dist_clip_Phi_le (n C₀ : ℕ) : ∀ᶠ s : Sc in adm, ∀ (p : PrimeWindow₂ C₀ s.J) (W : ResData p.1) [W.IsDense]
    (T : Tower W n s.lam s.eta), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, Unif (pair E₁ E₂) →
    dist (Phi T j E₁ E₂ c) ((Phi T j E₁ E₂ c).clip a) ≤ s.ti 17 := by
  filter_upwards [eventually_dist_clip_le₂ 17, ev_window, ev_pos, ev_t (1600 * (n + 1))] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := unif_pair_line hE c
  obtain ⟨h₁, h₂, -⟩ := unif_pair_iff.1 hL
  have hG : nrm (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.G_nrm j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : nrm (Phi T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (nrm_nonneg _) (by linarith)
    linarith [nrm_box_le (T.q j (ln E₁ E₂ c)) (hiN s.eta s.lam • T.G j E₂), nrm_smul (hiN s.eta s.lam) (T.G j E₂),
      T.q_nrm j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.Phi_subG j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]

theorem eventually_upperEnd_mul_dist_clip_le : ∀ᶠ s : Sc in adm, ∀ {L : Type} [RkLat L] (x : Fil L) (a : ℝ≥0), HasSubGaussianMoments x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * nrm x ^ 2 ≤ a ^ 2 → hiN s.eta s.lam * dist x (x.clip a) ≤ s.ti 17 := by
  filter_upwards [eventually_dist_clip_le₂ 19, eventually_mul_pow_mul_tinyError_le 2 1 17, ev_window, ev_pos] with s clip ti ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have near := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi near dist_nonneg (by linarith)).trans (by simpa using ti)

theorem chain {p : ℕ} [Fact p.Prime] [NeZero p] {Wb : ResData p} {n : ℕ} {lam η : ℝ} (S : Site Wb n lam η)
    (L : CurveLat S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (hϑ : 0 < ϑ) (hν : Spread ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → Ren) {w : S.W.M.F} (hw : InRange w R) {zb : Wb.M.F} (hz : OnMesh zb ϑ (r * ϑ))
    {ξ : Fil L.S} (hξ : L.IsMin ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (loFib Wb.mass ν ϑ r (fun i => g i • zb) σ 0) (S.inc (L.evF 0 ξ)) ≤
        √(err σ) + dist zb (S.inc w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := exists_curveLat Wb.M Wb.mass
  have pos : (0 : ℝ) < ϑ := hϑ
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have mesh : ∀ i, OnMesh (g i • zb) ϑ (r * ϑ) := fun i => (g_step_range (g i)).2 hz
  have range : ∀ i, InRange (g i • w) R := fun i => (g_step_range (δ := 0) (g i)).1 hw
  have range' : ∀ i, InRange (S.inc (g i • w)) (r * ϑ) := fun i => InRange.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.exists_min hν pos (by positivity) width _ fun i => (mesh i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.exists_min hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := lo_near Wb.mass L' hϑ hν hπ mesh h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have lip : dist ξ₁ ξ₂ ≤ dist zb (S.inc w) := (h₁.lip h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.inc_act, _root_.dist_smul]
  have compare : dist (S.inc (L.evF 0 ξ)) (L'.evF 0 ξ₂) ≤ 9 * √r * ϑ :=
    lo_compare S.W.mass Wb.mass S.φ S.lg L L' hϑ hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (loFib Wb.mass ν ϑ r (fun i => g i • zb) σ 0) (S.inc (L.evF 0 ξ)) (L'.evF 0 ξ₁)
    (L'.evF 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.lipschitz_dist_evalFil_le 0 ξ₁ ξ₂]

end AbcFoundations.JetTheory.MinimizerSplitting
