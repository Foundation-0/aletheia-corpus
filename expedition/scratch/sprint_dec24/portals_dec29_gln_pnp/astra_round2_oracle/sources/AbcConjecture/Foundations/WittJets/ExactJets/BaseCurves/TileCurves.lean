module
public import AbcConjecture.Foundations.WittJets.ExactJets.BaseCurves.Additivity

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.BaseCurves
open HCone JetTheory
variable {p m : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {X Y : NameSampleSpace → ZMod (p ^ (m + 1))}
  (hE : Unif (pair X Y))
include hE

theorem labels_congr {x x' y y' : UniformVariablePoint W (m + 1)} (hx : ∀ E, Unif E → x E = x' E) (hy : ∀ E, Unif E → y E = y' E) :
    tileLabelsMiddleSum x y X Y = tileLabelsMiddleSum x' y' X Y ∧ tileLabelsFirstSum x y X Y = tileLabelsFirstSum x' y' X Y ∧ ∀ s, fibV x y X Y s = fibV x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := unif_pair_iff.1 hE
  have hS := (unif_pair_iff.1 (unif_add hE)).1
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [tileLabelsMiddleSum, tileLabelsMiddleSum, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [tileLabelsFirstSum, tileLabelsFirstSum, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [fibV, fibV, hx X hX, hx Y hY, hy Y hY, hx _ (unif_pair_iff.1 (WindowJets.unif_shear_one hE _)).1]

variable [W.IsDense] (S : Sys D) {η l : ℝ}

theorem tile_sys (h : JetTheory.Par p η l) (hI : win η l ⊆ WindowInterval p) :
    hC p (nodes3 p) (zA S (tile η l) X Y) = hC p (nodes3 p) (zB S (tile η l) X Y) ∧
      ∀ s : ZMod p, dist (hInf p (nodes3 p) (zA S (tile η l) X Y) (rat p s)) (vF S (tile η l) X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * wd η := by
  obtain ⟨L⟩ := exists_levels (D := D) h
  have top : ∀ E, Unif E → S.G (tile η l) (m + 1) (m + 1) E = UniformVariablePoint.mul (lo η l).toNNReal (L.G (m + 1)) E :=
    fun E hE => by rw [S.G_smul (profile_oneA hI) _ le_rfl hE, S.G_self, S.link η l h hI L _ E hE]
  have low : ∀ E, Unif E → S.G (tile η l) (m + 1) m E = UniformVariablePoint.mul (lo η l).toNNReal ((L.G m).up (m + 1)) E :=
    fun E hE => (S.G_smul (profile_oneA hI) _ m.le_succ hE).trans
      (congrArg _ (S.link η l h hI L m _ (hE.comp (balanced_red m.le_succ))))
  obtain ⟨eA, eB, eV⟩ := labels_congr hE top low
  simp only [zA, zB, vF, eA, eB, eV]
  exact tile_curve h L m hE

variable {ξ : StrongCurve₂ p W.M} (s : ZMod p)

theorem le_inner_tile (h : JetTheory.Par p η l) (hI : win η l ⊆ WindowInterval p) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hη : η ≤ t ^ 2)
    (test : nrm (hC p (nodes3 p) (zA S (tile η l) X Y)) ^ 2 ≤ ip (hC p (nodes3 p) (zA S (tile η l) X Y)) ξ) :
    (8 * m + 5 - (12 * nrm ξ + 8) * t) * profileInnerProduct p (tile η l) (tile η l) ≤
      ip (ξ.fib (rat p s)) (vF S (tile η l) X Y s) := by
  have fib := test.trans (HarderNarasimhan.CurveFiltration.inner_le_inner_fiber _ _ (rat p s))
  rw [nrm_hC p _ _ (rat p s), hC_fib] at fib
  have near := (tile_sys hE S h hI).2 s
  obtain ⟨e₁, e₂⟩ := tile_err h ht ht1 hη
  have key := le_inner_of_dist_le fib le_rfl (y := vF S (tile η l) X Y s)
  rw [norm_sq_baseFiber S hE ((profile_oneA hI).smul _), HarderNarasimhan.CurveFiltration.nrm_fib] at key
  have lin := mul_le_mul_of_nonneg_left ((Real.le_sqrt_of_sq_le near).trans e₁) (nrm_nonneg ξ)
  linarith

theorem pip_gam_mul_le_inner_of_passes_tile_tests {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ WindowInterval p)
    (test : ∀ η l, JetTheory.Par p η l → win η l ⊆ U →
      nrm (hC p (nodes3 p) (zA S (tile η l) X Y)) ^ 2 ≤ ip (hC p (nodes3 p) (zA S (tile η l) X Y)) ξ) :
    (8 * m + 5) * profileInnerProduct p (gam U) (gam U) ≤ ip (ξ.fib (rat p s)) (vF S (gam U) X Y s) := by
  have pf := profile_gam hU.measurableSet hI
  have one : (1 : ℝ) ≤ 8 * m + 5 := by linarith [m.cast_nonneg (α := ℝ)]
  have ξ0 := nrm_nonneg ξ
  rw [← norm_sq_baseFiber S hE pf s]
  refine norm_sq_le_inner_of_approx (8 * m + 5 + (12 * nrm ξ + 8)) fun t ht ht1 => ?_
  obtain ⟨η, Λ, hη, wins, sub, near⟩ := exists_tiles S.p7 hU hI (pow_pos ht 2)
  have pfk : ∀ l ∈ Λ, IsWindowProfile p (tile η l) := fun l hl => (profile_oneA ((sub l hl).trans hI)).smul _
  refine ⟨vF S (∑ l ∈ Λ, tile η l) X Y s, ?_, ?_⟩
  · refine le_trans (b := (8 * m + 5) * t) (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    rw [dist_comm, dist_sq_baseFiber S hE pf (IsWindowProfile.sum pfk), mul_pow]
    exact mul_le_mul (le_self_pow₀ one two_ne_zero) near.le
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  · have sum := (Finset.sum_le_sum fun l hl => le_inner_tile hE S s (wins.par l hl) ((sub l hl).trans hI) ht ht1 hη.le
      (test η l (wins.par l hl) (sub l hl))).trans (sum_inner_baseFiber_le S hE pfk s _)
    rw [← Finset.mul_sum, ← profileInner_sum_tiles wins fun l hl => (sub l hl).trans hI] at sum
    rw [norm_sq_baseFiber S hE (IsWindowProfile.sum pfk), ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (MeasureTheory.integral_nonneg fun _ => by positivity)) sum
    have : 0 ≤ (12 * nrm ξ + 8) * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left one this, mul_nonneg (sq_nonneg (8 * m + 5 : ℝ)) ht.le]

end AbcFoundations.WittJets.BaseCurves
