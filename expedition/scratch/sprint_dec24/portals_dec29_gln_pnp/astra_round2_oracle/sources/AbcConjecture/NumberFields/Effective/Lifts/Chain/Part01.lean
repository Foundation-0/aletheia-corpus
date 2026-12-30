module
public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Basic
import AbcConjecture.Foundations.Places.Words
public import AbcConjecture.NumberFields.Effective.Lifts.Scale
public import AbcConjecture.NumberFields.Effective.Lifts.Chain.Basic
public import AbcConjecture.NumberFields.Effective.Lifts.Chain.NumericalBounds
public import AbcConjecture.NumberFields.Effective.Lifts.Lift
public import AbcConjecture.NumberFields.Effective.Lifts.CutAtPrime
public import AbcConjecture.NumberFields.Effective.Lifts.Statement
public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.BaseCase

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Chain
variable [AbcNumberFields.Lifts.LiftLevel]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA in
theorem _root_.AbcNumberFields.Lifts.smallLifts_base (a : ℕ) : AbcNumberFields.Lifts.SmallLifts d n C₀ 0 a 0 := by
  filter_upwards [AbcNumberFields.Lifts.ev_large] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.zero hA).mono (by linarith [hs.t]) (by simp), Most.of_forall (hs.error_pos₂ a).le fun p E hE => ?_⟩
  have red : A.reduceFiltration p.1 0 = 0 := nrm_eq_zero.1 ((mean_reduction_and_norm_reduction p.1 0).2.trans nrm_zero)
  beta_reduce
  rw [red, (𝒮 p).T.G_zero E hE.1, Site.inc_zero, dist_self]
  exact (hs.error_pos₂ a).le
include h₀
theorem _root_.AbcNumberFields.Lifts.seed {j a c : ℕ} (h : AbcNumberFields.Lifts.SmallLifts d n C₀ j a c)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ 𝒮 : Fam A n C₀ s,
    ∃ (B : BoxAtLevel s n C₀ j) (G : A.M.F), Seed d 𝒮 B G (s.er a) (s.lam ^ c) := by
  filter_upwards [h,
    AbcNumberFields.Lifts.eventually_fit_coord₂ n h₀] with s h hfit 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (hfit (ex n j) 0 (one_le_ex n j)) (abs_intValue_le _)
  obtain ⟨I, hI⟩ := fin_livesOn hG.fin
  obtain ⟨l, hl⟩ := exists_name_notMem (s.sz n C₀ (ex n j + 1)) (insert (nm (s.sz n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := exists_box (s.two_le_sz n C₀ _) (s.two_le_sz n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
theorem _root_.AbcNumberFields.Lifts.ev_nrm_lift
    [AbcNumberFields.Lifts.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (𝒮 : Fam A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → IsLift 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (iv (coord (s.sz n C₀ k) l)) → nrm G ≤ 2 := by
  filter_upwards [AbcNumberFields.Lifts.ev_hat_name n h₀,
    AbcNumberFields.Lifts.ev_nrm_G n,
    AbcNumberFields.Lifts.eventually_primeCount_pos₂ h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := Most.exists_good lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := nrm_le_add_dist (A.reduceFiltration p.1 G) ((𝒮 p).inc ((𝒮 p).T.G j E))
  rw [(mean_reduction_and_norm_reduction p.1 G).2, (Site.inc_mean _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
theorem _root_.AbcNumberFields.Lifts.op_word (k c : ℕ) (hk : 2 ≤ k)
    [AbcNumberFields.Lifts.Bd (C : ℝ)] (hbe0 : 36 * k + 183 ≤ AbcNumberFields.Lifts.LiftLevel.be) (hbe1 : c + 1 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∃ C' : ℕ, C' = c + 36 * k + 184 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (𝒮 : Fam A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (zo : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Small s q → Small s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, Fix (pair B.X B.Y) (zo p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (prZ B.X w) ≤ s.ti 2 ∧
      nrm w ≤ 3 * nrm z + s.lam * s.t / 5 + 20 ∧ Most (s.ti 1) fun p =>
        let e := 3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).inc (zo p)) + 20
        let u := cQ (thetaNNReal s.eta s.lam) B (zo p)
        dist (B.g 6 • A.reduceFiltration p.1 w) ((𝒮 p).inc (prZ B.X6 u)) ≤ e ∧ nrm (pr0 u) ≤ e ∧ nrm (pr0 (prZ B.X6 u)) ≤ e) := by
  obtain ⟨C₁, eqn1, hQ⟩ := AbcNumberFields.Lifts.word_Q (n := n) hA h₀ k (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  refine ⟨c + C₁ + 1, by omega, ?_⟩
  filter_upwards [AbcNumberFields.Lifts.ev_large,
    hQ,
    AbcNumberFields.Lifts.ev_J 1 c (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega))] with s hs hQ hJ 𝒮 q q' B z R zo hq hq' sq sq' hz hR fix
  clear hbe0 hbe1 eqn1
  unfold Small at sq sq'
  have ht := hs.t_pos
  obtain ⟨w, hw, near, hnrm, red⟩ := hQ 𝒮 B z R _ zo hq hq' (by linarith [sq_nonneg s.t]) hz
    (by linarith [hs.one_le_pow k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, near.trans (hs.invPow_antitone hk), hnrm.trans ?_, red.mono (hs.invPow_antitone (by omega)) fun _ h => h⟩
  · linarith [hs.lam_t_sq, hs.pow_le hk, hs.one_le_pow k]
  · linarith [hs.pow_lt (show c < c + C₁ + 1 by omega), hs.pow_lt (show C₁ < c + C₁ + 1 by omega),
      hs.one_le_pow (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ s.t / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.lam_pos]
theorem _root_.AbcNumberFields.Lifts.one (a' : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] [AbcNumberFields.Lifts.Bd (C : ℝ)] (hal0 : 3 * a' + 9 ≤ AbcNumberFields.Lifts.LiftLevel.al) : ∃ a : ℕ, a = 3 * a' + 8 ∧ (∀ c : ℕ, c + 20 ≤ AbcNumberFields.Lifts.LiftLevel.be → ∃ C' : ℕ, C' = c + 275 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (𝒮 : Fam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BoxAtLevel s n C₀ j) (G : A.M.F), Seed d 𝒮 B G (s.er a) (s.lam ^ c) →
    ∃ y, State d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.er a') ∧ nrm y ≤ s.t * s.lam)) := by
  obtain ⟨a₁, eqn1, hloc⟩ := AbcNumberFields.Lifts.one_loc n h₀ (a' + 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c hbe0 => ?_⟩
  obtain ⟨C₁, eqn2, hbox⟩ := AbcNumberFields.Lifts.eventually_exists_rat_approx_boxSum_smul_FZ hA h₀ 2 (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  obtain ⟨C₂, eqn3, hQ⟩ := AbcNumberFields.Lifts.op_word (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl (AbcNumberFields.Lifts.lv (by intro _ _; omega)) (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  refine ⟨C₂, by omega, ?_⟩
  filter_upwards [AbcNumberFields.Lifts.ev_large,
    hloc,
    hbox,
    hQ,
    AbcNumberFields.Lifts.ev_small n h₀,
    AbcNumberFields.Lifts.ev_hat_name n h₀,
    AbcNumberFields.Lifts.ev_nrm_lift (A := A) (n := n) h₀,
    AbcNumberFields.Lifts.ev_J 1 (c + 1) (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_one_le (a₁ + a' + 2) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.eventually_mul_ti_one_le_er 1 (a' + 1) (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega))]
    with s hs hloc hbox hQ small hat hnrm hJ one ti 𝒮 j hj B G hG
  clear hal0 hbe0 eqn1 eqn2 eqn3
  set ε := s.er (a₁ + a' + 2)
  have hl := hs.lam_pos
  have ht := hs.t
  have hlt : 100 * (s.lam * s.t) ≤ s.lam * s.t ^ 2 := by nlinarith [hs.t_le_sq]
  have hl1 : 100 * s.lam ≤ s.lam * s.t := by nlinarith
  have hq := s.two_le_sz n C₀ (ex n j + 1)
  have hlG := hG.rat.smul hA s.lN
  rw [hs.lN, ← pow_succ'] at hlG
  obtain ⟨z, hz, hznrm, redz⟩ := hbox B.X _ _ _ (unif_name hq _) (small _ (ex_le n j)) hlG
    (by linarith [hs.lam_t_sq]) (by linarith)
  have hGnrm := hnrm 𝒮 j hj.le _ _ _ G (one_le_ex n j) (by linarith [hs.hundred_mul_error_le_one (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [nrm_smul, hs.lN] at hznrm
  choose zo fix near sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, nearK, hynrm, redy⟩ := hQ 𝒮 B z _ zo hq (s.two_le_sz n C₀ _) (small _ (ex_le n j))
    (small _ ((Nat.le_succ _).trans (ex_le n j)))
    (hz.mono le_rfl (hs.pow_add_le (by omega) (by omega)))
    (by linarith [hs.lam_t_sq, hs.big]) fix
  refine ⟨y, ⟨hy, nearK, ((redz.and hG.lift).and redy).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.big]⟩
  · linarith [hs.hundred_mul_error_succ_le a', hs.error_antitone (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.error_pos₂ (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.lY (one_le_ex n j) p
  have hz₀ : dist (A.reduceFiltration p.1 z) ((𝒮 p).inc (zo p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := near p E hE
    rw [← (𝒮 p).inc_dist, box_comm, Site.inc_box, Site.inc_smul, Site.inc_smul,
      Site.inclusion_varFiltration _ (unif_name hq _).1, dist_comm] at h₁
    have h₂ := dist_box (A.reduceFiltration p.1 (s.lN • G)) (s.lN • FZ (A.res p.1) B.X) (s.lN • (𝒮 p).inc ((𝒮 p).T.G j E))
      (s.lN • FZ (A.res p.1) B.X)
    rw [dist_self, Arith.reduceFil_smul, HCone.dist_smul, hs.lN, ← Arith.reduceFil_smul] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.reduceFiltration p.1 z) (A.reduceFiltration p.1 (s.lN • G) ⊞₂ s.lN • FZ (A.res p.1) B.X)
      (s.lN • (𝒮 p).inc ((𝒮 p).T.G j E) ⊞₂ s.lN • FZ (A.res p.1) B.X) ((𝒮 p).inc (zo p))]
  have small₁ := mul_le_mul_of_nonneg_right (hs.hundred_mul_error_le_of_lt (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have small₂ := mul_le_mul_of_nonneg_right (hs.hundred_mul_error_le_of_lt (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have small₃ := mul_le_mul_of_nonneg_right (hs.hundred_mul_error_succ_le a') hl.le
  have range : InRange y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, hsh, hrange, hnear⟩ := clip_projection_base_case (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, hsh.mono (by linarith), hrange, by linarith⟩
end AbcFoundations.JetTheory.Chain
