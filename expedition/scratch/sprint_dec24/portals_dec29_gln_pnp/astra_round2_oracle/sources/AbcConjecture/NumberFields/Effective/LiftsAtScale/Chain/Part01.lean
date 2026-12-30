module
public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Basic
import AbcConjecture.Foundations.Places.Words
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Chain.Basic
public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.BaseCase

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Chain
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA in
theorem _root_.AbcNumberFields.LiftsT.smallLifts_base (a : ℕ) : AbcNumberFields.LiftsT.SmallLifts d n C₀ 0 a 0 := by
  filter_upwards [AbcNumberFields.LiftsT.ev_large] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.zero hA).mono (by linarith [hs.t]) (by simp), Most.of_forall (hs.scaleError_pos a).le fun p E hE => ?_⟩
  have red : A.reduceFiltration p.1 0 = 0 := nrm_eq_zero.1 ((mean_reduction_and_norm_reduction p.1 0).2.trans nrm_zero)
  beta_reduce
  rw [red, (𝒮 p).T.G_zero E hE.1, Site.inc_zero, dist_self]
  exact (hs.scaleError_pos a).le
include h₀
theorem _root_.AbcNumberFields.LiftsT.seed {j a c : ℕ} (h : AbcNumberFields.LiftsT.SmallLifts d n C₀ j a c)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ 𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s,
    ∃ (B : BoxAtLevel s n C₀ j) (G : A.M.F), AbcNumberFields.LiftsT.Seed d 𝒮 B G ((AbcNumberFields.LiftsT.er s) a) (s.lam ^ c) := by
  filter_upwards [h,
    AbcNumberFields.LiftsT.eventually_fit_coord_atScale n h₀] with s h hfit 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (hfit (ex n j) 0 (one_le_ex n j)) (abs_intValue_le _)
  obtain ⟨I, hI⟩ := fin_livesOn hG.fin
  obtain ⟨l, hl⟩ := exists_name_notMem (s.sz n C₀ (ex n j + 1)) (insert (nm (s.sz n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := exists_box (s.two_le_sz n C₀ _) (s.two_le_sz n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩
theorem _root_.AbcNumberFields.LiftsT.ev_nrm_lift
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → AbcNumberFields.LiftsT.IsLift 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (iv (coord (s.sz n C₀ k) l)) → nrm G ≤ 2 := by
  filter_upwards [AbcNumberFields.LiftsT.ev_hat_name n h₀,
    AbcNumberFields.LiftsT.ev_nrm_G n,
    AbcNumberFields.LiftsT.eventually_primeCount_pos_atScale h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := Most.exists_good lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := nrm_le_add_dist (A.reduceFiltration p.1 G) ((𝒮 p).inc ((𝒮 p).T.G j E))
  rw [(mean_reduction_and_norm_reduction p.1 G).2, (Site.inc_mean _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]
include hA
theorem _root_.AbcNumberFields.LiftsT.op_word (k c : ℕ) (hk : 2 ≤ k)
    [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hbe0 : 36 * k + 183 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) (hbe1 : c + 1 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∃ C' : ℕ, C' = c + 36 * k + 184 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (zo : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → AbcNumberFields.LiftsT.Small s q → AbcNumberFields.LiftsT.Small s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, Fix (pair B.X B.Y) (zo p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (prZ B.X w) ≤ s.ti 2 ∧
      nrm w ≤ 3 * nrm z + s.lam * (AbcNumberFields.LiftsT.tt s) / 5 + 20 ∧ Most (s.ti 1) fun p =>
        let e := 3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).inc (zo p)) + 20
        let u := cQ (thetaNNReal (AbcNumberFields.LiftsT.eta s) s.lam) B (zo p)
        dist (B.g 6 • A.reduceFiltration p.1 w) ((𝒮 p).inc (prZ B.X6 u)) ≤ e ∧ nrm (pr0 u) ≤ e ∧ nrm (pr0 (prZ B.X6 u)) ≤ e) := by
  obtain ⟨C₁, eqn1, hQ⟩ := AbcNumberFields.LiftsT.word_Q (n := n) hA h₀ k (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  refine ⟨c + C₁ + 1, by omega, ?_⟩
  filter_upwards [AbcNumberFields.LiftsT.ev_large,
    hQ,
    AbcNumberFields.LiftsT.ev_J 1 c (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))] with s hs hQ hJ 𝒮 q q' B z R zo hq hq' sq sq' hz hR fix
  clear hbe0 hbe1 eqn1
  unfold AbcNumberFields.LiftsT.Small at sq sq'
  have ht := hs.t_pos
  obtain ⟨w, hw, near, hnrm, red⟩ := hQ 𝒮 B z R _ zo hq hq' (by linarith [sq_nonneg (AbcNumberFields.LiftsT.tt s)]) hz
    (by linarith [hs.one_le_pow k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, near.trans (hs.ti_le_ti_of_le hk), hnrm.trans ?_, red.mono (hs.ti_le_ti_of_le (by omega)) fun _ h => h⟩
  · linarith [hs.lam_t_sq, hs.pow_le hk, hs.one_le_pow k]
  · linarith [hs.pow_lt (show c < c + C₁ + 1 by omega), hs.pow_lt (show C₁ < c + C₁ + 1 by omega),
      hs.one_le_pow (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ (AbcNumberFields.LiftsT.tt s) / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.lam_pos]
theorem _root_.AbcNumberFields.LiftsT.one (a' : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hal0 : 3 * a' + 9 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) : ∃ a : ℕ, a = 3 * a' + 8 ∧ (∀ c : ℕ, c + 20 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be → ∃ C' : ℕ, C' = c + 275 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BoxAtLevel s n C₀ j) (G : A.M.F), AbcNumberFields.LiftsT.Seed d 𝒮 B G ((AbcNumberFields.LiftsT.er s) a) (s.lam ^ c) →
    ∃ y, AbcNumberFields.LiftsT.State d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') ((AbcNumberFields.LiftsT.er s) a') ∧ nrm y ≤ (AbcNumberFields.LiftsT.tt s) * s.lam)) := by
  obtain ⟨a₁, eqn1, hloc⟩ := AbcNumberFields.LiftsT.one_loc n h₀ (a' + 1) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c hbe0 => ?_⟩
  obtain ⟨C₁, eqn2, hbox⟩ := AbcNumberFields.LiftsT.eventually_exists_rat_approx_boxSum_smul_FZ_atScale hA h₀ 2 (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  obtain ⟨C₂, eqn3, hQ⟩ := AbcNumberFields.LiftsT.op_word (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl (AbcNumberFields.LiftsT.lv (by intro _ _; omega)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  refine ⟨C₂, by omega, ?_⟩
  filter_upwards [AbcNumberFields.LiftsT.ev_large,
    hloc,
    hbox,
    hQ,
    AbcNumberFields.LiftsT.ev_small n h₀,
    AbcNumberFields.LiftsT.ev_hat_name n h₀,
    AbcNumberFields.LiftsT.ev_nrm_lift (A := A) (n := n) h₀,
    AbcNumberFields.LiftsT.ev_J 1 (c + 1) (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_one_le (a₁ + a' + 2) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_mul_ti_one_le_er_atScale 1 (a' + 1) (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))]
    with s hs hloc hbox hQ small hat hnrm hJ one ti 𝒮 j hj B G hG
  clear hal0 hbe0 eqn1 eqn2 eqn3
  set ε := (AbcNumberFields.LiftsT.er s) (a₁ + a' + 2)
  have hl := hs.lam_pos
  have ht := hs.t
  have hlt : 100 * (s.lam * (AbcNumberFields.LiftsT.tt s)) ≤ s.lam * (AbcNumberFields.LiftsT.tt s) ^ 2 := by nlinarith [hs.t_le_sq]
  have hl1 : 100 * s.lam ≤ s.lam * (AbcNumberFields.LiftsT.tt s) := by nlinarith
  have hq := s.two_le_sz n C₀ (ex n j + 1)
  have hlG := hG.rat.smul hA s.lN
  rw [hs.lN, ← pow_succ'] at hlG
  obtain ⟨z, hz, hznrm, redz⟩ := hbox B.X _ _ _ (unif_name hq _) (small _ (ex_le n j)) hlG
    (by linarith [hs.lam_t_sq]) (by linarith)
  have hGnrm := hnrm 𝒮 j hj.le _ _ _ G (one_le_ex n j) (by linarith [hs.hundred_mul_er_le_one (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [nrm_smul, hs.lN] at hznrm
  choose zo fix near sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, nearK, hynrm, redy⟩ := hQ 𝒮 B z _ zo hq (s.two_le_sz n C₀ _) (small _ (ex_le n j))
    (small _ ((Nat.le_succ _).trans (ex_le n j)))
    (hz.mono le_rfl (hs.pow_add_le (by omega) (by omega)))
    (by linarith [hs.lam_t_sq, hs.big]) fix
  refine ⟨y, ⟨hy, nearK, ((redz.and hG.lift).and redy).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.big]⟩
  · linarith [hs.hundred_mul_er_succ_le a', hs.er_le_er_of_le (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.scaleError_pos (a' + 1)]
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
  have small₁ := mul_le_mul_of_nonneg_right (hs.hundred_mul_er_le_er_of_lt (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have small₂ := mul_le_mul_of_nonneg_right (hs.hundred_mul_er_le_er_of_lt (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have small₃ := mul_le_mul_of_nonneg_right (hs.hundred_mul_er_succ_le a') hl.le
  have range : InRange y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, hsh, hrange, hnear⟩ := clip_projection_base_case (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, hsh.mono (by linarith), hrange, by linarith⟩
end AbcFoundations.JetTheory.Chain
