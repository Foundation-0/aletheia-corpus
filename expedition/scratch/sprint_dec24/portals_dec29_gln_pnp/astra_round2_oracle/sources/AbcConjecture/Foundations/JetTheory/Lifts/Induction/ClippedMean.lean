module

public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.BaseCase
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity
import AbcConjecture.Foundations.Places.Words

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Chain
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem three {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, Two d n C₀ j a c → Three d n C₀ j a' C' := by
  obtain ⟨r, a₁, hloc⟩ := three_loc n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2 + r, fun c => ?_⟩
  obtain ⟨C', hmeet⟩ := op_meet (n := n) hA h₀ r 3 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [ev_large, h, hloc, hmeet, cop (n := n) hA h₀ 4, per_loc n h₀, ev_small n h₀, ev_J 1 C',
    ev_one_le (a₁ + a' + 2), eventually_mul_tinyError_le_error 3 (a' + 1)] with s hs h hloc hmeet hcop hper small hJ one ti 𝒮
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := most_choose shadow
  have hl := hs.lam_pos
  obtain ⟨l', ne⟩ := exists_name_ne (s.sz n C₀ (ex n (j + 1) + 1)) (nm (s.sz n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := exists_box (s.two_le_sz n C₀ _) (s.two_le_sz n C₀ _) ne
  have hXY := B.unif (s.two_le_sz n C₀ _) (s.two_le_sz n C₀ _)
  obtain ⟨hX, hY, ind⟩ := unif_pair_iff.1 hXY
  have hW : Unif (sh B.X (iv B.Y)) :=
    unif_sh hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, redw⟩ := hmeet 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (ex_le n j)) hy
  have cop := hcop 𝒮 w _ _ (fun p => prZ B.Y (s.rho r • yo p B.X ⊞₂ s.lN • FZ (𝒮 p).W (sh B.X (iv B.Y)))) hw le_rfl
    (by linarith [hs.J_le_two_sq])
  refine ⟨B.lY, w, hw, ((shadow.and redw).and cop).mono ?_ ?_⟩
  · linarith [hs.hundred_mul_error_succ_le a', hs.error_antitone (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.error_pos₂ (a' + 1),
      hs.invPow_antitone (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, per, near⟩, hp₁⟩, hp₂⟩
  have weight : s.t ^ r * dist (A.reduceFiltration p.1 y) ((𝒮 p).inc (yo p B.X)) ≤ s.er (a₁ + a' + 2) * s.lam := by
    rw [← hs.pow_mul_error_add r, mul_assoc]
    exact mul_le_mul_of_nonneg_left near (pow_pos hs.t_pos r).le
  have small₀ := mul_le_mul_of_nonneg_right (hs.error_antitone (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have small₁ := mul_le_mul_of_nonneg_right (hs.hundred_mul_error_le_of_lt (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have small₂ := mul_le_mul_of_nonneg_right (hs.hundred_mul_error_le_of_lt (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have small₃ := mul_le_mul_of_nonneg_right (hs.hundred_mul_error_succ_le a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh per).mono (by linarith)) hXY (by linarith [hs.invPow_le_one 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + s.er (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [Site.inc_dist]
  exact hyh E hE

theorem four {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, Three d n C₀ j a c → SmallLifts d n C₀ j a c → Four d n C₀ j a' C' := by
  obtain ⟨a₁, hloc⟩ := four_loc n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, hbox⟩ := op_box hA h₀ 4
  obtain ⟨C₂, hQ⟩ := op_word (n := n) hA h₀ 5 (c + C₁ + 2) (by omega)
  refine ⟨C₂, fun h h' => ?_⟩
  filter_upwards [ev_large, h, h', hloc, hbox, hQ, ev_small n h₀, eventually_fit_coord n h₀, ev_hat_name n h₀,
    ev_base n (C₀ := C₀) (by omega), ev_J 1 (c + 1), ev_one_le (a₁ + a' + 2), eventually_mul_tinyError_le_error 1 (a' + 1)]
    with s hs h h' hloc hbox hQ small fit hat base hJ one ti 𝒮
  set δ := s.er (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := most_choose shadow
  have hl := hs.lam_pos
  have hq := s.two_le_sz n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := exists_name_ne (s.sz n C₀ 1) (nm (s.sz n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := exists_box hq (s.two_le_sz n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (iv B.Y) (fit 1 B.lY le_rfl)
    fun ω => (abs_intValue_le _ ω).trans (by exact_mod_cast sz_mono base (one_le_ex n j))
  have hlG := hG.smul hA s.lN
  rw [hs.lN, ← pow_succ'] at hlG
  have range : 4 * (s.lam * (s.t + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * (s.t + 1) ≤ s.lam * s.t ^ 2 := by gcongr; linarith [hs.t_le_sq, hs.t]
    linarith [hs.lam_t_sq, hs.pow_le (show 2 ≤ 4 by omega), hs.one_le_pow 2]
  have hc := hs.pow_le (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, redz⟩ := hbox y _ _ _ _ _ hy hlG le_rfl (by linarith [hs.one_le_pow 4])
    (by linarith [hs.J_le_cube]) (by linarith [hs.J_le_cube])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.pow_lt (show c + 1 < c + C₁ + 2 by omega), hs.pow_lt (show C₁ < c + C₁ + 2 by omega),
      hs.one_le_pow (c + C₁ + 2)]
  have shad : ∀ p, ∃ zo : (𝒮 p).W.M.F, Fix (pair B.X B.Y) zo ∧ (Mid (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, Hat s E₁ (iv B.X) → Hat s E₂ (iv B.Y) →
        dist zo (yh p E₁ ⊞₂ s.lN • (𝒮 p).T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.er a₁ * s.lam → nrm (pr0 (cQ (thetaNNReal s.eta s.lam) B zo)) ≤ s.er a₁ * s.lam →
        nrm (pr0 (prZ B.X6 (cQ (thetaNNReal s.eta s.lam) B zo))) ≤ s.er a₁ * s.lam → ∀ E, Hat s E (iv B.X6) →
        dist (prZ B.X6 (cQ (thetaNNReal s.eta s.lam) B zo)) ((𝒮 p).T.q j E) ≤ s.er (a' + 1) * s.lam)) := fun p => by
    by_cases mid : Mid (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fix_zero _, fun h => absurd h mid⟩
  choose zo fix hzo using shad
  obtain ⟨w, hw, -, -, redw⟩ := hQ 𝒮 B z _ zo hq (s.two_le_sz n C₀ _) (small _ (ex_le n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.pow_lt (show 4 < 5 by omega), hs.one_le_pow 4]) fix
  refine ⟨B.lX, w, hw, Most.mono (((shadow.and lift).and redz).and redw) ?_ ?_⟩
  · linarith [hs.hundred_mul_error_succ_le a', hs.error_antitone (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.error_pos₂ (a' + 1),
      hs.invPow_antitone (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, near⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := hzo p mid
  obtain ⟨E₁, hE₁⟩ := hat _ B.lX (Nat.le_add_left 1 _) p
  obtain ⟨E₂, hE₂⟩ := hat 1 B.lY le_rfl p
  have hz₀ : dist (A.reduceFiltration p.1 z) ((𝒮 p).inc (zo p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ hE₁ hE₂
    rw [← (𝒮 p).inc_dist, Site.inc_box, Site.inc_smul, dist_comm] at h₁
    have h₂ := dist_box (A.reduceFiltration p.1 y) (A.reduceFiltration p.1 (s.lN • G)) ((𝒮 p).inc (yh p E₁))
      (s.lN • (𝒮 p).inc ((𝒮 p).T.G j E₂))
    rw [Arith.reduceFil_smul, HCone.dist_smul, hs.lN, ← Arith.reduceFil_smul] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ hE₂) hl.le
    linarith [near E₁ hE₁, hs.invPow_le_one 4, dist_triangle4 (A.reduceFiltration p.1 z) (A.reduceFiltration p.1 y ⊞₂ A.reduceFiltration p.1 (s.lN • G))
      ((𝒮 p).inc (yh p E₁) ⊞₂ s.lN • (𝒮 p).inc ((𝒮 p).T.G j E₂)) ((𝒮 p).inc (zo p))]
  have small₁ := mul_le_mul_of_nonneg_right (hs.hundred_mul_error_le_of_lt (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have small₂ := mul_le_mul_of_nonneg_right (hs.hundred_mul_error_le_of_lt (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have small₃ := mul_le_mul_of_nonneg_right (hs.hundred_mul_error_succ_le a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.variableMap₆ (local_intValue (unif_name hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.q_normalPoint j hj).eqv _ _ hE.1, ← (𝒮 p).inc_dist, Site.inc_act] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))

theorem five {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, Four d n C₀ j a c → SmallLifts d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := five_loc n h₀ (a' + 1)
  refine ⟨a' + 1 + r, fun c => ?_⟩
  obtain ⟨C', hmeet⟩ := op_meet (n := n) hA h₀ r 5 c (by omega)
  refine ⟨C', fun h => ?_⟩
  filter_upwards [ev_large, h, hloc, hmeet, exists_isRat_isLift_of_clip (n := n) hA h₀ 1, ev_small n h₀, ev_nrm_G n,
    ev_one_le (a' + 1), eventually_mul_tinyError_le_error 2 (a' + 1)] with s hs h hloc hmeet hclip small hG one ti 𝒮 V fit hV
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.lam_pos
  have hq := s.two_le_sz n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := fit.1
  obtain ⟨g, l', fresh, move⟩ := exists_move_coord (s.sz n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.q_normalPoint j hj).eqv) (local_intValue (unif_name hq l).1) g
  rw [show variableMap₂ g (iv (coord _ l)) = iv (coord _ l') from congrArg iv move] at lift'
  have hX := unif_name hq l'
  have ind := indep_of_disjoint (dependsOn_coord _ l') hI (Finset.disjoint_singleton_left.2 fresh)
  choose E₀ hE₀ last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind fit hV
  obtain ⟨w, hw, redw⟩ := hmeet 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) fit.1 (unif_sh hX ind) (small _ (ex_le n _))
    (hy.g hA g)
  have hlN : s.lN ≠ 0 := fun e => hl.ne' (by rw [← hs.lN, e, NNReal.coe_zero])
  have lift₁ : IsLift 𝒮 (2 * s.er (a' + 1)) (5 * s.er (a' + 1)) (s.lN⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine Most.mono (Most.and lift' redw) (by linarith [hs.error_antitone (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : s.t ^ r * dist (A.reduceFiltration p.1 (g • y)) ((𝒮 p).inc ((𝒮 p).T.q j (E₀ p))) ≤ s.er (a' + 1) * s.lam := by
      rw [← hs.pow_mul_error_add r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (hE₀ p)) (pow_pos hs.t_pos r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).inc_dist, Site.inc_smul] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := HCone.dist_smul s.lN (A.reduceFiltration p.1 (s.lN⁻¹ • w)) ((𝒮 p).inc ((𝒮 p).T.G (j + 1) E))
    rw [Arith.reduceFil_smul, smul_smul, mul_inv_cancel₀ hlN, one_smul, hs.lN, ← Arith.reduceFil_smul] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have tiny := hs.hundred_mul_error_le_one a'.succ_pos
  obtain ⟨G, hRationalPoints, liftG⟩ := hclip 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.G_nrm _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.GIsNormalPoint _ hj).inN E hE).mean⟩) fit (by linarith) (by linarith)
    (hw.smul hA s.lN⁻¹) lift₁
  refine ⟨G, hRationalPoints.mono le_rfl ?_, liftG.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.lN]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.one_le)
  all_goals linarith [hs.hundred_mul_error_succ_le a', hs.error_pos₂ (a' + 1), hs.invPow_pos 1]

end AbcFoundations.JetTheory.Chain
