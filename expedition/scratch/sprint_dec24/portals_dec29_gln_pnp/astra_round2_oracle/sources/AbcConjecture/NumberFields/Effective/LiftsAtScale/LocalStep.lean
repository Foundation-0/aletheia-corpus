module
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting
import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.Clipping
import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.LabelCurve
import AbcConjecture.Foundations.JetTheory.Lifts.LevelZeroCurves
import AbcConjecture.Foundations.JetTheory.Lifts.LevelZeroCurves
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Splitting.Local
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalStep

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone MinimizerSplitting
private theorem nodes_inj (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))
theorem _root_.AbcNumberFields.LiftsT.curve_Phi (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (p : PrimeWindow₂ C₀ s.J) (W : ResData p.1) [W.IsDense]
    (T : Tower W n s.lam (AbcNumberFields.LiftsT.eta s)) (L : CurveLat W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, Unif (pair E₁ E₂) →
    ∃ χ : Fil L.S, InRange χ (s.lam ^ 2) ∧ L.dgF χ ≠ ∞ ∧ (L.dgF χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.evF (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (T.q j (ln E₁ E₂ i) ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j E₂) ≤ 3 := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_dist_Phi_clip_le_atScale n C₀,
    AbcNumberFields.LiftsT.ev_window,
    AbcNumberFields.LiftsT.ev_mesh,
    AbcNumberFields.LiftsT.ev_pos,
    AbcNumberFields.LiftsT.ev_lam 2 2 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_lam_ge 3 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, hJ⟩ hl₂ hl₃ p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast hl₃.trans k₁
  have kp : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (sq_le_prime h₀ (by linarith) p))
  have R₂ : (⌈s.lam * (AbcNumberFields.LiftsT.tt s)⌉₊ : ℝ) ≤ 2 * (s.lam * (AbcNumberFields.LiftsT.tt s)) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * (AbcNumberFields.LiftsT.tt s) by positivity), show 1 ≤ s.lam * (AbcNumberFields.LiftsT.tt s) by nlinarith]
  have R₃ : (⌈s.lam * (AbcNumberFields.LiftsT.tt s)⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(wd (AbcNumberFields.LiftsT.eta s)) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, near⟩ := exists_curve_near_family L p.1 (by omega) (nodes_inj _ p.1 kp) (Phi T j E₁ E₂) ⌈s.lam * (AbcNumberFields.LiftsT.tt s)⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.nodes_Phi j hj _ _ c E₁ E₂ k₃ (nodes_inj _ p.1 kp) hE).trans <|
      calc 7 * s.lam * √(wd (AbcNumberFields.LiftsT.eta s)) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (near i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * (AbcNumberFields.LiftsT.tt s))) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * (AbcNumberFields.LiftsT.tt s) ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring
private theorem _root_.AbcNumberFields.LiftsT.shadow (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] (hal0 : 2 * a + 3 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (p : PrimeWindow₂ C₀ s.J) (W : ResData p.1)
    [W.IsDense] (T : Tower W n s.lam (AbcNumberFields.LiftsT.eta s)) (L : CurveLat W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : NameSampleSpace → ZMod (s.sz n C₀ (ex n j + 1))) (Y : NameSampleSpace → ZMod q') (E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : Fil L.S), Sh T j δ yo → Unif X → Unif E → Indep X (pair Y E) → Fix E y →
    dist y (hiN (AbcNumberFields.LiftsT.eta s) s.lam • T.G j E) ≤ s.ti 17 →
    (∀ v ≤ s.nS C₀ + 1, pr (fun ω => res p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      res p.1 n (sh X (fun ω => v * iv Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.nS C₀ + 1) => yo (sh X fun ω => ((i : ℕ) + 1 : ℕ) * iv Y ω) ⊞₂ y
    (∀ i, InRange (z i) (s.lam ^ 5) ∧ nrm (z i) ≤ 2 * (AbcNumberFields.LiftsT.tt s) ^ 2 * s.lam) → L.IsMin (succNode _) (s.ti 16) z ξ →
    InRange ξ (s.lam ^ 5) → Sh T j (δ + (AbcNumberFields.LiftsT.er s) a * s.lam) (readOn X (prZ X (L.evF 0 ξ))) := by
  filter_upwards [AbcNumberFields.LiftsT.ev_splits,
    AbcNumberFields.LiftsT.ev_spread h₀,
    AbcNumberFields.LiftsT.curve_Phi n h₀,
    AbcNumberFields.LiftsT.eventually_dist_Phi_clip_le_atScale n C₀,
    AbcNumberFields.LiftsT.ev_mod n C₀,
    AbcNumberFields.LiftsT.eventually_hiN_mul_dist_clip_le_atScale,
    AbcNumberFields.LiftsT.ev_log_sz n h₀ (ex n 0 + 1) (by unfold ex; omega),
    AbcNumberFields.LiftsT.ev_window,
    AbcNumberFields.LiftsT.ev_mesh,
    AbcNumberFields.LiftsT.ev_rise a (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_width,
    AbcNumberFields.LiftsT.ev_pos,
    AbcNumberFields.LiftsT.ev_lam 2 2 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))] with s splits spread curve
    clipΦ mod clipF log ⟨_, hi⟩ ⟨_, hdg, _, hτ, _⟩ rise ⟨hϑ, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX fy hy wrap z hz hξ range
  clear hal0
  let f : Fin (s.nS C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have fy' : Fix (pair Y E) y := fy.mono funOf_snd
  have fz : ∀ i, Fix (pair X (pair Y E)) (z i) := fun i =>
    fix_box ((h.eqv.fix (sh_indep hX iX (f i)).1).mono (funOf_sh (f i))) (fy'.mono funOf_snd)
  have hs : Splits L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (spread p) (fun i => ⟨fz i, hz i⟩) hξ range
  have hu := isMin_fix L hϑ.le fz hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * (AbcNumberFields.LiftsT.tt s) ≤ s.lam ^ 2 := by nlinarith
  have coeΦ : ((s.lam * (AbcNumberFields.LiftsT.tt s)).toNNReal : ℝ) = s.lam * (AbcNumberFields.LiftsT.tt s) := Real.coe_toNNReal _ (by nlinarith)
  have coeF : (((AbcNumberFields.LiftsT.tt s) ^ 2).toNNReal : ℝ) = (AbcNumberFields.LiftsT.tt s) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(readOn_eqv hX (fix_proj X _)).1, fun X' hX' F hF iF => ?_, fun F F' hF => ?_⟩
  · refine (dn_step (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.nS C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * (AbcNumberFields.LiftsT.tt s)).toNNReal)
      (coeΦ.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => clipΦ p W T j hj _ coeΦ.ge (coeΦ.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF iF).trans (by linarith)
    obtain ⟨χ, rχ, fin, dg, near⟩ := curve p W T L j hj E₁ E₂ hE
    exact ⟨χ, rχ.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg hϑ.le).trans hdg, near⟩
  · refine (up_step h hX iX f fy' hu hs (a := ((AbcNumberFields.LiftsT.tt s) ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [coeF]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (AbcNumberFields.LiftsT.tt s)), pow (show 2 ≤ 5 by norm_num)]
    · refine clipF _ _ (subGaussian_varFiltration hX'.1) (by rw [coeF]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [norm_sq_varFiltration hX'.1, hX'.H, ZMod.card, coeF]
      nlinarith
theorem _root_.AbcNumberFields.LiftsT.step_loc (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] (hal0 : 2 * a + 3 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (p : PrimeWindow₂ C₀ s.J) (Wb : ResData p.1)
    (S : Site Wb n s.lam (AbcNumberFields.LiftsT.eta s)) (j : ℕ), j < n → ∀ (B : Box (s.sz n C₀ (ex n j + 1)) (s.sz n C₀ (ex n j)))
    (yo : (NameSampleSpace → ZMod (s.sz n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (zb : Wb.M.F),
    Sh S.T j δ yo → InRange (yo B.X) R → nrm (yo B.X) ≤ (AbcNumberFields.LiftsT.tt s) ^ 2 * s.lam → R + 3 * s.lam * (AbcNumberFields.LiftsT.tt s) ≤ r * s.th 16 →
    (r : ℝ) * s.th 16 ≤ s.lam ^ 4 → OnMesh zb (s.th 16) (r * s.th 16) →
    (∀ E, Hat s E (iv B.Y) → dist zb (S.inc (yo B.X ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • S.T.G j E)) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.nS C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.th 16 : ℝ) ^ 2 ∧ InRange u (R + 2 * s.lam * (AbcNumberFields.LiftsT.tt s)) ∧
      Sh S.T j (δ + (AbcNumberFields.LiftsT.er s) a * s.lam) (readOn B.X (prZ B.X u)) ∧
      ∀ σ, Function.Injective (succNode (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (loFib Wb.mass (succNode _) (s.th 16) r (fun i => B.g (i + 1) • zb) σ 0) (S.inc u) ≤ √(err σ) + e + 1 := by
  filter_upwards [AbcNumberFields.LiftsT.shadow n h₀ a (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_hat_Split n h₀,
    AbcNumberFields.LiftsT.ev_spread h₀,
    AbcNumberFields.LiftsT.eventually_hiN_mul_dist_clip_le_atScale,
    AbcNumberFields.LiftsT.ev_window,
    AbcNumberFields.LiftsT.ev_mesh,
    AbcNumberFields.LiftsT.ev_width,
    AbcNumberFields.LiftsT.ev_pos,
    AbcNumberFields.LiftsT.ev_t n (AbcNumberFields.LiftsT.T_self (n : ℝ))]
    with s shadow hat spread clip ⟨hw, hi⟩ ⟨th, _, hϑ₁, hτ, mesh⟩ ⟨hϑ, _, hπ⟩ ⟨ht, hl, hJ⟩ hn p Wb S j hj B yo δ R e r
    zb h hR hm hr hr' hz he
  clear hal0
  obtain ⟨E, hE, iE, gE, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := exists_curveLat S.W.M S.W.mass
  have hX := (unif_pair_iff.1 (B.unif (s.two_le_sz _ _ _) (s.two_le_sz _ _ _))).1
  have hR₀ : 0 ≤ R := (nrm_nonneg _).trans (hR.nrm_le S.W.mass).1
  have lt : 1 ≤ s.lam * (AbcNumberFields.LiftsT.tt s) := by nlinarith
  rw [th] at hr hr'
  have coe : ((AbcNumberFields.LiftsT.tt s).toNNReal : ℝ) = (AbcNumberFields.LiftsT.tt s) := Real.coe_toNNReal _ (by linarith)
  set y := hiN (AbcNumberFields.LiftsT.eta s) s.lam • (S.T.G j E).clip (AbcNumberFields.LiftsT.tt s).toNNReal
  have fy : Fix E y := fix_smul (fun g hg => by rw [renaming_smul_clip, (S.T.GIsNormalPoint j hj.le).eqv.fix hE.1 g hg]) _
  have ry : InRange y (2 * s.lam * (AbcNumberFields.LiftsT.tt s)) := ((inRange_clip_self _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (hiN (AbcNumberFields.LiftsT.eta s) s.lam • S.T.G j E) ≤ s.ti 17 := by
    rw [HCone.dist_smul, dist_comm]
    refine clip _ _ (S.T.G_nrm j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.G_nrm j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have rw₀ : InRange (yo B.X ⊞₂ y) (R + 2 * s.lam * (AbcNumberFields.LiftsT.tt s)) := hR.box ry
  have small : R + 2 * s.lam * (AbcNumberFields.LiftsT.tt s) ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have rz : ∀ i : Fin (s.nS C₀ + 1), InRange (B.g (i + 1) • (yo B.X ⊞₂ y)) (R + 2 * s.lam * (AbcNumberFields.LiftsT.tt s)) := fun i =>
    (g_step_range (δ := 0) _).1 rw₀
  have labels : (fun i : Fin (s.nS C₀ + 1) => B.g (i + 1) • (yo B.X ⊞₂ y)) =
      fun i : Fin (s.nS C₀ + 1) => yo (sh B.X fun ω => ((i : ℕ) + 1 : ℕ) * iv B.Y ω) ⊞₂ y :=
    funext fun i => by rw [g_box, h.eqv _ _ hX, B.gX, fy _ (gE _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.exists_min (spread p) hϑ (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ rz
  obtain ⟨err, e₀, e₁, e₂⟩ := chain S L (ϑ := s.th 16) (r := r) (by rw [← NNReal.coe_pos, th]; exact hϑ) (spread p) hJ₀
    (mesh r hr').1 (by positivity) (by rw [th]; linarith) (fun i => B.g (i + 1)) rw₀ hz (th ▸ hξ)
  refine ⟨L.evF 0 ξ, err, e₀, e₁, (L.inRange_evalFil 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 iE fy hy wrap (fun i => ?_) (labels ▸ hξ)
      (range.mono small)
    rw [← labels]
    refine ⟨(rz i).mono small, ?_⟩
    rw [nrm, ← g_zero (B.g (i + 1)), _root_.dist_smul, ← nrm]
    nlinarith [nrm_box_le (yo B.X) y, (ry.nrm_le S.W.mass).1]
  · have unclip := dist_box (yo B.X) (hiN (AbcNumberFields.LiftsT.eta s) s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.inc_dist] at unclip
    rw [th]
    linarith [dist_triangle zb (S.inc (yo B.X ⊞₂ hiN (AbcNumberFields.LiftsT.eta s) s.lam • S.T.G j E)) (S.inc (yo B.X ⊞₂ y)), he E hE,
      (mesh r hr').2]
end AbcFoundations.JetTheory
