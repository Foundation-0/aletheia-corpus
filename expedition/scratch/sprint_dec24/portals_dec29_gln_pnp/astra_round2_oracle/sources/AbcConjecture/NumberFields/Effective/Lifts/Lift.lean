module
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime
import AbcConjecture.Foundations.JetTheory.Lifts.Averaging.RandomTranslates
import AbcConjecture.Foundations.JetTheory.Lifts.Averaging.ShiftedFiber
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.UniformShifts
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps
import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite
public import AbcConjecture.NumberFields.Effective.Lifts.Scale
public import AbcConjecture.NumberFields.Effective.Lifts.Lift.GroupAverage
public import AbcConjecture.NumberFields.Effective.Lifts.Lift.FiberAtSix
public import AbcConjecture.NumberFields.Effective.Lifts.Lift.Word
public import AbcConjecture.NumberFields.Effective.Lifts.Operations.Clipping
public import AbcConjecture.NumberFields.Effective.Lifts.Variables
public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.Lifts.LiftLevel]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {Wb : ResData p} {lam η : ℝ} (S : Site Wb n lam η)
end Inc
namespace IsLift
variable {s : Sc} {𝒮 : Fam A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : PrimeWindow₂ C₀ s.J, (NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : NameSampleSpace → ℤ}
end IsLift
private theorem _root_.AbcNumberFields.Lifts.ev_log_card (n C₀ : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ p : PrimeWindow₂ C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [AbcNumberFields.Lifts.ev_lam (n * (C₀ + 1)) 1 (AbcNumberFields.Lifts.mul_add_one_le_T n C₀) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_pos,
    AbcNumberFields.Lifts.ev_J_ge 2 (AbcNumberFields.Lifts.T_num (by norm_num))] with s hl ⟨ht, _, hJ⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * s.t) := by gcongr; exact this
    _ = n * (C₀ + 1) * s.t ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans hJ
set_option linter.unusedVariables false in
theorem _root_.AbcNumberFields.Lifts.lift_near (h₀ : 10 ≤ C₀) (c : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] (hbe0 : 4 * c + 5 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (𝒮 : Fam A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : NameSampleSpace → ℤ), (∀ p, Eqv (x p) ∧ ShiftLe (x p) (FZ (𝒮 p).W)) → Fit s n C₀ V' →
    pr (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → IsLift 𝒮 ς e y x V → IsLift 𝒮 ς (e + s.ti c) y x V' := by
  filter_upwards [AbcNumberFields.Lifts.ev_fano (c + 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_log_card n C₀,
    AbcNumberFields.Lifts.ev_J_ge 4 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_lam_ge 4 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone]
    with s fano card hJ hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx fit hVV' h
  clear hbe0
  refine Most.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, unif, near⟩ := fit.2 p
  have j0 : 0 ≤ s.J⁻¹ := by positivity
  have j4 : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : Hat s E₀ V := by
    refine ⟨unif, (LocalPeriod.prob_le_add near hVV' fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, rs, rs, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left j4 (pow_nonneg j0 4)]
  have apart : pr (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (LocalPeriod.prob_le_add near hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left j4 (pow_nonneg j0 4), mul_le_mul_of_nonneg_left j4 (pow_nonneg j0 3),
        pow_nonneg j0 3]
  have half : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ j0 j4 3).trans (by norm_num)
  have le : LeUpToDist 0 (x p) fun E => (1 : ℝ≥0) • FZ (𝒮 p).W E := by simpa only [one_smul] using le_iff.1 (hx p).2
  have move := mod_near (hx p).1 le unif hE.1 apart half
  have cost := (fano _ _ (pow_nonneg j0 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [Site.inc_dist]
  refine move.trans (le_trans ?_ cost)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.AbcNumberFields.Lifts.eventually_exists_isRat_isLift_clip (c : ℕ)
    (hbe0 : 4 * c + 5 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (𝒮 : Fam A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : NameSampleSpace → ℤ),
    (∀ p E, Unif E → HasSubGaussianMoments (x p E) ∧ nrm (x p E) ≤ 1 ∧ (x p E).mean = 0) → Fit s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → IsLift 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ IsLift 𝒮 ς (e + s.ti c) y' x V := by
  filter_upwards [AbcNumberFields.Lifts.eventually_dist_clip_le₃ (c + 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.Fit_hat,
    AbcNumberFields.Lifts.eventually_primeCount_pos₂ h₀,
    AbcNumberFields.Lifts.ev_t 100 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_pos,
    AbcNumberFields.Lifts.eventually_mul_pow_mul_ti_le 2 0 0 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone]
    with s clip hat hn ht ⟨_, tl, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx fit hς he hy h
  clear hbe0
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √s.t ≤ s.t := by
    have : 10 ≤ √s.t := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ s.t by linarith)]
  have near : ∀ p E, Unif E → dist (A.reduceFiltration p.1 y) ((𝒮 p).inc (x p E)) ≤ e →
      dist (A.reduceFiltration p.1 (y.clip a)).ctr ((𝒮 p).inc (x p E)) ≤ e + s.ti (c + 1) ∧
        |(y.clip a).mean| ≤ e + s.ti (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (tl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (Fil.lipschitzWith_one_clip a).dist_le_mul (A.reduceFiltration p.1 y) ((𝒮 p).inc (x p E))
    rw [← Site.inc_dist, Site.inclusion_clip₂, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← Arith.reduceFil_clip] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := dist_centered_le (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.reduceFiltration p.1 (y.clip a))
      (((𝒮 p).inc_mean _).1.trans mean)
    rw [Arith.reduceFil_mean] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := Most.exists_good h hς hn
  obtain ⟨E, hE⟩ := hat fit p
  have mean := (near p E hE.1 (hp E hE)).2
  have half : s.ti (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.ti, Sc.ti, pow_zero] at small
    rw [Sc.ti, Sc.ti] at this
    rw [Sc.ti]
    linarith
  refine ⟨_, (hy.clip hA a).mono (by linarith) le_rfl, Most.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.reduction_center₂]
  exact (near p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem _root_.AbcNumberFields.Lifts.op_proj (c : ℕ)
    [AbcNumberFields.Lifts.Bd (C : ℝ)] (hbe0 : 30 * c + 49 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (𝒮 : Fam A n C₀ s) {Γ : Type} (Z : NameSampleSpace → Γ) (v : A.M.F)
    (R B : ℝ) (vo : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (prZ Z v) ≤ s.ti c ∧ Most (s.ti c) fun p =>
      dist (A.reduceFiltration p.1 w) ((𝒮 p).inc (prZ Z (vo p))) ≤ dist (A.reduceFiltration p.1 v) ((𝒮 p).inc (vo p)) + s.ti c) := by
  obtain ⟨C', eqn1, hC'⟩ := AbcNumberFields.Lifts.op_mean hA h₀ (c + 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    AbcNumberFields.Lifts.eventually_mul_pow_mul_ti_le 3 0 c (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_lam_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B vo hZ hv hR hB
  clear hbe0 eqn1
  rw [pow_zero, mul_one, add_zero] at small
  have τ0 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.ev_stabOn hZ v τ0).and
    (eventually_all.2 fun p => Lift.ev_stabOn hZ (vo p) τ0)).exists
  have := Lift.finite_stabOn Z I
  obtain ⟨w, hw, near, nearP⟩ := mean (Lift.stabOn Z I) v R B hv (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add near hI).trans (by linarith)),
    nearP.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.lipschitz_dist_subgroupProj_le (Lift.stabOn Z I) (A.reduceFiltration p.1 v) ((𝒮 p).inc (vo p))
  have h₃ := hIP p
  rw [← Site.inc_dist, Site.inc_proj] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.AbcNumberFields.Lifts.cop (c : ℕ)
    [AbcNumberFields.Lifts.Bd (C : ℝ)] (hbe0 : 30 * c + 79 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (𝒮 : Fam A n C₀ s) (v : A.M.F) (R B : ℝ) (vo : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → Most (s.ti c) fun p =>
      nrm (pr0 (vo p)) ≤ dist (A.reduceFiltration p.1 v) ((𝒮 p).inc (vo p)) + s.ti c := by
  obtain ⟨C', eqn1, hC'⟩ := AbcNumberFields.Lifts.op_proj (n := n) hA h₀ (c + 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  filter_upwards [hC',
    AbcNumberFields.Lifts.eventually_mul_pow_mul_ti_le 2 0 c (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_lam_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B vo hv hR hB
  clear hbe0 eqn1
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, near, nearP⟩ := proj 𝒮 (fun _ => ()) v R B vo ⟨∅, fun _ _ _ => rfl⟩ hv
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [proj_const_eq_projInvariant, (inInvariantPolarCone_iff v).1 (inInvariantPolarCone_of_mean_eq_zero₂ hv.mean)] at near
  refine nearP.mono (anti c.le_succ) fun p h => ?_
  rw [proj_const_eq_projInvariant] at h
  have := dist_triangle_left ((𝒮 p).inc (pr0 (vo p))) 0 (A.reduceFiltration p.1 w)
  rw [← nrm, ← nrm, ((𝒮 p).inc_mean _).2, (mean_reduction_and_norm_reduction p.1 w).2, nrm.eq_1 w] at this
  linarith
theorem _root_.AbcNumberFields.Lifts.word_Q (c : ℕ)
    [AbcNumberFields.Lifts.Bd (C : ℝ)] (hbe0 : 36 * c + 183 ≤ AbcNumberFields.Lifts.LiftLevel.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (𝒮 : Fam A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (zo : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, Fix (pair B.X B.Y) (zo p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧ dist w (prZ B.X w) ≤ s.ti c ∧
      nrm w ≤ 3 * nrm z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ Most (s.ti c) fun p =>
        let e := 3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).inc (zo p)) + 20
        let u := cQ (thetaNNReal s.eta s.lam) B (zo p)
        dist (B.g 6 • A.reduceFiltration p.1 w) ((𝒮 p).inc (prZ B.X6 u)) ≤ e ∧ nrm (pr0 u) ≤ e ∧ nrm (pr0 (prZ B.X6 u)) ≤ e) := by
  obtain ⟨C₁, eqn1, pre⟩ := AbcNumberFields.Lifts.op_six_neg hA h₀ (c + 3) (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  obtain ⟨C₂, eqn2, proj⟩ := AbcNumberFields.Lifts.op_proj (n := n) hA h₀ (c + 3) (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    AbcNumberFields.Lifts.cop (n := n) hA h₀ (c + 3) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_seven_le h₀,
    AbcNumberFields.Lifts.ev_lam_ge 18 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_lam 1 2 (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_t 1 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_J 3 m (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_J_ge 2 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_mul_pow_mul_ti_le 5 0 c (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone]
    with s pre proj cop seven hl tl ht hm hJ small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D zo hq hq' ent hz hR hD fix
  clear hbe0 eqn1 eqn2
  have h1 : 1 ≤ s.lam := by linarith
  have pw : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have τ1 : s.ti (c + 3) ≤ 1 := by simpa [Sc.ti] using anti (Nat.zero_le (c + 3))
  have τc : 5 * s.ti (c + 3) ≤ s.ti c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨pw (by omega), pw (by omega), by positivity⟩
  have low : 18 ≤ s.lam * s.t ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * s.t ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), pw (show c + 1 ≤ c + 2 by omega), pw (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left tl (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.entropy_coordinateRestriction B hq hq'] at ent ⊢
  obtain ⟨v, ratv, nrmv, nearv⟩ := pre (fun i => B.g (n3 i) • z) R D B.I (thetaNNReal s.eta s.lam) (fun _ => hz.g hA _)
    (hR.trans (pw (by omega))) hD ent (Lift.thetaNNReal_le_two_mul (by linarith))
  obtain ⟨u, ratu, nearu, nearuP⟩ := proj 𝒮 (CoordinateRestriction₂ B.I) v _ _ (fun p => hZ p.1 (fun i => (n3 i : ℤ))
    (fun i => B.g (n3 i) • zo p) 6 ⊞₂ thetaNNReal s.eta s.lam • negCoordinateFiltration (𝒮 p).W B.I) (uniform_coordinateRestriction _).1 ratv (by linarith)
    (by linarith)
  have loc6 : Loc B.X6 := Loc.variableMap₅ ⟨_, dependsOn_coord q B.lX⟩ _
  obtain ⟨w, ratw, nearw, nearwP⟩ := proj 𝒮 B.X6 u _ _ (fun p => cQ (thetaNNReal s.eta s.lam) B (zo p)) loc6 ratu
    (by linarith) (by linarith)
  have copu := cop 𝒮 u _ _ (fun p => cQ (thetaNNReal s.eta s.lam) B (zo p)) ratu (by linarith) (by linarith)
  have copw := cop 𝒮 w _ _ (fun p => prZ B.X6 (cQ (thetaNNReal s.eta s.lam) B (zo p))) ratw (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (ratw.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((nearv.and nearuP).and nearwP).and copu).and copw).mono (by linarith) ?_⟩
  ·
    have cc := (cone_fix (X := A.M.F) B.X6).1.cconv (cone_fix B.X6).2
    rw [← _root_.dist_smul (B.g 6), renaming_smul_proj, smul_inv_smul]
    exact ((Hadamard.dist_proj_le cc w (Hadamard.proj_mem cc u)).trans nearw).trans (by linarith [pos (c + 3)])
  · have gn : ∀ (g : Ren) (y : A.M.F), nrm (g • y) = nrm y := fun g y => by
      rw [nrm, nrm, ← _root_.dist_smul g y, g_zero]
    have h₁ := Lift.norm_fixedProj_le B.X6 u
    have h₂ := Lift.norm_fixedProj_le (CoordinateRestriction₂ B.I) v
    simp only [gn, Fin.sum_univ_three] at nrmv ⊢
    unfold nrm at h₁ h₂ nrmv ⊢
    linarith [dist_triangle w (prZ B.X6 u) 0, dist_triangle u (prZ (CoordinateRestriction₂ B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).inc (B.g (n3 i) • zo p)
    rw [← Lift.shadow_eq_fixedProj B hq hq' (seven p) _ (fix p), Site.inc_box, Site.inc_smul, Site.inclusion_negCoordinateFiltration,
      Site.inclusion_integerNodeFiber _ (threeNodes_injective_algebraicClosure (seven p))] at h₂
    have lab : ∀ g : Ren, dist (A.reduceFiltration p.1 (g • z)) ((𝒮 p).inc (g • zo p)) = dist (A.reduceFiltration p.1 z) ((𝒮 p).inc (zo p)) :=
      fun g => by rw [reduction_smul, Site.inc_act, _root_.dist_smul]
    simp only [lab, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [reduction_smul, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end AbcFoundations.JetTheory
