module
public import AbcConjecture.Foundations.WittJets.ExactJets.TileCurves.Curve
import all AbcConjecture.Foundations.JetTheory.LiftCurves.TwoGradings
import all AbcConjecture.Foundations.JetTheory.LiftCurves.CurveBounds

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.Tile
open HCone Hadamard JetTheory LiftCurves
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j} [W.IsDense]
  {O : InvMember D η l G} (h : JetTheory.Par p η l) (hG : Good D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : UniformVariablePoint W (j + 1)}

abbrev eX (p j : ℕ) : NameSampleSpace → ZMod (p ^ (j + 1)) := fE (fr (1 : FinitaryGLZModPow p j) 0)
abbrev eY (p j : ℕ) : NameSampleSpace → ZMod (p ^ (j + 1)) := fE (fr (1 : FinitaryGLZModPow p j) 1)

theorem lineVariable_zero (X Y : NameSampleSpace → ZMod (p ^ (j + 1))) : planeLine X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  simp [planeLine]
theorem lineVariable_one (X Y : NameSampleSpace → ZMod (p ^ (j + 1))) :
    planeLine X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  simp [planeLine, ZMod.val_one]
theorem direction_zero_eq_reduceVecModP : dE j ((0 : ZMod p) : OnePoint (ZMod p)) = reduceVecModP (fr (1 : FinitaryGLZModPow p j) 0) := by simp [dE, LiftCurves.dl, planeLine₂]

include h hG
theorem curveA (hq : O.Lift c γ q) {s : OnePoint (Kb p)} (hs : s ∉ nodes3 p ∨ ∃ t, rat p t = s) :
    let z := labelsAtZeroOneInfty (q (eX p j)) (q (fun ω => eX p j ω + eY p j ω) ⊞₂ c • G.up (j + 1) (eY p j)) (q (eY p j))
    hInf p (nodes3 p) z s ∈ FrameConeClosure G 1 ∧ O.gr (hInf p (nodes3 p) z s) = bandCurve O γ s ⊞₂ (c + c) • V' O 1 := by
  have mid := lab_dE_labF h hG hq (g := 1) rfl (1 : ZMod p)
  rw [framePairLabel, lab, lineVariable_one] at mid
  exact curve h hG hq.prof rfl (direction_zero_eq_reduceVecModP (p := p) ▸ lab_frameVector_zero_of_lift h hG hq 1) mid (lab_frameVector_one_of_lift h hG hq 1) (add_zero _)
    (by rw [zero_add]) hs

theorem curveB (hq : O.Lift c γ q) {s : OnePoint (Kb p)} (hs : s ∉ nodes3 p ∨ ∃ t, rat p t = s) :
    let z := labelsAtZeroOneInfty (q (eX p j) ⊞₂ c • G.up (j + 1) (eY p j)) (q fun ω => eX p j ω + eY p j ω) (q (eY p j))
    hInf p (nodes3 p) z s ∈ FrameConeClosure G 1 ∧ O.gr (hInf p (nodes3 p) z s) = bandCurve O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, f⟩ := exists_lineFrame (1 : FinitaryGLZModPow p j) (1 : ZMod p)
  have mid := lab_dE_labF h hG hq (g := g) f.span (0 : ZMod p)
  have fst := lab_frameVector_zero_of_lift h hG hq g
  have snd := lab_frameVector_one_of_lift h hG hq g
  rw [framePairLabel, lab, lineVariable_zero] at mid
  rw [f.line, f.bar₀, lineVariable_one] at fst
  rw [f.coline, f.bar₁] at snd
  exact curve h hG hq.prof f.span mid fst snd (add_zero _) (by rw [add_zero]) hs

theorem gr_tileFiber (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (eX p j) ⊞₂ q (eY p j)) ⊞₂ framePairLabel q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ FrameConeClosure G 1 ∧
      O.gr u = O.Z.F (γ + γ) (dE j s) ⊞₂ O.Z.F γ (dE j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  have flat : framePairLabel q q 1 (s : OnePoint (ZMod p)) = q (eX p j) ⊞₂ q (eY p j) := by
    simpa only [nsmul_eq_mul, framePairLabel, lab, planeLine, colineVar] using
      (hq.mono h hG hq le_rfl fun _ _ => le_rfl).nsmul hq.isNormalPoint₂.eqv hq.isNormalPoint₂.eqv s.val (unif_fr_pair 1)
  obtain ⟨mem, gr⟩ := label_pair_inU_and_image h hG hq hq 1 (s : OnePoint (ZMod p))
  obtain ⟨mem', gr'⟩ := gr_framePairLabel_smul_up h hG hq 1 (s : OnePoint (ZMod p))
  have ind := indep_line (indep_fr (1 : FinitaryGLZModPow p j)) (s : OnePoint (ZMod p))
  have d₀ := ind.ne_zero 0
  have d₁ := ind.ne_zero 1
  have F₀ := O.perp_F h hG 1 hq.prof d₀
  have bands := (prod_cones (isCone_line O.Z d₀) (isCone_line O.Z d₁)
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact O.Z.inner_F_F_eq_zero_of_linearIndependent ha hb ind)
    ⟨γ, hq.prof, rfl⟩ ⟨γ, hq.prof, rfl⟩ ⟨γ, hq.prof, rfl⟩ (isCone_line O.Z d₁).zero).2.2
  have prod := (O.prod_perp h hG ((O.cone_perp h hG 1).box _ F₀ _ (O.perp_F h hG 1 hq.prof d₁)) F₀ c c c c).2
  rw [box_zero, box_zero, ← O.Z.F_add hq.prof hq.prof d₀] at bands
  rw [← smul_box, smul_box_smul] at prod
  rw [← flat]
  refine ⟨InFrameCone₂.mem_frameConeClosure_of_inFrameCone (mem.box h hG mem'), ?_⟩
  rw [O.gr_box h hG (InFrameCone₂.mem_frameConeClosure_of_inFrameCone mem) (InFrameCone₂.mem_frameConeClosure_of_inFrameCone mem'), gr, gr', box_comm _ (c • V' O 1), box_comm _ (c • V' O 1)]
  exact prod.trans ((box_comm _ _).trans (congrArg (· ⊞₂ _) bands))

theorem dist_chi (s : ZMod p) :
    let γ := (lo η l).toNNReal • windowIndicator η l
    dist (chi O γ 1 (nodesF p) s) (O.Z.F (γ + γ) (dE j s) ⊞₂ O.Z.F γ (dE j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * wd η := by
  intro γ
  have hγ : IsBoundedBorelProfile p γ := (isBoundedBorelProfile_windowIndicator η l).smul _
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * windowIndicator η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (lo_pos h).le]
  have three : 2 * Real.exp (wd η) ≤ (nodesF p).card * ((1 : ℝ≥0) : ℝ) := by
    rw [card_nodesF]
    push_cast
    linarith [h.wd_le.2.2, h.η4]
  have prof := profile_a h le_rfl three eγ
  have ind := indep_line (indep_fr (1 : FinitaryGLZModPow p j)) (s : OnePoint (ZMod p))
  have on := isBoundedBorelProfile_onLine hγ (nodesF p).card
  have off := isBoundedBorelProfile_offLine hγ
  have size : 0 ≤ η * l := mul_nonneg h.η0.le (by linarith [h.l2])
  have w0 : 0 ≤ wd η := by linarith [h.wd_le.1, h.η0]
  have near : ∀ μ, |(μ - lo η l) * windowIndicator η l μ| ≤ η * l * windowIndicator η l μ := fun μ => by
    by_cases hw : μ ∈ win η l
    · rw [windowIndicator_of_mem hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (sub_nonneg.2 hw.1.le)]
      have := hw.2
      rw [hi] at this
      rw [lo]
      linarith
    · simp [windowIndicator_of_notMem hw]
  have b₀ := dist_F_le O.Z (O.law h hG) h (ind.ne_zero 0) on (hγ.add hγ) size fun μ _ => by
    refine (near μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    rw [(prof μ).2.1, Pi.add_apply, NNReal.coe_add, eγ, card_nodesF]
    push_cast
    ring
  have b₁ := dist_F_le O.Z (O.law h hG) h (ind.ne_zero 1) off hγ size fun μ _ => by
    refine (near μ).trans_eq' (congrArg _ ?_)
    rw [(prof μ).2.2, eγ]
    push_cast
    ring
  rw [chi_eq hγ 1 _ (fun μ _ => (prof μ).1)]
  refine (dist_plane O.Z ind on off (hγ.add hγ) hγ).trans_le
    ((add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt w0]
  ring

theorem dist_tileFiber (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • windowIndicator η l) q) (s : ZMod p) :
    let y : UniformVariablePoint W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (hInf p (nodes3 p) (labelsAtZeroOneInfty (q (eX p j)) (q (fun ω => eX p j ω + eY p j ω) ⊞₂ y (eY p j)) (q (eY p j)))
      (rat p s)) ((q (eX p j) ⊞₂ q (eY p j)) ⊞₂ framePairLabel q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * wd η := by
  obtain ⟨mem, gr⟩ := curveA h hG hq (.inr ⟨(s : OnePoint (ZMod p)), rfl⟩)
  obtain ⟨mem', gr'⟩ := gr_tileFiber h hG hq s
  have T := two O h hG 1
  intro y
  rw [← O.gr_dist h hG mem mem', gr, gr', bandCurve_rat, T.dist_box (kept_chi h hG hq.prof 1 _ _)
    (T.both_box (kept_F O h hG 1 (hq.prof.add hq.prof) (dl_frame_ne_zero _ _)) (kept_F O h hG 1 hq.prof (dl_frame_ne_zero _ _)))]
  exact dist_chi h hG s

end AbcFoundations.WittJets.Tile
