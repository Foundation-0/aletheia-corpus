module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.Splitting

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.ForeignWeight
open HCone Hadamard JetTheory JetTheory.CutLift
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {η l η' l' : ℝ} {D : Digits W} {G : UniformVariablePoint W j}
variable {γp γm : ℝ → ℝ≥0} {S : Set ℝ}

theorem curveProfiles_pos (hb : CurveProfiles p η' l' γp γm) (h' : JetTheory.Par p η' l') (hA : win η' l' ⊆ S) (i : ℕ) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    levelDigitProfile η l j (three p l') (S.indicator γp) i μ - theta η' l' = levelDigitProfile η l j (WindowUpperEndNNReal η' l') (psi η' l') i μ ∧
      levelDigitProfile η l j (three p l') (S.indicator γm) i μ - theta η' l' = levelDigitProfile η l j (WindowUpperEndNNReal η' l') 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have plus : S.indicator γp μ - theta η' l' = psi η' l' μ := by
    by_cases hS : μ ∈ S
    · rwa [Set.indicator_of_mem hS]
    · have z : psi η' l' μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hS (hA ((h'.psi_le μ).2.1 e)))
      simp [hS, z]
  have minus : S.indicator γm μ - theta η' l' = 0 := by
    by_cases hS : μ ∈ S <;> simp [hS, tsub_eq_zero_of_le v₁]
  rw [three_eq h']
  by_cases hw : μ ∈ win η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [levelDigitProfile, windowIndicator, ite_apply, hw, lt, lt.ne]
    · simp [levelDigitProfile, windowIndicator, ite_apply, hw, plus, minus]
    · simp [levelDigitProfile, windowIndicator, ite_apply, hw, gt.ne', gt.not_gt]
  · by_cases i₀ : i = 0 <;> simp [levelDigitProfile, windowIndicator, ite_apply, hw, i₀, plus, minus]

variable [W.IsDense]
variable (D) in
theorem curveProfiles_digits (hb : CurveProfiles p η' l' γp γm) (h : JetTheory.Par p η l) (hS : MeasurableSet S) (c : ℝ≥0)
    {X Y : NameSampleSpace → ZMod (p ^ (j + 1))} (hE : Unif (pair X Y)) :
    c • DigitModelSum D η l j X Y ⊞₂ digitModelCurve D η l j (S.indicator fun _ => l'.toNNReal) (NodesZeroTwoThree p) X Y (6 : ZMod p) =
      dg D η l j c (S.indicator γp) (pl 1 6 X Y) ⊞₂ dg D η l j c (S.indicator γm) (pl 1 2 X Y) := by
  have hw : MeasurableSet (win η l) := measurableSet_Ioo
  have uA := uniform_carryFreeForm one_ne_zero 6 hE
  have e : pl (-4) 1 Y (pl 1 6 X Y) = pl 1 2 X Y := funext fun ω => by
    simp only [pl, Equiv.apply_symm_apply]
    congr 1
    module
  have uA' := uniform_carryFreeForm (neg_ne_zero.2 (four_ne h)) 1 (unif_swap uA)
  rw [e] at uA'
  have uB := unif_swap uA'
  obtain ⟨u, u', -⟩ := unif_pair_iff.1 uB
  let ω : ℕ → ℝ → ℝ≥0 := fun i => if i < j then windowIndicator η l else 0
  have hω : ∀ i, IsBoundedBorelProfile p (ω i) := fun i => by
    dsimp only [ω]
    split_ifs
    exacts [isBoundedBorelProfile_windowIndicator η l, IsBoundedBorelProfile.const 0]
  have one : ∀ {m : ℕ} {a : ℝ → ℝ≥0}, IsBoundedBorelProfile p a → ∀ i, IsBoundedBorelProfile p (if i = m then a else 0) := fun ha i => by
    split_ifs
    exacts [ha, IsBoundedBorelProfile.const 0]
  have prof : ∀ a : ℝ → ℝ≥0, levelDigitProfile η l j c a = c • ω +
      ((fun i => if i = 0 then a * (1 - windowIndicator η l) else 0) + fun i => if i = j then a * windowIndicator η l else 0) := fun a => by
    funext i
    rw [levelDigitProfile, add_assoc]
    simp [ω]
  have V : DigitModelSum D η l j X Y = digitSum D (j + 1) ω (pl 1 6 X Y) ⊞₂ digitSum D (j + 1) ω (pl 1 2 X Y) := by
    rw [DigitModelSum, LevelAuxiliaryPoint, digitSum_up j.le_succ (fun _ => isBoundedBorelProfile_windowIndicator η l) (unif_pair_iff.1 hE).1,
      digitSum_up j.le_succ (fun _ => isBoundedBorelProfile_windowIndicator η l) (unif_pair_iff.1 hE).2.1,
      ← digitSum_shear D hω hω (fun _ _ _ => le_rfl) hE one_ne_zero 6, box_comm, box_comm (digitSum D _ ω (pl 1 6 X Y)),
      ← e, digitSum_shear D hω hω (fun _ _ _ => le_rfl) (unif_swap uA) (neg_ne_zero.2 (four_ne h)) 1]
  have p₁ := hb.hp.indicator (hS.diff hw)
  have p₂ := hb.hm.indicator (hS.diff hw)
  have p₃ := hb.hp.indicator (hS.inter hw)
  have p₄ := hb.hm.indicator (hS.inter hw)
  have hc : ∀ i, IsBoundedBorelProfile p ((c • ω) i) := fun i => (hω i).smul c
  have add : ∀ {γ δ : ℕ → ℝ → ℝ≥0}, (∀ i, IsBoundedBorelProfile p (γ i)) → (∀ i, IsBoundedBorelProfile p (δ i)) → ∀ i, IsBoundedBorelProfile p ((γ + δ) i) :=
    fun hγ hδ i => (hγ i).add (hδ i)
  rw [dg, dg, prof, prof]
  simp only [indicator_mul_windowIndicator]
  rw [(two_add D hc hc (add (one p₁) (one p₃)) (add (one p₂) (one p₄)) uB).1,
    (two_add D (one p₁) (one p₂) (one p₃) (one p₄) uB).1,
    (digitSum_add hω hω c u).2.1, (digitSum_add hω hω c u').2.1, ← smul_box, ← V,
    digitSum_single₂ D j.succ_pos _ u, digitSum_single₂ D j.succ_pos _ u', digitSum_single₂ D j.lt_succ_self _ u,
    digitSum_single₂ D j.lt_succ_self _ u', digitModelCurve, (indicator_mul_windowIndicator _ _).1, (indicator_mul_windowIndicator _ _).2,
    hb.curve_six_eq_band_box_band D (hS.diff hw) (uniform_digit_pair hE j.succ_pos), hb.curve_six_eq_band_box_band D (hS.inter hw) (uniform_digit_pair hE j.lt_succ_self),
    digit_comp_pl _ _ _ _ j.succ_pos, digit_comp_pl _ _ _ _ j.succ_pos, digit_comp_pl _ _ _ _ j.lt_succ_self, digit_comp_pl _ _ _ _ j.lt_succ_self]
  rfl

variable {O : InvMember D η l G} (h : JetTheory.Par p η l) (hG : Good D η l j G)
include h hG
theorem curve (hb : CurveProfiles p η' l' γp γm) (hS : MeasurableSet S) {x : UniformVariablePoint W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) {g : FinitaryGLZModPow p j} (hg : Base g) :
    Curve O (three p l') (S.indicator γp) (S.indicator γm) (hR p (NodesZeroTwoThree p)
      (lab x (fun E => l'.toNNReal • G.up (j + 1) E) (fE (fr g 0)) (fE (fr g 1))) (6 : ZMod p)) := by
  have hE := unif_plane g zero_ne_one
  have ny := isNormalPoint_smul (O.lift_G h hG).isNormalPoint₂ l'.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), Fix (pair (fE (fr g 0)) (fE (fr g 1)))
      (lab x (fun E => l'.toNNReal • G.up (j + 1) E) (fE (fr g 0)) (fE (fr g 1)) v) := fun v =>
    (fix_pair hx.isNormalPoint₂.eqv ny.eqv (unif_line hE v).1).mono (unif_line hE v).2.1
  refine ⟨((fibCone_fix _).fib _ _ _ fun v _ => fix v).mono hg.funOf, inFrameCone_of_frameSpan_eq h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := InFrameCone.fib h hG (NodesZeroTwoThree p) (fun v _ => (hx.label_inU_and_image h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [indicatorWeight_pair zero_ne_one, three, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.gr_rationalNodeFiber h hG, hb.curve _ _ _ _ (indep_fr g zero_ne_one) S hS, hg.line_six, hg.line_two,
      gr_V O h hG g zero_ne_one, VB_eq_of_span_frame_eq h hG g 1 _ _ hg.sp, ← gr_V O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.label_curve_near_digitModel h hG hE (NodesZeroTwoThree p) (card_nodesZeroTwoThree h).ge (six_notMem h)).1
    have n₂ := chart_two D (by linarith [h.p7]) hE (isUnit_linePairMatrix h)
      (isBoundedBorelProfile_levelDigitProfile (η := η) (l := l) (j := j) (ϱ := three p l') (hb.hp.indicator hS))
      (isBoundedBorelProfile_levelDigitProfile (η := η) (l := l) (j := j) (ϱ := three p l') (hb.hm.indicator hS))
    have e := (residueRay_frame_invariant (W := W) (unif_vec hE) _ (isUnit_linePairMatrix h)).1
    rw [XiV, XiV, finsetBox_fin_two, finsetBox_fin_two, hg.lin_zero, hg.lin_one] at e
    rw [curveProfiles_digits D hb h hS _ hE, XiV, finsetBox_fin_two] at n₁
    rw [hg.lin_zero, hg.lin_one] at n₂
    simp only [linePairMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, digit_one, digit_val₂] at n₂
    rw [xi₂, e]
    exact near_trans n₁ (near_symm n₂)
  · obtain ⟨-, uA, iA⟩ := unif_pair_iff.1 (unif_three (p := p) (j := j))
    have i := iA.mono hg.funOf fun _ _ e => e
    have u₃ := unif_pair_iff.2 ⟨hE, uA, i⟩
    obtain ⟨uX, -, iX⟩ := unif_pair_iff.1 (u₃.comp (balanced_equiv (Equiv.prodAssoc _ _ _)) :
      Unif (pair (fE (fr g 0)) (pair (fE (fr g 1)) (vE p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := exists_shear uX iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, fE (fr g 0) (τ.1.symm ω) = fE (fr g 0) ω + vE p j 2 ω := congrFun t₁
    have tY : ∀ ω, fE (fr g 1) (τ.1.symm ω) = fE (fr g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have tA : variableMap₂ τ (vE p j 2) = vE p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, tA, ?_⟩
    · rw [hg.vE_zero_eq_frame_add_six_mul]; funext ω; simp only [Function.comp_apply, tX, tY]; ring
    · rw [hg.vE_one_eq_frame_add_two_mul]; funext ω; simp only [Function.comp_apply, tX, tY]; ring
    rw [box_comm, three, ← rationalNodeFiber_box_smul_FZ uA i.symm _ _ fun v _ => fix v]
    refine (fibCone_fixed {τ}).fib _ _ _ (fun v hv _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨uL, fL, -⟩ := unif_line hE (s : OnePoint (ZMod p))
    obtain ⟨uL₁, uL₂, -⟩ := unif_pair_iff.1 uL
    have tL : variableMap₂ τ (planeLine (fE (fr g 0)) (fE (fr g 1)) (s : OnePoint (ZMod p))) =
        fun ω => planeLine (fE (fr g 0)) (fE (fr g 1)) (s : OnePoint (ZMod p)) ω + vE p j 2 ω := by
      funext ω; simp only [planeLine, Function.comp_apply, tX, tY]; ring
    rw [e, Function.Embedding.coeFn_mk, lab, g_box, g_box, hx.isNormalPoint₂.eqv τ _ uL₁, ny.eqv τ _ uL₂, smul_comm, smul_varFiltration τ uA.1,
      tA, tL, show variableMap₂ τ (colineVar (fE (fr g 0)) (fE (fr g 1)) (s : OnePoint (ZMod p))) = _ from funext tY,
      box_comm (x _), box_comm (x _)]
    exact shift_beside hx.isNormalPoint₂.eqv hx.le (unif_pair_iff.2 ⟨uL, uA, i.mono fL fun _ _ e => e⟩) (ny.inN _ uL₂)
      (ny.eqv.fix uL₂)

end AbcFoundations.WittJets.ForeignWeight
