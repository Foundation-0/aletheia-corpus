module

public import AbcConjecture.Foundations.JetTheory.DigitChart.Plane

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

private theorem dist_box_level {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : HCone.Par n n' a) (hb : HCone.Par n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + nrm n ^ 2 + 2 * (ip n a - ip n b) := by
  rw [dist_sq_eq, dist_sq_eq, nrm_box_sq, coneInner_comm _ b, HCone.Par.inner_box_of_parallel h ha hb, coneInner_comm b a, coneInner_comm n, coneInner_comm n]
  ring

variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense] {D : Digits W} {η l : ℝ}

private theorem isProfile_oneA (η l : ℝ) (_ : ℕ) : IsBoundedBorelProfile p (windowIndicator η l) := isBoundedBorelProfile_windowIndicator η l
private theorem isProf_one_sub_oneA (η l : ℝ) (_ : ℕ) : IsBoundedBorelProfile p (1 - windowIndicator η l) := (IsBoundedBorelProfile.const 1).sub (isBoundedBorelProfile_windowIndicator (p := p) η l).1

private theorem Cd_box_Yd_eq_FZ_and_inner_eq_zero {j : ℕ} {L : NameSampleSpace → ZMod (p ^ j)} (hL : Unif L) :
    LevelPoint₆ D η l j L ⊞₂ LevelAuxiliaryPoint D η l j L = FZ W L ∧ ip (LevelPoint₆ D η l j L) (LevelAuxiliaryPoint D η l j L) = 0 := by
  have cases : ∀ μ, windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := fun μ => by by_cases h : μ ∈ win η l <;> simp [windowIndicator, h]
  obtain ⟨add, -, prod⟩ := digitSum_add (D := D) (isProf_one_sub_oneA η l) (isProfile_oneA η l) 0 hL
  refine ⟨add.symm.trans ?_, prod.trans (Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_))⟩
  · rw [← digitSum_one (D := D) hL]
    refine congrArg (digitSum D j · L) (funext fun _ => funext fun μ => ?_)
    rcases cases μ with e | e <;> simp [e]
  · rcases cases μ with e | e <;> simp [e]

variable {n : ℕ} {E E' : NameSampleSpace → ZMod (p ^ (n + 1))} (hE : Unif (pair E E'))
private def carryFreeSum (E E' : NameSampleSpace → ZMod (p ^ (n + 1))) : NameSampleSpace → ZMod (p ^ (n + 1)) := flatLine E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem carryFreeSum_comm (E E' : NameSampleSpace → ZMod (p ^ (n + 1))) : carryFreeSum E E' = carryFreeSum E' E := by
  refine funext fun ω => (bijective_digits _).1 (funext fun i => ?_)
  refine (congrFun (digit_comp_flatLine E E' _ i.2) ω).trans (.trans ?_ (congrFun (digit_comp_flatLine E' E _ i.2) ω).symm)
  simp [planeLine, add_comm]

include hE
omit [W.IsDense] in
private theorem uniform_carryFreeSum : Unif (pair (carryFreeSum E E') E') ∧ Unif (pair (carryFreeSum E E') E) := by
  obtain ⟨h₁, h₂, ind⟩ := unif_pair_iff.1 hE
  exact ⟨unif_flatLine _ hE, carryFreeSum_comm E E' ▸ unif_flatLine _ (unif_pair_iff.2 ⟨h₂, h₁, ind.symm⟩)⟩

private theorem residueRay_carryFreeSum : XiV W _ ![E, E'] = XiV W _ ![carryFreeSum E E', E] := by
  obtain ⟨h₁, h₂, ind⟩ := unif_pair_iff.1 hE
  rw [carryFreeSum_comm]
  refine .trans ?_ ((sameLow_flatLine E' E (1 : ZMod p)).xiV (unif_two.2 (unif_pair_iff.2 ⟨h₂, h₁, ind.symm⟩))).symm
  rw [XiV, XiV, finsetBoxSum_fin_two, finsetBoxSum_fin_two, box_comm]
  rfl

private theorem exists_levelAuxiliaryPoint_opposite {𝒦 : Set W.M.F} (h𝒦 : IsDigitCone D ![E, E'] 𝒦) : ∃ Y', LevelAuxiliaryPoint D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, Fix E x → HCone.Par (LevelAuxiliaryPoint D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, HCone.Par (LevelAuxiliaryPoint D η l _ E') Y' x) ∧
    HCone.Par (LevelAuxiliaryPoint D η l _ E') Y' (LevelPoint₆ D η l _ (carryFreeSum E E')) := by
  obtain ⟨T, -, ind⟩ := exists_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_blk ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := unif_pair_iff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := unif_pair_iff.1 (uniform_carryFreeSum hE).1
  have h₃₁ := (unif_pair_iff.1 (uniform_carryFreeSum hE).2).2.2
  have nY : IsNormalPoint (LevelAuxiliaryPoint D η l (n + 1)) := isNormalPoint_digitSum (isProfile_oneA η l)
  have nC : IsNormalPoint (LevelPoint₆ D η l (n + 1)) := isNormalPoint_digitSum (isProf_one_sub_oneA η l)
  have ker : ∀ ω ω', pair E E' ω = pair E E' ω' ↔ pair (carryFreeSum E E') E' ω = pair (carryFreeSum E E') E' ω' := fun ω ω' => by
    have := (sameLow_flatLine E E' (1 : ZMod p)).ker ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, InInvariantPolarCone z ∧ B.LivesOnBlock z := fun z hz => ⟨h𝒦.inN z hz, ((h𝒦.fix z hz).mono (Z' := pair E E')
    fun ω ω' e => funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have mY : LevelAuxiliaryPoint D η l _ E ∈ 𝒦 ∧ LevelAuxiliaryPoint D η l _ E' ∈ 𝒦 := ⟨h𝒦.digitSum (isProfile_oneA η l) 0, h𝒦.digitSum (isProfile_oneA η l) 1⟩
  have mC : LevelPoint₆ D η l _ E ∈ 𝒦 ∧ LevelPoint₆ D η l _ E' ∈ 𝒦 := ⟨h𝒦.digitSum (isProf_one_sub_oneA η l) 0, h𝒦.digitSum (isProf_one_sub_oneA η l) 1⟩
  have mF : FZ W E ∈ 𝒦 := (Cd_box_Yd_eq_FZ_and_inner_eq_zero (D := D) (η := η) (l := l) h₁).1 ▸ h𝒦.flat.box _ mC.1 _ mY.1
  have mc := h𝒦.flat.box _ mF _ mC.2
  have sum : LevelAuxiliaryPoint D η l _ E' ⊞₂ (FZ W E ⊞₂ LevelPoint₆ D η l _ E') = B.top W := by
    rw [box_comm, h𝒦.flat.assoc mF mC.2 mY.2, (Cd_box_Yd_eq_FZ_and_inner_eq_zero h₂).1, hB.top, (varFiltration_pair h₁₂).1]
  obtain ⟨opp, -, -, keeps⟩ := cmp (on _ mY.2) (on _ mc) sum
  simp only [opp.keeps_iff] at keeps
  refine ⟨_, opp, fun x hx => (keeps x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (keeps x (on x hx).2).2 ?_, (keeps _ (((nC.eqv.fix h₃).mono fun ω ω' e =>
      congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge)).2 ?_⟩
  · have := coneInner_box_superadditive x (FZ W E) (LevelPoint₆ D η l _ E')
    rw [coneInner_comm x (LevelPoint₆ ..), N_var h₁₂.symm (nC.inN _ h₂) (nC.eqv.fix h₂) hx] at this
    rw [hB.top, (inner_FZ_pair_of_indep h₁₂ hx).1, coneInner_comm x (LevelAuxiliaryPoint ..), N_var h₁₂.symm (nY.inN _ h₂) (nY.eqv.fix h₂) hx]
    linarith
  · rw [← sum, h𝒦.flat.add _ mY.2 _ mc _ hx]
  ·
    obtain ⟨𝒦', h'⟩ := exists_digitCone D (unif_two.2 (uniform_carryFreeSum hE).1)
    have orth : ∀ {Z : NameSampleSpace → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (carryFreeSum E E') Z → Fix Z y →
        ip (LevelPoint₆ D η l _ (carryFreeSum E E')) y = 0 := fun h => N_var h (nC.inN _ h₃) (nC.eqv.fix h₃)
    have plane : LevelPoint₆ D η l _ (carryFreeSum E E') ⊞₂ LevelPoint₆ D η l _ E' = LevelPoint₆ D η l _ E ⊞₂ LevelPoint₆ D η l _ E' := by
      rw [LevelPoint₆, carryFreeSum]
      exact digitSum_plane _ hE (isProf_one_sub_oneA η l)
    have e₁ : ip (LevelPoint₆ D η l _ (carryFreeSum E E')) (B.top W) = nrm (LevelPoint₆ D η l _ (carryFreeSum E E')) ^ 2 := by
      have mC' : LevelPoint₆ D η l _ (carryFreeSum E E') ∈ 𝒦' := h'.digitSum (isProf_one_sub_oneA η l) 0
      have mY' : LevelAuxiliaryPoint D η l _ (carryFreeSum E E') ∈ 𝒦' := h'.digitSum (isProfile_oneA η l) 0
      have top : B.top W = FZ W (pair (carryFreeSum E E') E') :=
        hB.top.trans (varFiltration_congr (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
      rw [top, (inner_FZ_pair_of_indep h₃₂ (nC.eqv.fix h₃)).1,
        ← (Cd_box_Yd_eq_FZ_and_inner_eq_zero (D := D) (η := η) (l := l) h₃).1, h'.flat.add _ mC' _ mY' _ mC', coneInner_self,
        (Cd_box_Yd_eq_FZ_and_inner_eq_zero h₃).2, add_zero]
    have e₂ := coneInner_box_superadditive (LevelPoint₆ D η l _ (carryFreeSum E E')) (LevelAuxiliaryPoint D η l _ E) (LevelPoint₆ D η l _ (carryFreeSum E E') ⊞₂ LevelPoint₆ D η l _ E')
    have e₃ := coneInner_box_superadditive (LevelPoint₆ D η l _ (carryFreeSum E E')) (LevelPoint₆ D η l _ (carryFreeSum E E')) (LevelPoint₆ D η l _ E')
    rw [coneInner_self, orth h₃₂ (nC.eqv.fix h₂)] at e₃
    rw [orth h₃₁ (nY.eqv.fix h₁)] at e₂
    rw [e₁, orth h₃₂ (nY.eqv.fix h₂), ← (Cd_box_Yd_eq_FZ_and_inner_eq_zero (D := D) (η := η) (l := l) h₁).1, box_comm (LevelPoint₆ D η l _ E),
      h𝒦.flat.assoc mY.1 mC.1 mC.2, ← plane]
    linarith

private theorem le_dist_digits (c ϱ t : ℝ≥0) {x : W.M.F} (hx : Fix E x) :
    (nrm (c • LevelAuxiliaryPoint D η l _ E) - nrm x) ^ 2 + nrm (c • LevelPoint₆ D η l _ (carryFreeSum E E')) ^ 2 + nrm (ϱ • LevelAuxiliaryPoint D η l _ E') ^ 2 ≤
      dist ((c • LevelPoint₆ D η l _ (carryFreeSum E E') ⊞₂ (c • LevelAuxiliaryPoint D η l _ E ⊞₂ ϱ • LevelAuxiliaryPoint D η l _ E')) ⊞₂ t • XiV W _ ![E, E'])
        (x ⊞₂ t • XiV W _ ![E, E']) ^ 2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := unif_pair_iff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := unif_pair_iff.1 (uniform_carryFreeSum hE).1
  have h₃₁ := (unif_pair_iff.1 (uniform_carryFreeSum hE).2).2.2
  have nY : IsNormalPoint (LevelAuxiliaryPoint D η l (n + 1)) := isNormalPoint_digitSum (isProfile_oneA η l)
  have nC : IsNormalPoint (LevelPoint₆ D η l (n + 1)) := isNormalPoint_digitSum (isProf_one_sub_oneA η l)
  obtain ⟨𝒦, h𝒦⟩ := exists_digitCone D (unif_two.2 hE)
  obtain ⟨Y', opp, parE, par𝒦, parC⟩ := exists_levelAuxiliaryPoint_opposite (η := η) (l := l) hE h𝒦
  have opp := opp_smul opp ϱ
  have pC := (parC.smul c).smul_left ϱ
  have pY := ((parE _ (nY.eqv.fix h₁)).smul c).smul_left ϱ
  have pΞ := ((par𝒦 _ h𝒦.xiV).smul t).smul_left ϱ
  have px := (parE x hx).smul_left ϱ
  have pz := pC.box opp pY
  have orth : ∀ {Z : NameSampleSpace → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → Fix Z y → ip (ϱ • LevelAuxiliaryPoint D η l _ E') y = 0 :=
    fun h hy => by rw [coneInner_smul_left, N_var h.symm (nY.inN _ h₂) (nY.eqv.fix h₂) hy, mul_zero]
  have fC := (cone_fix _).1.smul c _ (nC.eqv.fix h₃)
  have fY := (cone_fix _).1.smul c _ (nY.eqv.fix h₁)
  rw [← HCone.Par.assoc opp pC pY, box_comm _ (t • _), ← HCone.Par.assoc opp pΞ pz, box_comm (t • _),
    dist_box_level opp (pz.box opp pΞ) (px.box opp pΞ), pz.inner_box_left_of_parallel opp pΞ, px.inner_box_left_of_parallel opp pΞ,
    pC.inner_box_left_of_parallel opp pY, orth h₃₂ fC, orth h₁₂ fY, orth h₁₂ hx, add_zero, sub_self, mul_zero, add_zero,
    add_le_add_iff_right]
  obtain ⟨𝒦', h'⟩ := exists_digitCone D (unif_two.2 (uniform_carryFreeSum hE).2)
  have mC : c • LevelPoint₆ D η l _ (carryFreeSum E E') ∈ 𝒦' := h'.flat.smul c _ (h'.digitSum (isProf_one_sub_oneA η l) 0)
  have mY : c • LevelAuxiliaryPoint D η l _ E ∈ 𝒦' := h'.flat.smul c _ (h'.digitSum (isProfile_oneA η l) 1)
  have mQ : t • ResidueFiltrationSum W _ (carryFreeSum E E') ∈ 𝒦' := h'.flat.smul t _ (h'.xi 0)
  have mP : t • ResidueFiltrationSum W _ E ∈ 𝒦' := h'.flat.smul t _ (h'.xi 1)
  have fQ := (cone_fix _).1.smul t _ (inInvariantPolarCone_residueFiltrationSum (W := W) h₃).2
  have fP := (cone_fix _).1.smul t _ (inInvariantPolarCone_residueFiltrationSum (W := W) h₁).2
  have split : t • XiV W _ ![E, E'] = t • ResidueFiltrationSum W _ (carryFreeSum E E') ⊞₂ t • ResidueFiltrationSum W _ E := by
    rw [residueRay_carryFreeSum hE, XiV, finsetBoxSum_fin_two, smul_box]
    rfl
  have mCQ := h'.flat.box _ mC _ mQ
  rw [split, h'.flat.box_box_comm mC mY mQ mP, box_comm x, ← (N_cancel_var h₃₁ (h'.inN _ mQ) fQ fP hx).2,
    (N_prod_var h₃₁ (h'.inN _ mCQ) (h'.inN _ mQ) (h'.inN _ (h'.flat.box _ mCQ _ mQ)) ((cone_fix _).1.box _ fC _ fQ) fQ
      ((cone_fix _).1.box _ fY _ fP) ((cone_fix _).1.box _ fP _ hx)).1, box_comm (c • LevelPoint₆ ..), dist_comm,
    dist_box_self, add_comm, add_le_add_iff_left, box_comm, ← dist_box_self (t • ResidueFiltrationSum W _ E) x,
    ← dist_box_self (t • ResidueFiltrationSum W _ E) (c • LevelAuxiliaryPoint ..), dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2

variable (h : Par p η l) {G : UniformVariablePoint W (n + 1)} (hG : Good D η l (n + 1) G) {c ϱ : ℝ≥0} (hϱ : c ≤ ϱ)
include h hG hϱ
private theorem near_digits : Near (XiV W _ ![E, E']) (c • FZ W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • LevelPoint₆ D η l _ (carryFreeSum E E') ⊞₂ (c • LevelAuxiliaryPoint D η l _ E ⊞₂ ϱ • LevelAuxiliaryPoint D η l _ E')) := by
  obtain ⟨h₁, h₂, -⟩ := unif_pair_iff.1 hE
  have h₃ := (unif_pair_iff.1 (uniform_carryFreeSum hE).1).1
  have line : planeLine (p := p) E E' (1 : ZMod p) = fun ω => E ω + E' ω := by
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    simp [planeLine, ZMod.val_one]
  have hL : Unif fun ω => E ω + E' ω := line ▸ (unif_pair_iff.1 (unif_line (p := p) hE (1 : ZMod p)).1).1
  have one : ∀ _ : ℕ, IsBoundedBorelProfile p 1 := fun _ => IsBoundedBorelProfile.const 1
  have eF : ∀ L, Unif L → digitSum D (n + 1) (c • fun _ => 1) L = c • FZ W L := fun L hL => by
    rw [(digitSum_add one one c hL).2.1, digitSum_one hL]
  have eY : digitSum D (n + 1) (ϱ • fun _ => windowIndicator η l) E' = ϱ • LevelAuxiliaryPoint D η l _ E' :=
    (digitSum_add (isProfile_oneA η l) (isProfile_oneA η l) ϱ h₂).2.1
  have smul : ∀ (a : ℝ≥0) {γ}, IsBoundedBorelProfile p γ → ∀ i, IsBoundedBorelProfile p ((a • fun _ : ℕ => γ) i) := fun a _ hγ _ => hγ.smul a
  have hp : 3 ≤ p := le_trans (by norm_num) h.p7
  have chart := fun x y => chart_line (D := D) (1 : ZMod p) hE hp (smul c (one 0)) (smul ϱ (isProfile_oneA η l 0))
    (x := x) (y := y)
  specialize chart (c • FZ W fun ω => E ω + E' ω) (ϱ • G E')
  rw [line, show colineVar (p := p) E E' (1 : ZMod p) = E' from rfl, eF _ hL, eY, ← carryFreeSum, eF _ h₃] at chart
  have near := chart ((cone_fix _).1.smul c _ (fix_varFiltration hL.1)) ((cone_fix _).1.smul ϱ _ (hG.isNormalPoint₂.eqv.fix h₂))
    (Near.refl _ _) ((hG.near E' h₂).smul ϱ)
  obtain ⟨𝒦, h𝒦⟩ := exists_digitCone D (unif_two.2 (uniform_carryFreeSum hE).1)
  have mY : LevelAuxiliaryPoint D η l _ (carryFreeSum E E') ∈ 𝒦 ∧ LevelAuxiliaryPoint D η l _ E' ∈ 𝒦 := h𝒦.digitSum_pair_mem (isProfile_oneA η l)
  have mC : LevelPoint₆ D η l _ (carryFreeSum E E') ∈ 𝒦 := (h𝒦.digitSum_pair_mem (isProf_one_sub_oneA η l)).1
  have plane : LevelAuxiliaryPoint D η l _ (carryFreeSum E E') ⊞₂ LevelAuxiliaryPoint D η l _ E' = LevelAuxiliaryPoint D η l _ E ⊞₂ LevelAuxiliaryPoint D η l _ E' := by
    rw [LevelAuxiliaryPoint, carryFreeSum]
    exact digitSum_plane _ hE (isProfile_oneA η l)
  have flat : c • LevelAuxiliaryPoint D η l _ E ⊞₂ ϱ • LevelAuxiliaryPoint D η l _ E' = c • LevelAuxiliaryPoint D η l _ (carryFreeSum E E') ⊞₂ ϱ • LevelAuxiliaryPoint D η l _ E' := by
    rw [← add_tsub_cancel_of_le hϱ, ← box_smul_smul, ← box_smul_smul, ← smul_box, ← smul_box, plane]
  rw [flat, ← h𝒦.flat.assoc (h𝒦.flat.smul c _ mC) (h𝒦.flat.smul c _ mY.1) (h𝒦.flat.smul ϱ _ mY.2), ← smul_box,
    (Cd_box_Yd_eq_FZ_and_inner_eq_zero h₃).1]
  exact near

theorem Good.inner_FZ_add_box_le_norm_mul {x : W.M.F} (hx : Fix E x) :
    ip (c • FZ W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ nrm (c • G E) * nrm x := by
  obtain ⟨h₁, h₂, h₁₂⟩ := unif_pair_iff.1 hE
  have h₃ := (unif_pair_iff.1 (uniform_carryFreeSum hE).1).1
  obtain ⟨hL, ind⟩ := h₁₂.shear h₁ fun a => Equiv.addRight a
  have far := ge_of_tendsto' ((tendsto_dRay _ _ _).pow 2) fun t => le_dist_digits (D := D) (η := η) (l := l) hE c ϱ t hx
  rw [← (near_digits hE h hG hϱ).dRay_eq] at far
  replace far := far.trans (pow_le_pow_left₀ (dRay_nonneg _ _ _) (dRay_le _ _ _) 2)
  have nY : ∀ L, Unif L → nrm (LevelAuxiliaryPoint D η l _ L) = nrm (G E) := fun L hL => by
    rw [← (hG.near L hL).law.2.1, ← sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _), hG.nrm_sq h hL, hG.nrm_sq h h₁]
  have nF : nrm (FZ W fun ω => E ω + E' ω) ^ 2 = nrm (LevelPoint₆ D η l _ (carryFreeSum E E')) ^ 2 + nrm (G E) ^ 2 := by
    have := nrm_box_sq (LevelPoint₆ D η l _ (carryFreeSum E E')) (LevelAuxiliaryPoint D η l _ (carryFreeSum E E'))
    rw [(Cd_box_Yd_eq_FZ_and_inner_eq_zero h₃).1, (Cd_box_Yd_eq_FZ_and_inner_eq_zero h₃).2, nY _ h₃, norm_sq_varFiltration h₃.1, h₃.H, mul_zero, add_zero] at this
    exact (norm_sq_varFiltration hL.1).trans (hL.H.trans this)
  have orth : ip (FZ W fun ω => E ω + E' ω) (G E') = 0 :=
    N_var ind (inInvariantPolarCone_variableFiltration hL.1) (fix_varFiltration hL.1) (hG.isNormalPoint₂.eqv.fix h₂)
  rw [dist_sq_eq, nrm_box_sq, coneInner_smul_smul, orth] at far
  simp only [nrm_smul, mul_pow, nF, nY _ h₁, nY _ h₂, (hG.near E' h₂).law.2.1] at far ⊢
  nlinarith

end AbcFoundations.JetTheory
