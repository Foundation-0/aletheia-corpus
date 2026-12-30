module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.Curve

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {η l : ℝ} {D : Digits W} {G : UniformVariablePoint W j}

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem le_inner_barycenter (h : ∀ i, c ≤ ip (u i) z) (N : ℕ) : c ≤ ip (bar u N) z := by
  refine le_trans ?_ ((bar_spec u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_comm] using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ => h i
omit [Hadamard X] in
theorem le_inner_of_tendsto (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ ip (u i) z) : c ≤ ip x z :=
  ge_of_tendsto' ((continuous_coneInner.tendsto (x, z)).comp (lim.prodMk_nhds tendsto_const_nhds)) h
end Cone

def xiG (O : InvMember D η l G) (a b : AA p j) : O.T.N.F :=
  WindowUpperEndNNReal η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (psi η l) (reduceVecModP a)
def xiD (D : Digits W) (η l : ℝ) (j : ℕ) : W.M.F :=
  dg D η l j (WindowUpperEndNNReal η l) (psi η l) (vE p j 0) ⊞₂ dg D η l j (WindowUpperEndNNReal η l) 0 (vE p j 1)

theorem inner_le_inner_gr₂ (O : InvMember D η l G) (u u' : W.M.F) : ip u u' ≤ ip (O.gr u) (O.gr u') :=
  (Fil.inner_le_mapVal _ _ _ u u').1
theorem nrm_gr (O : InvMember D η l G) (u : W.M.F) : nrm (O.gr u) = nrm u := (Fil.inner_le_mapVal _ _ _ u u).2

variable [W.IsDense] (O : InvMember D η l G) (h : Par p η l) (hG : Good D η l j G)
include h hG
theorem isNormalPoint_up_succ : IsNormalPoint (G.up (j + 1)) := (hG.read_up h j.le_succ).1
theorem gr_V₂ {a b : ℕ} (hab : a ≠ b) :
    O.G' (eA a) ⊞₂ O.G' (eA b) = O.gr (G.up (j + 1) (vE p j a) ⊞₂ G.up (j + 1) (vE p j b)) :=
  (gr_V O h hG 1 hab).trans (by rw [FrameBlockSum, finsetBox_pair hab]; rfl)
theorem keptAll_V {a b : AA p j} (ha : reduceVecModP a ≠ 0) (hb : reduceVecModP b ≠ 0) : O.Z.KeptAll (O.G' a ⊞₂ O.G' b) :=
  O.Z.fibCone_keptAll.cone.box _ (O.keptAll_G h hG ha) _ (O.keptAll_G h hG hb)
theorem nrm_G {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) : nrm (G.up (j + 1) L) ^ 2 = j * wd η :=
  hG.nrm_sq h (hL.comp (balanced_red j.le_succ))
theorem inner_up_up_eq_zero_of_unif_pair {L L' : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif (pair L L')) :
    ip (G.up (j + 1) L) (G.up (j + 1) L') = 0 :=
  let ⟨u, u', i⟩ := unif_pair_iff.1 hL
  N_var i ((isNormalPoint_up_succ h hG).inN L u) ((isNormalPoint_up_succ h hG).eqv.fix u) ((isNormalPoint_up_succ h hG).eqv.fix u')
theorem nrm_V : nrm (O.G' (eA 0) ⊞₂ O.G' (eA 1)) ^ 2 = 2 * (j * wd η) := by
  rw [gr_V₂ O h hG zero_ne_one, nrm_gr, nrm_box_sq, nrm_G h hG (gen_carryVariable 0).unif, nrm_G h hG (gen_carryVariable 1).unif,
    inner_up_up_eq_zero_of_unif_pair h hG (gen_two zero_ne_one).unif]
  ring
theorem norm_xiG_sq : nrm (xiG O (eA 0) (eA 1)) ^ 2 =
    WindowUpperEndNNReal η l ^ 2 * (2 * (j * wd η)) + ∫ μ, (psi η l μ * psi η l μ : ℝ) ∂logMeasure₂ p := by
  rw [xiG, nrm_box_sq, nrm_smul, mul_pow, nrm_V O h hG, ← coneInner_self (O.Z.F _ _),
    O.Z.inner_lineBand_lineBand (isBoundedBorelProfile_psi η l) (isBoundedBorelProfile_psi η l) (reduceVecModP_eA_ne 0), O.law h hG, coneInner_smul_left,
    ((keptAll_V O h hG (reduceVecModP_eA_ne 0) (reduceVecModP_eA_ne 1)).orthogonal_and_keeps_profiles (isBoundedBorelProfile_psi η l)).1 _ (reduceVecModP_eA_ne 0)]
  ring
omit hG in
theorem norm_xiD_sq : nrm (xiD D η l j) ^ 2 =
    WindowUpperEndNNReal η l ^ 2 * (2 * (j * wd η)) + ∫ μ, (psi η l μ * psi η l μ : ℝ) ∂logMeasure₂ p := by
  have zero : IsBoundedBorelProfile p 0 := IsBoundedBorelProfile.const 0
  rw [← coneInner_self, xiD, dg, dg, (two_add D (isBoundedBorelProfile_levelDigitProfile (isBoundedBorelProfile_psi η l)) (isBoundedBorelProfile_levelDigitProfile zero)
    (isBoundedBorelProfile_levelDigitProfile (isBoundedBorelProfile_psi η l)) (isBoundedBorelProfile_levelDigitProfile zero) (gen_two zero_ne_one).unif).2, ← dg, ← dg,
    inner_digitPoint₂ h (isBoundedBorelProfile_psi η l) (isBoundedBorelProfile_psi η l) (gen_carryVariable 0).unif, inner_digitPoint₂ h zero zero (gen_carryVariable 1).unif]
  simp
  ring

theorem inFrameCone_neg_block (g : FinitaryGLZModPow p j) (a : ℕ) : InFrameCone G g (Finsupp.single a (-1)) ((frBlk ιE g a).neg W) := by
  have := inFrameCone_theta h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rwa [theta_neg, one_smul] at this
omit [Fact p.Prime] [W.IsDense] h hG in
theorem Sp_frA_zero_one_eq (i : ℕ) : Sp (frA p j i) {0, 1} = Sp 1 {0, 1} :=
  frameSpan_pair ((frame_frA i).2.2 0 (by omega) (by omega)) ((frame_frA i).2.2 1 (by omega) (by omega))
theorem inFrameCone_negAt (i : ℕ) : InFrameCone G (frA p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (negAt W j (2 * i + 2) (2 * i + 3)) := by
  rw [← neg_planeBlock_frA, neg_planeBlock _ zero_ne_one]
  exact (inFrameCone_neg_block h hG _ 0).box h hG (inFrameCone_neg_block h hG _ 1)

variable {O} {γp γm : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem inFrameCone_uSeq (hu : InFrameCone G 1 (indicatorWeight {0, 1} (three p l)) u) (i : ℕ) :
    InFrameCone G 1 (indicatorWeight {0, 1} (WindowUpperEndNNReal η l)) (uSeq j (theta η l) u i) := by
  refine inFrameCone_of_frameSpan_eq h hG (Sp_frA_zero_one_eq i) ?_
  have e : indicatorWeight {0, 1} (WindowUpperEndNNReal η l) = indicatorWeight {0, 1} (three p l) +
      (theta η l : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [indicatorWeight_pair zero_ne_one, indicatorWeight_pair zero_ne_one, three_eq h, smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (inFrameCone_of_frameSpan_eq h hG (Sp_frA_zero_one_eq i).symm hu).box h hG ((inFrameCone_negAt h hG i).smul h hG (theta η l))

theorem lower (hb : CurveProfiles p η l γp γm) (hS : MeasurableSet S) (hA : win η l ⊆ S)
    (hu : Curve O (three p l) (S.indicator γp) (S.indicator γm) u) (i : ℕ) :
    nrm (xiG O (eA 0) (eA 1)) ^ 2 ≤ ip (O.gr (uSeq j (theta η l) u i)) (xiG O (eA 0) (eA 1)) := by
  have hψ := isBoundedBorelProfile_psi (p := p) η l
  have g₀ := gen_two (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := unif_pair_iff.1 g₀.unif
  have kept := keptAll_V O h hG (reduceVecModP_eA_ne 0) (reduceVecModP_eA_ne 1)
  set V := O.G' (eA 0) ⊞₂ O.G' (eA 1) with hV
  set ψ := O.Z.F (psi η l) (reduceVecModP (eA 0 : AA p j)) with hψ₀
  set n := negAt W j (2 * i + 2) (2 * i + 3) with hn
  have n₁ : -(2 * (j * wd η)) ≤ ip (O.gr n) V := by
    rw [hV, gr_V₂ O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (inner_le_inner_gr₂ O _ _)
    have f₀ := (isNormalPoint_up_succ h hG).eqv.fix u₀
    have f₁ := (isNormalPoint_up_succ h hG).eqv.fix u₁
    have par : _ + _ = _ := par_top (W := W) (on_of_is (planeBlock_frA_is i) (fix_pair (isNormalPoint_up_succ h hG).eqv (isNormalPoint_up_succ h hG).eqv g₀.unif))
    rw [neg_planeBlock_frA, (planeBlock_frA_is i).top, coneInner_comm, mass_add g₀.unif (f₀.mono (funOf_fst _ _)) (f₁.mono (funOf_snd _ _)),
      (varFiltration_pair ind).1, inner_box_eq_of_indep_of_inN ind (inInvariantPolarCone_variableFiltration u₀.1) (fix_varFiltration u₀.1) (fix_varFiltration u₁.1) f₁, box_comm,
      inner_box_eq_of_indep_of_inN ind.symm (inInvariantPolarCone_variableFiltration u₁.1) (fix_varFiltration u₁.1) (fix_varFiltration u₀.1) f₀, (hG.read_up h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.read_up h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [coneInner_comm]
    linarith
  have n₂ : -∫ μ, (psi η l μ : ℝ) ∂logMeasure₂ p ≤ ip (O.gr n) ψ := by
    have m₀ := (O.mass h hG hψ (frA p j i) 0 0).2
    have m₁ := (O.mass h hG hψ (frA p j i) 1 0).2
    rw [(frame_frA i).2.2 0 (by omega) (by omega), O.law h hG] at m₀ m₁
    rw [hn, ← neg_planeBlock_frA, neg_planeBlock _ zero_ne_one, InvMember.gr,
      (gr_frameConeClosure h hG O.T (mem_frameConeClosure_of_inU (inFrameCone_neg_block h hG _ 0)) (mem_frameConeClosure_of_inU (inFrameCone_neg_block h hG _ 1))).2.1, coneInner_comm]
    refine le_trans (le_of_eq ?_) (coneInner_box_superadditive _ _ _)
    rw [coneInner_comm, coneInner_comm ψ, m₀, m₁]
    simp
  have c₁ : three p l * (2 * (j * wd η)) ≤ ip V (O.gr u) := by
    rw [hu.gr]
    refine le_trans ?_ ((add_le_add le_rfl (coneInner_box_superadditive _ _ _)).trans (coneInner_box_superadditive _ _ _))
    rw [coneInner_smul_right, coneInner_self, nrm_V O h hG, (kept.orthogonal_and_keeps_profiles (hb.hp.indicator hS)).1 _ (by simp),
      (kept.orthogonal_and_keeps_profiles (hb.hm.indicator hS)).1 _ (by simp)]
    simp
  have c₂ : ∫ μ, (psi η l μ * psi η l μ : ℝ) ∂logMeasure₂ p + theta η l * ∫ μ, (psi η l μ : ℝ) ∂logMeasure₂ p ≤ ip ψ (O.gr u) := by
    rw [hu.gr]
    refine le_trans ?_ ((add_le_add le_rfl (coneInner_box_superadditive _ _ _)).trans (coneInner_box_superadditive _ _ _))
    have hd : (Finsupp.single 0 1 : Vec p) ≠ 0 := by simp
    have hθ : IsBoundedBorelProfile p fun _ => theta η l := IsBoundedBorelProfile.const _
    have add := coneInner_box_superadditive (O.Z.F (psi η l) (Finsupp.single 0 1)) (O.Z.F (psi η l) (Finsupp.single 0 1))
      (O.Z.F (fun _ => theta η l) (Finsupp.single 0 1))
    rw [← O.Z.F_add hψ hθ hd, O.Z.inner_lineBand_lineBand hψ hψ hd, O.Z.inner_lineBand_lineBand hψ hθ hd, O.Z.inner_lineBand_lineBand hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [coneInner_smul_right, coneInner_comm, hψ₀, (kept.orthogonal_and_keeps_profiles hψ).1 _ (reduceVecModP_eA_ne 0), reduceVecModP_eA,
      O.Z.inner_lineBand_lineBand hψ (hb.hp.indicator hS) hd, O.Z.inner_F_F_eq_zero_of_linearIndependent hψ (hb.hm.indicator hS) (indep_single zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.law h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.m_supp] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [hb.mul_psi h hA hμ]
  rw [uSeq, InvMember.gr, (gr_frameConeClosure h hG O.T (mem_frameConeClosure_of_inU (inFrameCone_of_frameSpan_eq h hG (Sp_frA_zero_one_eq i).symm hu.inU))
    (mem_frameConeClosure_of_inU ((inFrameCone_negAt h hG i).smul h hG (theta η l)))).2.1, O.T.gr_smul, norm_xiG_sq O h hG, coneInner_comm]
  refine le_trans ?_ (coneInner_box_superadditive _ _ _)
  have b₁ := coneInner_box_superadditive (O.gr u) (WindowUpperEndNNReal η l • V) ψ
  have b₂ := coneInner_box_superadditive (O.gr n) (WindowUpperEndNNReal η l • V) ψ
  rw [coneInner_smul_right] at b₁ b₂
  rw [coneInner_smul_right, xiG, ← hV, ← hψ₀, coneInner_comm _ (O.gr u), coneInner_comm _ (O.gr n)]
  rw [coneInner_comm] at c₁ c₂
  rw [three_eq h, NNReal.coe_add] at c₁
  have r := (WindowUpperEndNNReal η l).coe_nonneg
  have t := (theta η l).coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t, mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]

structure Lim (O : InvMember D η l G) (u Φ : W.M.F) : Prop where
  cu : Φ ∈ BlockConeClosure G 1 {0, 1} (WindowUpperEndNNReal η l)
  gr : O.gr Φ = xiG O (eA 0) (eA 1)
  on : LivesOn (namePair p j 0 1) Φ
  near : Near (xi₂ W j) Φ (xiD D η l j)
  cut : Fix (vP p j 0 1) Φ → cut W (theta η l) u = Φ

theorem exists_lim (hb : CurveProfiles p η l γp γm) (hS : MeasurableSet S) (hA : win η l ⊆ S)
    (hu : Curve O (three p l) (S.indicator γp) (S.indicator γm) u) : ∃ Φ, Lim O u Φ := by
  have hp : 3 ≤ p := by linarith [h.p7]
  have prof := fun {a} (ha : IsBoundedBorelProfile p a) => isBoundedBorelProfile_levelDigitProfile (η := η) (l := l) (j := j) (ϱ := three p l) ha
  obtain ⟨C, up⟩ := upper D hp (prof (hb.hp.indicator hS)) (prof (hb.hm.indicator hS)) (theta η l) hu.fix hu.near
    (ξ := xiD D η l j) (by
      rw [xiD, dg, dg]
      congr 1
      · exact digitSum_congr D (isBoundedBorelProfile_levelDigitProfile (isBoundedBorelProfile_psi η l))
          (fun i => (prof (hb.hp.indicator hS) i).sub measurable_const)
          (fun i hi μ hμ => (hb.pos h hA hi hμ).1.symm) (gen_carryVariable 0).unif
      · exact digitSum_congr D (isBoundedBorelProfile_levelDigitProfile (IsBoundedBorelProfile.const 0))
          (fun i => (prof (hb.hm.indicator hS) i).sub measurable_const)
          (fun i hi μ hμ => (hb.pos h hA hi hμ).2.symm) (gen_carryVariable 1).unif)
  set ξ' := xiG O (eA 0) (eA 1)
  set β : ℕ → ℕ → W.M.F := fun m N => bar (fun i => uSeq j (theta η l) u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have inU : ∀ m N, InFrameCone G 1 (indicatorWeight {0, 1} (WindowUpperEndNNReal η l)) (β m N) := fun m N =>
    InFrameCone.bar_mem h hG (fun i => inFrameCone_uSeq h hG hu.inU (m + i)) N
  have low : ∀ m N, nrm ξ' ^ 2 ≤ ip (O.gr (β m N)) ξ' := fun m N => by
    rw [hβ, InvMember.gr, gr_bar h hG O.T fun i => mem_frameConeClosure_of_inU (inFrameCone_uSeq h hG hu.inU (m + i))]
    exact le_inner_barycenter (fun i => lower h hG hb hS hA hu (m + i)) N
  have est : ∀ m N, dist (O.gr (β m N)) ξ' ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [norm_xiD_sq h, ← norm_xiG_sq O h hG] at this
    rw [dist_sq_eq, nrm_gr]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have tgr : ∀ m, Tendsto (fun N => O.gr (β m N)) atTop (𝓝 ξ') := fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [est m N])) ε)
  have iso : ∀ {x y}, x ∈ FrameConeClosure G 1 → y ∈ FrameConeClosure G 1 → dist (O.gr x) (O.gr y) = dist x y := fun hx hy =>
    (gr_frameConeClosure h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (tgr 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (mem_frameConeClosure_of_inU (inU 0 _)) (mem_frameConeClosure_of_inU (inU 0 _))] using this
  have cu : Φ ∈ BlockConeClosure G 1 {0, 1} (WindowUpperEndNNReal η l) := mem_closure_of_tendsto lim (Eventually.of_forall (inU 0))
  have gr : O.gr Φ = ξ' := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (tgr 0)
    simpa only [iso (mem_frameConeClosure_of_inU (inU 0 _)) (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure cu)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← gr, iso (mem_frameConeClosure_of_inU (inU m _)) (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure cu)] using tendsto_iff_dist_tendsto_zero.1 (tgr m))
  have on : LivesOn (namePair p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := exists_far (p := p) (j := j) I
    refine (cone_fixed {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (bar_spec _ N).2.2.2 _ ((cone_fixed {γ}).1.cconv (cone_fixed {γ}).2) fun i _ _ e => ?_
    exact e ▸ livesOn_uSeq hu.fix _ (m + i) γ I hγ (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, cu, gr, on, le_antisymm ?_ (dRay_nonneg _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [est 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, cut W (theta η l) u = prZ (vP p j 0 1) (uSeq j (theta η l) u i) := fun i => by
      rw [cut_eq (planeBlock_frA_is i) hu.fix, neg_planeBlock_frA, uSeq]
    have cone := cone_fix (X := W.M.F) (vP p j 0 1)
    have h₁ : nrm (cut W (theta η l) u) ^ 2 ≤ ip Φ (cut W (theta η l) u) :=
      le_inner_of_tendsto lim fun N => le_inner_barycenter (fun i => by rw [pr (0 + i)]; exact (proj_cone cone.1 cone.2 _).2.1.ge) N
    have h₂ := (proj_cone cone.1 cone.2 (uSeq j (theta η l) u 0)).2.2.2.2 Φ fix
    have h₃ := lower h hG hb hS hA hu 0
    rw [← prZ, ← pr 0] at h₂
    rw [show xiG O (eA 0) (eA 1) = O.gr Φ from gr.symm, nrm_gr,
      (gr_frameConeClosure h hG O.T (mem_frameConeClosure_of_inU (inFrameCone_uSeq h hG hu.inU 0)) (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure cu)).2.2] at h₃
    have h₄ := dist_sq_eq Φ (cut W (theta η l) u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end AbcFoundations.JetTheory.CutLift
