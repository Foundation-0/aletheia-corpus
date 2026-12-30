module

public import AbcConjecture.Foundations.JetTheory.MeetLift.UpperBound
public import AbcConjecture.Foundations.JetTheory.LiftLabels

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MeetLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime]

section Bands
theorem linearIndependent_pair_of_form {d d' : Vec p} {φ : Form p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := LinearIndependent.pair_iff.2 fun s t e => by
  have ht : t = 0 := by simpa [h, h'] using congrArg φ e
  exact ⟨by simpa [ht, hd] using e, ht⟩
theorem finForm_lapply (a : ℕ) : FinForm p (Finsupp.lapply a) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single a 1),
    (eventually_ne_atTop a).mono fun n hn => by simp [e, hn.symm]⟩

variable {M : FiniteLengthSystem.{0} (Kb p)} (B : Bands p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ')
  {d d' : Vec p} {φ φ' : Form p} (hφ : FinForm p φ) (hφ' : FinForm p φ')
include hγ hγ' hφ hφ'
theorem regroup (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.KeptAll k)
    (hk' : B.KeptAll k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by simp [e])
  have o₁ := B.opp hγ hφ h₁
  have o₂ := B.opp hγ' hφ' h₂
  have p₁ : ∀ k, B.KeptAll k → HCone.Par (B.F γ d) (B.H γ φ) k := fun k hk =>
    (o₁.keeps_iff k).1 ((hk.orthogonal_and_keeps_profiles hγ).2.2 d φ hφ h₁)
  have p₂ : ∀ k, B.KeptAll k → HCone.Par (B.F γ' d') (B.H γ' φ') k := fun k hk =>
    (o₂.keeps_iff k).1 ((hk.orthogonal_and_keeps_profiles hγ').2.2 d' φ' hφ' h₂)
  have p₃ : HCone.Par (B.F γ' d') (B.H γ' φ') (B.F γ d) := by
    rw [HCone.Par, B.inner_F_F_eq_zero_of_linearIndependent hγ hγ' (linearIndependent_pair_of_form hd h₃ h₂), B.inner_F_H_eq_zero₂ hγ hγ' hφ' hd h₃, add_zero]
  rw [← HCone.Par.assoc o₂ (HCone.Par.box o₂ (p₂ k hk) p₃) (p₂ k' hk'), box_comm _ k',
    ← HCone.Par.assoc o₁ (p₁ k' hk') (p₁ k hk), box_comm k' k,
    HCone.Par.assoc o₂ (p₂ _ (B.fibCone_keptAll.cone.box _ hk _ hk')) p₃]
theorem integral_sq_le_inner_meet (hδ : IsBoundedBorelProfile p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0) (h₃ : φ' d = 0)
    (h₄ : φ' d' = 1) : ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ ip (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have hd' : d' ≠ 0 := fun e => by simp [e] at h₄
  have hs : d + d' ≠ 0 := fun e => by simpa [h₁, h₂] using congrArg φ e
  have li := linearIndependent_pair_of_form hd h₃ (h₄.trans_ne one_ne_zero)
  have li' := linearIndependent_pair_of_form (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : FinForm p (φ' - φ) := ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d',
    (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩
  obtain ⟨𝒦, flat, mem, -⟩ := B.flat_frame ![d', d + d'] ![φ' - φ, φ] (Fin.forall_fin_two.2 ⟨hψ, hφ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  have pγ := hγ.sub hδ.1
  have pγ' := hγ'.sub hδ.1
  have split : B.F γ d' ⊞₂ B.F γ' (d + d') =
      (B.F δ d ⊞₂ B.F δ d') ⊞₂ (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d')) := by
    rw [← B.flatF hδ li, box_comm _ (B.F δ d')]
    conv_lhs => rw [← add_tsub_cancel_of_le le, ← add_tsub_cancel_of_le le', B.F_add hδ pγ hd', B.F_add hδ pγ' hs]
    exact box_box_comm flat (mem _ 0 hδ).1 (mem _ 0 pγ).1 (mem _ 1 hδ).1 (mem _ 1 pγ').1
  have i₁ := coneInner_box_superadditive (B.F δ d) (B.F δ d ⊞₂ B.F δ d') (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d'))
  have i₂ := coneInner_box_superadditive (B.F δ d) (B.F δ d) (B.F δ d')
  have i₃ := coneInner_box_superadditive (B.F δ d) (B.F (γ - δ) d') (B.F (γ' - δ) (d + d'))
  rw [B.inner_lineBand_lineBand hδ hδ hd, B.inner_F_F_eq_zero_of_linearIndependent hδ hδ li] at i₂
  rw [B.inner_F_F_eq_zero_of_linearIndependent hδ pγ li, B.inner_F_F_eq_zero_of_linearIndependent hδ pγ' li'] at i₃
  rw [split]
  linarith
end Bands

variable {W : ResData p} {j : ℕ}
theorem reduceVecModP_eA (m : ℕ) : reduceVecModP (eA m : AA p j) = Finsupp.single m 1 := by
  rw [reduceVecModP, Finsupp.mapRange_single, digit_zero_one]
theorem reduceVecModP_add (a b : AA p j) : reduceVecModP (a + b) = reduceVecModP a + reduceVecModP b := Finsupp.mapRange_add digit_zero_add a b
theorem reduceVecModP_eA_ne (m : ℕ) : reduceVecModP (eA m : AA p j) ≠ 0 := by simp [reduceVecModP_eA]
theorem unifSeq_basis : UnifSeq fun m => fE (eA m : AA p j) := fun _ _ _ i => unif_fr 1 i
theorem exists_frame_add {m : ℕ} (hm : m ≠ 0) : ∃ g : FinitaryGLZModPow p j, fr g 0 = eA 0 + eA m ∧ fr g m = eA m := by
  obtain ⟨g, hg⟩ := exists_frame (p := p) (n := j) ![eA m, eA 0 + eA m] (by
    convert linearIndependent_pair_of_form (p := p) (d := Finsupp.single m (1 : ZMod p))
      (d' := Finsupp.single 0 (1 : ZMod p) + Finsupp.single m (1 : ZMod p)) (φ := Finsupp.lapply 0)
      (by simp) (by simp [hm.symm]) (by simp [hm.symm]) using 1
    funext i
    fin_cases i <;> simp [reduceVecModP_add, reduceVecModP_eA]) ⟨![m, 0], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hm, hm.symm]⟩
  exact ⟨g, hg 1, hg 0⟩
theorem theta_two (g : FinitaryGLZModPow p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    Theta W ιE g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • FZ W (fE (fr g a)) ⊞₂ t • FZ W (fE (fr g b)) := by
  have level : ∀ (n n' : W.M.F) (c : ℝ≥0), lev n n' c = c • n := fun n n' c => by
    simp [lev, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg)]
  have supp : (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)).support = {a, b} := by
    ext i
    by_cases h : i = a <;> by_cases h' : i = b <;> simp_all [Finsupp.single_apply, eq_comm]
  rw [Theta, supp, finsetBoxSum_pair hab, (frBlk_is g a).top, (frBlk_is g b).top]
  simp [hab, hab.symm, level]

variable [W.IsDense] {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j} {O : InvMember D η l G} (h : Par p η l)
  (hG : Good D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : UniformVariablePoint W (j + 1)} (hx : O.Lift ϱ β x) {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem equivariant_smul_varFiltration (c : ℝ≥0) : Eqv fun E : NameSampleSpace → ZMod (p ^ (j + 1)) => c • FZ W E := fun g E hE => by
  rw [smul_comm, smul_varFiltration g hE.1]
include h hG
theorem inFrameCone_smul_varFiltration (g : FinitaryGLZModPow p j) (i : ℕ) (c : ℝ≥0) : InFrameCone G g (Finsupp.single i c) (c • FZ W (fE (fr g i))) :=
  inFrameCone_single h hG g i (equivariant_smul_varFiltration c) (varFiltration_le_self.smul c) fun L hL => by
    rw [coneInner_smul_left, (hG.read_up h j.le_succ).2.2.2.2.1 L hL]
include hx hm
theorem inFrameCone_uPt (hc : c ≠ 0) (le : c ≤ ϱ) :
    InFrameCone G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ)) (uPt c x (fE (eA 0)) (fE (eA m))) := by
  obtain ⟨g, g₀, g₁⟩ := exists_frame_add (p := p) (j := j) hm
  have hϱ : ϱ ≠ 0 := (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
  have := InFrameCone.box h hG (hx.inU h hG g m) (inFrameCone_smul_varFiltration h hG g 0 c)
  rw [g₀, g₁, fE, fE, form_add] at this
  refine InFrameCone.congr h hG this ?_
  rw [theta_two g hm hϱ hc, theta_two 1 hm hϱ hc, g₀, g₁, fE, fE, form_add, box_comm, box_comm (ϱ • _)]
  exact ShiftLe.mono_F (equivariant_smul_varFiltration c) (varFiltration_le_self.smul c) le _ _ (unifSeq_basis.pair hm.symm)

theorem gr_uPt (le : c ≤ ϱ) : O.gr (uPt c x (fE (eA 0)) (fE (eA m))) =
    ((ϱ • O.G' (eA m) ⊞₂ c • O.G' (eA 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.gr (c • LiftedLevelPoint D η l j (fE (eA 0 + eA m))) := by
  obtain ⟨g, g₀, g₁⟩ := exists_frame_add (p := p) (j := j) hm
  have pair := unifSeq_basis (p := p) (j := j).pair hm.symm
  have pair' : Unif (JetTheory.pair (fE (eA m : AA p j)) (fE (eA 0 + eA m : AA p j))) := by
    rw [fE, fE, form_add]
    exact unif_add' pair
  have hS := unif_snd pair'
  have bar : reduceVecModP (eA 0 + eA m : AA p j) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [reduceVecModP_add, reduceVecModP_eA, reduceVecModP_eA]
  have bar0 : reduceVecModP (eA 0 + eA m : AA p j) ≠ 0 := fun e => by simpa [bar, hm.symm] using DFunLike.congr_fun e 0
  have lf := (O.lift_f h hG).smul h hG c
  have lG := fun c => (O.lift_G h hG).smul h hG c
  simp only [mul_one] at lf lG
  have split : uPt c x (fE (eA 0)) (fE (eA m)) = (x (fE (eA m)) ⊞₂ c • fOf G (fE (eA 0 + eA m))) ⊞₂
      c • LiftedLevelPoint D η l j (fE (eA 0 + eA m)) := by
    rw [← (N_cancel_var (indep_of_unif pair') (hx.isNormalPoint₂.inN _ (unif_fst pair')) (hx.isNormalPoint₂.eqv.fix (unif_fst pair'))
      (lf.isNormalPoint₂.eqv.fix hS) ((cone_fix _).1.smul c _ ((hG.Cp_isNormalPoint h).eqv.fix hS))).2, ← smul_box, hG.f_compl h hS,
      fE, fE, fE, form_add]
    rfl
  have u₁ := hx.inU h hG g m
  have u₂ := lf.inU h hG g 0
  have u₃ := inFrameCone_smul_varFiltration h hG g 0 c
  have v₁ := (lG ϱ).inU h hG g m
  have v₂ := (lG c).inU h hG g 0
  have w₁ := (lG ϱ).inU h hG 1 m
  have w₂ := (lG c).inU h hG 1 0
  have C0 := (Cp_keeps_subspacePoint_inner_eq_zero h hG g 0).2
  rw [g₀] at u₂ u₃ v₂ C0
  rw [g₁] at u₁ v₁
  have add : ∀ᶠ d in atTop, ip (StandardFrameSum G d) ((x (fE (eA m)) ⊞₂ c • fOf G (fE (eA 0 + eA m))) ⊞₂
      c • LiftedLevelPoint D η l j (fE (eA 0 + eA m))) = ip (StandardFrameSum G d) (x (fE (eA m)) ⊞₂ c • fOf G (fE (eA 0 + eA m))) +
        ip (StandardFrameSum G d) (c • LiftedLevelPoint D η l j (fE (eA 0 + eA m))) := by
    filter_upwards [InFrameCone.box h hG u₁ u₂, InFrameCone.box h hG u₁ u₃, C0] with d e₁ e₂ e₃
    have e₃ := (e₃ ⊥ bot_le).1
    rw [subspacePoint_bot h hG] at e₃
    rw [← split, e₁.2, coneInner_smul_right, e₃, mul_zero, add_zero, ← e₂.2, fE, fE, fE, form_add]
    rfl
  have flatG : ϱ • O.G' (eA m) ⊞₂ c • O.G' (eA 0 + eA m) = ϱ • O.G' (eA m) ⊞₂ c • O.G' (eA 0) := by
    have e := (lG c).mono h hG (lG ϱ) le (fun _ _ => by simp) _ _ pair
    rw [← form_add, box_comm, box_comm (c • _)] at e
    simp only [← O.T.gr_smul]
    rw [← (gr_frameConeClosure h hG O.T (subset_closure ⟨_, v₁⟩) (subset_closure ⟨_, v₂⟩)).2.1, e]
    exact (gr_frameConeClosure h hG O.T (subset_closure ⟨_, w₁⟩) (subset_closure ⟨_, w₂⟩)).2.1
  have kept : ∀ (c : ℝ≥0) (a : AA p j), reduceVecModP a ≠ 0 → O.Z.KeptAll (c • O.G' a) := fun c a ha =>
    O.Z.fibCone_keptAll.cone.smul c _ (O.keptAll_G h hG ha)
  have const : c • (1 : ℝ → ℝ≥0) = fun _ => c := funext fun _ => mul_one c
  rw [split, InvMember.gr, (O.T.gr_iso add).2, (gr_frameConeClosure h hG O.T (subset_closure ⟨_, u₁⟩) (subset_closure ⟨_, u₂⟩)).2.1,
    ← InvMember.gr, ← InvMember.gr, hx.gr_at h hG (reduceVecModP_eA_ne m), lf.gr_at h hG bar0, bar, reduceVecModP_eA, const,
    regroup O.Z hx.prof (IsBoundedBorelProfile.const c) (finForm_lapply m) (finForm_lapply 0) (by simp) (by simp [hm.symm])
      (by simp [hm.symm]) (kept _ _ (reduceVecModP_eA_ne m)) (kept _ _ bar0), flatG]

omit hx hm in
theorem nrm_G' (m : ℕ) : nrm (O.G' (eA m)) ^ 2 = j * wd η := by
  rw [InvMember.G', InvMember.gr, FiniteLengthSystem.Degen.fil, (Fil.inner_le_mapVal _ _ _ _ 0).2]
  exact hG.nrm_sq h ((uniform_of_reduceVecModP_ne_zero (reduceVecModP_eA_ne m)).comp (balanced_red j.le_succ))

theorem lower (le : c ≤ ϱ) : c * c * (j * wd η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
    ip (O.gr (uPt c x (fE (eA 0)) (fE (eA m))))
      (c • O.G' (eA 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ : IsBoundedBorelProfile p ((fun _ => c) ⊓ β) := (IsBoundedBorelProfile.const c).min hx.prof.1
  have pair := unifSeq_basis (p := p) (j := j).pair hm.symm
  have pair' : Unif (JetTheory.pair (fE (eA 0 : AA p j)) (fE (eA 0 + eA m : AA p j))) := by
    rw [fE, fE, form_add]
    exact unif_add pair
  have nG := (O.lift_G h hG).isNormalPoint₂
  have fixC : Fix (fE (eA 0 + eA m : AA p j)) (c • LiftedLevelPoint D η l j (fE (eA 0 + eA m))) :=
    (cone_fix _).1.smul c _ ((hG.Cp_isNormalPoint h).eqv.fix (unif_snd pair'))
  have k₀ := O.keptAll_G h hG (reduceVecModP_eA_ne 0)
  have k₁ := O.keptAll_G h hG (reduceVecModP_eA_ne m)
  have cone := O.Z.fibCone_keptAll.cone
  have ne : ∀ m, (Finsupp.single m 1 : Vec p) ≠ 0 := fun m => by simp
  have ne' : (Finsupp.single 0 1 + Finsupp.single m 1 : Vec p) ≠ 0 := fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0
  have a₁ : 0 ≤ ip (O.G' (eA 0)) (O.G' (eA m)) :=
    (N_var (indep_of_unif pair) (nG.inN _ (unif_fst pair)) (nG.eqv.fix (unif_fst pair))
      (nG.eqv.fix (unif_snd pair))).ge.trans (Fil.inner_le_mapVal _ _ _ _ _).1
  have a₂ : 0 ≤ ip (O.G' (eA 0)) (O.gr (c • LiftedLevelPoint D η l j (fE (eA 0 + eA m)))) :=
    (N_var (indep_of_unif pair') (nG.inN _ (unif_fst pair')) (nG.eqv.fix (unif_fst pair')) fixC).ge.trans
      (Fil.inner_le_mapVal _ _ _ _ _).1
  have a₃ := coneInner_box_superadditive (O.G' (eA 0)) (ϱ • O.G' (eA m)) (c • O.G' (eA 0))
  have a₄ := coneInner_box_superadditive (O.G' (eA 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [coneInner_smul_right, coneInner_smul_right, coneInner_self, nrm_G' h hG] at a₃
  rw [(k₀.orthogonal_and_keeps_profiles hx.prof).1 _ (ne m), (k₀.orthogonal_and_keeps_profiles (IsBoundedBorelProfile.const c)).1 _ ne'] at a₄
  have b₁ := (Bands.KeptAll.orthogonal_and_keeps_profiles (cone.box _ (cone.smul ϱ _ k₁) _ (cone.smul c _ k₀)) hδ).1 _ (ne 0)
  have b₂ := integral_sq_le_inner_meet O.Z hx.prof (IsBoundedBorelProfile.const c) (finForm_lapply 0) (finForm_lapply m) hδ inf_le_right inf_le_left
    (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp) (by simp [hm.symm]) (by simp [hm]) (by simp)
  have b₃ := O.pos h hG hδ (fixC.mono (Z' := CoordinateRestriction₂ (nms _ ιE _)) fun _ _ e =>
    form_dependsOn ιE (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩) (ne 0)
  have three : ∀ z k b w : O.T.N.F, ip z k + ip z b + ip z w ≤ ip z ((k ⊞₂ b) ⊞₂ w) := fun z k b w =>
    (add_le_add (coneInner_box_superadditive z k b) le_rfl).trans (coneInner_box_superadditive z _ w)
  rw [gr_uPt h hG hx hm le]
  refine le_trans ?_ (coneInner_box_superadditive _ _ _)
  rw [coneInner_smul_right, coneInner_comm _ (O.G' _), coneInner_comm _ (O.Z.F _ _)]
  refine add_le_add ?_ (le_trans ?_ (three _ _ _ _))
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (three _ _ _ _)) c.2
    linarith [mul_nonneg ϱ.coe_nonneg a₁]
  · rw [coneInner_comm] at b₁
    linarith

end AbcFoundations.JetTheory.MeetLift
