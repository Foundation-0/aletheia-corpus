module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.Plane

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {η l : ℝ} {D : Digits W} {G : UniformVariablePoint W j}

theorem exists_conj {Γ : Type} [Fintype Γ] {E E' : NameSampleSpace → Γ} (h : Unif E) (h' : Unif E') : ∃ g : Ren, variableMap₂ g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem g_near (g : Ren) {Ξ x y : W.M.F} (h : Near Ξ x y) : Near (g • Ξ) (g • x) (g • y) :=
  le_antisymm ((dRay_mono fun t => by rw [← smul_comm, ← g_box, ← g_box, _root_.dist_smul]).trans_eq h)
    (dRay_nonneg _ _ _)

variable [W.IsDense] {O : InvMember D η l G} (h : Par p η l) (hG : Good D η l j G) {u Φ : W.M.F}
include h hG
theorem Lim.exchange (hΦ : Lim O u Φ) : Φ ⊞₂ WindowUpperEndNNReal η l • G.up (j + 1) (vE p j 2) =
    rho _ ιE (swp p j 1 2) • Φ ⊞₂ WindowUpperEndNNReal η l • G.up (j + 1) (vE p j 1) := by
  have s₀ : fr (swp p j 1 2) 0 = eA 0 := swap_basisVec 1 2 0
  have s₁ : fr (swp p j 1 2) 1 = eA 2 := swap_basisVec 1 2 1
  obtain ⟨m, gr, -⟩ := hΦ.move h hG (swp p j 1 2)
  have m' := BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure (BlockConeClosure.sp h hG (frameSpan_pair (g' := 1) s₀ s₁) m)
  have cone := (cone_frameConeClosure h hG (1 : FinitaryGLZModPow p j)).1
  have mG := fun a => cone.smul (WindowUpperEndNNReal η l) _ (up_frame_mem_frameConeClosure h hG O 1 a)
  have kG := fun a => O.Z.fibCone_keptAll.cone.smul (WindowUpperEndNNReal η l) _ (O.keptAll_G h hG (reduceVecModP_eA_ne a))
  have kV := fun a b => O.Z.fibCone_keptAll.cone.smul (WindowUpperEndNNReal η l) _ (keptAll_V O h hG (reduceVecModP_eA_ne a) (reduceVecModP_eA_ne b))
  have V : ∀ a b c, (O.G' (eA a) ⊞₂ O.G' (eA b)) ⊞₂ O.G' (eA c) =
      O.gr ((G.up (j + 1) (vE p j a) ⊞₂ G.up (j + 1) (vE p j b)) ⊞₂ G.up (j + 1) (vE p j c)) := fun a b c => by
    have mem := up_frame_mem_frameConeClosure h hG O 1
    exact ((gr_frameConeClosure h hG O.T (cone.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (gr_frameConeClosure h hG O.T (mem a) (mem b)).2.1)).symm
  obtain ⟨u₀, u₁₂, ind⟩ := unif_pair_iff.1 (unif_three.comp (balanced_equiv (Equiv.prodAssoc _ _ _)) :
    Unif (pair (vE p j 0) (vP p j 1 2)))
  have assoc := fun {y y'} => fun hy hy' =>
    (N_cancel_var ind (y := y) (y' := y') ((isNormalPoint_up_succ h hG).inN _ u₀) ((isNormalPoint_up_succ h hG).eqv.fix u₀) hy hy').2
  have f₁ := ((isNormalPoint_up_succ h hG).eqv.fix (gen_carryVariable 1).unif).mono (funOf_fst _ (vE p j 2))
  have f₂ := ((isNormalPoint_up_succ h hG).eqv.fix (gen_carryVariable 2).unif).mono (funOf_snd (vE p j 1) _)
  refine dist_eq_zero.1 ((gr_frameConeClosure h hG O.T (cone.box _ (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure hΦ.cu) _ (mG 2))
    (cone.box _ m' _ (mG 1))).1.symm.trans ?_)
  rw [(gr_frameConeClosure h hG O.T (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure hΦ.cu) (mG 2)).2.1, (gr_frameConeClosure h hG O.T m' (mG 1)).2.1, O.T.gr_smul, O.T.gr_smul,
    dist_eq_zero]
  change O.gr _ ⊞₂ _ • O.G' (eA 2) = O.gr _ ⊞₂ _ • O.G' (eA 1)
  rw [hΦ.gr, gr, s₀, s₁, xiG, xiG, kept_swap (isBoundedBorelProfile_psi η l) (kV 0 1) (kG 2) (reduceVecModP_eA_ne 0),
    kept_swap (isBoundedBorelProfile_psi η l) (kV 0 2) (kG 1) (reduceVecModP_eA_ne 0), ← smul_box, ← smul_box, V, V, ← assoc f₁ f₂,
    ← assoc f₂ f₁, box_comm (G.up _ (vE p j 1))]

theorem Lim.split (hΦ : Lim O u Φ) : Φ = WindowUpperEndNNReal η l • G.up (j + 1) (vE p j 1) ⊞₂ prZ (vE p j 0) Φ := by
  have fix := hΦ.fix h hG
  have nG := isNormalPoint_smul (isNormalPoint_up_succ h hG) (WindowUpperEndNNReal η l)
  have t₀ : variableMap₂ (rho _ ιE (swp p j 1 2)) (vE p j 0) = vE p j 0 := (renameVar_rho_fE _ _).trans (congrArg fE (swap_basisVec 1 2 0))
  have t₁ : variableMap₂ (rho _ ιE (swp p j 1 2)) (vE p j 1) = vE p j 2 := (renameVar_rho_fE _ _).trans (congrArg fE (swap_basisVec 1 2 1))
  have fix' : Fix (vP p j 0 2) (rho _ ιE (swp p j 1 2) • Φ) := by
    rw [vP, ← t₀, ← t₁]
    exact fix.smul _
  have e := congrArg (prZ (vP p j 0 1)) (hΦ.exchange h hG)
  have cone := cone_fix (X := W.M.F) (vP p j 0 1)
  rw [box_comm, box_comm (_ • Φ), proj_box_eq_of_indep (unif_pair_iff.1 unif_three).2.2.symm (fun _ _ e => e)
      (nG.inN _ (gen_carryVariable 2).unif) (nG.eqv.fix (gen_carryVariable 2).unif) fix, prZ, proj_eq_self (cone.1.cconv cone.2) fix,
    proj_congr_of_funOf (Z := vP p j 0 1) (Z' := vP p j 1 0) (funOf_comp _ Prod.swap) (funOf_comp _ Prod.swap),
    proj_pair_box_left (unif_pair_iff.1 (unif_mid unif_three)).2.2 (funOf_fst _ _) (nG.inN _ (gen_carryVariable 1).unif)
      (nG.eqv.fix (gen_carryVariable 1).unif) fix'] at e
  have keep := renaming_smul_proj (rho _ ιE (swp p j 1 2)) (vE p j 0) Φ
  have f₀ : Fix (vE p j 0) (prZ (vE p j 0) Φ) := (proj_cone (cone_fix _).1 (cone_fix _).2 Φ).1
  rw [t₀, f₀ _ t₀] at keep
  rwa [← keep] at e

theorem Lim.lift (hΦ : Lim O u Φ) {a a' : ℝ → ℝ≥0} (hu : Curve O (three p l) a a' u) :
    O.Lift (WindowUpperEndNNReal η l) (psi η l) (readOn (vE p j 0) (prZ (vE p j 0) Φ)) := by
  have split := hΦ.split h hG
  set q₀ := prZ (vE p j 0) Φ
  have hψ := isBoundedBorelProfile_psi (p := p) η l
  have g₀ := gen_two (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := unif_pair_iff.1 g₀.unif
  have f₀ : Fix (vE p j 0) q₀ := (proj_cone (cone_fix _).1 (cone_fix _).2 Φ).1
  obtain ⟨eqv, at₀⟩ := readOn_eqv u₀ f₀
  set q := readOn (vE p j 0) q₀
  have nG := isNormalPoint_smul (isNormalPoint_up_succ h hG) (WindowUpperEndNNReal η l)
  have n₀ : InInvariantPolarCone q₀ := by
    rw [inInvariantPolarCone_iff, ← (N_box_var ind.symm (nG.inN _ u₁) (nG.eqv.fix u₁) f₀).1, ← split, ← inInvariantPolarCone_iff]
    exact hΦ.inN
  have isNormalPoint₂ : IsNormalPoint q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := exists_conj u₀ hL
    rw [← eqv g _ u₀, at₀]
    exact n₀.g g⟩
  have kept := O.keptAll_G h hG (reduceVecModP_eA_ne (p := p) (j := j) 0)
  have ipG : ∀ L, Unif L → ip (q L) (G.up (j + 1) L) = WindowUpperEndNNReal η l * (j * wd η) := fun L hL => by
    obtain ⟨g, rfl⟩ := exists_conj u₀ hL
    rw [← eqv g _ u₀, ← (isNormalPoint_up_succ h hG).eqv g _ u₀, inner_smul_invariant, at₀,
      ← inner_box_eq_of_indep_of_inN ind.symm (nG.inN _ u₁) (nG.eqv.fix u₁) f₀ ((isNormalPoint_up_succ h hG).eqv.fix u₀), ← split]
    refine (gr_frameConeClosure h hG O.T (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure hΦ.cu) (up_frame_mem_frameConeClosure h hG O 1 0)).2.2.symm.trans ?_
    have opp := O.Z.opp hψ (finForm_lapply 0) (d := reduceVecModP (eA 0 : AA p j)) (by simp [reduceVecModP_eA])
    change ip (O.gr Φ) (O.G' (eA 0)) = _
    rw [hΦ.gr, xiG, coneInner_comm, HCone.Par.inner_box_of_parallel opp
        (par_keptAll hψ (O.Z.fibCone_keptAll.cone.smul _ _ (keptAll_V O h hG (reduceVecModP_eA_ne 0) (reduceVecModP_eA_ne 1)))
          (by simp [reduceVecModP_eA])) (par_keptAll hψ kept (by simp [reduceVecModP_eA])), (kept.orthogonal_and_keeps_profiles hψ).1 _ (reduceVecModP_eA_ne 0),
      coneInner_smul_right, box_comm, inner_box_self, nrm_gr, nrm_G h hG u₀,
      show ip (O.G' (eA 0)) (O.G' (eA 1)) = _ from (gr_frameConeClosure h hG O.T (up_frame_mem_frameConeClosure h hG O 1 0) (up_frame_mem_frameConeClosure h hG O 1 1)).2.2]
    simp [show ip (G.up (j + 1) (fE (fr 1 0))) (G.up (j + 1) (fE (fr 1 1))) = 0 from inner_up_up_eq_zero_of_unif_pair h hG g₀.unif]
  have le : ShiftLe q fun E => WindowUpperEndNNReal η l • FZ W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, u₂, i₂⟩ := unif_pair_iff.1 (unif_three (p := p) (j := j))
    have plus : InPlus (three p l • FZ W (vE p j 2) ⊞₂ u) := Fix.inPlus (Z := pair (vP p j 0 1) (vE p j 2))
      ((cone_fix _).1.box _ (((cone_fix _).1.smul _ _ (fix_varFiltration u₂.1)).mono (funOf_snd _ _)) _
        (hu.fix.mono (funOf_fst _ _))) unif_three.1
    have e := g_cut τ plus (theta η l)
    rw [fixed, cut_F u₂ i₂.symm hu.fix (three_eq h ▸ le_add_self), three_eq h, add_tsub_cancel_right,
      hΦ.cut (hΦ.fix h hG), split, ← at₀, g_box, g_box, smul_comm, smul_comm τ, smul_varFiltration τ u₂.1, eqv τ _ u₀,
      (isNormalPoint_up_succ h hG).eqv τ _ u₁, t₀, t₁, t₂, box_comm, box_comm (_ • FZ W _)] at e
    have u₃ : Unif (pair (pair (vE p j 1) fun ω => vE p j 0 ω + vE p j 2 ω) (vE p j 2)) :=
      unif_bij unif_three (f := fun x => ((x.1.2, x.1.1 + x.2), x.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have uq := (unif_pair_iff.1 (unif_pair_iff.1 u₃).1).2.1
    have sh := shift_beside nG.eqv ((hG.read_up h j.le_succ).2.2.1.smul (WindowUpperEndNNReal η l)) u₃ (isNormalPoint₂.inN _ uq) (eqv.fix uq)
    obtain ⟨-, u₀₂, i₁⟩ := unif_pair_iff.1 (unif_mid (unif_three (p := p) (j := j)))
    have fF : Fix (vP p j 0 2) (WindowUpperEndNNReal η l • FZ W (vE p j 2)) :=
      ((cone_fix _).1.smul _ _ (fix_varFiltration u₂.1)).mono (funOf_snd _ _)
    have fq : Fix (vP p j 0 2) (q (vE p j 0)) := (eqv.fix u₀).mono (funOf_fst _ _)
    have fq' : Fix (vP p j 0 2) (q fun ω => vE p j 0 ω + vE p j 2 ω) :=
      (eqv.fix uq).mono (funOf_comp (vP p j 0 2) fun x => x.1 + x.2)
    have cancel := fun {y y'} => fun hy hy' => N_cancel_var i₁ (y := y) (y' := y') (nG.inN _ u₁) (nG.eqv.fix u₁) hy hy'
    have base : (q fun ω => vE p j 0 ω + vE p j 2 ω) ⊞₂ WindowUpperEndNNReal η l • FZ W (vE p j 2) =
        q (vE p j 0) ⊞₂ WindowUpperEndNNReal η l • FZ W (vE p j 2) := by
      rw [← dist_eq_zero, ← (cancel ((cone_fix _).1.box _ fq' _ fF) ((cone_fix _).1.box _ fq _ fF)).1,
        (cancel fq' fF).2, (cancel fq fF).2, ← e, dist_eq_zero, box_comm _ (q _), box_comm _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := exists_conj u₀₂ hE
    obtain rfl : variableMap₂ g (vE p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : variableMap₂ g (vE p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [g_box] at this
    rwa [eqv g _ uq, eqv g _ u₀, smul_comm, smul_varFiltration g u₂.1] at this
  refine ⟨hψ, isNormalPoint₂, le, ipG, ?_, fun L hL => ?_⟩
  · have mq : q₀ ∈ FrameConeClosure G 1 := at₀ ▸ mem_frameConeClosure_of_inU (inFrameCone_single h hG 1 0 eqv le ipG)
    have mG := (cone_frameConeClosure h hG (1 : FinitaryGLZModPow p j)).1.smul (WindowUpperEndNNReal η l) _ (up_frame_mem_frameConeClosure h hG O 1 1)
    have e : O.gr Φ = WindowUpperEndNNReal η l • O.G' (eA 1) ⊞₂ O.gr q₀ := by
      rw [← O.T.gr_smul, split]
      exact (gr_frameConeClosure h hG O.T mG mq).2.1
    obtain ⟨opp, keeps⟩ := O.opp_G h hG 1 1
    have off : ∀ {y : W.M.F}, Fix (vE p j 0) y → (frBlk ιE (1 : FinitaryGLZModPow p j) 1).Off W y := fun hy => by
      rw [frBlk, map_one]
      exact block_names_off_iff_livesOff.2 (((gen_carryVariable 0).livesOn hy).off (by simp [nE_inj]))
    have par := fun {y} hy => (par_of_keeps (x := y) opp hy).smul_left (WindowUpperEndNNReal η l)
    have k₀ := (isCone_keeps opp).smul (WindowUpperEndNNReal η l) _ (keeps _ (off ((isNormalPoint_up_succ h hG).eqv.fix u₀))).1
    have k₁ := (O.keeps_G h hG hψ 1 1 (reduceVecModP_eA_ne (j := j) 0)).1
    have kG := fun a => O.Z.fibCone_keptAll.cone.smul (WindowUpperEndNNReal η l) _ (O.keptAll_G h hG (reduceVecModP_eA_ne a))
    rw [hΦ.gr, xiG, smul_box, ← kept_swap hψ (kG 0) (kG 1) (reduceVecModP_eA_ne 0), box_comm _ (O.gr q₀)] at e
    rw [at₀, ← reduceVecModP_eA (j := j), ← dist_eq_zero, ← HCone.Par.dist_box (opp_smul opp (WindowUpperEndNNReal η l))
      (par (keeps _ (off f₀)).1) (par ((isCone_keeps opp).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := exists_conj u₀ hL
    have p₁ := isNormalPoint_digitSum (D := D) (j := j + 1) (isBoundedBorelProfile_levelDigitProfile (η := η) (l := l) (j := j) (ϱ := WindowUpperEndNNReal η l) hψ)
    have p₂ := isBoundedBorelProfile_levelDigitProfile (η := η) (l := l) (j := j) (ϱ := WindowUpperEndNNReal η l) (IsBoundedBorelProfile.const (p := p) 0)
    rw [← eqv g _ u₀, ← eqv_Xi _ g _ u₀, dg, ← p₁.eqv g _ u₀, at₀]
    refine g_near g (le_antisymm (le_trans (dRay_mono fun t => ?_) hΦ.near.le) (dRay_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.p7]
    have x₀ := (cone_fix _).1.smul t _ (xi_basic (W := W) u₀).2
    have x₁ := (cone_fix _).1.smul t _ (xi_basic (W := W) u₁).2
    have pr : ∀ {x y : W.M.F}, InInvariantPolarCone x → Fix (vE p j 1) x → InInvariantPolarCone (x ⊞₂ t • ResidueFiltrationSum W (j + 1) (vE p j 1)) → Fix (vE p j 0) y →
        prZ (vE p j 0) ((x ⊞₂ y) ⊞₂ t • xi₂ W j) = y ⊞₂ t • ResidueFiltrationSum W (j + 1) (vE p j 0) := fun nx fx nx' fy => by
      have fy' := (cone_fix _).1.box _ fy _ x₀
      rw [xi₂, box_comm (ResidueFiltrationSum W _ _), smul_box,
        (N_prod_var ind.symm nx ((xi_basic u₁).1.smul t) nx' fx x₁ fy x₀).2.2,
        proj_box_eq_of_indep ind.symm (fun _ _ e => e) nx' ((cone_fix _).1.box _ fx _ x₁) fy', prZ,
        proj_eq_self ((cone_fix _).1.cconv (cone_fix _).2) fy']
    have lG := ((O.lift_G h hG).smul h hG (WindowUpperEndNNReal η l)).near _ u₁
    rw [← pr (nG.inN _ u₁) (nG.eqv.fix u₁) ((lG.dig u₁ hp (isBoundedBorelProfile_levelDigitProfile ((IsBoundedBorelProfile.const 0).smul _))).1 t) f₀,
      ← pr ((isNormalPoint_digitSum p₂).inN _ u₁) ((isNormalPoint_digitSum (D := D) p₂).eqv.fix u₁)
        (((near_refl _ _).dig u₁ hp p₂).1 t) (p₁.eqv.fix u₀), ← split, box_comm (digitSum D _ _ (vE p j 1))]
    exact ((proj_lip ((cone_fix (vE p j 0)).1.cconv (cone_fix _).2)).dist_le_mul _ _).trans_eq (one_mul _)

end AbcFoundations.JetTheory.CutLift
