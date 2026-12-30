module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.LowerBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {η l : ℝ} {D : Digits W} {G : UniformVariablePoint W j}

section Bands
variable {M : FiniteLengthSystem.{0} (Kb p)} {B : Bands p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : Vec p}
theorem finForm_lapply (i : ℕ) : FinForm p (Finsupp.lapply i) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
    (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
theorem par_keptAll (hγ : IsBoundedBorelProfile p γ) (hy : B.KeptAll y) {i : ℕ} (hd : d i ≠ 0) :
    HCone.Par (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  par_of_keeps (B.opp hγ (finForm_lapply i) hd) ((hy.orthogonal_and_keeps_profiles hγ).2.2 d _ (finForm_lapply i) hd)
theorem kept_swap (hγ : IsBoundedBorelProfile p γ) (hy : B.KeptAll y) (hy' : B.KeptAll y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hd
  rw [box_comm _ y', box_comm y y', HCone.Par.assoc (B.opp hγ (finForm_lapply i) hi) (par_keptAll hγ hy' hi)
    (par_keptAll hγ hy hi)]
theorem kept_shuffle (hγ : IsBoundedBorelProfile p γ) (hy : B.KeptAll y) (hy' : B.KeptAll y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have ne : d' ≠ 0 := ind.ne_zero 1
  have opp := B.opp hγ (finForm_lapply i) hd
  have par : HCone.Par (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [HCone.Par, coneInner_comm, B.inner_F_F_eq_zero_of_linearIndependent hγ hγ ind, B.inner_F_H_eq_zero₂ hγ hγ (finForm_lapply i) ne hd', add_zero]
  rw [box_comm, ← HCone.Par.assoc opp (HCone.Par.box opp (par_keptAll hγ hy' hd) par) (par_keptAll hγ hy hd),
    kept_swap hγ hy' hy ne, box_comm y' y, box_comm (B.F γ d),
    HCone.Par.assoc opp (par_keptAll hγ (B.fibCone_keptAll.cone.box _ hy _ hy') hd) par]
end Bands

omit [Fact p.Prime] in
theorem off_renaming {γ : Ren} {I J : Finset Name} (hγ : Renaming γ.1 I) (hd : Disjoint J I) {a b : NameSampleSpace}
    (h : off J a b) : off J (γ.1 a) (γ.1 b) := funext fun n => by
  by_cases hn : n.1 ∈ I
  · exact congrFun (hγ.2 a b (funext fun m => congrFun h ⟨m.1, Finset.disjoint_right.1 hd m.2⟩)) ⟨n.1, hn⟩
  · exact (congrFun (hγ.1 a) ⟨n.1, hn⟩).trans ((congrFun h n).trans (congrFun (hγ.1 b) ⟨n.1, hn⟩).symm)

variable [W.IsDense] {O : InvMember D η l G} (h : Par p η l) (hG : Good D η l j G) {u Φ : W.M.F}
omit h hG in
theorem Lim.inN (hΦ : Lim O u Φ) : InInvariantPolarCone Φ := by
  obtain ⟨Ξ, Ξ', R⟩ := exists_ray W j 2
  have p₁ := isBoundedBorelProfile_levelDigitProfile (η := η) (l := l) (j := j) (ϱ := WindowUpperEndNNReal η l) (isBoundedBorelProfile_psi (p := p) η l)
  have p₂ := isBoundedBorelProfile_levelDigitProfile (η := η) (l := l) (j := j) (ϱ := WindowUpperEndNNReal η l) (IsBoundedBorelProfile.const (p := p) 0)
  have g₀ := gen_two (p := p) (j := j) zero_ne_one
  have near : Near Ξ Φ (xiD D η l j) := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.livesOn (fix_pair (isNormalPoint_digitSum p₁).eqv (isNormalPoint_digitSum p₂).eqv g₀.unif))).trans hΦ.near
  simpa using near.inN R.opp ((isCone_keeps R.opp).box _ (R.keeps_digitSum_vE D p₁ two_pos) _ (R.keeps_digitSum_vE D p₂ one_lt_two))
    (inInvariantPolarCone_box_pair (isNormalPoint_digitSum p₁) (isNormalPoint_digitSum p₂) g₀.unif) R.inv 0

include h hG
theorem act_G (g : FinitaryGLZModPow p j) {a : AA p j} (ha : reduceVecModP a ≠ 0) : O.T.b.fil g (O.G' a) = O.G' (g.1 a) := by
  rw [O.T.b_fil, finitaryGLAction_fil, (isNormalPoint_up_succ h hG).eqv _ _ (uniform_of_reduceVecModP_ne_zero ha), renameVar_rho_fE]
theorem Lim.move (hΦ : Lim O u Φ) (g : FinitaryGLZModPow p j) : rho _ ιE g • Φ ∈ BlockConeClosure G g {0, 1} (WindowUpperEndNNReal η l) ∧
    O.gr (rho _ ιE g • Φ) = xiG O (fr g 0) (fr g 1) ∧ (planeBlock g 0 1).LivesOnBlock (rho _ ιE g • Φ) := by
  refine ⟨by simpa using BlockConeClosure.move h hG hΦ.cu g, ?_, by simpa [Blk.LivesOnBlock, planeBlock] using hΦ.on⟩
  rw [InvMember.gr, ← finitaryGLAction_fil, ← O.T.b_fil, ← InvMember.gr, hΦ.gr, xiG, xiG, ← act_G h hG g (reduceVecModP_eA_ne 0),
    ← act_G h hG g (reduceVecModP_eA_ne 1), ← O.act_F h hG (isBoundedBorelProfile_psi η l) g (reduceVecModP_eA_ne 0)]
  simp only [Act.fil, FiniteLengthSystem.mapFiltration_box, FiniteLengthSystem.mapFiltration_smul₂]

theorem up_frame_mem_frameConeClosure (O : InvMember D η l G) (g : FinitaryGLZModPow p j) (a : ℕ) : G.up (j + 1) (fE (fr g a)) ∈ FrameConeClosure G g :=
  mem_frameConeClosure_of_inU ((O.lift_G h hG).inU h hG g a)
theorem gr_up_box_four (g : FinitaryGLZModPow p j) (a b c d : ℕ) : (O.G' (fr g a) ⊞₂ O.G' (fr g b)) ⊞₂ (O.G' (fr g c) ⊞₂ O.G' (fr g d)) =
    O.gr ((G.up (j + 1) (fE (fr g a)) ⊞₂ G.up (j + 1) (fE (fr g b))) ⊞₂
      (G.up (j + 1) (fE (fr g c)) ⊞₂ G.up (j + 1) (fE (fr g d)))) := by
  have mem := up_frame_mem_frameConeClosure h hG O g
  have cone := (cone_frameConeClosure h hG g).1
  rw [InvMember.gr, (gr_frameConeClosure h hG O.T (cone.box _ (mem a) _ (mem b)) (cone.box _ (mem c) _ (mem d))).2.1,
    (gr_frameConeClosure h hG O.T (mem a) (mem b)).2.1, (gr_frameConeClosure h hG O.T (mem c) (mem d)).2.1]

theorem xiG_flat (i : ℕ) :
    xiG O (eA 0 + eA (2 * i + 2)) (eA 1 + eA (2 * i + 3)) ⊞₂ xiG O (eA (2 * i + 2)) (eA (2 * i + 3)) =
      xiG O (eA 0) (eA 1) ⊞₂ xiG O (eA (2 * i + 2)) (eA (2 * i + 3)) := by
  have hψ := isBoundedBorelProfile_psi (p := p) η l
  obtain ⟨b₀, b₁, b₂⟩ := frame_frB (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have kept : ∀ {a b : AA p j}, reduceVecModP a ≠ 0 → reduceVecModP b ≠ 0 → O.Z.KeptAll (WindowUpperEndNNReal η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.fibCone_keptAll.cone.smul _ _ (keptAll_V O h hG ha hb)
  have ind := indep_fr (frB p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have ind' : LinearIndependent (ZMod p) ![reduceVecModP (eA 0 : AA p j), reduceVecModP (eA (2 * i + 2) : AA p j)] :=
    indep_fr 1 (by omega)
  have V := gr_up_box_four (O := O) h hG (frB p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := gr_up_box_four (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.read_up h j.le_succ).2.1
  have e := le_tens (isNormalPoint_up_succ h hG) (isNormalPoint_up_succ h hG) (isNormalPoint_up_succ h hG).eqv (isNormalPoint_up_succ h hG).eqv flat flat _ _
    ((gen_two zero_ne_one).pair (gen_two (a := 2 * i + 2) (b := 2 * i + 3) (by omega)) (disjoint_namePair (by omega))).unif
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, fE, fE, form_add, form_add] at V
  rw [xiG, xiG, xiG, kept_shuffle hψ (kept (b₀ ▸ reduceVecModP_fr_ne _ 0) (b₁ ▸ reduceVecModP_fr_ne _ 1))
      (kept (reduceVecModP_eA_ne _) (reduceVecModP_eA_ne _)) ind (i := 0) (by simp [reduceVecModP_add, reduceVecModP_eA]) (by simp [reduceVecModP_eA]),
    kept_shuffle hψ (kept (reduceVecModP_eA_ne _) (reduceVecModP_eA_ne _)) (kept (reduceVecModP_eA_ne _) (reduceVecModP_eA_ne _)) ind' (i := 0)
      (by simp [reduceVecModP_eA]) (by simp [reduceVecModP_eA]), reduceVecModP_add, O.Z.flatF hψ ind', ← smul_box, ← smul_box, V]
  exact congrArg₂ (fun x y => WindowUpperEndNNReal η l • x ⊞₂ y) ((congrArg O.gr e).trans V'.symm) rfl

theorem Lim.flat (hΦ : Lim O u Φ) (i : ℕ) : rho _ ιE (frA p j i * frC p j i) • Φ ⊞₂ rho _ ιE (frC p j i) • Φ =
    Φ ⊞₂ rho _ ιE (frC p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := frame_frA (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := frame_frB (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := frame_frC (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : fr (frA p j i * frC p j i) 0 = eA 0 + eA (2 * i + 2) := by rw [fr_mul, c₀, ← a₀]
  have e₁ : fr (frA p j i * frC p j i) 1 = eA 1 + eA (2 * i + 3) := by rw [fr_mul, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (frA p j i * frC p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (frC p j i)
  have disj : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := BlockConeClosure.sp h hG (frameSpan_pair (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := BlockConeClosure.sp h hG (frameSpan_pair (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have m₅ := BlockConeClosure.sp h hG (frameSpan_pair (g' := 1) c₀ c₁) m₂
  have sp : Sp (frB p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) = Sp 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => mem_frameSpan (1 : FinitaryGLZModPow p j) hl
    have frb := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => mem_frameSpan (frB p j i) hl
    refine sp_eq ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and, forall_eq] at one frb ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at frb
      exact ⟨⟨(Submodule.add_mem_iff_left _ frb.2.1).1 frb.1.1,
        (Submodule.add_mem_iff_left _ frb.2.2).1 frb.1.2⟩, frb.2⟩
  rw [← dist_eq_zero, ← (gr_frameConeClosure h hG O.T (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure (BlockConeClosure.sp h hG sp (BlockConeClosure.box h hG disj m₃ m₄)))
      (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure (BlockConeClosure.box h hG disj hΦ.cu m₅))).1, (gr_frameConeClosure h hG O.T (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure m₃) (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure m₄)).2.1,
    (gr_frameConeClosure h hG O.T (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure hΦ.cu) (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure m₅)).2.1, dist_eq_zero]
  change O.gr _ ⊞₂ O.gr _ = O.gr _ ⊞₂ O.gr _
  rw [g₁, g₂, hΦ.gr, e₀, e₁, c₀, c₁, xiG_flat h hG]

theorem Lim.fix (hΦ : Lim O u Φ) : Fix (vP p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, far⟩ := exists_far (p := p) (j := j) I
  replace far := far i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := frame_frA (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := frame_frC (p := p) (j := j) i
  have gJ := gen_two (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : NameSampleSpace → Γ}, variableMap₂ γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.varMove_eq_of_disjoint hI far.symm gJ.dep)
  have cov := cov_planeBlock (g := frC p j i) (by omega) c₂ c₃ c₄
  have cov' := cov_planeBlock (g := frA p j i * frC p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [fr_mul, c₂]; exact a₂ 0 (by omega) (by omega)) (by rw [fr_mul, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [fr_mul, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := is_planeBlock (frC p j i) zero_ne_one
  have is' := is_planeBlock (frA p j i * frC p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [fr_mul, fr_mul, c₀, c₁, ← fr, ← fr, a₀, a₁, fE, fE, form_add, form_add] at is'
  have on : LivesOn (namePair p j (2 * i + 2) (2 * i + 3)) (rho _ ιE (frC p j i) • Φ) :=
    block_names_on_iff_livesOn.1 ((Blk.on_congr (is.symm.trans gJ.is) cov _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • rho _ ιE (frA p j i * frC p j i) • Φ = rho _ ιE (frA p j i * frC p j i) • Φ :=
    fixed_of_on (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ off_renaming hI far (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [g_box] at e
  rw [fixed, on γ I hI far, hΦ.flat h hG i] at e
  have off := hΦ.on.off (W := W) (disjoint_namePair (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (N_cancel (hΦ.inN.g _) (block_names_on_iff_livesOn.2 on) (block_names_off_iff_livesOff.2 (off.g hI far)) (block_names_off_iff_livesOff.2 off)).1,
    box_comm, ← e, box_comm, dist_self]

end AbcFoundations.JetTheory.CutLift
