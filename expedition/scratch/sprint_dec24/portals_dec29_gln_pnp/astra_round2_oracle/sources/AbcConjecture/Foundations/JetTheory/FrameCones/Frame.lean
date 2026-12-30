module

public import AbcConjecture.Foundations.JetTheory.FrameCones.FrameLevels
import AbcConjecture.Foundations.Preliminaries.ConeSums.Regrouping

@[expose] public section

open Filter
open scoped NNReal BigOperators Matrix
noncomputable section
namespace AbcFoundations.JetTheory.FrameCones
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : FinitaryGLZModPow p j} {d : ℕ} {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem form_eq {q : ℕ} (a : ℕ →₀ ZMod q) (ω : NameSampleSpace) :
    form q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => coord q (ι l) ω) a := rfl

theorem linearIndependent_frame {R : Type} [CommRing R] (g : FinitaryGLRing R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have all := (Finsupp.linearIndependent_single_one R ℕ).map' g.1.toLinearMap g.1.ker
  exact all.comp (fun l : s => l.1) Subtype.val_injective

theorem exists_matrix {R : Type} [CommRing R] [Nontrivial R] {g g' : FinitaryGLRing R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s') (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  rw [Set.image_eq_range, Set.image_eq_range] at e
  let b := Module.Basis.span (linearIndependent_frame g s)
  let b' := (Module.Basis.span (linearIndependent_frame g' s')).map (LinearEquiv.ofEq _ _ e.symm)
  let c := b'.reindex (b.indexEquiv b').symm
  refine ⟨b.indexEquiv b', (b.toMatrix c)ᵀ, ?_, fun α => ?_⟩
  · have := b.invertibleToMatrix c
    exact (Matrix.isUnit_transpose _).2 (isUnit_of_invertible _)
  · have := congrArg Subtype.val (b.sum_toMatrix_smul_self c α)
    simpa [b, b', c] using this.symm

theorem span_fr (hg : FinitaryGLRing.MemFiniteLevel g d) : Submodule.span (ZMod (p ^ (j + 1))) (fr g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (fr (1 : FinitaryGLZModPow p j) '' Finset.range d) := by
  set N := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (Finset.range d : Set ℕ)
  have one : Submodule.span _ (fr (1 : FinitaryGLZModPow p j) '' Finset.range d) = N := (Finsupp.supported_eq_span_single _ _).symm
  have map : Submodule.span _ (fr g '' Finset.range d) = N.map g.1.toLinearMap := by
    rw [← one, Submodule.map_span, Set.image_image]
    rfl
  have le : N.map g.1.toLinearMap ≤ N := by
    rw [← map, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact Finset.coe_subset.2 (hg.2 l (by simpa using hl))
  have fin : (N : Set (AA p j)).Finite := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp _).symm.toEquiv
  have maps : Set.MapsTo g.1 N N := fun a ha => le ⟨a, ha, rfl⟩
  rw [map, one]
  exact le_antisymm le ((fin.injOn_iff_bijOn_of_mapsTo maps).1 g.1.injective.injOn).surjOn

omit [Fact p.Prime] in
theorem funOf_form {a : AA p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (fr g '' s)) :
    FunOf (form _ ι a) fun ω (l : s) => frm ι g l ω := fun ω ω' e => by
  rw [form_eq, form_eq]
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  exact congrFun e ⟨l, hl⟩

theorem unif_lin {R : Type} [CommRing R] [Fintype R] {E : σ → NameSampleSpace → R} (hE : Unif fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : Unif fun ω α => lin (M α) E ω :=
  hE.comp (balanced_hom M.mulVecLin.toAddMonoidHom (Matrix.mulVec_surjective_iff_isUnit.2 hM))
theorem unif_two {R : Type} [AddCommGroup R] [Fintype R] {E : σ → NameSampleSpace → R} (hE : Unif fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : Unif (pair (E a) (E b)) :=
  hE.comp (balanced_hom ((Pi.evalAddMonoidHom _ a).prod (Pi.evalAddMonoidHom _ b)) fun c =>
    ⟨fun α => if α = a then c.1 else c.2, by simp [hab.symm]⟩)

structure Nice (x : UniformVariablePoint W (j + 1)) (m : ℝ) : Prop where
  isNormalPoint₂ : IsNormalPoint x
  flat : ShiftLe x x
  le_F : ShiftLe x (FZ W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, Unif E → x (fun ω => β * E ω) = x E
  mass : ∀ E, Unif E → ip (FZ W E) (x E) = m
def V (ι : ℕ ↪ ℕ) (x : UniformVariablePoint W (j + 1)) (g : FinitaryGLZModPow p j) (s : Finset ℕ) : W.M.F := finsetBoxSum s fun l => x (frm ι g l)

variable {x y : UniformVariablePoint W (j + 1)} {m : ℝ}
theorem rho_V (hx : Eqv x) (g' : FinitaryGLZModPow p j) : rho _ ι g' • V ι x g s = V ι x (g' * g) s := by
  rw [V, renaming_smul_finsetBoxSum]
  exact finsetBoxSum_congr₃ fun l _ => by rw [hx _ _ (unif_frm_one ι g l), renameVar_rho_frm]
theorem V_livesOn (hx : Eqv x) (hg : FinitaryGLRing.MemFiniteLevel g d) : LivesOn (nms (p ^ (j + 1)) ι d) (V ι x g (Finset.range d)) :=
  (cone_livesOn _).1.finsetBoxSum₂ fun l hl =>
    (hx.fix (unif_frm_one ι g l)).livesOn (form_dependsOn ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]
theorem nice_of_good {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G) :
    Nice (G.up (j + 1)) (j * wd η) :=
  let ⟨a, b, c, d, e, _⟩ := hG.read_up h j.le_succ
  ⟨a, b, c, d, e⟩

theorem exists_flat (hx : IsNormalPoint x) {E : σ → NameSampleSpace → ZMod (p ^ (j + 1))} (hE : Unif fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, FlatCone 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, InInvariantPolarCone y :=
  let ⟨one, ind⟩ := unif_pi_iff.1 hE
  N_flat ind fun α => ⟨hx.inN _ (one α), hx.eqv.fix (one α)⟩

theorem boxSum_linear_eq_of_invertible (hx : Nice x m) {E : σ → NameSampleSpace → ZMod (p ^ (j + 1))} (hE : Unif fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (finsetBoxSum Finset.univ fun α => x (lin (M α) E)) = finsetBoxSum Finset.univ fun α => x (E α) := by
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun M =>
    IsUnit M ∧ (finsetBoxSum Finset.univ fun α => x (lin (M α) E)) = finsetBoxSum Finset.univ fun α => x (E α)
  have add : ∀ (n : ℕ) M a b, a ≠ b → P M → P (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
    rintro n M a b hab ⟨unit, e⟩
    have unit' : IsUnit (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
      rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self _ hab, ← Matrix.isUnit_iff_isUnit_det]
    obtain ⟨𝒦, flat, mem, -⟩ := exists_flat hx.isNormalPoint₂ (unif_lin hE unit)
    obtain ⟨𝒦', flat', mem', -⟩ := exists_flat hx.isNormalPoint₂ (unif_lin hE unit')
    have row : lin (M a + (n : ZMod (p ^ (j + 1))) • M b) E = fun ω => lin (M a) E ω + n • lin (M b) E ω := by
      funext ω
      simp [lin, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨unit', Eq.trans ?_ e⟩
    rw [flat.finsetBoxSum_two₂ hab mem, flat'.finsetBoxSum_two₂ hab mem', Matrix.updateRow_self, Matrix.updateRow_ne hab.symm, row,
      hx.flat.nsmul hx.isNormalPoint₂.eqv hx.isNormalPoint₂.eqv n (unif_two (unif_lin hE unit) hab)]
    refine congrArg _ (finsetBoxSum_congr₃ fun c hc => ?_)
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))]
  refine (stab_induction ∅ P ⟨isUnit_one, finsetBoxSum_congr₃ fun a _ => congrArg x (funext fun ω => ?_)⟩ ?_
    (fun M a b hab _ h => by simpa using add 1 M a b hab h) (add p) M hM (by simp)).2
  · simp [lin, Matrix.one_apply]
  · rintro M a β ⟨unit, e⟩
    refine ⟨?_, Eq.trans (finsetBoxSum_congr₃ fun c _ => ?_) e⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      exact β.isUnit.mul ((Matrix.isUnit_iff_isUnit_det M).1 unit)
    · rcases eq_or_ne c a with rfl | hc
      · rw [Matrix.updateRow_self, ← hx.unit β _ ((unif_pi_iff.1 (unif_lin hE unit)).1 c)]
        exact congrArg x (funext fun ω => by simp [lin, Finset.mul_sum, mul_assoc])
      · rw [Matrix.updateRow_ne hc]

theorem flat_V (hx : IsNormalPoint x) (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, FlatCone 𝒦 ∧ (∀ l ∈ s, x (frm ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, InInvariantPolarCone y :=
  (exists_flat hx (unif_frm_on ι g s)).imp fun _ h => ⟨h.1, fun l hl => h.2.1 ⟨l, hl⟩, h.2.2⟩

theorem V_frame (hx : Nice x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (fr g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (fr g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨two_le p j⟩
  obtain ⟨i, M, hM, row⟩ := exists_matrix e
  obtain ⟨𝒦, flat, mem, -⟩ := flat_V hx.isNormalPoint₂ ι g s
  obtain ⟨𝒦', flat', mem', -⟩ := flat_V hx.isNormalPoint₂ ι g' s'
  have left : V ι x g s = finsetBoxSum Finset.univ fun α : s => x (frm ι g α) :=
    flat.finsetBoxSum_eq_of_inner mem (fun α _ => mem α α.2) fun z _ => (Finset.sum_coe_sort s fun l => ip z (x (frm ι g l))).symm
  have right : V ι x g' s' = finsetBoxSum Finset.univ fun α : s => x (frm ι g' (i α)) :=
    flat'.finsetBoxSum_eq_of_inner mem' (fun α _ => mem' _ (i α).2) fun z _ =>
      (Finset.sum_coe_sort s' fun l => ip z (x (frm ι g' l))).symm.trans
        (i.sum_comp fun α => ip z (x (frm ι g' α))).symm
  rw [left, right, ← boxSum_linear_eq_of_invertible hx (unif_frm_on ι g s) hM]
  refine finsetBoxSum_congr₃ fun α _ => congrArg x (funext fun ω => ?_)
  rw [frm, fr, row, form_eq, map_sum]
  simp only [_root_.map_smul, smul_eq_mul]
  rfl
theorem V_range (hx : Nice x m) (hg : FinitaryGLRing.MemFiniteLevel g d) : V ι x 1 (Finset.range d) = V ι x g (Finset.range d) :=
  V_frame hx (span_fr hg).symm

theorem frameSum_inInvariantPolarCone (hx : IsNormalPoint x) : InInvariantPolarCone (V ι x g s) :=
  let ⟨_, flat, mem, inN⟩ := flat_V hx ι g s
  inN _ (flat.finsetBoxSum_mem mem)
theorem V_kept (hx : Eqv x) : V ι x g s ∈ Kept W ι g :=
  cone_kept.finsetBoxSum₂ fun l _ => kept_of_fix (hx.fix (unif_frm_one ι g l))

theorem inner_frame_V_of_fix (hx : IsNormalPoint x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : Fix (frm ι g i) u) :
    ip (V ι x g s) u = ip (x (frm ι g i)) u := by
  obtain ⟨𝒦, flat, mem, -⟩ := flat_V hx ι g s
  have split : V ι x g s = V ι x g (s.erase i) ⊞₂ x (frm ι g i) := by
    rw [box_comm, V, V, ← finsetBoxSum_insert (u := fun l => x (frm ι g l)) flat (Finset.notMem_erase i s)
      (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]
  have ind : Indep (fun ω (l : s.erase i) => frm ι g l ω) (frm ι g i) :=
    (indep_frm ι g (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s))).mono (fun _ _ e => e)
      fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have fix : Fix (fun ω (l : s.erase i) => frm ι g l ω) (V ι x g (s.erase i)) :=
    (cone_fix _).1.finsetBoxSum₂ fun l hl => (hx.eqv.fix (unif_frm_one ι g l)).mono fun _ _ e => congrFun e ⟨l, hl⟩
  have := (N_prod_var ind (x' := 0) (frameSum_inInvariantPolarCone hx) (fun _ _ => (coneInner_zero_left _).le) (by simpa using frameSum_inInvariantPolarCone hx) fix
    (cone_fix _).1.zero (hx.eqv.fix (unif_frm_one ι g i)) hu).2.1
  rw [split, ← zero_box u, this, coneInner_zero_right, zero_add, zero_box]

theorem inner_frame_V_Theta (hx : Nice x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    ip (V ι x g s) (Theta W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(level_theta ι g β).ip_eq _ (V_kept hx.isNormalPoint₂.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  rw [(is_frm ι g l).top, inner_frame_V_of_fix hx.isNormalPoint₂ (hβ hl) (fix_varFiltration (unif_frm_one ι g l).1), coneInner_comm,
    hx.mass _ (unif_frm_one ι g l)]

theorem theta_ones_V : Theta W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (FZ W) g s := by
  refine (level_theta ι g _).unique (IsLevel.isLevel_boxSum cone_kept fun l _ => ?_) fun z _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
  have := level_theta (W := W) ι g (Finsupp.single l (1 : ℝ≥0))
  rwa [theta_single_nonneg, one_smul] at this

theorem boxSum_box_boxSum (hx : IsNormalPoint x) (hy : IsNormalPoint y) {A B : ℕ → NameSampleSpace → ZMod (p ^ (j + 1))}
    (h : Unif (pair (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (finsetBoxSum s fun l => x (A l)) ⊞₂ (finsetBoxSum s fun l => y (B l)) = finsetBoxSum s fun l => x (A l) ⊞₂ y (B l) := by
  have sum : Unif fun ω (α : s ⊕ s) => Sum.elim (fun l : s => A l) (fun l : s => B l) α ω := by
    convert h.comp (balanced_equiv (Equiv.sumArrowEquivProdArrow s s _).symm) using 1
    funext ω α
    cases α <;> rfl
  obtain ⟨one, ind⟩ := unif_pi_iff.1 sum
  obtain ⟨𝒦, flat, mem, -⟩ := N_flat ind (x := Sum.elim (fun l : s => x (A l)) fun l : s => y (B l)) (by
    rintro (l | l)
    exacts [⟨hx.inN _ (one (.inl l)), hx.eqv.fix (one (.inl l))⟩, ⟨hy.inN _ (one (.inr l)), hy.eqv.fix (one (.inr l))⟩])
  exact (flat.finsetBoxSum_box₂ (fun l hl => mem (.inl ⟨l, hl⟩)) fun l hl => mem (.inr ⟨l, hl⟩)).symm

theorem shift_V (hx : Nice x m) {τ : Ren} (hτ : ShiftOn (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V ιE x 1 (Finset.range d) ⊞₂ FZ W (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d)) =
      V ιO x 1 (Finset.range d) ⊞₂ FZ W (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d)) := by
  have one : FinitaryGLRing.MemFiniteLevel (1 : FinitaryGLZModPow p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have co : ∀ ι l, frm ι (1 : FinitaryGLZModPow p j) l = coord _ (ι l) := form_single
  have OE := unif_swap (uniform_pair_even_odd_coords (two_le p j) (Finset.range d))
  have moved : τ • V ιE x 1 (Finset.range d) =
      finsetBoxSum (Finset.range d) fun l => x fun ω => coord _ (ιO l) ω + coord _ (ιE l) ω := by
    rw [V, renaming_smul_finsetBoxSum]
    refine finsetBoxSum_congr₃ fun l hl => ?_
    rw [hx.isNormalPoint₂.eqv _ _ (unif_frm_one ιE 1 l), co, (hτ.2 l hl).1]
    simp only [add_comm]
  rw [moved, ← (theta_ones_range one).1, theta_ones_V, V, V]
  simp only [co]
  rw [boxSum_box_boxSum (A := fun l => coord _ (ιO l)) hx.isNormalPoint₂ isNormalPoint_FZ OE,
    boxSum_box_boxSum (A := fun l ω => coord _ (ιO l) ω + coord _ (ιE l) ω) hx.isNormalPoint₂ isNormalPoint_FZ (unif_shear OE)]
  refine finsetBoxSum_congr₃ fun l _ => hx.le_F _ _ ?_
  exact unif_two (unif_coord (two_le p j) ⟨![ιO l, ιE l], by simp [Function.Injective, Fin.forall_fin_two,
    ιE_ne_ιO, (ιE_ne_ιO l l).symm]⟩) (zero_ne_one' (Fin 2))

end AbcFoundations.JetTheory.FrameCones
