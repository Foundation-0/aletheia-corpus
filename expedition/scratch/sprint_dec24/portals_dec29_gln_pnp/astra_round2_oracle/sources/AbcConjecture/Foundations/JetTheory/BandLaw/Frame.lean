module

public import AbcConjecture.Foundations.JetTheory.BandLaw.FrameClasses

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

namespace BandLaw

theorem vmv_inv_frame_eq_coord (g : FinitaryGLZModPow p j) (i : ℕ) :
    variableMap₂ (rho _ ιE g)⁻¹ (fE (fr g i)) = coord (p ^ (j + 1)) (ιE i) := by
  rw [← map_inv, rho_form ιE two_le_q, ← form_single]
  exact congrArg _ (g.1.symm_apply_apply _)

theorem unif_fr_one (g : FinitaryGLZModPow p j) (i : ℕ) : Unif (fE (fr g i)) := uniform_of_reduceVecModP_ne_zero (reduceVecModP_fr_ne g i)

theorem on_fr {g : FinitaryGLZModPow p j} {i : ℕ} {y : W.M.F} (hy : Fix (fE (fr g i)) y) : (frBlk ιE g i).LivesOnBlock y :=
  hy.on (le_of_eq (frBlk_is g i).symm)

theorem name_mem_image_iff {q i : ℕ} {s : Finset ℕ} : nm q (ιE i) ∈ s.image (fun l => nm q (ιE l)) ↔ i ∈ s :=
  Function.Injective.mem_finset_image (f := fun l => nm q (ιE l)) fun _ _ e => ιE.injective (congrArg Prod.snd e)

theorem mem_nameSet_iff {q n i : ℕ} : nm q (ιE i) ∈ nms q ιE n ↔ i < n := name_mem_image_iff.trans Finset.mem_range

theorem livesOn_of_on {g : FinitaryGLZModPow p j} {i n : ℕ} (hg : FinitaryGLRing.MemFiniteLevel g n) (hi : i < n) {y : W.M.F}
    (hy : (frBlk ιE g i).LivesOnBlock y) : LivesOn (nms (p ^ (j + 1)) ιE n) y := by
  have := (LivesOn.mono hy (Finset.singleton_subset_iff.2 (mem_nameSet_iff.2 hi))).renaming (rho_renaming ιE two_le_q hg)
  rwa [frBlk, smul_inv_smul] at this

theorem dependsOn_coordinateRestriction (I : Finset Name) : DependsOn (CoordinateRestriction₂ I) (I : Set Name) :=
  fun _ _ h => funext fun n => h n n.2

variable [W.IsDense]

theorem off_fr {g : FinitaryGLZModPow p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i) {y : W.M.F}
    (hy : Fix (fun ω α => fE (fr g (ι α)) ω) y) : (frBlk ιE g i).Off W y := by
  have dep : DependsOn (variableMap₂ (rho _ ιE g)⁻¹ fun ω α => fE (fr g (ι α)) ω)
      (((Finset.univ.image ι).image fun l => nm (p ^ (j + 1)) (ιE l) : Finset Name) : Set Name) := fun ω ω' e => by
    funext α
    have := fun ω => congrFun (vmv_inv_frame_eq_coord g (ι α)) ω
    refine (this ω).trans (Eq.trans ?_ (this ω').symm)
    rw [coord, coord, e _ (Finset.mem_coe.2 (name_mem_image_iff.2 (by simp)))]
  refine ((hy.smul _).livesOn dep).off ?_
  rw [frBlk, Finset.disjoint_singleton_left, name_mem_image_iff]
  simpa using hι

theorem off_fr_ne {g : FinitaryGLZModPow p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : Fix (fE (fr g l)) y) :
    (frBlk ιE g i).Off W y :=
  off_fr (fun _ : Unit => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem frameBlock_off_of_coordinateRestriction {g : FinitaryGLZModPow p j} {i : ℕ} (hg : ∀ l < i, fr g l = eA l) {y : W.M.F}
    (hy : Fix (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE i)) y) : (frBlk ιE g i).Off W y := by
  refine off_fr (fun l : Fin i => l) (fun l => l.2.ne) (hy.mono fun ω ω' e => ?_)
  have : Setoid.ker (fun ω (l : Fin i) => coord (p ^ (j + 1)) (ιE l) ω) ω ω' := funext fun l => by
    have := congrFun e l
    rwa [hg l l.2, fE, form_single] at this
  rw [block_names_is_coord ιE two_le_q i] at this
  exact this

theorem off_fr_of_livesOn {g : FinitaryGLZModPow p j} {i n : ℕ} (hg : FinitaryGLRing.MemFiniteLevel g n) (hi : i < n) {I : Finset Name}
    (hI : Disjoint (nms (p ^ (j + 1)) ιE n) I) {y : W.M.F} (hy : LivesOn I y) : (frBlk ιE g i).Off W y := by
  have fix : (rho _ ιE g)⁻¹ • y = y := inv_smul_eq_iff.2 (hy _ _ (rho_renaming ιE two_le_q hg) hI.symm).symm
  rw [Blk.Off, frBlk, fix]
  exact hy.off (hI.mono_left (Finset.singleton_subset_iff.2 (mem_nameSet_iff.2 hi)))

theorem inner_box_of_off {B : Blk} {x y u : W.M.F} (hN : InInvariantPolarCone x) (hx : B.LivesOnBlock x) (hy : B.Off W y) (hu : B.Off W u) :
    ip (x ⊞₂ y) u = ip y u := by
  have cone : IsCone (Set.range fun c : ℝ≥0 => c • x) :=
    ⟨⟨0, HCone.zero_smul x⟩, by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_box_smul a b x).symm⟩⟩
  have := N_prod (B := B) cone (by rintro _ ⟨c, rfl⟩; exact ⟨hN.smul c, (cone_on B).1.smul c _ hx⟩)
    ⟨1, one_smul _ x⟩ cone.zero hy hu
  simpa using this.2.1

theorem exists_flat (g : FinitaryGLZModPow p j) (s : Finset ℕ) {x : ℕ → W.M.F} (hx : ∀ l, InInvariantPolarCone (x l) ∧ Fix (fE (fr g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, FlatCone 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 :=
  let ⟨𝒦, h, h', _⟩ := N_flat (unif_pi_iff.1 (unif_fr g (Function.Embedding.subtype (· ∈ s)))).2
    (x := fun l : s => x l) fun l => hx l
  ⟨𝒦, h, fun l hl => h' ⟨l, hl⟩⟩

theorem finsetBox_erase (g : FinitaryGLZModPow p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, InInvariantPolarCone (x l) ∧ Fix (fE (fr g l)) (x l)) : finsetBoxSum s x = x i ⊞₂ finsetBoxSum (s.erase i) x := by
  obtain ⟨𝒦, h, h'⟩ := exists_flat g s hx
  rw [← finsetBoxSum_insert h (s.notMem_erase i) (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]

omit [W.IsDense] in
theorem finsetBox_congr {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) : finsetBoxSum s x = finsetBoxSum s y := by
  rw [finsetBoxSum, finsetBoxSum, List.map_congr_left fun l hl => e l (Finset.mem_toList.1 hl)]

theorem exists_disjoint_livesOn_yH {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G) {φ : Form p}
    (hφ : FinForm p φ) {n : ℕ} (hn : VanishesOnInitialSpan p n φ) :
    ∃ I, Disjoint (nms (p ^ (j + 1)) ιE n) I ∧ LivesOn I (yH D η l G φ) := by
  obtain ⟨m, hm⟩ := (FinForm.eventually hφ).exists
  refine ⟨_, ?_, (hyperplanePoint_inN_and_livesOn h hG hφ).2 (Finset.Ico n m) fun i hi => ?_⟩
  · rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [mem_nameSet_iff, not_lt]
    exact (Finset.mem_Ico.1 hi).1
  · rcases lt_or_ge i n with hi' | hi'
    · exact hn i hi'
    · exact hm i (by rw [Finset.mem_Ico] at hi; omega)

variable {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G)
include h hG

theorem isNormalPoint_up_succ₃ : IsNormalPoint (G.up (j + 1)) := (hG.read_up h j.le_succ).1

theorem G_basic {a : AA p j} (ha : reduceVecModP a ≠ 0) :
    InInvariantPolarCone (G.up (j + 1) (fE a)) ∧ Fix (fE a) (G.up (j + 1) (fE a)) :=
  ⟨(isNormalPoint_up_succ₃ h hG).inN _ (uniform_of_reduceVecModP_ne_zero ha), (isNormalPoint_up_succ₃ h hG).eqv.fix (uniform_of_reduceVecModP_ne_zero ha)⟩

theorem f_basic {a : AA p j} (ha : reduceVecModP a ≠ 0) : InInvariantPolarCone (fOf G (fE a)) ∧ Fix (fE a) (fOf G (fE a)) :=
  ⟨(hG.f_normalPoint h).inN _ (uniform_of_reduceVecModP_ne_zero ha), (hG.f_normalPoint h).eqv.fix (uniform_of_reduceVecModP_ne_zero ha)⟩

theorem inN_and_fix_Cp {a : AA p j} (ha : reduceVecModP a ≠ 0) : InInvariantPolarCone (LiftedLevelPoint D η l j (fE a)) ∧ Fix (fE a) (LiftedLevelPoint D η l j (fE a)) :=
  ⟨(hG.Cp_isNormalPoint h).inN _ (uniform_of_reduceVecModP_ne_zero ha), (hG.Cp_isNormalPoint h).eqv.fix (uniform_of_reduceVecModP_ne_zero ha)⟩

theorem nrm_G {a : AA p j} (ha : reduceVecModP a ≠ 0) : nrm (G.up (j + 1) (fE a)) ^ 2 = j * wd η :=
  hG.nrm_sq h ((uniform_of_reduceVecModP_ne_zero ha).comp (balanced_red j.le_succ))

theorem frameBlock_off_erase (g : FinitaryGLZModPow p j) (i : ℕ) (s : Finset ℕ) : (frBlk ιE g i).Off W (FrameBlockSum G g (s.erase i)) :=
  (frBlk ιE g i).cone_off.1.finsetBoxSum₂ fun k hk =>
    off_fr_ne (Finset.ne_of_mem_erase hk) (G_basic h hG (reduceVecModP_fr_ne g k)).2

theorem V_split (g : FinitaryGLZModPow p j) (i : ℕ) : ∀ᶠ n in atTop,
    StandardFrameSum G n = G.up (j + 1) (fE (fr g i)) ⊞₂ FrameBlockSum G g ((Finset.range n).erase i) := by
  filter_upwards [eventually_act_Vd_eq h hG g, eventually_gt_atTop i] with n hn hi
  rw [hn.2]
  exact finsetBox_erase g (Finset.mem_range.2 hi) fun k => G_basic h hG (reduceVecModP_fr_ne g k)

theorem zB_eq_fOf_box_VB (g : FinitaryGLZModPow p j) (i : ℕ) : ∀ᶠ n in atTop, zB G (Submodule.span (ZMod p) {reduceVecModP (fr g i)}) n =
    fOf G (fE (fr g i)) ⊞₂ FrameBlockSum G g ((Finset.range n).erase i) := by
  filter_upwards [FinitaryGLRing.eventually_in g, eventually_gt_atTop i] with n hn hi
  rw [subspacePoint_eq_of_adapted h hG (g := g) (s := {i}) ⟨hn, by simpa using hi, by simp⟩, zFr,
    finsetBox_erase g (Finset.mem_range.2 hi) fun k => ?_, ite_eq_left (Finset.mem_singleton_self i), FrameBlockSum]
  · exact congrArg _ (finsetBox_congr fun k hk => ite_eq_right (by simpa using Finset.ne_of_mem_erase hk))
  · split_ifs
    exacts [f_basic h hG (reduceVecModP_fr_ne g k), G_basic h hG (reduceVecModP_fr_ne g k)]

theorem inner_zB_eq_inner_Vd {g : FinitaryGLZModPow p j} {i : ℕ} {u : W.M.F} (hu : (frBlk ιE g i).Off W u) : ∀ᶠ n in atTop,
    ip (zB G (Submodule.span (ZMod p) {reduceVecModP (fr g i)}) n) u = ip (StandardFrameSum G n) u ∧
    ip (FrameBlockSum G g ((Finset.range n).erase i)) u = ip (StandardFrameSum G n) u := by
  filter_upwards [V_split h hG g i, zB_eq_fOf_box_VB h hG g i] with n hV hz
  have hf := f_basic h hG (reduceVecModP_fr_ne g i)
  have hG' := G_basic h hG (reduceVecModP_fr_ne g i)
  rw [hV, hz, inner_box_of_off hf.1 (on_fr hf.2) (frameBlock_off_erase h hG g i _) hu,
    inner_box_of_off hG'.1 (on_fr hG'.2) (frameBlock_off_erase h hG g i _) hu]
  exact ⟨rfl, rfl⟩

theorem inner_Vd_member_eq {a : AA p j} (ha : reduceVecModP a ≠ 0) {x : UniformVariablePoint W (j + 1)} (hx : Eqv x) (hle : ShiftLe x (FZ W))
    (hip : ∀ L, Unif L → ip (x L) (G.up (j + 1) L) = j * wd η) : ∀ᶠ n in atTop, ip (StandardFrameSum G n) (x (fE a)) = j * wd η := by
  obtain ⟨g, rfl⟩ := exists_fr_zero ha
  filter_upwards [inFrameCone_single h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip),
    eventually_inner_Vd_Theta h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem inner_Vd_fOf {a : AA p j} (ha : reduceVecModP a ≠ 0) : ∀ᶠ n in atTop, ip (StandardFrameSum G n) (fOf G (fE a)) = j * wd η :=
  inner_Vd_member_eq h hG ha (hG.f_normalPoint h).eqv (hG.f_le_F h) fun _ hL => (hG.inner_fOf_up_and_inner_Cp_up h hL).1

theorem inner_Vd_FZ {a : AA p j} (ha : reduceVecModP a ≠ 0) : ∀ᶠ n in atTop, ip (StandardFrameSum G n) (FZ W (fE a)) = j * wd η :=
  inner_Vd_member_eq h hG ha equivariant_varFiltration varFiltration_le_self (hG.read_up h j.le_succ).2.2.2.2.1

theorem inner_Vd_up {a : AA p j} (ha : reduceVecModP a ≠ 0) : ∀ᶠ n in atTop, ip (StandardFrameSum G n) (G.up (j + 1) (fE a)) = j * wd η :=
  (eventually_support a).mono fun n hn => by rw [← subspacePoint_bot h hG, inner_subspacePoint_up h hG bot_le ha hn]

theorem inner_Vd_self (n : ℕ) : ip (StandardFrameSum G n) (StandardFrameSum G n) = n * (j * wd η) := by
  rw [← subspacePoint_bot h hG, (inner_subspacePoint_and_box_sup_inf h hG bot_le bot_le).1]
  simp

theorem inner_frameSum_eq_mul_width {Bs : Submodule (ZMod p) (Vec p)} {n : ℕ} (hB : Bs ≤ SubspaceAtIndex p n) :
    ip (StandardFrameSum G n) (zB G Bs n) = n * (j * wd η) := by
  rw [← subspacePoint_bot h hG, (inner_subspacePoint_and_box_sup_inf h hG bot_le hB).1]
  simp

theorem norm_sq_zB {d : Vec p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ SubspaceAtIndex p n) :
    nrm (zB G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * wd η) + Real.log p := by
  rw [← coneInner_self, (inner_subspacePoint_and_box_sup_inf h hG hB hB).1, inf_idem, finrank_span_singleton hd]
  simp

theorem adm_z (d : Vec p) : Adm (StandardFrameSum G) (zB G (Submodule.span (ZMod p) {d})) :=
  let ⟨_, hn⟩ := (eventually_span_le d).exists
  adm_subspacePoint h hG hn

end BandLaw

end AbcFoundations.JetTheory
