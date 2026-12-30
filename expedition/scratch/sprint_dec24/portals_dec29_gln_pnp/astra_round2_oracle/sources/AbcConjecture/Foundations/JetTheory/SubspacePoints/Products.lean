module

public import AbcConjecture.Foundations.JetTheory.SubspacePoints.FrameIndependence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

namespace SubspacePoints
abbrev nmS (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset Name := s.image fun l => nm q (ι l)
theorem name_injective₂ (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => nm q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)
theorem disjoint_nameSet {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (nmS q ι s) (nmS q ι t) :=
  (Finset.disjoint_image (name_injective₂ q ι)).2 h
theorem form_dependsOn_nameSet {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ} (h : a.support ⊆ s) :
    DependsOn (form q ι a) (nmS q ι s : Set Name) := fun ω ω' e =>
  Finsupp.sum_congr fun l hl => by
    rw [coord, coord, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]
theorem funOf_coordinateRestriction₄ {Γ : Type} {Z : NameSampleSpace → Γ} {I : Finset Name} (h : DependsOn Z (I : Set Name)) : FunOf Z (CoordinateRestriction₂ I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩
theorem dependsOn_coordinateRestriction₅ (I : Finset Name) : DependsOn (CoordinateRestriction₂ I) (I : Set Name) := fun _ _ e => funext fun n => e n n.2
theorem block_names_top_eq_FZ (I : Finset Name) : (Blk.names I).top W = FZ W (CoordinateRestriction₂ I) := rfl
theorem block_names_neg_eq_negT₂ (I : Finset Name) : (Blk.names I).neg W = negCoordinateFiltration W I := one_smul _ _
theorem block_names_on_iff_livesOn₂ {I : Finset Name} {y : W.M.F} : (Blk.names I).LivesOnBlock y ↔ LivesOn I y := by
  rw [Blk.LivesOnBlock, Blk.names, inv_one, one_smul]
theorem renaming_ends {γ : Ren} {I : Finset Name} (h : Renaming γ.1 I) :
    γ • FZ W (CoordinateRestriction₂ I) = FZ W (CoordinateRestriction₂ I) ∧ γ • negCoordinateFiltration W I = negCoordinateFiltration W I := by
  refine ⟨?_, (Blk.neg_congr (B := ⟨γ, I⟩) (B' := .names I) h.move_fine.2).trans (block_names_neg_eq_negT₂ I)⟩
  rw [← Blk.top_eq ⟨γ, I⟩, Blk.top, Blk.var, h.move_fine.1]
  rfl

theorem rho_eqv {x : UniformVariablePoint W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) {a : AA p j} (ha : Unif (form _ ι a)) :
    rho _ ι g • x (form _ ι a) = x (form _ ι (g.1 a)) := by rw [hx _ _ ha, rho_form ι (two_le p j)]
theorem unif_form_fr (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) (l : ℕ) : Unif (form _ ι (fr g l)) := by
  rw [← rho_form ι (two_le p j), form_single]
  exact ((unif_pi_iff.1 (unif_coord (two_le p j) ⟨fun _ : Unit => ι l, fun _ _ _ => rfl⟩)).1 ()).variableMap₃ _
theorem frBlk_top (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) (l : ℕ) : (frBlk ι g l).top W = FZ W (form _ ι (fr g l)) := by
  rw [← rho_eqv equivariant_varFiltration ι g (a := eA l) (unif_form_fr ι 1 l), form_single, ← (is_coord (two_le p j) (ι l)).top,
    ← (Blk.top_move _ _).1, Blk.move, Blk.names, mul_one, frBlk]
theorem varFiltration_nameSet (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    FZ W (CoordinateRestriction₂ (nmS q ι s)) = finsetBoxSum s fun l => FZ W (CoordinateRestriction₂ {nm q (ι l)}) := by
  have list : ∀ t : List ℕ, t.Nodup →
      FZ W (CoordinateRestriction₂ (nmS q ι t.toFinset)) = (t.map fun l => FZ W (CoordinateRestriction₂ {nm q (ι l)})).foldr (· ⊞₂ ·) 0 := fun t ht => by
    induction t with
    | nil => exact (varFiltration_congr (fun _ _ _ => funext fun n => absurd n.2 (by simp)) fun _ _ _ => rfl).trans (varFiltration_const ())
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.1 ht
      rw [List.toFinset_cons, Finset.insert_eq, nmS, Finset.image_union, top_union (disjoint_nameSet (by simpa using ha)),
        ih ht, nmS, Finset.image_singleton]
      rfl
  have := list _ s.nodup_toList
  rwa [Finset.toList_toFinset] at this
theorem rho_smul_varFiltration_nameSet (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) (s : Finset ℕ) :
    rho _ ι g • FZ W (CoordinateRestriction₂ (nmS (p ^ (j + 1)) ι s)) = finsetBoxSum s fun l => FZ W (form _ ι (fr g l)) := by
  rw [varFiltration_nameSet, renaming_smul_finsetBoxSum]
  exact finsetBoxSum_congr₂ fun l _ => ((frBlk ι g l).top_eq.symm).trans (frBlk_top ι g l)
theorem top_frame (ι : ℕ ↪ ℕ) {g : FinitaryGLZModPow p j} {d : ℕ} (hg : FinitaryGLRing.MemFiniteLevel g d) :
    FZ W (CoordinateRestriction₂ (nms (p ^ (j + 1)) ι d)) = finsetBoxSum (Finset.range d) fun l => FZ W (form _ ι (fr g l)) := by
  rw [← rho_smul_varFiltration_nameSet, ← (renaming_ends (rho_renaming ι (two_le p j) hg)).1]
  rfl
theorem theta_ind (ι : ℕ ↪ ℕ) (g : FinitaryGLZModPow p j) {s : Finset ℕ} {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    Theta W ι g β = finsetBoxSum s fun l => FZ W (form _ ι (fr g l)) := by
  have supp : β.support = s := by
    ext i
    simp [hβ]
  rw [Theta, supp]
  exact finsetBoxSum_congr₂ fun l hl => by simp [lev, hβ, hl, frBlk_top, Real.toNNReal_of_nonpos]

variable [W.IsDense]
theorem polarSumPair_varFiltration {Γ : Type} [Fintype Γ] {E : NameSampleSpace → Γ} (hE : Unif E) {x : W.M.F} (hx : InInvariantPolarCone x ∧ Fix E x) :
    PolarSumPair E x (FZ W E) := by
  obtain ⟨E', -, ind⟩ := exists_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_blk ind.symm
  refine ⟨hx.1, inInvariantPolarCone_variableFiltration hE.1, ?_, hx.2, fix_varFiltration hE.1⟩
  simpa [hB.top] using (N'_shift B.opp ⟨B.inN.1, B.on_top.1.onFin⟩ ⟨B.inN.2, B.on_top.2.onFin⟩ hx.1
    (Blk.keeps_on (hx.2.on hB.ge)) 1).1

variable {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : NameSampleSpace → ZMod (p ^ (j + 1))}
include h hG
theorem polarSumPair_point (hL : Unif L) : PolarSumPair L (pt G c L) (pt G c' L) := by
  have mixed : InInvariantPolarCone (fOf G L ⊞₂ G.up (j + 1) L) := by simpa using (hG.inner_fOf_up_and_inner_Cp_up h hL).2.2 1 1
  refine ⟨(pt_mem h hG hL).1, (pt_mem h hG hL).1, ?_, (pt_mem h hG hL).2, (pt_mem h hG hL).2⟩
  by_cases e : c ↔ c'
  · rw [show pt G c' L = pt G c L from if_congr e.symm rfl rfl]
    exact (polarSumPair_self (pt_mem h hG hL).1 (pt_mem h hG hL).2).box
  · by_cases hc : c
    · rwa [pt_pos G hc, pt_neg G (by tauto)]
    · rwa [pt_neg G hc, pt_pos G (by tauto), box_comm]
theorem inner_point_point (hL : Unif L) : ip (pt G c L) (pt G c' L) = j * wd η + if c ∧ c' then Real.log p else 0 := by
  have mixed := (hG.inner_fOf_up_and_inner_Cp_up h hL).1
  by_cases hc : c <;> by_cases hc' : c' <;> simp only [pt, hc, hc', ite_true, ite_false, and_true, and_false]
  · rw [coneInner_self, (hG.f_mass h hL).2, add_comm]
  · rw [mixed, add_zero]
  · rw [coneInner_comm, mixed, add_zero]
  · rw [coneInner_self, hG.nrm_sq h (hL.comp (balanced_red j.le_succ)), add_zero]
theorem inner_pt_FZ_of_unif (hL : Unif L) : ip (pt G c L) (FZ W L) = j * wd η + if c then Real.log p else 0 := by
  by_cases hc : c <;> simp only [pt, hc, ite_true, ite_false]
  · rw [coneInner_comm, (hG.f_mass h hL).1, add_comm]
  · rw [coneInner_comm, (hG.read_up h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem sum_ite_range {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  simp [Finset.sum_add_distrib, Finset.inter_eq_right.2 hs]

theorem polarCone_and_fix_finsetBoxSum_point (g : FinitaryGLZModPow p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] {t : Finset ℕ}
    (ht : ∀ i ∈ s, (fr g i).support ⊆ t) : InInvariantPolarCone (finsetBoxSum s fun i => pt G (c i) (fE (fr g i))) ∧
      Fix (CoordinateRestriction₂ (nmS (p ^ (j + 1)) ιE t)) (finsetBoxSum s fun i => pt G (c i) (fE (fr g i))) :=
  ⟨(inner_box_finsetBoxSum_of_indep (Z := fun i => fE (fr g i)) (indep_fr g s) fun i _ => polarSumPair_point (c' := True) h hG (unif_frameVector g i)).1,
    (cone_fix _).1.finsetBoxSum₂ fun i hi =>
      (pt_mem h hG (unif_frameVector g i)).2.mono (funOf_coordinateRestriction₄ (form_dependsOn_nameSet ιE (ht i hi)))⟩
end SubspacePoints
open SubspacePoints

variable [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G)
  {Bs Bs' : Submodule (ZMod p) (Vec p)} {d : ℕ}
include h hG
theorem SubspacePoints.Vd_eq_framePoint_empty {g : FinitaryGLZModPow p j} (hg : FinitaryGLRing.MemFiniteLevel g d) : StandardFrameSum G d = zFr G g ∅ d :=
  zFr_congr h hG (adapted_empty hg) (adapted_empty (in_one d))
theorem subspacePoint_bot : zB G ⊥ d = StandardFrameSum G d := (subspacePoint_eq_of_adapted h hG (adapted_empty (in_one d))).trans rfl
theorem subspacePoint_succ (hB : Bs ≤ SubspaceAtIndex p d) : zB G Bs (d + 1) = zB G Bs d ⊞₂ G.up (j + 1) (fE (eA d)) := by
  obtain ⟨g, s, ha⟩ := exists_adapted (j := j) hB
  rw [subspacePoint_eq_of_adapted h hG ha, subspacePoint_eq_of_adapted h hG (ha.mono d.le_succ), zFr_eq, Finset.range_add_one,
    (flatOn_pt h hG g _ _).insert Finset.notMem_range_self, box_comm,
    pt_neg G fun hd => Finset.notMem_range_self (ha.2.1 hd), fr, ha.1.1 d le_rfl, zFr_eq]
theorem subspacePoint_inN_fix_inner_nonneg (hB : Bs ≤ SubspaceAtIndex p d) :
    InInvariantPolarCone (zB G Bs d) ∧ Fix (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d)) (zB G Bs d) ∧ ∀ u, InPlus u → 0 ≤ ip (zB G Bs d) u := by
  obtain ⟨g, s, ha⟩ := exists_adapted (j := j) hB
  have basic := polarCone_and_fix_finsetBoxSum_point h hG g (Finset.range d) (· ∈ s) fun i hi => ha.1.2 i (Finset.mem_range.1 hi)
  rw [subspacePoint_eq_of_adapted h hG ha]
  refine ⟨basic.1, basic.2, fun u hu => ?_⟩
  rw [coneInner_comm]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (inner_finsetBoxSum u _ _)
  rw [coneInner_comm]
  exact inner_nonneg_of_le_self (isNormalPoint_pt (c := i ∈ s) h hG) (pt_le h hG id) (unif_frameVector g i) hu
theorem rho_smul_subspacePoint (hB : Bs ≤ SubspaceAtIndex p d) {g : FinitaryGLZModPow p j} (hg : FinitaryGLRing.MemFiniteLevel g d) (hB' : ∀ a, reduceVecModP a ∈ Bs ↔ reduceVecModP (g.1 a) ∈ Bs') :
    rho _ ιE g • zB G Bs d = zB G Bs' d := by
  obtain ⟨k, s, ha⟩ := exists_adapted (j := j) hB
  rw [subspacePoint_eq_of_adapted h hG ha, subspacePoint_eq_of_adapted h hG (ha.move hg hB'), zFr_eq, renaming_smul_finsetBoxSum]
  exact finsetBoxSum_congr₂ fun i _ => rho_eqv (isNormalPoint_pt h hG).eqv ιE g (unif_frameVector k i)
theorem inner_subspacePoint_and_box_sup_inf (hB : Bs ≤ SubspaceAtIndex p d) (hB' : Bs' ≤ SubspaceAtIndex p d) : ip (zB G Bs d) (zB G Bs' d) =
    d * (j * wd η) + Module.finrank (ZMod p) (Bs ⊓ Bs' : Submodule (ZMod p) (Vec p)) * Real.log p ∧
    zB G Bs d ⊞₂ zB G Bs' d = zB G (Bs ⊔ Bs') d ⊞₂ zB G (Bs ⊓ Bs') d := by
  obtain ⟨g, s, s', a, a', sup, inf⟩ := exists_adapted₂ (j := j) hB hB'
  have prod := fun t t' : Finset ℕ => inner_box_finsetBoxSum_of_indep (Z := fun i => fE (fr g i)) (indep_fr g (Finset.range d))
    fun i _ => polarSumPair_point (c := i ∈ t) (c' := i ∈ t') h hG (unif_frameVector g i)
  rw [subspacePoint_eq_of_adapted h hG a, subspacePoint_eq_of_adapted h hG a', subspacePoint_eq_of_adapted h hG sup, subspacePoint_eq_of_adapted h hG inf, zFr_eq, zFr_eq, zFr_eq, zFr_eq, (prod s s').2.1,
    (prod s s').2.2, (prod _ _).2.2, inf.finrank, ← sum_ite_range inf.2.1]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, finsetBoxSum_congr₂ fun i _ => ?_⟩
  · simp only [inner_point_point h hG (unif_frameVector g i), Finset.mem_inter]
  · by_cases hi : i ∈ s <;> by_cases hi' : i ∈ s' <;> simp [pt, hi, hi', box_comm]
theorem SubspacePoints.mass_subspacePoint (hB : Bs ≤ SubspaceAtIndex p d) : ip (zB G Bs d) (FZ W (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d))) =
    ip (zB G Bs d) (SubspacePointAtIndex G d) := by
  rw [SubspacePointAtIndex, (inner_subspacePoint_and_box_sup_inf h hG hB le_rfl).1, inf_eq_left.2 hB]
  obtain ⟨g, s, a⟩ := exists_adapted (j := j) hB
  rw [subspacePoint_eq_of_adapted h hG a, top_frame ιE a.1, zFr_eq, a.finrank, ← sum_ite_range a.2.1,
    (inner_box_finsetBoxSum_of_indep (Z := fun i => fE (fr g i)) (indep_fr g (Finset.range d))
      fun i _ => polarSumPair_varFiltration (unif_frameVector g i) (pt_mem h hG (unif_frameVector g i))).2.1]
  exact Finset.sum_congr rfl fun i _ => inner_pt_FZ_of_unif h hG (unif_frameVector g i)
theorem inner_subspacePoint_up (hB : Bs ≤ SubspaceAtIndex p d) {a : AA p j} (ha : reduceVecModP a ≠ 0) (had : a.support ⊆ Finset.range d) :
    ip (zB G Bs d) (G.up (j + 1) (fE a)) = j * wd η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := exists_adapted_vec hB ha had
  rw [subspacePoint_eq_of_adapted h hG ad, zFr_eq, ← pt_neg G not_false, (inner_box_finsetBoxSum_point (Z := fun i => fE (fr g i)) (indep_fr g _)
    (fun i _ => pt_mem h hG (unif_frameVector g i)) (Finset.mem_range.2 hi) (polarSumPair_point h hG (unif_frameVector g i))).1,
    inner_point_point h hG (unif_frameVector g i)]
  simp
theorem SubspacePoints.mass_G {a : AA p j} (ha : reduceVecModP a ≠ 0) (had : a.support ⊆ Finset.range d) :
    ip (FZ W (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d))) (G.up (j + 1) (fE a)) = j * wd η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := exists_adapted_vec (Bs := ⊥) bot_le ha had
  have u := unif_frameVector g
  rw [top_frame ιE ad.1, ← pt_neg G not_false, (inner_box_finsetBoxSum_point (Z := fun i => fE (fr g i)) (indep_fr g _)
    (fun i _ => ⟨inInvariantPolarCone_variableFiltration (u i).1, fix_varFiltration (u i).1⟩) (Finset.mem_range.2 hi) (polarSumPair_varFiltration (u i) (pt_mem h hG (u i))).symm).1,
    coneInner_comm, inner_pt_FZ_of_unif h hG (u i)]
  simp
theorem f_box_V {a : AA p j} (ha : reduceVecModP a ≠ 0) (had : a.support ⊆ Finset.range d) :
    fOf G (fE a) ⊞₂ StandardFrameSum G d = zB G (Submodule.span (ZMod p) {reduceVecModP a}) d ⊞₂ G.up (j + 1) (fE a) := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := exists_adapted_vec (Bs := ⊥) bot_le ha had
  have prod := fun (t : Finset ℕ) (c : Prop) [Decidable c] => (inner_box_finsetBoxSum_point (Z := fun i => fE (fr g i)) (indep_fr g _)
    (fun i _ => pt_mem (c := i ∈ t) h hG (unif_frameVector g i)) (Finset.mem_range.2 hi)
    (polarSumPair_point (c' := c) h hG (unif_frameVector g i))).2
  rw [subspacePoint_eq_of_adapted h hG (adapted_single ad.1 hi), Vd_eq_framePoint_empty h hG ad.1, box_comm, ← pt_pos G trivial, ← pt_neg G not_false,
    zFr_eq, zFr_eq, prod, prod]
  refine finsetBoxSum_congr₂ fun i' _ => ?_
  by_cases e : i' = i <;> simp [pt, e, box_comm]

end AbcFoundations.JetTheory
