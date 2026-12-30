module

public import AbcConjecture.Foundations.JetTheory.SubspacePoints.Laws

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j d : ℕ}

namespace SubspacePoints
theorem par_neg [W.IsDense] {I : Finset Name} {y : W.M.F} (hy : LivesOn I y) :
    HCone.Par (negCoordinateFiltration W I) (FZ W (CoordinateRestriction₂ I)) y := HCone.Par.symm (((opp_negCoordinateFiltration I).keeps_iff y).1 hy.keeps)
theorem neg_opp (I : Finset Name) : negCoordinateFiltration W I ⊞₂ FZ W (CoordinateRestriction₂ I) = 0 := (box_comm _ _).trans (opp_negCoordinateFiltration I)
theorem assoc_neg [W.IsDense] {I : Finset Name} {x y : W.M.F} (hx : LivesOn I x) (hy : LivesOn I y) :
    x ⊞₂ (y ⊞₂ negCoordinateFiltration W I) = x ⊞₂ y ⊞₂ negCoordinateFiltration W I := (HCone.Par.assoc (neg_opp I) (par_neg hx) (par_neg hy)).symm
theorem frBlk_neg {g : FinitaryGLZModPow p j} (hg : FinitaryGLRing.MemFiniteLevel g d) {i : ℕ} (hi : i < d) : (frBlk ιE g i).neg W =
    finsetBoxSum ((Finset.range d).erase i) (fun i' => FZ W (fE (fr g i'))) ⊞₂ negCoordinateFiltration W (nms (p ^ (j + 1)) ιE d) := by
  have names : nmS (p ^ (j + 1)) ιE {i} ∪ nmS (p ^ (j + 1)) ιE ((Finset.range d).erase i) =
      nms (p ^ (j + 1)) ιE d := by
    rw [← Finset.image_union, ← Finset.insert_eq, Finset.insert_erase (Finset.mem_range.2 hi), nms]
  rw [← rho_smul_varFiltration_nameSet, ← (renaming_ends (rho_renaming ιE (two_le p j) hg)).2, ← g_box, ← names,
    ← negCoordinateFiltration_eq_box_union (disjoint_nameSet (by simp)), nmS, Finset.image_singleton, Blk.neg, frBlk]

variable [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G) {g : FinitaryGLZModPow p j}
include h hG
theorem inInvariantPolarCone_and_fix_Cp {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) : InInvariantPolarCone (LiftedLevelPoint D η l j L) ∧ Fix L (LiftedLevelPoint D η l j L) :=
  ⟨(hG.Cp_isNormalPoint h).inN L hL, (hG.Cp_isNormalPoint h).eqv.fix hL⟩
theorem duo_fOf_Cp_of_unif {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) : PolarSumPair L (fOf G L) (LiftedLevelPoint D η l j L) :=
  ⟨(hG.f_normalPoint h).inN L hL, (inInvariantPolarCone_and_fix_Cp h hG hL).1, hG.f_compl h hL ▸ inInvariantPolarCone_variableFiltration hL.1, (hG.f_normalPoint h).eqv.fix hL,
    (inInvariantPolarCone_and_fix_Cp h hG hL).2⟩
theorem polarCone_and_fix_finsetBoxSum_Cp (g : FinitaryGLZModPow p j) (s : Finset ℕ) {t : Finset ℕ} (ht : ∀ i ∈ s, (fr g i).support ⊆ t) :
    InInvariantPolarCone (finsetBoxSum s fun i => LiftedLevelPoint D η l j (fE (fr g i))) ∧
      Fix (CoordinateRestriction₂ (nmS (p ^ (j + 1)) ιE t)) (finsetBoxSum s fun i => LiftedLevelPoint D η l j (fE (fr g i))) :=
  ⟨(inner_box_finsetBoxSum_of_indep (Z := fun i => fE (fr g i)) (indep_fr g s) fun i _ => (duo_fOf_Cp_of_unif h hG (unif_frameVector g i)).symm).1,
    (cone_fix _).1.finsetBoxSum₂ fun i hi =>
      (inInvariantPolarCone_and_fix_Cp h hG (unif_frameVector g i)).2.mono (funOf_coordinateRestriction₄ (form_dependsOn_nameSet ιE (ht i hi)))⟩
theorem Vf_eq_boxF_frame (hg : FinitaryGLRing.MemFiniteLevel g d) : SubspacePointAtIndex G d = finsetBoxSum (Finset.range d) fun i => fOf G (fE (fr g i)) :=
  (subspacePoint_eq_of_adapted h hG (adapted_range hg)).trans (finsetBoxSum_congr₂ fun _ hi => ite_eq_left hi)
theorem Vf_box_boxF_Cp_eq_FZ (hg : FinitaryGLRing.MemFiniteLevel g d) : SubspacePointAtIndex G d ⊞₂ finsetBoxSum (Finset.range d) (fun i => LiftedLevelPoint D η l j (fE (fr g i))) =
    FZ W (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d)) := by
  rw [Vf_eq_boxF_frame h hG hg, top_frame ιE hg, (inner_box_finsetBoxSum_of_indep (Z := fun i => fE (fr g i)) (indep_fr g _)
    fun i _ => duo_fOf_Cp_of_unif h hG (unif_frameVector g i)).2.2]
  exact finsetBoxSum_congr₂ fun i _ => hG.f_compl h (unif_frameVector g i)
theorem livesOn_subspacePoint {Bs : Submodule (ZMod p) (Vec p)} (hB : Bs ≤ SubspaceAtIndex p d) :
    LivesOn (nms (p ^ (j + 1)) ιE d) (zB G Bs d) := (subspacePoint_inN_fix_inner_nonneg h hG hB).2.1.livesOn (dependsOn_coordinateRestriction₅ _)
end SubspacePoints
open SubspacePoints

variable [W.IsDense] {D : Digits W} {η l : ℝ} (h : Par p η l) {G : UniformVariablePoint W j} (hG : Good D η l j G)
include h hG
theorem Vf_keeps_oppositeSubspacePoint {g : FinitaryGLZModPow p j} (hg : FinitaryGLRing.MemFiniteLevel g d) : Fil.Opp (SubspacePointAtIndex G d) (OppositeSubspacePoint D η l g d) ∧ InInvariantPolarCone (OppositeSubspacePoint D η l g d) ∧
    LivesOn (nms (p ^ (j + 1)) ιE d) (OppositeSubspacePoint D η l g d) ∧
    (∀ Bs d', Bs ≤ SubspaceAtIndex p d → d ≤ d' → Fil.Keeps (SubspacePointAtIndex G d) (OppositeSubspacePoint D η l g d) (zB G Bs d')) ∧
    ∀ a : AA p j, reduceVecModP a ≠ 0 → a.support ⊆ Finset.range d →
      Fil.Keeps (SubspacePointAtIndex G d) (OppositeSubspacePoint D η l g d) (G.up (j + 1) (fE a)) := by
  obtain ⟨cN, cF⟩ := polarCone_and_fix_finsetBoxSum_Cp h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have hV : InInvariantPolarCone (SubspacePointAtIndex G d) ∧ (Blk.names (nms (p ^ (j + 1)) ιE d)).LivesOnBlock (SubspacePointAtIndex G d) :=
    ⟨(subspacePoint_inN_fix_inner_nonneg h hG le_rfl).1, block_names_on_iff_livesOn₂.2 (livesOn_subspacePoint h hG le_rfl)⟩
  obtain ⟨opp, inN, on, keeps⟩ := cmp hV ⟨cN, block_names_on_iff_livesOn₂.2 (cF.livesOn (dependsOn_coordinateRestriction₅ _))⟩ (Vf_box_boxF_Cp_eq_FZ h hG hg)
  rw [block_names_neg_eq_negT₂] at opp inN on keeps
  have read := hG.read_up h j.le_succ
  refine ⟨opp, inN, block_names_on_iff_livesOn₂.1 on, fun Bs d' hB hd => ?_, fun a ha had => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base =>
      refine (keeps _ (block_names_on_iff_livesOn₂.2 (livesOn_subspacePoint h hG hB))).2 ?_
      rw [block_names_top_eq_FZ, mass_subspacePoint h hG hB]
      exact le_add_of_nonneg_right ((subspacePoint_inN_fix_inner_nonneg h hG hB).2.2 _ ⟨_, cF⟩)
    | succ d' hd ih =>
      have far : LivesOn (nmS (p ^ (j + 1)) ιE {d'}) (G.up (j + 1) (fE (eA d'))) :=
        (read.1.eqv.fix (unif_frameVector 1 d')).livesOn (form_dependsOn_nameSet ιE Finsupp.support_single_subset)
      have off : (Blk.names (nms (p ^ (j + 1)) ιE d)).Off W (G.up (j + 1) (fE (eA d'))) := by
        rw [Blk.Off, Blk.names, inv_one, one_smul]
        exact far.off (disjoint_nameSet (by simpa using hd))
      rw [subspacePoint_succ h hG (hB.trans (Ad_mono hd))]
      exact (opp.keeps_iff _).2 (HCone.Par.box opp ((opp.keeps_iff _).1 ih)
        ((opp.keeps_iff _).1 (N'_keeps opp hV ⟨inN, on⟩ off).1))
  · refine (keeps _ (block_names_on_iff_livesOn₂.2 ((read.1.eqv.fix (uniform_of_reduceVecModP_ne_zero ha)).livesOn (form_dependsOn ιE had)))).2 ?_
    rw [block_names_top_eq_FZ, coneInner_comm, mass_G h hG ha had, coneInner_comm, SubspacePointAtIndex, inner_subspacePoint_up h hG le_rfl ha had]
    exact le_add_of_nonneg_right (inner_nonneg_of_le_self read.1 read.2.1 (uniform_of_reduceVecModP_ne_zero ha) ⟨_, cF⟩)

theorem SubspacePoints.f_neg_eq {g : FinitaryGLZModPow p j} (hg : FinitaryGLRing.MemFiniteLevel g d) {i : ℕ} (hi : i < d) : ∃ c : W.M.F,
    Fix (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d)) c ∧
      fOf G (fE (fr g i)) ⊞₂ (frBlk ιE g i).neg W = (SubspacePointAtIndex G d ⊞₂ c) ⊞₂ negCoordinateFiltration W (nms (p ^ (j + 1)) ιE d) := by
  have u := unif_frameVector g
  have mem := Finset.mem_range.2 hi
  have fixed : ∀ i' ∈ Finset.range d, ∀ y : W.M.F, Fix (fE (fr g i')) y → Fix (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d)) y :=
    fun i' hi' y hy => hy.mono (funOf_coordinateRestriction₄ (form_dependsOn ιE (hg.2 i' (Finset.mem_range.1 hi'))))
  have duo : ∀ i', PolarSumPair (fE (fr g i')) (fOf G (fE (fr g i'))) (if i' = i then 0 else LiftedLevelPoint D η l j (fE (fr g i'))) := by
    intro i'
    split_ifs
    exacts [polarSumPair_zero (duo_fOf_Cp_of_unif h hG (u i')).inN (duo_fOf_Cp_of_unif h hG (u i')).fix, duo_fOf_Cp_of_unif h hG (u i')]
  have prod := (inner_box_finsetBoxSum_of_indep (Z := fun i => fE (fr g i)) (indep_fr g (Finset.range d)) fun i' _ => duo i').2.2
  have flat := flatOn_of_indep (Z := fun i => fE (fr g i)) (indep_fr g (Finset.range d)) fun i' _ =>
    ⟨(duo i').box, (cone_fix _).1.box _ (duo i').fix _ (duo i').fix'⟩
  have rest : Fix (CoordinateRestriction₂ (nms (p ^ (j + 1)) ιE d)) (finsetBoxSum ((Finset.range d).erase i) fun i' => FZ W (fE (fr g i'))) :=
    (cone_fix _).1.finsetBoxSum₂ fun i' hi' => fixed i' (Finset.mem_of_mem_erase hi') _ (fix_varFiltration (u i').1)
  refine ⟨finsetBoxSum (Finset.range d) fun i' => if i' = i then 0 else LiftedLevelPoint D η l j (fE (fr g i')),
    (cone_fix _).1.finsetBoxSum₂ fun i' hi' => fixed i' hi' _ (duo i').fix', ?_⟩
  rw [frBlk_neg hg hi, assoc_neg ((fixed i mem _ (duo i).fix).livesOn (dependsOn_coordinateRestriction₅ _))
    (rest.livesOn (dependsOn_coordinateRestriction₅ _)), Vf_eq_boxF_frame h hG hg, prod, flat.erase mem, ite_eq_left rfl, box_zero]
  refine congrArg (fun y => fOf G (fE (fr g i)) ⊞₂ y ⊞₂ negCoordinateFiltration W (nms (p ^ (j + 1)) ιE d)) (finsetBoxSum_congr₂ fun i' hi' => ?_)
  rw [ite_eq_right (Finset.ne_of_mem_erase hi'), hG.f_compl h (u i')]

theorem Cp_keeps_subspacePoint_inner_eq_zero (g : FinitaryGLZModPow p j) (i : ℕ) :
    Fil.Opp (LiftedLevelPoint D η l j (fE (fr g i))) (fOf G (fE (fr g i)) ⊞₂ (frBlk ιE g i).neg W) ∧
    ∀ᶠ d in atTop, ∀ Bs ≤ SubspaceAtIndex p d, ip (zB G Bs d) (LiftedLevelPoint D η l j (fE (fr g i))) = 0 ∧
      ip (zB G Bs d) (fOf G (fE (fr g i)) ⊞₂ (frBlk ιE g i).neg W) = 0 := by
  have u := unif_frameVector g i
  have duo := duo_fOf_Cp_of_unif h hG u
  have is := frBlk_is g i
  have opp := (cmp ⟨duo.inN', duo.fix'.on is.ge⟩ ⟨duo.inN, duo.fix.on is.ge⟩
    (by rw [box_comm, hG.f_compl h u, is.top])).1
  refine ⟨opp, ?_⟩
  filter_upwards [FinitaryGLRing.eventually_in g, eventually_gt_atTop i] with d hg hi Bs hB
  obtain ⟨c, hc, e⟩ := f_neg_eq h hG hg hi
  have pos := (subspacePoint_inN_fix_inner_nonneg h hG hB).2.2
  have par := par_neg (livesOn_subspacePoint h hG hB)
  have h₁ := pos _ (duo.fix'.inPlus u.1)
  have h₂ := opp.ip_add_ip_nonpos (zB G Bs d)
  have h₃ := coneInner_box_superadditive (zB G Bs d) (SubspacePointAtIndex G d) c
  have h₄ := pos c ⟨_, hc⟩
  have h₅ := HCone.Par.inner_box_of_parallel (neg_opp _) (par_neg ((cone_livesOn _).1.box _ (livesOn_subspacePoint h hG le_rfl) _
    (hc.livesOn (dependsOn_coordinateRestriction₅ _)))) par
  rw [HCone.Par, mass_subspacePoint h hG hB] at par
  rw [← SubspacePointAtIndex, ← e] at h₅
  constructor <;> linarith

end AbcFoundations.JetTheory
