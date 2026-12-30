module

public import AbcConjecture.Foundations.JetTheory.Order
import AbcConjecture.Foundations.JetTheory.ShiftOrder.Averages

@[expose] public section

open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.CutMap
open HCone Hadamard

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {n n' m m' u x y : X}

theorem inner_box_smul_opposite_level (h : n ⊞₂ n' = 0) (hu : Par n n' u) (hx : Par n n' x) (θ : ℝ≥0) :
    ip (u ⊞₂ θ • n') x = ip u x - θ * ip n x := by
  have e : ip x n + ip x n' = 0 := hx
  rw [coneInner_comm, Par.inner_box_of_parallel (opp_smul ((box_comm n' n).trans h) θ) (hu.symm.smul_left θ) (hx.symm.smul_left θ),
    coneInner_smul_right, coneInner_comm u, coneInner_comm n, eq_neg_of_add_eq_zero_right e]
  ring

theorem box_box_ends (h : n ⊞₂ n' = 0) (h' : m ⊞₂ m' = 0) (hx : Par n n' x) (hy : Par n n' y) (hx' : Par m m' x)
    (hy' : Par m m' y) (hn : Par m m' n) : (x ⊞₂ y) ⊞₂ (n ⊞₂ m) = (x ⊞₂ n) ⊞₂ (y ⊞₂ m) := by
  rw [← Par.assoc h' (hx'.box h' hy') hn, ← Par.assoc h' (hx'.box h' hn) hy', box_comm x y, Par.assoc h hy hx,
    box_comm y]
end Cone

variable {I J : Finset Name}

theorem dependsOn_coordinateRestriction₂ (I : Finset Name) : DependsOn (CoordinateRestriction₂ I) (I : Set Name) := dependsOn_iff_on.2 le_rfl
theorem funOf_coordinateRestriction (h : I ⊆ J) : FunOf (CoordinateRestriction₂ I) (CoordinateRestriction₂ J) := fun _ _ e =>
  funext fun n => congrFun e ⟨n, h n.2⟩
theorem funOf_union (I J : Finset Name) : FunOf (CoordinateRestriction₂ (I ∪ J)) (pair (CoordinateRestriction₂ I) (CoordinateRestriction₂ J)) := fun _ _ e =>
  (fine_union I J).ge (show (fine I ⊓ fine J) _ _ from Prod.ext_iff.1 e)
theorem funOf_pair (I J : Finset Name) : FunOf (pair (CoordinateRestriction₂ I) (CoordinateRestriction₂ J)) (CoordinateRestriction₂ (I ∪ J)) := fun _ _ e =>
  Prod.ext (funOf_coordinateRestriction Finset.subset_union_left _ _ e) (funOf_coordinateRestriction Finset.subset_union_right _ _ e)
theorem funOf_of_dependsOn {Γ : Type} {Z : NameSampleSpace → Γ} (h : DependsOn Z (I : Set Name)) : FunOf Z (CoordinateRestriction₂ I) :=
  fun _ _ e => dependsOn_iff_on.1 h e

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K}

theorem livesOn_negRestriction (I : Finset Name) : LivesOn I (negCoordinateFiltration W I) := livesOn_F_of_isOn (LeveledPartitionParty.isOn_variablePartition le_top)
theorem inInvariantPolarCone_negRestriction (I : Finset Name) : InInvariantPolarCone (negCoordinateFiltration W I) := party_inN_F_of_plus ⟨I, LeveledPartitionParty.isOn_variablePartition le_top⟩
theorem smul_negRestriction {g : Ren} (hg : Renaming g.1 I) : g • negCoordinateFiltration W I = negCoordinateFiltration W I :=
  (Blk.neg_congr (B := ⟨g, I⟩) (B' := Blk.names I) hg.move_fine.2).trans (one_smul _ _)

variable [W.IsDense] {u x : W.M.F}

theorem par_on (h : LivesOn I x) : Par (FZ W (CoordinateRestriction₂ I)) (negCoordinateFiltration W I) x := (opp_negCoordinateFiltration I).keeps_iff_par.1 h.keeps
theorem par_off (h : LivesOn J x) (hd : Disjoint I J) : Par (FZ W (CoordinateRestriction₂ I)) (negCoordinateFiltration W I) x :=
  (opp_negCoordinateFiltration I).keeps_iff_par.1 fun t => keepsSub_off (h.off hd t)

private theorem inner_negT_union_le (hd : Disjoint I J) (hu : LivesOn I u) (hx : Fix (CoordinateRestriction₂ (I ∪ J)) x) (θ : ℝ≥0) :
    ip (u ⊞₂ θ • negCoordinateFiltration W (I ∪ J)) x ≤ ip (u ⊞₂ θ • negCoordinateFiltration W I) x := by
  have px := par_on (hx.livesOn (dependsOn_coordinateRestriction₂ _))
  have level : ip x (FZ W (CoordinateRestriction₂ (I ∪ J))) + ip x (negCoordinateFiltration W (I ∪ J)) = 0 := px
  have split := coneInner_box_superadditive x (FZ W (CoordinateRestriction₂ J)) (negCoordinateFiltration W (I ∪ J))
  have pos := inner_nonneg_of_le_self isNormalPoint_FZ varFiltration_le_self (uniform_coordinateRestriction J) (show InPlus x from ⟨_, hx⟩)
  have low := coneInner_box_superadditive x u (θ • negCoordinateFiltration W I)
  rw [← negCoordinateFiltration_eq_box_union hd, coneInner_comm x (FZ W (CoordinateRestriction₂ J))] at split
  rw [coneInner_smul_right, coneInner_comm x (_ ⊞₂ _), coneInner_comm x u] at low
  rw [inner_box_smul_opposite_level (opp_negCoordinateFiltration _) (par_on (hu.mono Finset.subset_union_left)) px, coneInner_comm (FZ W _) x]
  nlinarith [θ.coe_nonneg]

private theorem inner_le_inner_union_of_livesOn (hd : Disjoint I J) (hu : LivesOn I u) (hx : LivesOn I x) (θ : ℝ≥0) :
    ip (u ⊞₂ θ • negCoordinateFiltration W I) x ≤ ip (u ⊞₂ θ • negCoordinateFiltration W (I ∪ J)) x := by
  have px := par_on hx
  have level : ip x (FZ W (CoordinateRestriction₂ I)) + ip x (negCoordinateFiltration W I) = 0 := px
  have split := coneInner_box_superadditive x (negCoordinateFiltration W I) (negCoordinateFiltration W J)
  have low := coneInner_box_superadditive x u (θ • negCoordinateFiltration W (I ∪ J))
  rw [← negCoordinateFiltration_union hd, coneInner_comm x (negCoordinateFiltration W J), inner_eq_zero_of_inN_of_livesOn hd.symm (inInvariantPolarCone_negRestriction J) (livesOn_negRestriction J) hx] at split
  rw [coneInner_smul_right, coneInner_comm x (_ ⊞₂ _), coneInner_comm x u] at low
  rw [inner_box_smul_opposite_level (opp_negCoordinateFiltration _) (par_on hu) px, coneInner_comm (FZ W _) x]
  nlinarith [θ.coe_nonneg]

theorem cut_union (hd : Disjoint I J) (hu : LivesOn I u) (θ : ℝ≥0) :
    prZ (CoordinateRestriction₂ (I ∪ J)) (u ⊞₂ θ • negCoordinateFiltration W (I ∪ J)) = prZ (CoordinateRestriction₂ I) (u ⊞₂ θ • negCoordinateFiltration W I) := by
  obtain ⟨cone, closed⟩ := cone_fix (X := W.M.F) (CoordinateRestriction₂ (I ∪ J))
  obtain ⟨cone₁, closed₁⟩ := cone_fix (X := W.M.F) (CoordinateRestriction₂ I)
  obtain ⟨mem, sq, -, -, near⟩ := proj_cone cone closed (u ⊞₂ θ • negCoordinateFiltration W (I ∪ J))
  obtain ⟨mem₁, sq₁, le₁, -⟩ := proj_cone cone₁ closed₁ (u ⊞₂ θ • negCoordinateFiltration W I)
  rw [prZ, prZ]
  set p := proj {y : W.M.F | Fix (CoordinateRestriction₂ (I ∪ J)) y} (u ⊞₂ θ • negCoordinateFiltration W (I ∪ J))
  set p₁ := proj {y : W.M.F | Fix (CoordinateRestriction₂ I) y} (u ⊞₂ θ • negCoordinateFiltration W I)
  have blk : projLivesOn I p = prZ (CoordinateRestriction₂ I) p :=
    projLivesOn_eq_proj hd (dependsOn_coordinateRestriction₂ I) (dependsOn_coordinateRestriction₂ J) (Fix.mono mem (funOf_union I J))
  have avg : ip p (u ⊞₂ θ • negCoordinateFiltration W I) ≤ ip (projLivesOn I p) (u ⊞₂ θ • negCoordinateFiltration W I) :=
    (proj_cone (cone_livesOn I).1 (cone_livesOn I).2 p).2.2.1 _
      ((cone_livesOn I).1.box _ hu _ ((cone_livesOn I).1.smul θ _ (livesOn_negRestriction I)))
  have down := inner_negT_union_le hd hu mem θ
  have top := le₁ _ (proj_cone cone₁ closed₁ p).1
  have cs := (le_abs_self _).trans (abs_coneInner_le p₁ (prZ (CoordinateRestriction₂ I) p))
  have short : nrm (prZ (CoordinateRestriction₂ I) p) ≤ nrm p := by
    have := ShiftOrder.nrm_sq_proj cone₁ closed₁ p
    exact le_of_sq_le_sq (by rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)) (nrm_nonneg _)
  rw [blk, coneInner_comm p, coneInner_comm (prZ _ _)] at avg
  have norm : nrm p ^ 2 ≤ nrm p₁ * nrm p :=
    sq.symm.trans_le (down.trans (avg.trans (top.trans
      (cs.trans (mul_le_mul_of_nonneg_left short (nrm_nonneg _))))))
  have up := inner_le_inner_union_of_livesOn hd hu (Fix.livesOn mem₁ (dependsOn_coordinateRestriction₂ I)) θ
  have close := near p₁ (Fix.mono mem₁ (funOf_coordinateRestriction Finset.subset_union_left))
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  nlinarith [sq_nonneg (nrm p - nrm p₁)]

theorem cut_subset (h : I ⊆ J) (hu : LivesOn I u) (θ : ℝ≥0) :
    prZ (CoordinateRestriction₂ J) (u ⊞₂ θ • negCoordinateFiltration W J) = prZ (CoordinateRestriction₂ I) (u ⊞₂ θ • negCoordinateFiltration W I) := by
  rw [← cut_union (J := J \ I) Finset.disjoint_sdiff hu θ, Finset.union_sdiff_of_subset h]

theorem cut_eq_of_livesOn (hI : LivesOn I u) (hJ : LivesOn J u) (θ : ℝ≥0) :
    prZ (CoordinateRestriction₂ I) (u ⊞₂ θ • negCoordinateFiltration W I) = prZ (CoordinateRestriction₂ J) (u ⊞₂ θ • negCoordinateFiltration W J) :=
  (cut_subset Finset.subset_union_left hI θ).symm.trans (cut_subset Finset.subset_union_right hJ θ)

theorem box_sub_level (hd : Disjoint I J) {u₁ u₂ : W.M.F} (h₁ : LivesOn I u₁) (h₂ : LivesOn J u₂) (θ : ℝ≥0) :
    (u₁ ⊞₂ u₂) ⊞₂ θ • negCoordinateFiltration W (I ∪ J) = (u₁ ⊞₂ θ • negCoordinateFiltration W I) ⊞₂ (u₂ ⊞₂ θ • negCoordinateFiltration W J) := by
  rw [negCoordinateFiltration_union hd, smul_box]
  exact box_box_ends (opp_smul (opp_negCoordinateFiltration I).symm θ) (opp_smul (opp_negCoordinateFiltration J).symm θ)
    ((par_on h₁).symm.smul_left θ) ((par_off h₂ hd).symm.smul_left θ) ((par_off h₁ hd.symm).symm.smul_left θ)
    ((par_on h₂).symm.smul_left θ) (((par_off (livesOn_negRestriction I) hd.symm).symm.smul θ).smul_left θ)

theorem cut_box_near_of_disjoint (hd : Disjoint I J) {u₁ u₂ : W.M.F} (h₁ : LivesOn I u₁) (h₂ : LivesOn J u₂) (θ : ℝ≥0)
    (n₁ : InInvariantPolarCone u₁) (n₁' : InInvariantPolarCone (prZ (CoordinateRestriction₂ I) (u₁ ⊞₂ θ • negCoordinateFiltration W I))) :
    dist (prZ (CoordinateRestriction₂ (I ∪ J)) ((u₁ ⊞₂ u₂) ⊞₂ θ • negCoordinateFiltration W (I ∪ J)))
        (prZ (CoordinateRestriction₂ I) (u₁ ⊞₂ θ • negCoordinateFiltration W I) ⊞₂ prZ (CoordinateRestriction₂ J) (u₂ ⊞₂ θ • negCoordinateFiltration W J)) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • negCoordinateFiltration W I) (prZ (CoordinateRestriction₂ I) (u₁ ⊞₂ θ • negCoordinateFiltration W I)) *
        nrm (pr0 (prZ (CoordinateRestriction₂ J) (u₂ ⊞₂ θ • negCoordinateFiltration W J))) := by
  have on : ∀ {I : Finset Name} {u : W.M.F}, LivesOn I u → LivesOn I (u ⊞₂ θ • negCoordinateFiltration W I) := fun {I _} hu =>
    (cone_livesOn I).1.box _ hu _ ((cone_livesOn I).1.smul θ _ (livesOn_negRestriction I))
  have loc := (uniform_coordinateRestriction I).1
  rw [box_sub_level hd h₁ h₂, proj_congr_of_funOf (funOf_union I J) (funOf_pair I J)]
  exact dist_proj_pair_box_sq_le hd (dependsOn_coordinateRestriction₂ I) (dependsOn_coordinateRestriction₂ J) (on h₁) (on h₂)
    (N'_shift (opp_negCoordinateFiltration I) ⟨inInvariantPolarCone_variableFiltration loc, (fix_varFiltration loc).onFin loc⟩ ⟨inInvariantPolarCone_negRestriction I, I, livesOn_negRestriction I⟩ n₁ h₁.keeps θ).2 n₁'

end AbcFoundations.JetTheory.CutMap
