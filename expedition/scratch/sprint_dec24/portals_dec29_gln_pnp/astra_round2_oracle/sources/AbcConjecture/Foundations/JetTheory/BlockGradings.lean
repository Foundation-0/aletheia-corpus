module

public import AbcConjecture.Foundations.JetTheory.PartyGradings.VariableFiltrations
public import AbcConjecture.Foundations.JetTheory.PartyGradings.DisjointSupport

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ Δ : Type}

section Names
variable {I J : Finset Name}
private theorem isOn_top (I : Finset Name) : (LeveledPartitionParty.F (fine I)).IsOn I := LeveledPartitionParty.isOn_F le_rfl
private theorem isOn_neg (I : Finset Name) : (LeveledPartitionParty.FT ⊤ I).IsOn I := LeveledPartitionParty.isOn_variablePartition le_top

private theorem F_add (I J : Finset Name) :
    (LeveledPartitionParty.F (fine I)).add (LeveledPartitionParty.F (fine J)) = LeveledPartitionParty.F (fine (I ∪ J)) := by
  funext t
  simp only [LeveledPartitionParty.add, LeveledPartitionParty.F, fine_union]
  split_ifs <;> simp
private theorem topPartition_add_eq_union (I J : Finset Name) : (LeveledPartitionParty.FT ⊤ I).add (LeveledPartitionParty.FT ⊤ J) = LeveledPartitionParty.FT ⊤ (I ∪ J) := by
  funext t
  simp only [LeveledPartitionParty.add, LeveledPartitionParty.FT, off_union, top_inf_eq]
  split_ifs with h₀ h₁ h₁
  exacts [bot_sup_eq _, rfl, absurd (h₁.trans (by norm_num)) h₀, top_inf_eq _]

theorem top_union (hd : Disjoint I J) : FZ W (CoordinateRestriction₂ (I ∪ J)) = FZ W (CoordinateRestriction₂ I) ⊞₂ FZ W (CoordinateRestriction₂ J) :=
  (congrArg W.F (F_add I J)).symm.trans (W.add I J _ _ (isOn_top I) (isOn_top J) hd)
theorem negCoordinateFiltration_union (hd : Disjoint I J) : negCoordinateFiltration W (I ∪ J) = negCoordinateFiltration W I ⊞₂ negCoordinateFiltration W J :=
  (congrArg W.F (topPartition_add_eq_union I J)).symm.trans (W.add I J _ _ (isOn_neg I) (isOn_neg J) hd)
theorem opp_negCoordinateFiltration (I : Finset Name) : Fil.Opp (FZ W (CoordinateRestriction₂ I)) (negCoordinateFiltration W I) := W.opp_top I
private theorem par_of_disjoint {x : LeveledPartitionParty Name} (h : x.IsOn I) (hd : Disjoint I J) :
    Par (FZ W (CoordinateRestriction₂ J)) (negCoordinateFiltration W J) (W.F x) :=
  (congrArg₂ (· + ·) (W.inner_eq_zero_of_disjoint₂ h (isOn_top J) hd) (W.inner_eq_zero_of_disjoint₂ h (isOn_neg J) hd)).trans (add_zero 0)
theorem negCoordinateFiltration_eq_box_union (hd : Disjoint I J) : negCoordinateFiltration W I = FZ W (CoordinateRestriction₂ J) ⊞₂ negCoordinateFiltration W (I ∪ J) := by
  rw [negCoordinateFiltration_union hd, box_comm (FZ W (CoordinateRestriction₂ J))]
  exact (Par.cancel ((box_comm _ _).trans (opp_negCoordinateFiltration J)) (par_of_disjoint (isOn_neg I) hd).symm).symm
theorem top_eq (hd : Disjoint I J) : FZ W (CoordinateRestriction₂ I) = FZ W (CoordinateRestriction₂ (I ∪ J)) ⊞₂ negCoordinateFiltration W J := by
  rw [top_union hd]
  exact (Par.cancel (opp_negCoordinateFiltration J) (par_of_disjoint (isOn_top I) hd)).symm

private theorem mean_top (I : Finset Name) : (FZ W (CoordinateRestriction₂ I)).mean = 0 := (W.mean_F ⟨I, isOn_top I⟩).1

theorem keepsSub_on {S : W.M.Sub Unit} (h : S ∈ W.M.WordClosure (stepsOn LeveledPartitionParty.Plus W.F I) Unit) :
    Fil.KeepsSub (FZ W (CoordinateRestriction₂ I)) (negCoordinateFiltration W I) S := by
  refine FiniteLengthSystem.keepsSub_of_mem_cl (opp_negCoordinateFiltration I) (mean_top I) ?_ h
  rintro _ ⟨x, a, -, on, rfl⟩
  have := W.top_keeps on (LeveledPartitionParty.isOn_zero (I := ∅)) (Finset.disjoint_empty_right I) a
  rwa [LeveledPartitionParty.add_zero'] at this
theorem keepsSub_off {S : W.M.Sub Unit} (h : SubOff W I S) : Fil.KeepsSub (FZ W (CoordinateRestriction₂ I)) (negCoordinateFiltration W I) S := by
  refine FiniteLengthSystem.keepsSub_of_mem_cl (opp_negCoordinateFiltration I) (mean_top I) ?_ h
  rintro _ ⟨J, hd, x, a, -, on, rfl⟩
  have := W.top_keeps LeveledPartitionParty.isOn_zero on hd a
  rwa [LeveledPartitionParty.add_comm', LeveledPartitionParty.add_zero'] at this

theorem LivesOn.keeps [W.IsDense] {y : W.M.F} (h : LivesOn I y) : Fil.Keeps (FZ W (CoordinateRestriction₂ I)) (negCoordinateFiltration W I) y := by
  obtain ⟨α, h₀, h₁⟩ := LeveledPartitionPartyModel.IsDense.big (W := W)
  refine ((opp_negCoordinateFiltration I).keeps_iff y).2 ((isClosed_par _ _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_))
  obtain ⟨J, z, near, -, words⟩ := exists_words_near y (half_pos hε)
  obtain ⟨D, hd, hJ⟩ : ∃ D, Disjoint I D ∧ J ⊆ I ∪ D := ⟨J \ I, Finset.disjoint_sdiff, by grind⟩
  have opp := opp_negCoordinateFiltration (W := W) (I ∪ D)
  have cc := cconv_par opp
  have hz : Par (FZ W (CoordinateRestriction₂ (I ∪ D))) (negCoordinateFiltration W (I ∪ D)) z := (opp.keeps_iff z).1 fun t =>
    keepsSub_on (FiniteLengthSystem.cl_mono (stepsOn_mono hJ) (FiniteLengthSystem.word_mem_cl (words t)))
  have top : Fil.Keeps (FZ W (CoordinateRestriction₂ D)) (negCoordinateFiltration W D) (FZ W (CoordinateRestriction₂ (I ∪ D))) := by
    have := W.top_keeps (isOn_top D) (isOn_top I) hd.symm
    rwa [F_add, Finset.union_comm] at this
  have neg : Fil.Keeps (FZ W (CoordinateRestriction₂ D)) (negCoordinateFiltration W D) (negCoordinateFiltration W (I ∪ D)) := by
    have := W.top_keeps (isOn_neg D) (isOn_neg I) hd.symm
    rwa [topPartition_add_eq_union, Finset.union_comm] at this
  have kept := FiniteLengthSystem.keeps_proj h₀ h₁ (opp_negCoordinateFiltration D) (mean_top D) opp top neg fun t => keepsSub_off (h.off hd.symm t)
  rw [(opp_negCoordinateFiltration D).keeps_iff] at top neg kept
  refine ⟨proj _ y, ?_, ((dist_proj_le cc y hz).trans near).trans_lt (half_lt_self hε)⟩
  rw [Set.mem_ofPred_eq, top_eq hd, negCoordinateFiltration_eq_box_union hd, box_comm (FZ W (CoordinateRestriction₂ D))]
  exact (opp_box ((box_comm _ _).trans (opp_negCoordinateFiltration D)) opp (Par.symm top) (Par.symm neg)).2 _ (Par.symm kept)
    (proj_mem cc y)
end Names

namespace Blk
theorem GeneratesBlock.top {B : Blk} {Z : NameSampleSpace → Γ} (h : B.GeneratesBlock Z) : B.top W = FZ W Z := by rw [Blk.top, ← h]; rfl
theorem top_eq (B : Blk) : B.top W = B.g • FZ W (CoordinateRestriction₂ B.I) := by
  rw [FZ, ker_coordinateRestriction, g_F B.g ⟨_, isOn_top B.I⟩, LeveledPartitionParty.move_F]
  rfl
theorem opp (B : Blk) : Fil.Opp (B.top W) (B.neg W) := by
  rw [top_eq]
  exact g_opp B.g (opp_negCoordinateFiltration B.I)
theorem top_move (g : Ren) (B : Blk) : (B.move g).top W = g • B.top W ∧ (B.move g).neg W = g • B.neg W := by
  rw [top_eq, top_eq]
  exact ⟨mul_smul _ _ _, mul_smul _ _ _⟩
private theorem neg_eq (B : Blk) :
    B.neg W = W.F fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then B.cov else ⊤ := by
  rw [Blk.neg, negCoordinateFiltration, g_F B.g ⟨_, isOn_neg B.I⟩]
  refine congrArg W.F (funext fun t => ?_)
  rw [LeveledPartitionParty.move, LeveledPartitionParty.FT, top_inf_eq]
  split_ifs
  exacts [Setoid.ext fun _ _ => B.g.1.symm.injective.eq_iff, rfl, rfl]
theorem neg_congr {B B' : Blk} (h : B.cov = B'.cov) : B.neg W = B'.neg W := by rw [neg_eq, neg_eq, h]
private theorem Off.congr {B B' : Blk} (h : B.var = B'.var) (h' : B.cov = B'.cov) {y : W.M.F} (hy : B.Off W y) :
    B'.Off W y := by
  have back : ∀ {Y Y' : Var Name}, Y.move B.g.1 = Y'.move B'.g.1 → Y.move (B'.g⁻¹ * B.g).1 = Y' := fun e => by
    rw [Subgroup.coe_mul, Var.move_mul, e, ← Var.move_mul, ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  have := LivesOff.move (back h) (back h') hy
  rwa [smul_smul, mul_inv_cancel_right] at this
theorem off_congr {B B' : Blk} (h : B.var = B'.var) (h' : B.cov = B'.cov) (y : W.M.F) :
    B.Off W y ↔ B'.Off W y := ⟨Off.congr h h', Off.congr h.symm h'.symm⟩
theorem on_top (B : Blk) : B.LivesOnBlock (B.top W) ∧ B.LivesOnBlock (B.neg W) := by
  rw [Blk.LivesOnBlock, Blk.LivesOnBlock, top_eq, Blk.neg, inv_smul_smul, inv_smul_smul]
  exact ⟨livesOn_F_of_isOn (isOn_top B.I), livesOn_F_of_isOn (isOn_neg B.I)⟩
private theorem le_ker_inv {g : Ren} {Y : Var Name} {Z : NameSampleSpace → Γ} (h : Y.move g.1 ≤ Setoid.ker Z) :
    Y ≤ Setoid.ker (variableMap₂ g⁻¹ Z) := by
  rw [← Var.move_le_move g.1, ker_varMove, ← Var.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
  exact h
theorem Split.symm {B B₁ B₂ : Blk} (h : B.Split B₁ B₂) : B.Split B₂ B₁ := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  exact ⟨g, I₂, I₁, hd.symm, v₂, c₂, v₁, c₁, Finset.union_comm I₁ I₂ ▸ v, Finset.union_comm I₁ I₂ ▸ c⟩
theorem Split.ends {B B₁ B₂ : Blk} (h : B.Split B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.neg W = B₁.neg W ⊞₂ B₂.neg W ∧ B₁.neg W = B₂.top W ⊞₂ B.neg W := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, v, c⟩ := h
  have top : ∀ {B : Blk} {I}, B.var = (Blk.mk g I).var → B.top W = g • FZ W (CoordinateRestriction₂ I) := fun {B I} e => by
    rw [← top_eq ⟨g, I⟩, Blk.top, Blk.top, e]
  have neg : ∀ {B : Blk} {I}, B.cov = (Blk.mk g I).cov → B.neg W = g • negCoordinateFiltration W I := neg_congr
  rw [top v, top v₁, top v₂, neg c, neg c₁, neg c₂, ← g_box, ← g_box, ← g_box, ← top_union hd, ← negCoordinateFiltration_eq_box_union hd,
    ← negCoordinateFiltration_union hd]
  exact ⟨rfl, rfl, rfl⟩
theorem Split.on {B B₁ B₂ : Blk} (h : B.Split B₁ B₂) {y : W.M.F} (hy : B₁.LivesOnBlock y) : B.LivesOnBlock y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (on_congr v c y).2 (LivesOn.mono ((on_congr v₁ c₁ y).1 hy) Finset.subset_union_left)
theorem Split.off {B B₁ B₂ : Blk} (h : B.Split B₁ B₂) {y : W.M.F} (hy : B.Off W y) : B₁.Off W y := by
  obtain ⟨g, I₁, I₂, -, v₁, c₁, -, -, v, c⟩ := h
  exact (off_congr v₁ c₁ y).2 (LivesOff.mono ((off_congr v c y).1 hy) Finset.subset_union_left)
theorem cone_off (B : Blk) : IsCone {y | B.Off W y} ∧ IsClosed {y | B.Off W y} := by
  obtain ⟨cone, closed⟩ := cone_livesOff (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩, closed.preimage (continuous_const_smul B.g⁻¹)⟩
  · rw [Set.mem_ofPred_eq, Blk.Off, g_zero]
    exact cone.zero
  · rw [Set.mem_ofPred_eq, Blk.Off, smul_comm]
    exact cone.smul c _ hx
  · rw [Set.mem_ofPred_eq, Blk.Off, g_box]
    exact cone.box _ hx _ hy
private theorem keeps_block_of_keeps_names {B : Blk} {y : W.M.F}
    (h : Fil.Keeps (FZ W (CoordinateRestriction₂ B.I)) (negCoordinateFiltration W B.I) (B.g⁻¹ • y)) : Fil.Keeps (B.top W) (B.neg W) y := by
  have := g_keeps B.g h
  rwa [smul_inv_smul, ← top_eq] at this
theorem keeps_off {B : Blk} {y : W.M.F} (h : B.Off W y) : Fil.Keeps (B.top W) (B.neg W) y :=
  keeps_block_of_keeps_names fun t => keepsSub_off (h t)
end Blk

variable [W.IsDense]
theorem Blk.Split.off_of_on {B B₁ B₂ : Blk} (h : B.Split B₁ B₂) {y : W.M.F} (hy : B₂.LivesOnBlock y) : B₁.Off W y := by
  obtain ⟨g, I₁, I₂, hd, v₁, c₁, v₂, c₂, -, -⟩ := h
  exact (Blk.off_congr v₁ c₁ y).2 (LivesOn.off ((Blk.on_congr v₂ c₂ y).1 hy) hd)
theorem Fix.off {Z : NameSampleSpace → Γ} {y : W.M.F} (h : Fix Z y) {B : Blk} (hZ : B.VarOff Z) : B.Off W y := by
  obtain ⟨A, hA⟩ := (hZ.1.variableMap₅ B.g⁻¹).exists_on
  have on : Var.IsVariableOn (Setoid.ker (variableMap₂ B.g⁻¹ Z)) (A \ B.I) :=
    (fine_sdiff A B.I).le.trans (sup_le hA (Blk.le_ker_inv hZ.2))
  exact ((h.smul B.g⁻¹).livesOn (dependsOn_iff_on.2 on)).off Finset.disjoint_sdiff
theorem Blk.keeps_on {B : Blk} {y : W.M.F} (h : B.LivesOnBlock y) : Fil.Keeps (B.top W) (B.neg W) y :=
  Blk.keeps_block_of_keeps_names (LivesOn.keeps h)
theorem Blk.mass_add {B : Blk} {x y : W.M.F} (hx : B.LivesOnBlock x) (hy : B.LivesOnBlock y) :
    ip (B.top W) (x ⊞₂ y) = ip (B.top W) x + ip (B.top W) y :=
  Par.inner_box_left_of_parallel B.opp ((B.opp.keeps_iff x).1 (Blk.keeps_on hx)) ((B.opp.keeps_iff y).1 (Blk.keeps_on hy))
theorem mass_add [Fintype Γ] {E : NameSampleSpace → Γ} (hE : Unif E) {x y : W.M.F} (hx : Fix E x) (hy : Fix E y) :
    ip (FZ W E) (x ⊞₂ y) = ip (FZ W E) x + ip (FZ W E) y := by
  obtain ⟨E', -, ind⟩ := exists_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_blk ind.symm
  rw [← hB.top]
  exact Blk.mass_add (hx.on hB.ge) (hy.on hB.ge)

end AbcFoundations.JetTheory
