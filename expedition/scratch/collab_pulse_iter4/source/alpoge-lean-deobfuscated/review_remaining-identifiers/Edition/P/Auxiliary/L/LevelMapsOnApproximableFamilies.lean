/- Reading edition
Defines level subspaces from cell decompositions at Frobenius levels and constructs
monotone value-preserving maps from approximable families, proving existence, uniqueness
through generators, distance contraction and behaviour on constant families.
-/

module
public import P.Auxiliary.J.JetSpacesUnderMobiusAction
public import P.Auxiliary.C.CompleteValuedLatticeOfApproximableFamilies
public import P.Auxiliary.V.ValuedLatticeDistanceEstimates

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.LevelMap
variable {K : Type} [Field K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

theorem smul_smul_z (c : CellDecomposition M) (a b : ℕ) : ((c.smul a).smul b).z = (c.smul (b * a)).z := by
  rw [smul_fst_filtration, smul_fst_filtration, smul_fst_filtration, smul_smul, Nat.cast_mul]
theorem smul_smul_zPrime (c : CellDecomposition M) (a b : ℕ) : ((c.smul a).smul b).z' = (c.smul (b * a)).z' := by
  rw [smul_snd_filtration, smul_snd_filtration, smul_snd_filtration, smul_smul, Nat.cast_mul]

def levelSub (Λ : FrobeniusData K) (f : ℕ) (s : OnePoint K) (c : CellDecomposition M) (𝔟 : SaturatedFamily M) : M.Sub Unit :=
  𝔟.gradedJetSpace (chartMatrix (Λ.onePointInverseIterate f s)) c

theorem levelSub_congr {f : ℕ} {s : OnePoint K} {c c' : CellDecomposition M} (𝔟 : SaturatedFamily M) (hz : c'.z = c.z) (hz' : c'.z' = c.z') :
    levelSub Λ f s c' 𝔟 = levelSub Λ f s c 𝔟 := gradedJetSpace_congr2 (det_ne_zero2 _) 𝔟 hz hz'

theorem levelSub_smul_pow_zero (f : ℕ) (s : OnePoint K) (c : CellDecomposition M) (𝔟 : SaturatedFamily M) :
    levelSub Λ f s (c.smul (Λ.q ^ 0)) 𝔟 = levelSub Λ f s c 𝔟 := levelSub_congr 𝔟 (by simp [smul_fst_filtration]) (by simp [smul_snd_filtration])

theorem levelSub_succ_pull (f : ℕ) (s : OnePoint K) (c : CellDecomposition M) (𝔟 : SaturatedFamily M) :
    levelSub Λ (f + 1) s (c.smul Λ.q) (𝔟.pull Λ) = levelSub Λ f s c 𝔟 := by
  unfold levelSub
  rw [SaturatedFamily.gradedJetSpace_pull, FrobeniusData.up_one_down_succ]

private theorem val_levelSub_eq_growthRate (f : ℕ) (s : OnePoint K) (c : CellDecomposition M) (𝔟 : SaturatedFamily M) : val (levelSub Λ f s c 𝔟) = 𝔟.growthRate :=
  (FiniteRankModel.val_eq_dim _).trans (SaturatedFamily.dim_gradedJetSpace (det_ne_zero2 _) 𝔟 c)

variable [Infinite K]

private theorem rel_levelSub_le_rel_gen (f : ℕ) (s : OnePoint K) (c : CellDecomposition M) {𝔟 otherFamily4 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : otherFamily4.HasFiniteDegree) :
    ValuedLattice.rel (levelSub Λ f s c 𝔟) (levelSub Λ f s c otherFamily4) ≤ ValuedLattice.rel (ApproximableFamily.gen Λ f 𝔟 h) (ApproximableFamily.gen Λ f otherFamily4 h') := by
  have hWitness := ValuedLattice.val_mono (le_inf (SaturatedFamily.gradedJetSpace_mono c (SaturatedFamily.le_iff_pointwise.2 fun _ => inf_le_left))
    (SaturatedFamily.gradedJetSpace_mono c (SaturatedFamily.le_iff_pointwise.2 fun _ => inf_le_right)) :
    levelSub Λ f s c (𝔟.inf2 otherFamily4) ≤ levelSub Λ f s c 𝔟 ⊓ levelSub Λ f s c otherFamily4)
  rw [val_levelSub_eq_growthRate] at hWitness
  rw [ValuedLattice.rel, ValuedLattice.rel, ← ApproximableFamily.gen_inf, ApproximableFamily.val_gen, ApproximableFamily.val_gen, val_levelSub_eq_growthRate]
  linarith

theorem nonempty_lift_int (f k : ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : ∃ otherFamily4 h', ApproximableFamily.gen Λ (f + k) otherFamily4 h' = ApproximableFamily.gen Λ f 𝔟 h ∧
    ∀ s c, levelSub Λ (f + k) s (c.smul (Λ.q ^ k)) otherFamily4 = levelSub Λ f s c 𝔟 := by
  induction k with
  | zero => exact ⟨𝔟, h, rfl, fun s c => levelSub_smul_pow_zero f s c 𝔟⟩
  | succ k ih =>
    obtain ⟨otherFamily4, h', hg, ht⟩ := ih
    refine ⟨otherFamily4.pull Λ, (otherFamily4.pull_degree_eq Λ).2.1.2 h', (ApproximableFamily.gen_succ_pull (f + k) h').trans hg, fun s c => ?_⟩
    refine ((levelSub_congr _ ?_ ?_).trans (levelSub_succ_pull (f + k) s (c.smul (Λ.q ^ k)) otherFamily4)).trans (ht s c) <;>
      simp only [smul_smul_z, smul_smul_zPrime, pow_succ']

private theorem exists_gen_eq_levelSub_shift (j : ℕ) (s : OnePoint K) (c : CellDecomposition M) {i m : ℕ} (hm : i ≤ m) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    ∃ 𝔞 ha, ApproximableFamily.gen Λ (j + m) 𝔞 ha = ApproximableFamily.gen Λ (j + i) 𝔟 h ∧
      levelSub Λ (j + m) s (c.smul (Λ.q ^ m)) 𝔞 = levelSub Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨𝔞, ha, hg, ht⟩ := nonempty_lift_int (Λ := Λ) (j + i) k 𝔟 h
  refine ⟨𝔞, ha, by rw [← Nat.add_assoc]; exact hg, ?_⟩
  rw [← ht s (c.smul (Λ.q ^ i)), ← Nat.add_assoc]
  exact levelSub_congr _ (by rw [smul_smul_z, ← pow_add, Nat.add_comm k i])
    (by rw [smul_smul_zPrime, ← pow_add, Nat.add_comm k i])

def four_point_height_bound (Λ : FrobeniusData K) (M : FiniteRankModel.{0} K) (j : ℕ) : Set (ApproximableFamily Λ M) := {x | ∃ i 𝔟 h, x = ApproximableFamily.gen Λ (j + i) 𝔟 h}

theorem mem_closure_tail (j : ℕ) (x : ApproximableFamily Λ M) : x ∈ ValuedLattice.valClosure (four_point_height_bound Λ M j) := fun ε hε => by
  obtain ⟨f, 𝔟, h, hn⟩ := x.2 (ε / 2) (half_pos hε)
  obtain ⟨otherFamily4, h', he, -⟩ := nonempty_lift_int (Λ := Λ) f j 𝔟 h
  have hGenDist : ValuedLattice.dist2 x (ApproximableFamily.gen Λ f 𝔟 h) ≤ ε / 2 := (ApproximableFamily.dist_le_iff_forall _ _ _).2 hn
  refine ⟨_, ⟨f, otherFamily4, h', rfl⟩, ?_⟩
  rw [Nat.add_comm, he]
  linarith

structure IsLevelExtension (j : ℕ) (s : OnePoint K) (c : CellDecomposition M) (F : ApproximableFamily Λ M →o M.Sub Unit) : Prop where
  val : ∀ x, val (F x) = val x
  gen : ∀ i 𝔟 h, F (ApproximableFamily.gen Λ (j + i) 𝔟 h) = levelSub Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟

theorem exists_level_extension (j : ℕ) (s : OnePoint K) (c : CellDecomposition M) : ∃ F : ApproximableFamily Λ M →o M.Sub Unit, IsLevelExtension j s c F := by
  let P : ApproximableFamily Λ M → M.Sub Unit → Prop := fun x S =>
    ∃ i 𝔟 h, x = ApproximableFamily.gen Λ (j + i) 𝔟 h ∧ S = levelSub Λ (j + i) s (c.smul (Λ.q ^ i)) 𝔟
  have short : ∀ {a a' b b'}, P a a' → P b b' → ValuedLattice.rel a' b' ≤ ValuedLattice.rel a b := by
    rintro _ _ _ _ ⟨i, 𝔟, h, rfl, rfl⟩ ⟨i', otherFamily4, h', rfl, rfl⟩
    obtain ⟨𝔞, ha, ga, ta⟩ := exists_gen_eq_levelSub_shift (Λ := Λ) j s c (le_max_left i i') 𝔟 h
    obtain ⟨labelsB, ha', gaErr, hShiftChain⟩ := exists_gen_eq_levelSub_shift (Λ := Λ) j s c (le_max_right i i') otherFamily4 h'
    rw [← ga, ← gaErr, ← ta, ← hShiftChain]
    exact rel_levelSub_le_rel_gen _ _ _ ha ha'
  have dense : ∀ a, a ∈ ValuedLattice.valClosure {b | ∃ b', P b b'} := fun a ε hε => by
    obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := mem_closure_tail j a ε hε
    exact ⟨_, ⟨_, i, 𝔟, h, rfl, rfl⟩, hb⟩
  have val_eq : ∀ {a a'}, P a a' → val a' = val a := by
    rintro _ _ ⟨i, 𝔟, h, rfl, rfl⟩
    rw [val_levelSub_eq_growthRate, ApproximableFamily.val_gen]
  obtain ⟨F, hP, hWitness⟩ := ValuedLattice.exists_monotone_extension short dense val_eq
  exact ⟨F, ⟨hWitness, fun i 𝔟 h => hP _ _ ⟨i, 𝔟, h, rfl, rfl⟩⟩⟩

theorem eq_of_monotone_agree_on_gen (j : ℕ) {L : Type*} [CompleteValuedLattice L] {F G : ApproximableFamily Λ M → L} (hF : Monotone F) (hG : Monotone G)
    (gradedFiniteSlopeSum : ∀ x, val (F x) = val x) (hGVal3 : ∀ x, val (G x) = val x)
    (h : ∀ i 𝔟 h, F (ApproximableFamily.gen Λ (j + i) 𝔟 h) = G (ApproximableFamily.gen Λ (j + i) 𝔟 h)) (x : ApproximableFamily Λ M) : F x = G x := by
  refine ValuedLattice.eq_of_agree_on_dense (mem_closure_tail j) (f := F) (g := G)
    (ValuedLattice.dist_le_of_val_sub_le hF fun a b _ => by rw [gradedFiniteSlopeSum, gradedFiniteSlopeSum])
    (ValuedLattice.dist_le_of_val_sub_le hG fun a b _ => by rw [hGVal3, hGVal3]) ?_ x
  rintro _ ⟨i, 𝔟, h', rfl⟩
  exact h i 𝔟 h'

theorem const_eq_gen (f : ℕ) (S : M.Sub Unit) : ApproximableFamily.constantLift Λ S = ApproximableFamily.gen Λ f (SaturatedFamily.const S) (SaturatedFamily.const_finiteDegree_and_degree_zero S).1 :=
  ApproximableFamily.ext fun _ => (SaturatedFamily.eval_const2 S _).symm

namespace IsLevelExtension
variable {j : ℕ} {s : OnePoint K} {c : CellDecomposition M} {F : ApproximableFamily Λ M →o M.Sub Unit} (hF : IsLevelExtension j s c F)
include hF

theorem dist_map_le (x y : ApproximableFamily Λ M) : ValuedLattice.dist2 (F x) (F y) ≤ ValuedLattice.dist2 x y :=
  ValuedLattice.dist_le_of_val_sub_le F.monotone (fun a b _ => by rw [hF.val, hF.val]) x y

theorem top : F ⊤ = ⊤ := CompleteValuedLattice.eq_top_of_total_le (by rw [hF.val, FiniteRankModel.lattice_unitDim_eq, ← ApproximableFamily.lattice_unitDim_eq (Λ := Λ)]; rfl)
theorem map_const_bot : F ⊥ = ⊥ := CompleteValuedLattice.eq_bot_of_val_nonpos ((hF.val ⊥).trans_le (CompleteValuedLattice.val_bot (L := ApproximableFamily Λ M)).le)

theorem map_gen_base (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : F (ApproximableFamily.gen Λ j 𝔟 h) = levelSub Λ j s c 𝔟 :=
  (hF.gen 0 𝔟 h).trans (levelSub_smul_pow_zero j s c 𝔟)

theorem constantLift (S : M.Sub Unit) : F (ApproximableFamily.constantLift Λ S) = c.cellClosure Unit S := by
  rw [const_eq_gen j S, hF.map_gen_base]
  exact SaturatedFamily.gradedJetSpace_const (det_ne_zero2 _) c S

theorem smul_pow_eval_eq (i : ℕ) (S : M.Sub Unit) : (c.smul (Λ.q ^ i)).cellClosure Unit S = c.cellClosure Unit S := by
  have e := hF.gen i (SaturatedFamily.const S) (SaturatedFamily.const_finiteDegree_and_degree_zero S).1
  rw [← const_eq_gen, hF.constantLift] at e
  exact (SaturatedFamily.gradedJetSpace_const (det_ne_zero2 _) _ S).symm.trans e.symm

theorem map_le_of_le_const {A : M.Sub Unit} (hA : Filtration2.IsCellSplit c.z c.z' A) {x : ApproximableFamily Λ M} (hx : x ≤ ApproximableFamily.constantLift Λ A) : F x ≤ A :=
  (F.monotone hx).trans (by rw [hF.constantLift, c.cellClosure_of_isCellSplit hA])
end IsLevelExtension

end LocalModels.LevelMap
end AuxiliaryTheory
