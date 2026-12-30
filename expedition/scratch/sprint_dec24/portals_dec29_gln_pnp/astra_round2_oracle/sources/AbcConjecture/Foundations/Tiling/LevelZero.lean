module

public import AbcConjecture.Foundations.Tiling.LevelZeroRankParty
public import AbcConjecture.Foundations.Tiling.Holders
import AbcConjecture.Foundations.Tiling.RegisterChainFrames.Frame
import AbcConjecture.Foundations.Tiling.RegisterChainFrames.Limit

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling
open RegisterFrames

variable {F : Flat} {r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} (h : IsPartyRankLimit F r)
include h

theorem IsPartyRankLimit.chain (I : Finset Bit) (x : Bool → LeveledPartitionParty Bit) (hx : ∀ j, (x j).Chain)
    (hc : LeveledPartitionParty.OneChain I (x false) (x true)) :
    InFrame r (fun j => partitionRay (x j)) (fun j => partitionRay (x j)) fun j j' => LeveledPartitionParty.entropyInner I (x j) (x j') := by
  have hon : ∀ o, ChainPartitionOn I (x o) := fun o => ⟨hx o, by cases o; exacts [hc.1, hc.2.1]⟩
  obtain ⟨c, ξ, hξ⟩ : ∃ (c : VChain I) (ξ : Bool → Fin c.q → ℝ), ∀ o, c.Lev (x o) (ξ o) := by
    obtain ⟨c, ξ, ξ', h₀, h₁⟩ := exists_lev₂ (hon false) (hon true) hc
    exact ⟨c, Bool.rec ξ ξ', Bool.rec h₀ h₁⟩
  obtain ⟨n, hR, hn⟩ := exists_registers_eventually c
  refine inFrame_of_tendsto F n c.e c.e_pos hn ξ (fun o => (hξ o).nonneg)
    (fun o o' => ((hξ o).entropyInner (hξ o') (hon o) (hon o')).symm) fun b a m => ?_
  refine (h I (fun k => ⟨partitionRay (x (b k).1) (b k).2.1, (b k).2.2⟩) (fun i => ⟨partitionRay (x (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => (hon _).chainPartyOn_partitionRay _) fun i => (hon _).chainPartyOn_partitionRay _).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  obtain ⟨R⟩ := hR j hj
  have same : ∀ o (y : ℝ≥0), Same (partyEnd I j (partitionRay (x o) y)) ((registerEnd (n j) j ((y : ℝ) • ξ o)).comap R.e) :=
    fun o y => R.same ((hξ o).level_partitionRay y.2) ((hon o).chainPartyOn_partitionRay y).1.1
  exact (ex_pencil_same F one_pos (fun k => (same _ _).up _) (fun i => (same _ _).up _) m).trans
    (ex_pencil_comap F R.e 1 1 (fun k => (registerEnd (n j) j _).up _) (fun i => (registerEnd (n j) j _).up _) m)

theorem IsPartyRankLimit.add (I I' : Finset Bit) (x x' : LeveledPartitionParty Bit) (hx : ChainPartitionOn I x) (hx' : ChainPartitionOn I' x') (hd : Disjoint I I') :
    InFrame r (fun j => partitionRay (![x, x', x.add x'] j)) (fun j => partitionRay (![x, x', x.add x'] j))
      !![LeveledPartitionParty.entropyInner I x x, 0, LeveledPartitionParty.entropyInner I x x;
        0, LeveledPartitionParty.entropyInner I' x' x', LeveledPartitionParty.entropyInner I' x' x';
        LeveledPartitionParty.entropyInner I x x, LeveledPartitionParty.entropyInner I' x' x', LeveledPartitionParty.entropyInner I x x + LeveledPartitionParty.entropyInner I' x' x'] := by
  obtain ⟨c, ξ, -, hξ, -⟩ := exists_lev₂ hx hx hx.oneChain
  obtain ⟨c', ξ', -, hξ', -⟩ := exists_lev₂ hx' hx' hx'.oneChain
  obtain ⟨n, hR, hn⟩ := exists_registers_eventually c
  obtain ⟨n', hR', hn'⟩ := exists_registers_eventually c'
  let α : Fin 3 → ℝ := ![1, 0, 1]
  let α' : Fin 3 → ℝ := ![0, 1, 1]
  have hα : ∀ o, 0 ≤ α o ∧ 0 ≤ α' o := fun o => by fin_cases o <;> simp [α, α']
  let z : Fin 3 → ℝ → LeveledPartitionParty Bit × LeveledPartitionParty Bit := fun o y => (partitionRay x (y * α o), partitionRay x' (y * α' o))
  have hz : ∀ o y, ChainPartitionOn I (z o y).1 ∧ ChainPartitionOn I' (z o y).2 := fun o y => ⟨hx.chainPartyOn_partitionRay _, hx'.chainPartyOn_partitionRay _⟩
  have hadd : ∀ o y, (z o y).1.add (z o y).2 = partitionRay (![x, x', x.add x'] o) y := fun o y => by
    have h0 : ∀ w : LeveledPartitionParty Bit, partitionRay w 0 = LeveledPartitionParty.zero := fun w => ite_eq_left le_rfl
    fin_cases o <;> simp [z, α, α', h0, add_zero', partitionRay_add_distrib]
  refine inFrame_of_tendsto F (fun j => glue (n j) (n' j)) (glue c.e c'.e) (fun i => ?_) (fun i => ?_)
    (fun o => glue (α o • ξ) (α' o • ξ')) (fun o i => ?_) (fun o o' => ?_) fun b a m => ?_
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [glue_apply]
    exacts [c.e_pos p, c'.e_pos p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> simp only [glue_apply]
    exacts [hn p, hn' p]
  · obtain ⟨p | p, rfl⟩ := finSumFinEquiv.surjective i <;> rw [glue_apply]
    exacts [mul_nonneg (hα o).1 (hξ.nonneg p), mul_nonneg (hα o).2 (hξ'.nonneg p)]
  · rw [sum_glue, hξ.entropyInner hξ hx hx, hξ'.entropyInner hξ' hx' hx']
    simp only [glue_apply, Sum.elim_inl, Sum.elim_inr]
    fin_cases o <;> fin_cases o' <;> simp [α, α']
  have hP := h (I ∪ I') (fun k => ⟨partitionRay (![x, x', x.add x'] (b k).1) (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨partitionRay (![x, x', x.add x'] (a i).1) (a i).2.1, (a i).2.2⟩) m
    (fun k => hadd _ _ ▸ (hz _ _).1.add (hz _ _).2) fun i => hadd _ _ ▸ (hz _ _).1.add (hz _ _).2
  refine (tendsto_of_ratio (by simpa only [hadd] using hP) fun η hη => Nat.hyperfilter_le_atTop
    (pencil_cover F hd (fun k => ⟨z (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨z (a i).1 (a i).2.1, (a i).2.2⟩) m
      (fun k => hz _ _) (fun i => hz _ _) hη)).congr' ?_
  filter_upwards [Nat.hyperfilter_le_atTop ((eventually_ge_atTop #I).and (eventually_ge_atTop #I'))] with j hj
  obtain ⟨R⟩ := hR j hj.1
  obtain ⟨R'⟩ := hR' j hj.2
  have same : ∀ o (y : ℝ≥0), ∃ e, Same ((partyEnd I j (z o y).1).mul (partyEnd I' j (z o y).2)) e ∧
      Same e ((registerEnd (glue (n j) (n' j)) j ((y : ℝ) • glue (α o • ξ) (α' o • ξ'))).comap
        ((R.e.prodCongr R'.e).trans (glueEquiv (n j) (n' j)))) := fun o y => by
    rw [smul_glue, smul_smul, smul_smul]
    exact R.same_mul R' (hξ.level_partitionRay (mul_nonneg y.2 (hα o).1)) (hξ'.level_partitionRay (mul_nonneg y.2 (hα o).2))
      (hz o y).1.1.1 (hz o y).2.1.1
  choose e h₁ h₂ using same
  exact ((ex_pencil_same F one_pos (fun k => (h₁ _ _).up _) (fun i => (h₁ _ _).up _) m).trans
    (ex_pencil_same F one_pos (fun k => (h₂ _ _).up _) (fun i => (h₂ _ _).up _) m)).trans
    (ex_pencil_comap F _ 1 1 (fun k => (registerEnd _ j _).up _) (fun i => (registerEnd _ j _).up _) m)

end AbcFoundations.Tiling
