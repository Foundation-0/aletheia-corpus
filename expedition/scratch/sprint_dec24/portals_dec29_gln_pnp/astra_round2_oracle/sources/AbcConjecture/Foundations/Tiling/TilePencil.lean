module

public import AbcConjecture.Foundations.Tiling.LevelZeroRankParty
public import AbcConjecture.Foundations.Tiling.OneSidedTile
import AbcConjecture.Foundations.Tiling.LevelZero
import AbcConjecture.Foundations.Tiling.TileCover.BreakPoints
import AbcConjecture.Foundations.Tiling.TilePencil.RenamingAction
import AbcConjecture.Foundations.Tiling.TilePencil.Comparison

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

private theorem eventually_chainPartyOn {ι : Type} [Finite ι] {x : ι → LeveledPartitionParty Bit} (hx : ∀ i, (x i).Chain) :
    ∀ᶠ I in atTop, ∀ i, ChainPartitionOn I (x i) :=
  eventually_all.2 fun i => let ⟨J, hJ⟩ := (hx i).1
    (eventually_ge_atTop J).mono fun _ hI => ChainPartitionOn.mono ⟨hx i, hJ⟩ hI

variable {F : Flat} {r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} (h : IsPartyRankLimit F r)
include h

theorem IsPartyRankLimit.move {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (LeveledPartitionParty Bit)) (a : ι → Tag (LeveledPartitionParty Bit))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (Omega Bit)) (hb : ∀ k, (b k).c.Chain) (ha : ∀ i, (a i).c.Chain)
    (hg : IsRenaming g) :
    r.N (Tag.map (LeveledPartitionParty.move g) ∘ b) (Tag.map (LeveledPartitionParty.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, hJ⟩ := hg
  obtain ⟨I, hI, hb, ha⟩ := ((eventually_ge_atTop J).and ((eventually_chainPartyOn hb).and (eventually_chainPartyOn ha))).exists
  have hg := renaming_mono hJ hI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k => (hb k).move hg) fun i => (ha i).move hg)
    ((h I b a m hb ha).congr fun j => ?_))
  obtain ⟨e, he⟩ := exists_rename hg j
  refine Eq.trans ?_ (ex_pencil_comap F e ..)
  exact le_antisymm
    ((pencil_img (fun _ => (TilePencil.partyEnd_move he _).2.up le_rfl) (fun _ => (TilePencil.partyEnd_move he _).2.up le_rfl) m).ex_le F
      one_pos)
    ((pencil_img (fun _ => (TilePencil.partyEnd_move he _).1.up le_rfl) (fun _ => (TilePencil.partyEnd_move he _).1.up le_rfl) m).ex_le F
      one_pos)

private theorem IsPartyRankLimit.one_pos {I : Finset Bit} {x : LeveledPartitionParty Bit} (hx : ChainPartitionOn I x) (y : ℝ≥0) (β : ℝ) :
    0 < r.one ⟨LeveledPartitionParty.zero, 0⟩ ⟨partitionRay x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.oneChain
  have h₁ := hN (fun _ : Unit => (true, 0, 0)) (fun _ : Unit => (true, y, β)) 1
  have h₂ := hr'.shifts.col (fun _ : Unit => ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩) (fun _ : Unit => ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  have h₃ := hr'.pair ((y : ℝ) • ξ true) (((0 : ℝ≥0) : ℝ) • ξ true)
  have h₀ : partitionRay x ((0 : ℝ≥0) : ℝ) = LeveledPartitionParty.zero := ite_eq_left le_rfl
  simp only [Function.comp_def, Tag.up, zero_add] at h₂
  rw [TwoSided.one, ← h₀, h₁, h₂]
  exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_eq h₃.symm)

private theorem IsPartyRankLimit.sysVal_pos {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    {s : Sys Bit ρ κ} {I : Finset Bit} (hs : s.Valid (ChainPartitionOn I)) {a : ℝ} (ha : 0 ≤ a) : 0 < sysVal r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p : Matrix Unit ρ ℚ := .of fun _ k' => if k' = k then 1 else 0
  let q : Matrix κ Unit ℚ := .of fun i' _ => if i' = i then 1 else 0
  let v : Matrix ρ κ ℚ := s.v.map (↑)
  have e : (1 : Matrix Unit Unit ℚ) = (p * v : Matrix Unit κ ℚ) * q := by
    ext
    simp [p, q, v, Matrix.mul_apply, hi]
  refine (h.one_pos (hs.1 i) ⟨a, ha⟩ (a * s.β i)).trans_le ?_
  rw [TwoSided.one, e]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i => ⟨partitionRay (s.x i) a, a * s.β i⟩) _ _ q fun i' _ hq => ?_).trans
    (r.row _ _ _ _ p fun _ _ _ => le_rfl))
  obtain rfl : i' = i := (ite_ne_right_iff.1 hq).1
  exact le_rfl

theorem IsPartyRankLimit.tile (hF : F.Homog) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    (s : Sys Bit ρ κ) (I : Finset Bit) (E : Finset ℝ) (hs : s.Valid (Local I E)) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun j => (toIntegralFunctional F.toPFun (tilePlace E j L)).letterWeightedValue (tile s I E j) (tileWt s I E j) - L * Lam I j) hy
      (𝓝 (L * Real.log (sysVal r s (1 / L)))) := by
  have hon (i) : ChainPartitionOn I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.sysVal_pos ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE : ∀ e ∈ E, 0 < e := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP : Tendsto (fun j => (TilePencil.sysPencil s I j L fun i => breakPoints (s.x i)).ex F L) hy (𝓝 (sysVal r s (1 / L))) :=
    (h I (fun _ : ρ => ⟨LeveledPartitionParty.zero, 0⟩) (fun i => ⟨partitionRay (s.x i) (1 / L), 1 / L * s.β i⟩) _ (fun _ => chainPartyOn_zero_partition I)
      fun i => (hon i).chainPartyOn_partitionRay _).congr fun j => (TilePencil.ex_sysPencil_eq I j F hL hF fun i => (hon i).1.1).symm
  have hR : Tendsto (fun j => (∑ e ∈ E, e) * wd j) hy (𝓝 0) := by
    simpa using (TileCover.tendsto_wd.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have hup := hP.mul ((hR.mul_const (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
    Real.pi * Real.log (Fintype.card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at hup
  have hW : Tendsto (fun j => (TilePencil.tileWeightedTensor s I E j L).ex F L) hy (𝓝 (sysVal r s (1 / L))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP hup (fun j => TilePencil.ex_sysPencil_le I j F hL fun i => (hs.1 i).2.2)
      fun j => TilePencil.ex_tile_le I j F hL (fun i => (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he => (hE e he).le) (TileCover.wd_pos j).le) fun e he =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he => (hE e he).le) he) (TileCover.wd_pos j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [WeightedPlacedTensor.ex_of_ne_zero F L fun h0 => hj.ne' (WeightedPlacedTensor.ex_of_eq_zero F L h0), Real.log_exp, mul_div_cancel₀ _ hL.ne']
  rfl

end AbcFoundations.Tiling
