module

public import AbcConjecture.Foundations.Tiling.Levels
import AbcConjecture.Foundations.Tiling.ChainPartyFiltrations.Renaming
import AbcConjecture.Foundations.Tiling.ChainPartyFiltrations.Steps
import AbcConjecture.Foundations.Tiling.PureLayers.ColumnSums

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling
open HCone
variable {r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)}

theorem chainPartyOn_zero_partition (I : Finset Bit) : ChainPartitionOn I LeveledPartitionParty.zero := ChainParties.chainPartyOn_zero I
theorem ChainPartitionOn.chainPartyOn_partitionRay {I : Finset Bit} {x : LeveledPartitionParty Bit} (h : ChainPartitionOn I x) (y : ℝ) : ChainPartitionOn I (partitionRay x y) := ChainParties.chainPartyOn_pray h y
theorem ChainPartitionOn.add {I I' : Finset Bit} {x x' : LeveledPartitionParty Bit} (h : ChainPartitionOn I x) (h' : ChainPartitionOn I' x') : ChainPartitionOn (I ∪ I') (x.add x') :=
  ChainParties.chainPartyOn_union_add h h'
theorem ChainPartitionOn.mono {I J : Finset Bit} {x : LeveledPartitionParty Bit} (h : ChainPartitionOn I x) (hJ : I ⊆ J) : ChainPartitionOn J x := ChainParties.chainPartyOn_mono h hJ
theorem ChainPartitionOn.move {I : Finset Bit} {x : LeveledPartitionParty Bit} (h : ChainPartitionOn I x) {g : Equiv.Perm (Omega Bit)} (hg : Renaming g I) :
    ChainPartitionOn I (x.move g) := ChainParties.chainPartyOn_move h hg
theorem add_zero' (x : LeveledPartitionParty Bit) : x.add LeveledPartitionParty.zero = x ∧ LeveledPartitionParty.zero.add x = x := ChainParties.add_zero x
theorem partitionRay_add_distrib (x x' : LeveledPartitionParty Bit) (y : ℝ) : partitionRay (x.add x') y = (partitionRay x y).add (partitionRay x' y) := ChainParties.partitionRay_add x x' y
theorem ChainPartitionOn.oneChain {I : Finset Bit} {x : LeveledPartitionParty Bit} (h : ChainPartitionOn I x) : LeveledPartitionParty.OneChain I x x := ChainParties.oneChain_self h.2
theorem entropyInner_self_nonneg (I : Finset Bit) (x : LeveledPartitionParty Bit) : 0 ≤ LeveledPartitionParty.entropyInner I x x :=
  ChainParties.entropyInner_self_nonneg I x

namespace Level0
variable (h : Level0 r) (ρ : LengthRealization r)
include h

private theorem single {I : Finset Bit} {x : LeveledPartitionParty Bit} (hx : ChainPartitionOn I x) :
    InFrame r (fun _ : Bool => partitionRay x) (fun _ => partitionRay x) fun _ _ => LeveledPartitionParty.entropyInner I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.oneChain

theorem exists_model0 : Nonempty (Model0 ρ) := by
  classical
  obtain ⟨W⟩ := exists_window ρ.M _ _ le_sup_right
    ((ChainParties.rel_plain (h.single (chainPartyOn_zero_partition ∅)) (fun _ => ChainParties.partitionRay_zero _) (fun _ => ChainParties.partitionRay_zero _) ρ true).trans_ne
      ENNReal.one_ne_top)
  have isFil : ∀ x : LeveledPartitionParty Bit, x.Chain → IsFil fun b => W.read Unit (partitionStep ρ x 0 b) := fun x hx =>
    let ⟨_, on⟩ := hx.1
    ChainParties.isFil_cut (h.single ⟨hx, on⟩) (fun _ => ChainParties.partitionRay_zero _) (fun _ => ChainParties.partitionRay_zero _) W true
  exact ⟨⟨W, fun x => if hx : x.Chain then .of _ (isFil x hx) else 0, fun x hx b => by rw [dite_eq_left hx]⟩⟩

variable {ρ} (m : Model0 ρ)

theorem mass : m.W.N.mass = 1 :=
  ChainParties.mass_eq_one (h.single (chainPartyOn_zero_partition ∅)) (fun _ => ChainParties.partitionRay_zero _) (fun _ => ChainParties.partitionRay_zero _) m.W true

theorem move' {σ κ : Type} [Fintype σ] [Fintype κ] (v : Matrix σ κ ℤ) (x : κ → LeveledPartitionParty Bit) (a : κ → ℝ)
    (g : Equiv.Perm (Omega Bit)) (hx : ∀ i, (x i).Chain) (hg : IsRenaming g) :
    FiniteLengthSystem.lg (colSpan v fun i => (m.F ((x i).move g)).step (a i)) =
      FiniteLengthSystem.lg (colSpan v fun i => (m.F (x i)).step (a i)) := by
  have moved : ∀ i, ((x i).move g).Chain := fun i => by
    obtain ⟨I, on⟩ := (hx i).1
    obtain ⟨J, hg⟩ := hg
    exact ((ChainPartitionOn.mono ⟨hx i, on⟩ subset_union_left).move (Supp.renaming_mono hg subset_union_right)).1
  have read : ∀ y : κ → LeveledPartitionParty Bit, (∀ i, (y i).Chain) → FiniteLengthSystem.lg (colSpan v fun i => (m.F (y i)).step (a i)) = _ :=
    fun y hy => by
      simp only [fun i => m.step (y i) (hy i)]
      exact PureLayers.length_colSpan_read_eq_rel m.W le_sup_right v (fun i => ChainParties.le_cut ρ _ _ _ _)
        fun i => ChainParties.cut_le ρ _ (ChainParties.partitionRay_zero _) _ _
  rw [read _ moved, read x hx, ChainParties.rel_steps_move h ρ _ hx a hg]

theorem normal : ChainNormal LeveledPartitionParty.Chain m.F := fun I x x' hx hx' one p q s hp hq hs a b => by
  rw [m.step x hx, m.step x' hx']
  exact ChainParties.length_cut_inf (h.chain I (fun j => cond j x' x) (Bool.rec hx hx') one) (fun _ => ChainParties.partitionRay_zero _)
    (fun _ => ChainParties.partitionRay_zero _) m.W (j := false) (j' := true) hp hq hs a b

theorem add' (I I' : Finset Bit) (x x' : LeveledPartitionParty Bit) (hx : x.Chain) (hx' : x'.Chain) (hI : x.IsOn I)
    (hI' : x'.IsOn I') (hd : Disjoint I I') : m.F (x.add x') = m.F x ⊞₂ m.F x' := by
  have frame := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hz := (ChainPartitionOn.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ ^ 2 = LeveledPartitionParty.entropyInner I x x := ⟨_, Real.sq_sqrt (entropyInner_self_nonneg I x)⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ ^ 2 = LeveledPartitionParty.entropyInner I' x' x' := ⟨_, Real.sq_sqrt (entropyInner_self_nonneg I' x')⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν ^ 2 = σ ^ 2 + τ ^ 2 := ⟨_, Real.sq_sqrt (by positivity)⟩
  rw [← hσ, ← hτ] at frame
  have gram := @ChainParties.inner_eq_gram _ _ _ _ _ _ _ _ _ _ frame (fun _ => ChainParties.partitionRay_zero _) (fun _ => ChainParties.partitionRay_zero _) m.W
  have xx : ip (m.F x) (m.F x) = σ ^ 2 :=
    gram (j := 0) (j' := 0) (p := σ) (q := σ) (s := 0) rfl (sq σ).symm (by simp) (m.step x hx) (m.step x hx)
  have x'x' : ip (m.F x') (m.F x') = τ ^ 2 :=
    gram (j := 1) (j' := 1) (p := τ) (q := τ) (s := 0) rfl (sq τ).symm (by simp) (m.step x' hx') (m.step x' hx')
  have xx' : ip (m.F x) (m.F x') = 0 :=
    gram (j := 0) (j' := 1) (p := σ) (q := 0) (s := τ) rfl (mul_zero σ) (by simp) (m.step x hx) (m.step x' hx')
  have xz : ip (m.F x) (m.F (x.add x')) = σ ^ 2 :=
    gram (j := 0) (j' := 2) (p := σ) (q := σ) (s := τ) rfl (sq σ).symm rfl (m.step x hx) (m.step _ hz)
  have x'z : ip (m.F x') (m.F (x.add x')) = τ ^ 2 :=
    gram (j := 1) (j' := 2) (p := τ) (q := τ) (s := σ) rfl (sq τ).symm (add_comm _ _) (m.step x' hx') (m.step _ hz)
  have zz : ip (m.F (x.add x')) (m.F (x.add x')) = σ ^ 2 + τ ^ 2 :=
    gram (j := 2) (j' := 2) (p := ν) (q := ν) (s := 0) hν ((sq ν).symm.trans hν) (by simpa using hν)
      (m.step _ hz) (m.step _ hz)
  have norm : nrm (m.F x ⊞₂ m.F x') ^ 2 = σ ^ 2 + τ ^ 2 := by
    rw [nrm_box_sq, ← coneInner_self, ← coneInner_self, xx, x'x', xx', mul_zero, add_zero]
  refine eq_box ?_ ?_
  · rw [← sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _), norm, ← coneInner_self, zz]
  · rw [norm, coneInner_comm, xz, coneInner_comm, x'z]

end Level0
end AbcFoundations.Tiling
