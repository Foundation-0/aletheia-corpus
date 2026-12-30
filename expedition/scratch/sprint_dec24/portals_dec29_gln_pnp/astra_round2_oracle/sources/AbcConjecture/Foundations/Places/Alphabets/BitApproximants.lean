module

public import AbcConjecture.Foundations.Places.ModelNorms
public import AbcConjecture.Foundations.Places.BinaryApproximation.Bits
import AbcConjecture.Foundations.Places.BinaryApproximation.Pullback

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

namespace LeveledPartitionParty
variable {I I' : Finset Name} {x x' : LeveledPartitionParty Name} (k : ℕ)
set_option linter.unusedVariables false in
theorem pull_isOn (hx : x.Chain) (h : x.IsOn I) : (x.pull k).Chain ∧ (x.pull k).IsOn (Name.bits k I) :=
  BinaryApprox.pull_isOn k h
theorem disjoint_bits (h : Disjoint I I') (k' : ℕ) : Disjoint (Name.bits k I) (Name.bits k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := BinaryApprox.mem_bits.1 hb
  obtain ⟨n', hn', j', -, e⟩ := BinaryApprox.mem_bits.1 hb'
  exact Finset.disjoint_left.1 h hn ((BinaryApprox.bit_inj e).1 ▸ hn')
theorem pull_add (x x' : LeveledPartitionParty Name) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp [pull, add, ht]
  · simp only [pull, add, ht.not_ge, ite_false]
    rfl
set_option linter.unusedVariables false in
theorem pull_oneChain (hx : x.Chain) (hx' : x'.Chain) (h : OneChain I x x') :
    OneChain (Name.bits k I) (x.pull k) (x'.pull k) := by
  obtain ⟨c, on⟩ := BinaryApprox.pull_isOn k h.1
  obtain ⟨c', on'⟩ := BinaryApprox.pull_isOn k h.2.1
  refine ⟨on, on', fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [BinaryApprox.read_nonpos c hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [BinaryApprox.read_nonpos c' ht]; exact Or.inr le_sup_right
  have := h.2.2 s t
  rw [BinaryApprox.read_pos h.1 hs, BinaryApprox.read_pos h.2.1 ht] at this
  rw [BinaryApprox.read_pos on hs, BinaryApprox.read_pos on' ht, pull, pull, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge]
  exact this.imp (fun le => BinaryApprox.comap_mono _ le) fun le => BinaryApprox.comap_mono _ le
theorem tendsto_entropyInner_pull (hx : x.Chain) (hx' : x'.Chain) (h : OneChain I x x') :
    Tendsto (fun k => entropyInner (Name.bits k I) (x.pull k) (x'.pull k)) atTop (𝓝 (entropyInner I x x')) :=
  BinaryApprox.tendsto_entropyInner_pull hx hx' h.1 h.2.1
end LeveledPartitionParty

theorem ModelOn.cauchySeq_pull (m : ModelOn Bit) {x : LeveledPartitionParty Name} (hx : x.Chain) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, h⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, close⟩ := BinaryApprox.exists_dist_le m h (half_pos hε)
  have lim : Tendsto (fun k : ℕ => (∑ n ∈ I, Alphabet.size n : ℝ) / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (lim.eventually_lt_const hδ).exists
  refine ⟨k, fun k' le => ?_⟩
  have sub := BinaryApprox.bits_mono le (subset_refl I)
  rw [dist_comm]
  exact (close (Name.bits k' I) _ _ (BinaryApprox.fine_le_comap_approx sub) (BinaryApprox.fine_le_comap_approx subset_rfl)
    ((BinaryApprox.probOn_not_fine_le le sub).trans hk.le)).trans_lt (half_lt_self hε)
theorem ModelOn.exists_move_pull (m : ModelOn Bit) {I : Finset Name} {g : Equiv.Perm (Omega Name)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (Omega Bit), (∀ k, IsRenaming (h k)) ∧
      ∀ x : LeveledPartitionParty Name, x.Chain → x.IsOn I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, ren, lim⟩ := BinaryApprox.exists_renaming_approx hg
  refine ⟨h, fun k => ⟨_, ren k⟩, fun x _ on => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, close⟩ := BinaryApprox.exists_dist_le m on (half_pos hε)
  filter_upwards [lim.eventually_lt_const hδ] with k hk
  have le := BinaryApprox.fine_le_comap_approx (k := k) (I := I) subset_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, BinaryApprox.pull_eq k x, BinaryApprox.move_pullBy]
  exact (close (Name.bits k I) (g.symm ∘ Name.approx k) _ (fun _ _ e => hg.inv.2 _ _ (le e))
    (fun a b e => @le ((h k)⁻¹ a) ((h k)⁻¹ b) ((ren k).inv.2 a b e)) hk.le).trans_lt (half_lt_self hε)

end AbcFoundations
