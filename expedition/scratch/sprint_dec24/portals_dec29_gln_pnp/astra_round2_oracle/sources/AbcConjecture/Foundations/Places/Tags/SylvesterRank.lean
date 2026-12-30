module

public import AbcConjecture.Foundations.Places.Tags.Defs
import AbcConjecture.Foundations.Places.Tags.SylvesterRank.Level

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

namespace TagSys
variable {T : Type} [Preorder T] (τ : TagSys T)

theorem r_nonneg (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l :=
  TagRank.r_nonneg τ φ v l

theorem exists_lenReal : Nonempty τ.LenReal := by
  classical
  choose M U mono level using fun p : Finset T × ℕ => TagRank.exists_level_rel τ p.1 p.2
  let 𝒰 : Ultrafilter (Finset T × ℕ) := Ultrafilter.of atTop
  have final : ∀ p, ∀ᶠ q in (𝒰 : Filter (Finset T × ℕ)), p ≤ q := fun p =>
    Ultrafilter.of_le atTop (eventually_ge_atTop p)
  obtain ⟨N, ψ, -, lim⟩ := FiniteLengthSystem.exists_ultra_pre' 𝒰 (fun p => (M p).toPreLen)
    ⟨fun n => {p | n ≤ p.2}, fun n => (final (∅, n)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun p hp => Nat.not_succ_le_self _ (Set.mem_iInter.1 hp (p.2 + 1))⟩
  refine ⟨⟨N, fun l => ψ.app Unit (PP.piSub fun p => U p l),
    fun l l' h => ψ.mono (PP.piSub_le.2 fun p => mono p h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← TagRank.app_span, ← ψ.app_pow, TagRank.span_piSub, TagRank.pow_piSub]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [final (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), ⌈φ⌉₊)] with p hp
  refine (level p φ ((Nat.le_ceil φ).trans (Nat.cast_le.2 hp.2)) v l (hp.1 ?_) fun i => hp.1 ?_).symm <;> simp
end TagSys

end AbcFoundations
