module

public import AbcConjecture.Foundations.Tiling.TileLimitDefs
import AbcConjecture.Foundations.Places.JoinDegree.Basic
import AbcConjecture.Foundations.Tiling.TowerLimit.CenteredFiltration
import AbcConjecture.Foundations.Tiling.TowerLimit.UltrafilterLimit

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling

theorem ZeroModel.joinDeg_add {F : Flat} (Z : ZeroModel F) (I : Finset Bit) (E : Finset ℝ) :
    LawAdd I E (joinDeg Z.F) := fun s s' hs hs' => AbcFoundations.joinDeg_add Z.mass _ Z.F s s' hs hs'

theorem ZeroModel.joinDeg_diag {F : Flat} (Z : ZeroModel F) (I : Finset Bit) (E : Finset ℝ) :
    LawDiag I E (joinDeg Z.F) := fun x β hx => by
  refine (joinDeg_eq Z.F _).trans ((joinDegree_one_eq_sum Z.mass (fun j => Z.F (x j)) β).trans (sum_congr rfl fun j _ => ?_))
  rw [TowerLimitPassage.mean_eq_zero Z.normal (hx j).1 (hx j).2.1, zero_add]

theorem towers_of_local (J : SysFun Bit)
    (h : ∀ (I : Finset Bit) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∃ Δ : ℕ → SysFun Bit,
      (∀ ℓ ∈ P, Shared I E (Δ ℓ) J ℓ ∧ LawAdd I E (Δ ℓ) ∧ LawDiag I E (Δ ℓ)) ∧ LawStar I E J P Δ) :
    ∃ Δ, Towers LeveledPartitionParty.Chain J Δ := by
  let U : Ultrafilter (Finset Bit × Finset ℝ × Finset ℕ) := Ultrafilter.of atTop
  have late : ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a := fun a₀ =>
    (eventually_ge_atTop a₀).filter_mono (Ultrafilter.of_le _)
  have ex : TowerLimitPassage.Exhausts U (fun a => a.1) fun a => a.2.1.filter (0 < ·) :=
    { names := fun I₀ => (late (I₀, ∅, ∅)).mono fun _ le => le.1
      levels := fun E₀ pos => (late (∅, E₀, ∅)).mono fun _ le e he => mem_filter.2 ⟨le.2.1 he, pos e he⟩
      pos := fun _ _ he => (mem_filter.1 he).2 }
  choose Δ stage star using fun a : Finset Bit × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, TowerLimitPassage.towers_limFun ex (fun ℓ hℓ => (late (∅, ∅, {ℓ})).mono fun _ le =>
    mem_filter.2 ⟨le.2.2 (mem_singleton_self ℓ), hℓ⟩) stage star⟩

end AbcFoundations.Tiling
