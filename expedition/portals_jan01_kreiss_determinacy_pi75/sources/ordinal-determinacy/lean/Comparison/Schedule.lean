import Comparison.Nonempty
import Comparison.Answers

/-! A fair schedule in D for all requirements in a countable hull.
Enumerate pairs of a requirement and a natural number, retaining
repetitions. Use a single given default at irrelevant entries. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tape
namespace Tuples
variable {R S P n k j x y p q r l G O E N : Z} {w : Weak.Program D X}

def Fair (J F : Z) := IsFunc omegaZ J F ∧
  ∀ a ∈ J, ∀ n : ℕ, ∃ i : ℕ, n ≤ i ∧ pair (natZ i) a ∈ F

theorem avoid (u : UniqueValues f) (a : Z) (n : ℕ) :
    ∃ k : ℕ, ∀ j < n, pair (natZ j) (pair a (natZ k)) ∉ f := by
  have h (r : ℕ) : ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧
      ∀ j < r, pair (natZ j) (pair a (natZ k)) ∉ f := by
    induction r with
    | zero => exact fun m => ⟨m,le_rfl,fun _ t => (Nat.not_lt_zero _ t).elim⟩
    | succ r ih =>
      intro m
      by_cases e : ∃ i : ℕ, pair (natZ r) (pair a (natZ i)) ∈ f
      · obtain ⟨i,hi⟩ := e
        obtain ⟨k,le,p⟩ := ih (max m (i+1))
        refine ⟨k,by omega,?_⟩
        intro j lt t
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with l|rfl
        · exact p _ l t
        · have := natZ_inj.mp (pair_inj.mp (u t hi)).2
          omega
      · obtain ⟨k,le,p⟩ := ih m
        refine ⟨k,le,?_⟩
        intro j lt t
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with l|rfl
        · exact p _ l t
        · exact e ⟨_,t⟩
  obtain ⟨k,_,e⟩ := h n 0
  exact ⟨_,e⟩

theorem schedule (m : ModelsZF D) (hh : H ∈ CountableIn D Y) (o : omegaZ ⊆ H)
    (hj : J ∈ D) (sub : J ⊆ H) (ha : a ∈ J) : ∃ F ∈ D, Fair J F := by
  have h := square_small m hh (Y := prod H H) (fun _ h => h)
  have z := sub ha
  obtain ⟨g,hg,fn,onto⟩ := (mem_sep.mp h).2.resolve_left
    (fun k => k ⟨_,pair_mem_prod.mpr ⟨z,z⟩,rfl⟩)
  let P := fun (W : Z) (v : Fin 2 → Z) i x =>
    ∃ n ∈ v 0, ∃ b ∈ W, b = pair x n ∧ pair i b ∈ v 1
  have code : Definable P := by intro β r i x; unfold P; firstOrder
  let v := ![omegaZ,g]
  have hv : InModel D v := by intro i; fin_cases i; exact m.omega_mem; exact hg
  let f := filterPairs (prod omegaZ J) (P D v)
  have hf : f ∈ D := internal_pairs m (m.product m.omega_mem hj) (@code) hv
  have un : UniqueValues f := by
    intro i x y a b
    obtain ⟨_,_,_,_,_,rfl,t⟩ := pair_filterPairs.mp a
    obtain ⟨_,_,_,_,_,rfl,u⟩ := pair_filterPairs.mp b
    exact (pair_inj.mp ((isFunc_iff.mp fn).2.1 t u)).1
  refine ⟨_,pad_mem m m.omega_mem hj hf ha,pad_func un ha,?_⟩
  intro x hx n
  obtain ⟨k,miss⟩ := avoid (isFunc_iff.mp fn).2.1 x n
  obtain ⟨i,hi,e⟩ := onto _ (pair_mem_prod.mpr ⟨sub hx,o (natZ_in_omega k)⟩)
  obtain ⟨j,rfl⟩ := omegaZ_cases hi
  exact ⟨j,le_of_not_gt (fun l => miss j l e),
    pad_keeps hi hx (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,hx⟩,_,natZ_in_omega k,
      _,m.ordered (m.trans _ hj hx) (natZ_mem m k),rfl,e⟩)⟩

end Tuples

end
end UniversalDet.TA
