module

public import AbcConjecture.Foundations.Spectral.Tensor.Tables

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def tensorDirectSum {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, Σ i, X i v) : ℚ :=
  ∑ i, if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}

def directSumTerm (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (z : ∀ v, Σ i, W i v) : ℚ :=
  if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

theorem directSum_eq_sum_directSumTerm (T : ∀ i, (∀ v, W i v) → ℚ) : tensorDirectSum T = ∑ i, directSumTerm T i := by
  funext z
  simp only [tensorDirectSum, directSumTerm, Finset.sum_apply]

theorem directSumTerm_mk (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    directSumTerm T i (fun v => ⟨i, x v⟩) = T i x :=
  dite_eq_left fun _ => rfl

theorem directSumTerm_fst {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : directSumTerm T i z ≠ 0) (v : V) :
    (z v).1 = i := by
  by_contra hv
  exact h (dite_eq_right fun hall => hv (hall v))

theorem directSumTerm_mem_range {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : directSumTerm T i z ≠ 0)
    (v : V) : z v ∈ Set.range (Sigma.mk (β := fun i => W i v) i) := by
  obtain rfl := directSumTerm_fst h v
  exact ⟨(z v).2, rfl⟩

theorem directSum_apply_mk [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    tensorDirectSum T (fun v => ⟨i, x v⟩) = T i x := by
  rw [directSum_eq_sum_directSumTerm, Finset.sum_apply, Fintype.sum_eq_single i, directSumTerm_mk]
  intro j hj
  by_contra hne
  exact hj (directSumTerm_fst hne (Classical.arbitrary V)).symm

theorem exists_eq_mk_of_directSum_ne_zero {T : ∀ i, (∀ v, W i v) → ℚ} {z : ∀ v, Σ i, W i v} (h : tensorDirectSum T z ≠ 0) :
    ∃ (i : ι) (x : ∀ v, W i v), z = fun v => ⟨i, x v⟩ := by
  rw [directSum_eq_sum_directSumTerm, Finset.sum_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  choose x hx using directSumTerm_mem_range hi
  exact ⟨i, x, funext fun v => (hx v).symm⟩

theorem tableImage_directSum [∀ i v, Fintype (W i v)] (A : ∀ v, X v → (Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    tensorImage A (tensorDirectSum T) = ∑ i, tensorImage (fun v x y => A v x ⟨i, y⟩) (T i) := by
  classical
  rw [directSum_eq_sum_directSumTerm, tableImage_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [tableImage_of_extend A (fun v => Sigma.mk (β := fun i => W i v) i) (fun _ => sigma_mk_injective)
    fun _ => directSumTerm_mem_range]
  simp only [directSumTerm_mk]

end AbcFoundations
