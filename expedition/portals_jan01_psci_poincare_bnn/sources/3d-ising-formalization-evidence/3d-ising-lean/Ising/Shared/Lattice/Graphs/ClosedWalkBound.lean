import Ising.Shared.Lattice.Graphs.WalkCodes
import Ising.Shared.Lattice.Graphs.CodeSums

/-!
# The total weight of closed walks without reversals
-/

namespace Ising3D

/-- The displacement of the transverse steps of a block list has no component along the axis
`k` when no block step is along `k`. -/
theorem sum_map_stepVec_blocks_apply_axis (k : Fin 3) (bl : List ((Fin 3 × Bool) × ℤ))
    (h : ∀ p ∈ bl, p.1.1 ≠ k) : (bl.map fun p ↦ stepVec p.1).sum k = 0 := by
  induction bl with
  | nil => rfl
  | cons p bl ih =>
    rw [List.map_cons, List.sum_cons, Pi.add_apply,
      ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)]
    have hp : k ≠ p.1.1 := (h p List.mem_cons_self).symm
    by_cases hs : p.1.2 <;> simp [stepVec, unitVec, hs, Pi.single_eq_of_ne hp]

/-- The total weight of any finite family of nonempty closed walks without reversals is at most
`walkBound σ β`. -/
theorem sum_closed_walk_weight_le (σ : Equiv.Perm (Fin 3)) (β : Fin 3 → ℝ) (hβ : ∀ d, 0 ≤ β d)
    (h0 : β (σ 0) < 1) (h21 : β (σ 2) ≤ β (σ 1)) (hρ : walkRho σ β < 1)
    (L : Finset (List (Fin 3 × Bool))) (hne : ∀ l ∈ L, l ≠ [])
    (hclosed : ∀ l ∈ L, (l.map stepVec).sum = 0)
    (hnb : ∀ l ∈ L, l.IsChain fun s s' ↦ ¬ (s.1 = s'.1 ∧ s.2 ≠ s'.2)) :
    ∑ l ∈ L, (l.map fun s ↦ β s.1).prod ≤ walkBound σ β := by
  have hcode : ∀ l ∈ L, ∃ c : ℤ × List ((Fin 3 × Bool) × ℤ),
      (∀ p ∈ c.2, p.1.1 ≠ σ 0) ∧ expandCode (σ 0) c.1 c.2 = l := by
    intro l hl
    obtain ⟨n₀, bl, h1, h2⟩ := exists_expandCode (σ 0) l (hnb l hl)
    exact ⟨(n₀, bl), h1, h2⟩
  choose! code hcode_tr hcode_eq using hcode
  have hinj : Set.InjOn code L := fun a ha b hb h ↦ by
    rw [← hcode_eq a ha, ← hcode_eq b hb, h]
  have hw : ∀ l ∈ L, (l.map fun s ↦ β s.1).prod = codeWeight σ β (code l) := by
    intro l hl
    conv_lhs => rw [← hcode_eq l hl]
    rw [prod_map_expandCode]
    rfl
  have hS : ∀ l ∈ L, (code l).1 + ((code l).2.map fun p ↦ p.2).sum = 0 := by
    intro l hl
    have h := congrFun (hclosed l hl) (σ 0)
    rw [← hcode_eq l hl, sum_map_stepVec_expandCode, Pi.add_apply,
      sum_map_stepVec_blocks_apply_axis _ _ (hcode_tr l hl)] at h
    simpa [unitVec] using h
  have hT : ∀ l ∈ L, ((code l).2.map fun p ↦ stepVec p.1).sum = 0 := by
    intro l hl
    have h := hclosed l hl
    rw [← hcode_eq l hl, sum_map_stepVec_expandCode, hS l hl, zero_smul, zero_add] at h
    exact h
  rw [Finset.sum_congr rfl hw, ← Finset.sum_image hinj]
  apply sum_codeWeight_le σ β hβ h0 h21 hρ
  · simp only [Finset.mem_image]
    rintro c ⟨l, hl, rfl⟩
    exact hcode_tr l hl
  · simp only [Finset.mem_image]
    rintro c ⟨l, hl, rfl⟩ hc
    have h := hS l hl
    rw [hc] at h
    simp only [List.map_nil, List.sum_nil, add_zero] at h
    apply hne l hl
    rw [← hcode_eq l hl, hc, h]
    rfl
  · simp only [Finset.mem_image]
    rintro c ⟨l, hl, rfl⟩
    exact hS l hl
  · simp only [Finset.mem_image]
    rintro c ⟨l, hl, rfl⟩
    exact hT l hl

end Ising3D
