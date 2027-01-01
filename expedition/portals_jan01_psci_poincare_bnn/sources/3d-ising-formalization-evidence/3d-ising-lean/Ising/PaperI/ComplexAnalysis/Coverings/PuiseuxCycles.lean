import Ising.PaperI.ComplexAnalysis.Coverings.PuiseuxLift

/-!
# Stage C1b helpers: the cycles of a permutation

The roots over the punctured disc are permuted by the monodromy permutation `σ` of
`combRS_halfplane_roots`. This file lists the cycles of `σ` by representatives `r i` (the least
element of each cycle) and proves the multiset identity
`Σ_i Σ_{k < e_i} {f (σᵏ (r i))} = Σ_j {f j}`, `e_i` the minimal period of `r i`.
-/

open Filter Topology Metric
open scoped ContDiff

namespace Ising3D

noncomputable section

/-- Every point of `Fin n` has a positive minimal period under a permutation. -/
theorem combRS_puiseux_minimalPeriod_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    0 < Function.minimalPeriod σ x := by
  have h : Function.IsPeriodicPt σ (orderOf σ) x := by
    change (⇑(σ ^ orderOf σ)) x = x
    rw [pow_orderOf_eq_one]
    rfl
  exact h.minimalPeriod_pos (orderOf_pos σ)

/-- **Cycle decomposition as a multiset identity.** For a permutation `σ` of `Fin n` there are
representatives `r i`, `i < m`, of its cycles such that every `j` is `σᵏ (r i)` for exactly one
pair `(i, k)` with `k` below the minimal period of `r i`; in multiset form,
`Σ_i {f (σᵏ (r i)) : k < e_i} = {f j : j}` for every `f`. -/
theorem combRS_puiseux_cycles {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ (m : ℕ) (r : Fin m → Fin n), ∀ f : Fin n → ℂ,
      ∑ i, (Multiset.range (Function.minimalPeriod σ (r i))).map (fun k ↦ f ((σ ^ k) (r i))) =
        Multiset.map f Finset.univ.val := by
  classical
  set R : Finset (Fin n) := Finset.univ.filter (fun j ↦ ∀ y, σ.SameCycle j y → j ≤ y) with hR
  refine ⟨R.card, fun i ↦ (R.equivFin.symm i : Fin n), fun f ↦ ?_⟩
  set p : Fin n → ℕ := fun j ↦ Function.minimalPeriod σ j
  have hsing : ∀ {β : Type} (s : Finset β) (h : β → ℂ),
      s.val.map h = ∑ k ∈ s, ({h k} : Multiset ℂ) := by
    intro β s h
    have := Multiset.sum_map_singleton (s.val.map h)
    rw [Multiset.map_map] at this
    exact this.symm
  have h1 : ∑ i : Fin R.card, (Multiset.range (p (R.equivFin.symm i))).map
      (fun k ↦ f ((σ ^ k) (R.equivFin.symm i))) =
      ∑ j ∈ R, (Multiset.range (p j)).map (fun k ↦ f ((σ ^ k) j)) := by
    rw [← Finset.sum_coe_sort R]
    exact Equiv.sum_comp R.equivFin.symm
      (fun j : R ↦ (Multiset.range (p j)).map (fun k ↦ f ((σ ^ k) j)))
  change ∑ i : Fin R.card, (Multiset.range (p (R.equivFin.symm i))).map
      (fun k ↦ f ((σ ^ k) (R.equivFin.symm i))) = _
  rw [h1]
  have h2 : ∀ j, (Multiset.range (p j)).map (fun k ↦ f ((σ ^ k) j)) =
      ∑ k ∈ Finset.range (p j), ({f ((σ ^ k) j)} : Multiset ℂ) := fun j ↦
    hsing (Finset.range (p j)) _
  simp_rw [h2]
  rw [Finset.sum_sigma', ← Finset.sum_map_val, hsing Finset.univ f]
  refine Finset.sum_bij (fun x _ ↦ (σ ^ x.2) x.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨j, k⟩ hjk ⟨j', k'⟩ hjk' heq
    simp only [Finset.mem_sigma, Finset.mem_range, hR, Finset.mem_filter, Finset.mem_univ,
      true_and] at hjk hjk'
    simp only at heq
    have hsc : σ.SameCycle j j' := by
      have h1 : σ.SameCycle j ((σ ^ k) j) :=
        Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _)
      have h2 : σ.SameCycle j' ((σ ^ k') j') :=
        Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _)
      rw [heq] at h1
      exact h1.trans h2.symm
    have hjj : j = j' := le_antisymm (hjk.1 j' hsc) (hjk'.1 j hsc.symm)
    subst hjj
    have hkk : k = k' := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hjk.2 hjk'.2).mp heq
    subst hkk
    rfl
  · intro y _
    set C : Finset (Fin n) := Finset.univ.filter (fun x ↦ σ.SameCycle y x) with hC
    have hyC : y ∈ C := by
      simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Equiv.Perm.SameCycle.refl _ _
    set j := C.min' ⟨y, hyC⟩
    have hjC : j ∈ C := C.min'_mem _
    have hyj : σ.SameCycle y j := by
      simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at hjC
      exact hjC
    have hjR : j ∈ R := by
      simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and]
      intro y' hy'
      refine C.min'_le y' ?_
      simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hyj.trans hy'
    obtain ⟨i, hi⟩ := hyj.symm.exists_nat_pow_eq
    refine ⟨⟨j, i % p j⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨hjR, Nat.mod_lt _ (combRS_puiseux_minimalPeriod_pos σ j)⟩
    · change (σ ^ (i % p j)) j = y
      rw [← hi, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
      exact Function.iterate_mod_minimalPeriod_eq
  · intro x _
    rfl

end

end Ising3D
