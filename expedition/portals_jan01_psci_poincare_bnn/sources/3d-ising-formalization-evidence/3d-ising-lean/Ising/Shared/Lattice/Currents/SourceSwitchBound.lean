import Ising.Shared.Consequences.Correlations.Switching
import Ising.Shared.Lattice.Graphs.GraphGriffiths

/-!
# A Lebowitz-type bound from two applications of the switching lemma
-/

namespace Ising3D

open Finset

variable {V : Type*} [DecidableEq V]

/-- Finite subadditivity of the double-current weight: if, on every pair of currents with the
prescribed sources `(A, B)`, the event `P` implies one of the events `Q i` with `i ∈ s`, then
`W^{A,B}[P] ≤ Σ_{i ∈ s} W^{A,B}[Q i]`. -/
theorem doubleCurrentWeight_le_sum {ι : Type*} (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A B : Set V) (P : SimpleGraph V → Prop) (s : Finset ι)
    (Q : ι → SimpleGraph V → Prop)
    (h : ∀ n₁ n₂ : E → ℕ, currentSources E n₁ = A → currentSources E n₂ = B →
      P (currentGraph E (n₁ + n₂)) → ∃ i ∈ s, Q i (currentGraph E (n₁ + n₂))) :
    doubleCurrentWeight E J A B P ≤ ∑ i ∈ s, doubleCurrentWeight E J A B (Q i) := by
  have hnn : ∀ q : (E → ℕ) × (E → ℕ), 0 ≤ currentWeight E J q.1 * currentWeight E J q.2 :=
    fun q ↦ mul_nonneg (currentWeight_nonneg E J hJ q.1) (currentWeight_nonneg E J hJ q.2)
  unfold doubleCurrentWeight
  rw [← Summable.tsum_finsetSum fun i _ ↦ summable_doubleCurrent E J hJ _]
  refine Summable.tsum_le_tsum (fun p ↦ ?_) (summable_doubleCurrent E J hJ _)
    (summable_sum fun i _ ↦ summable_doubleCurrent E J hJ _)
  by_cases hp : p ∈ {p : (E → ℕ) × (E → ℕ) | currentSources E p.1 = A ∧
      currentSources E p.2 = B ∧ P (currentGraph E (p.1 + p.2))}
  · obtain ⟨i, hi, hQ⟩ := h p.1 p.2 hp.1 hp.2.1 hp.2.2
    rw [Set.indicator_of_mem hp]
    refine le_trans (le_of_eq ?_)
      (single_le_sum (fun j _ ↦ Set.indicator_nonneg (fun q _ ↦ hnn q) p) hi)
    rw [Set.indicator_of_mem (show p ∈ {p : (E → ℕ) × (E → ℕ) | currentSources E p.1 = A ∧
      currentSources E p.2 = B ∧ Q i (currentGraph E (p.1 + p.2))} from ⟨hp.1, hp.2.1, hQ⟩)]
  · rw [Set.indicator_of_notMem hp]
    exact sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun q _ ↦ hnn q) p

/-- On a finite graph with couplings `J ≥ 0`: for a finite set `C` of vertices and two further
distinct vertices `x, y`,
`⟨σ_C σ_x σ_y⟩ - ⟨σ_C⟩ ⟨σ_x σ_y⟩ ≤ Σ_{c ∈ C} ⟨σ_c σ_x⟩`. -/
theorem graphGibbs_prod_spin_mul_pair_sub_le (Vs : Finset V) (E : Finset (Sym2 V))
    (J : Sym2 V → ℝ) (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (C : Finset V) (hC : C ⊆ Vs) (x y : V) (hx : x ∈ Vs) (hy : y ∈ Vs) (hxy : x ≠ y)
    (hxC : x ∉ C) (hyC : y ∉ C) :
    graphGibbs Vs E J (fun S ↦ (∏ v ∈ C, spin S v) * (spin S x * spin S y)) -
        graphGibbs Vs E J (fun S ↦ ∏ v ∈ C, spin S v) *
          graphGibbs Vs E J (fun S ↦ spin S x * spin S y) ≤
      ∑ c ∈ C, graphGibbs Vs E J (fun S ↦ spin S c * spin S x) := by
  have hE' : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ (hE e he).1
  have h0 := currentSum_empty_pos E J hJ
  have hxD : x ∉ insert y C := by simp [hxy, hxC]
  have hDV : insert x (insert y C) ⊆ Vs := by
    simp [insert_subset_iff, hx, hy, hC]
  have hf : (fun S ↦ (∏ v ∈ C, spin S v) * (spin S x * spin S y)) =
      fun S ↦ ∏ v ∈ insert x (insert y C), spin S v := by
    funext S
    rw [prod_insert hxD, prod_insert hyC]
    ring
  rw [hf, graphGibbs_prod_spin_eq Vs E J hE hJ _ hDV, graphGibbs_prod_spin_eq Vs E J hE hJ C hC,
    SwitchingAux.gibbs_two Vs E J hE hJ hxy hx hy, sum_congr rfl fun c hc ↦
      SwitchingAux.gibbs_two Vs E J hE hJ (ne_of_mem_of_not_mem hc hxC) (hC hc) hx]
  -- the first switching: `Z_D Z_∅ - Z_C Z_{xy} = W^{D,∅}[x ↮ y]`
  have hsymm : symmDiff (C : Set V) {x, y} = ((insert x (insert y C) : Finset V) : Set V) := by
    ext v
    simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff, coe_insert,
      mem_coe]
    constructor
    · rintro (⟨hv, -⟩ | ⟨hv, hvC⟩)
      · exact Or.inr (Or.inr hv)
      · rcases hv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | hv)
      · exact Or.inr ⟨Or.inl rfl, hxC⟩
      · exact Or.inr ⟨Or.inr rfl, hyC⟩
      · exact Or.inl ⟨hv, by rintro (rfl | rfl) <;> contradiction⟩
  have hsw := doubleCurrentWeight_switch E J hE' hJ (C : Set V) x y hxy fun _ ↦ True
  rw [doubleCurrentWeight_true E J hJ, hsymm] at hsw
  have hsplit := SwitchingAux.weight_add E J hJ (insert x (insert y C) : Finset V) ∅
    (fun _ ↦ True)
    (fun G ↦ True ∧ G.Reachable x y) (fun G ↦ ¬ G.Reachable x y)
    (fun _ _ _ _ ↦ ⟨by tauto, by tauto⟩)
  rw [doubleCurrentWeight_true E J hJ, ← hsw] at hsplit
  -- parity: if `x ↮ y`, then `x` is joined to some `c ∈ C`
  have hle := doubleCurrentWeight_le_sum E J hJ (insert x (insert y C) : Finset V) ∅
    (fun G ↦ ¬ G.Reachable x y) C
    (fun c G ↦ True ∧ G.Reachable c x) fun n₁ n₂ h₁ h₂ hR ↦ by
      have hS : currentSources E (n₁ + n₂) = ((insert x (insert y C) : Finset V) : Set V) := by
        rw [currentSources_add, h₁, h₂]
        exact symmDiff_bot _
      have hev := even_card_sources_reachable E hE' (n₁ + n₂) _ hS x
      by_contra hne
      classical
      have hfil : {v ∈ insert x (insert y C) | (currentGraph E (n₁ + n₂)).Reachable x v} =
          {x} := by
        ext v
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | hv, hr⟩
          · rfl
          · exact absurd hr hR
          · exact absurd ⟨v, hv, trivial, hr.symm⟩ hne
        · rintro rfl
          exact ⟨Or.inl rfl, SimpleGraph.Reachable.refl _⟩
      rw [hfil, card_singleton] at hev
      exact Nat.not_even_one hev
  -- the second switching: `W^{D,∅}[c ↔ x] = Z_{D Δ cx} Z_{cx} ≤ Z_∅ Z_{cx}`
  have hterm : ∀ c ∈ C, doubleCurrentWeight E J ((insert x (insert y C) : Finset V) : Set V) ∅
      (fun G ↦ True ∧ G.Reachable c x) ≤ currentSum E J ∅ * currentSum E J {c, x} := by
    intro c hc
    have hcx : c ≠ x := ne_of_mem_of_not_mem hc hxC
    have hcy : c ≠ y := ne_of_mem_of_not_mem hc hyC
    have hA : symmDiff (((insert y C).erase c : Finset V) : Set V) {c, x} =
        ((insert x (insert y C) : Finset V) : Set V) := by
      ext v
      simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff, coe_insert,
        coe_erase, Set.mem_sdiff, mem_coe]
      by_cases hvc : v = c
      · subst hvc
        simp [hcx, hc]
      · by_cases hvx : v = x
        · subst hvx
          simp [hxy, hxC]
        · simp [hvc, hvx]
    rw [← hA, ← doubleCurrentWeight_switch E J hE' hJ _ c x hcx, doubleCurrentWeight_true E J hJ]
    refine mul_le_mul_of_nonneg_right ?_ (currentSum_nonneg E J hJ _)
    have hsub : (insert y C).erase c ⊆ Vs := (erase_subset _ _).trans (insert_subset hy hC)
    have hb := abs_graphGibbs_prod_spin_le_one Vs E J ((insert y C).erase c)
    rw [graphGibbs_prod_spin_eq Vs E J hE hJ _ hsub, abs_div,
      abs_of_nonneg (currentSum_nonneg E J hJ _), abs_of_pos h0, div_le_one h0] at hb
    exact hb
  -- conclusion
  have hkey : currentSum E J ((insert x (insert y C) : Finset V) : Set V) / currentSum E J ∅ -
      currentSum E J (C : Set V) / currentSum E J ∅ *
        (currentSum E J {x, y} / currentSum E J ∅) =
      doubleCurrentWeight E J ((insert x (insert y C) : Finset V) : Set V) ∅
        (fun G ↦ ¬ G.Reachable x y) / (currentSum E J ∅ * currentSum E J ∅) := by
    field_simp
    linear_combination hsplit
  rw [hkey, ← sum_div, div_le_div_iff₀ (mul_pos h0 h0) h0]
  calc _ ≤ (∑ c ∈ C, currentSum E J ∅ * currentSum E J {c, x}) * currentSum E J ∅ :=
        mul_le_mul_of_nonneg_right (hle.trans (sum_le_sum hterm)) h0.le
    _ = _ := by
      rw [← mul_sum]
      ring

end Ising3D
