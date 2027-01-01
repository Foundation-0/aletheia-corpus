import Ising.Shared.Lattice.Currents.SourceSwitchBound

/-!
# Lebowitz's inequality in product form on a finite graph

For the Ising model on a finite graph with couplings `J ≥ 0`, a finite set `C` of vertices and
two further distinct vertices `x, y ∉ C`,

`⟨σ_C σ_x σ_y⟩ - ⟨σ_C⟩ ⟨σ_x σ_y⟩ ≤ Σ_{c ∈ C} ⟨σ_{(C - c) ∪ y}⟩ ⟨σ_c σ_x⟩`

(`graphGibbs_prod_spin_mul_pair_sub_le_prod`). For `C = {u, v}` this is Lebowitz's inequality
`⟨σ_u σ_v σ_x σ_y⟩ - ⟨σ_u σ_v⟩ ⟨σ_x σ_y⟩ ≤ ⟨σ_u σ_x⟩ ⟨σ_v σ_y⟩ + ⟨σ_u σ_y⟩ ⟨σ_v σ_x⟩`.

The proof is the random-current argument of `graphGibbs_prod_spin_mul_pair_sub_le`
(`SourceSwitchBound.lean`), with the second switching kept as an identity. Write `Z_A` for the
sum of the weights of the currents with sources `A`, so that `⟨σ_A⟩ = Z_A / Z_∅`, and
`D = C ∪ {x, y}`.

* The switching lemma gives `Z_D Z_∅ - Z_C Z_{xy} = W^{D,∅}[x ↮ y]`, the weight of the pairs of
  currents with sources `(D, ∅)` whose sum does not connect `x` to `y`.
* The cluster of `x` in the sum of the two currents contains an even number of sources; if it
  does not contain `y`, it contains some `c ∈ C`. Hence
  `W^{D,∅}[x ↮ y] ≤ Σ_{c ∈ C} W^{D,∅}[c ↔ x]`.
* A second switching gives `W^{D,∅}[c ↔ x] = Z_{D Δ {c,x}} Z_{cx}`, and
  `D Δ {c, x} = (C - c) ∪ y`.

The bound `Σ_{c ∈ C} ⟨σ_c σ_x⟩` of `SourceSwitchBound.lean` discards the factors
`⟨σ_{(C - c) ∪ y}⟩ ≤ 1`. Keeping them is what makes the right-hand side summable over the
positions of the pair `{x, y}` on a lattice; this is the input of the mean-field bound for the
susceptibility (`SuscMeanFieldDeriv.lean`, `SuscMeanField.lean`).
-/

namespace Ising3D

open Finset

variable {V : Type*} [DecidableEq V]

/-- **Lebowitz's inequality, product form.** On a finite graph with couplings `J ≥ 0`, for a
finite set `C` of vertices and two further distinct vertices `x, y`,
`⟨σ_C σ_x σ_y⟩ - ⟨σ_C⟩ ⟨σ_x σ_y⟩ ≤ Σ_{c ∈ C} ⟨σ_{(C - c) ∪ y}⟩ ⟨σ_c σ_x⟩`.
For `C = {u, v}` the right-hand side is `⟨σ_v σ_y⟩ ⟨σ_u σ_x⟩ + ⟨σ_u σ_y⟩ ⟨σ_v σ_x⟩`. -/
theorem graphGibbs_prod_spin_mul_pair_sub_le_prod (Vs : Finset V) (E : Finset (Sym2 V))
    (J : Sym2 V → ℝ) (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (C : Finset V) (hC : C ⊆ Vs) (x y : V) (hx : x ∈ Vs) (hy : y ∈ Vs) (hxy : x ≠ y)
    (hxC : x ∉ C) (hyC : y ∉ C) :
    graphGibbs Vs E J (fun S ↦ (∏ v ∈ C, spin S v) * (spin S x * spin S y)) -
        graphGibbs Vs E J (fun S ↦ ∏ v ∈ C, spin S v) *
          graphGibbs Vs E J (fun S ↦ spin S x * spin S y) ≤
      ∑ c ∈ C, graphGibbs Vs E J (fun S ↦ ∏ v ∈ (insert y C).erase c, spin S v) *
        graphGibbs Vs E J (fun S ↦ spin S c * spin S x) := by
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
  have hsubc : ∀ c ∈ C, (insert y C).erase c ⊆ Vs := fun c _ ↦
    (erase_subset _ _).trans (insert_subset hy hC)
  rw [hf, graphGibbs_prod_spin_eq Vs E J hE hJ _ hDV, graphGibbs_prod_spin_eq Vs E J hE hJ C hC,
    SwitchingAux.gibbs_two Vs E J hE hJ hxy hx hy, sum_congr rfl fun c hc ↦ by
      rw [graphGibbs_prod_spin_eq Vs E J hE hJ _ (hsubc c hc),
        SwitchingAux.gibbs_two Vs E J hE hJ (ne_of_mem_of_not_mem hc hxC) (hC hc) hx]]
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
  -- the second switching, kept as an equality: `W^{D,∅}[c ↔ x] = Z_{D Δ cx} Z_{cx}`
  have hterm : ∀ c ∈ C, doubleCurrentWeight E J ((insert x (insert y C) : Finset V) : Set V) ∅
      (fun G ↦ True ∧ G.Reachable c x) =
        currentSum E J (((insert y C).erase c : Finset V) : Set V) * currentSum E J {c, x} := by
    intro c hc
    have hcx : c ≠ x := ne_of_mem_of_not_mem hc hxC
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
  -- conclusion
  have hkey : currentSum E J ((insert x (insert y C) : Finset V) : Set V) / currentSum E J ∅ -
      currentSum E J (C : Set V) / currentSum E J ∅ *
        (currentSum E J {x, y} / currentSum E J ∅) =
      doubleCurrentWeight E J ((insert x (insert y C) : Finset V) : Set V) ∅
        (fun G ↦ ¬ G.Reachable x y) / (currentSum E J ∅ * currentSum E J ∅) := by
    field_simp
    linear_combination hsplit
  have hrhs : ∑ c ∈ C, currentSum E J (((insert y C).erase c : Finset V) : Set V) /
        currentSum E J ∅ * (currentSum E J {c, x} / currentSum E J ∅) =
      (∑ c ∈ C, currentSum E J (((insert y C).erase c : Finset V) : Set V) *
        currentSum E J {c, x}) / (currentSum E J ∅ * currentSum E J ∅) := by
    rw [sum_div]
    refine sum_congr rfl fun c _ ↦ ?_
    field_simp
  rw [hkey, hrhs]
  refine div_le_div_of_nonneg_right ?_ (mul_pos h0 h0).le
  exact hle.trans (le_of_eq (sum_congr rfl hterm))

end Ising3D
