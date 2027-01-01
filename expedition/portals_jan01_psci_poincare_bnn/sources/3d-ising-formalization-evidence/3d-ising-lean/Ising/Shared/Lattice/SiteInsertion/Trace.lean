import Ising.Shared.Lattice.SiteInsertion.Definitions

/-!
# Site insertion, stage S1: the one-site trace

Adding to a finite region `Γ` a site `y ∉ Γ` none of whose successors `y + e_d` lies in `Γ`
adds exactly the bonds `{y - e_d, y}`, `d ∈ N`, where `N` is the set of directions whose
predecessor neighbour is present. Summing over the new spin `s = ±1`,

`Σ_s exp(K s Σ_{d ∈ N} σ_d) = 2 cosh^{|N|} K (1 + tanh² K Σ_{d < d' ∈ N} σ_d σ_{d'})`,

because `exp(K s σ) = cosh K (1 + s σ tanh K)`, the sum over `s` keeps the even subsets of `N`
and `|N| ≤ 3`. Averaging in `Γ` gives `Z_{Γ ∪ {y}} = Z_Γ · q(Γ, y)` (`siteIns_insert_ratio`).
-/

open Filter Topology

namespace Ising3D

/-- **Parity expansion for at most three factors.** For a set `N` of directions,
`∏_{d ∈ N} (1 + f_d) + ∏_{d ∈ N} (1 - f_d) = 2 (1 + Σ_{d < d' ∈ N} f_d f_{d'})`: the odd
subsets cancel and an even subset of a set with at most three elements has `0` or `2`
elements. -/
theorem siteIns_prod_one_add_add_prod_one_sub (N : Finset (Fin 3)) (f : Fin 3 → ℝ) :
    ∏ d ∈ N, (1 + f d) + ∏ d ∈ N, (1 - f d) =
      2 * (1 + ∑ p ∈ N.powersetCard 2, ∏ d ∈ p, f d) := by
  have h1 : ∏ d ∈ N, (1 - f d) = ∑ t ∈ N.powerset, (-1) ^ t.card * ∏ d ∈ t, f d := by
    simp only [sub_eq_add_neg]
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.prod_neg _
  have hc : N.card ≤ 3 := (Finset.card_le_univ N).trans (by simp)
  have h2 : ∀ j ∈ Finset.range (N.card + 1),
      ∑ t ∈ N.powersetCard j, (∏ d ∈ t, f d + (-1) ^ t.card * ∏ d ∈ t, f d) =
        (1 + (-1) ^ j) * ∑ t ∈ N.powersetCard j, ∏ d ∈ t, f d := by
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [(Finset.mem_powersetCard.1 ht).2]
    ring
  have h3 : ∑ j ∈ Finset.range (N.card + 1),
        (1 + (-1 : ℝ) ^ j) * ∑ t ∈ N.powersetCard j, ∏ d ∈ t, f d =
      ∑ j ∈ Finset.range 4, (1 + (-1 : ℝ) ^ j) * ∑ t ∈ N.powersetCard j, ∏ d ∈ t, f d := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj ↦ ?_
    have hlt : N.card < j := by
      simp only [Finset.mem_range, not_lt] at hj
      omega
    rw [Finset.powersetCard_eq_empty.2 hlt, Finset.sum_empty, mul_zero]
  rw [Finset.prod_one_add, h1, ← Finset.sum_add_distrib, Finset.sum_powerset,
    Finset.sum_congr rfl h2, h3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.powersetCard_zero,
    Finset.sum_singleton, Finset.prod_empty]
  ring

/-- **The one-site trace, spinwise.** For signs `σ_d = ±1`, `d ∈ N`,
`exp(K Σ σ_d) + exp(-K Σ σ_d) = 2 cosh^{|N|} K (1 + tanh² K Σ_{d < d' ∈ N} σ_d σ_{d'})`. -/
theorem siteIns_trace_identity (K : ℝ) (N : Finset (Fin 3)) (σ : Fin 3 → ℝ)
    (hσ : ∀ d ∈ N, σ d = 1 ∨ σ d = -1) :
    Real.exp (K * ∑ d ∈ N, σ d) + Real.exp (-(K * ∑ d ∈ N, σ d)) =
      2 * Real.cosh K ^ N.card *
        (1 + Real.tanh K ^ 2 * ∑ p ∈ N.powersetCard 2, ∏ d ∈ p, σ d) := by
  have hc : Real.cosh K ≠ 0 := (Real.cosh_pos K).ne'
  have e1 : ∀ d ∈ N, Real.exp (K * σ d) = Real.cosh K * (1 + Real.tanh K * σ d) := by
    intro d hd
    rw [exp_mul_sign_eq_cosh_add K (σ d) (hσ d hd), Real.tanh_eq_sinh_div_cosh]
    field_simp
  have e2 : ∀ d ∈ N, Real.exp (-(K * σ d)) = Real.cosh K * (1 - Real.tanh K * σ d) := by
    intro d hd
    have hneg : -(K * σ d) = K * (-σ d) := by ring
    have hσ' : -σ d = 1 ∨ -σ d = -1 := by
      rcases hσ d hd with h | h <;> simp [h]
    rw [hneg, exp_mul_sign_eq_cosh_add K (-σ d) hσ', Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring
  have e3 : ∀ p ∈ N.powersetCard 2,
      ∏ d ∈ p, Real.tanh K * σ d = Real.tanh K ^ 2 * ∏ d ∈ p, σ d := by
    intro p hp
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hp).2]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, Real.exp_sum,
    Finset.prod_congr rfl e1, Finset.prod_congr rfl e2, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, ← mul_add,
    siteIns_prod_one_add_add_prod_one_sub, Finset.sum_congr rfl e3, ← Finset.mul_sum]
  ring

/-- The map `d ↦ y - e_d` is injective. -/
theorem siteIns_sub_unitVec_injective (y : Site) :
    Function.Injective fun d : Fin 3 ↦ y - unitVec d := by
  intro a b h
  refine siteIns_mark_injective ?_
  simp only [siteIns_mark]
  exact neg_inj.2 (sub_right_injective h)

/-- **The bonds created by a site.** If no successor `y + e_d` lies in `Γ`, the bonds of
`Γ ∪ {y}` are those of `Γ` together with `(y - e_d, d)` for the directions `d` whose
predecessor neighbour lies in `Γ`. -/
theorem siteIns_bonds_insert (Γ : Finset Site) (y : Site)
    (hsucc : ∀ d : Fin 3, y + unitVec d ∉ Γ) :
    bonds (insert y Γ) =
      bonds Γ ∪ (siteIns_nbrs Γ y).image fun d ↦ (y - unitVec d, d) := by
  ext ⟨x, d⟩
  simp only [mem_bonds_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    siteIns_nbrs, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨hx | hx, hxd | hxd⟩
    · exfalso
      rw [hx] at hxd
      have h := congrFun hxd d
      simp [unitVec] at h
    · exfalso
      rw [hx] at hxd
      exact hsucc d hxd
    · refine Or.inr ⟨d, ?_, ?_, rfl⟩
      · rw [← hxd, add_sub_cancel_right]
        exact hx
      · rw [← hxd, add_sub_cancel_right]
    · exact Or.inl ⟨hx, hxd⟩
  · rintro (⟨hx, hxd⟩ | ⟨d', hd', hx, rfl⟩)
    · exact ⟨Or.inr hx, Or.inr hxd⟩
    · subst hx
      exact ⟨Or.inr hd', Or.inl (sub_add_cancel y _)⟩

/-- The new bonds are not bonds of `Γ`. -/
theorem siteIns_bonds_insert_disjoint (Γ : Finset Site) (y : Site) (hy : y ∉ Γ) :
    Disjoint (bonds Γ) ((siteIns_nbrs Γ y).image fun d ↦ (y - unitVec d, d)) := by
  refine Finset.disjoint_left.2 fun b hb hb' ↦ ?_
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hb'
  have h := (mem_bonds_iff.1 hb).2
  simp only [sub_add_cancel] at h
  exact hy h

/-- The zero-field Boltzmann weight of `Γ ∪ {y}`: the energy of `Γ` plus the energy
`K σ_y Σ_{d ∈ N} σ_{y - e_d}` of the new bonds. -/
theorem siteIns_boltzmann_insert (Γ : Finset Site) (y : Site) (hy : y ∉ Γ)
    (hsucc : ∀ d : Fin 3, y + unitVec d ∉ Γ) (K : ℝ) (S : Finset Site) :
    boltzmann (insert y Γ) (fun _ ↦ K) 0 S =
      Real.exp (∑ b ∈ bonds Γ, K * spin S b.1 * spin S (b.1 + unitVec b.2) +
        K * (spin S y * ∑ d ∈ siteIns_nbrs Γ y, spin S (y - unitVec d))) := by
  have hinj : Function.Injective fun d : Fin 3 ↦ (y - unitVec d, d) :=
    fun a b h ↦ (Prod.mk.inj h).2
  rw [boltzmann, siteIns_bonds_insert Γ y hsucc,
    Finset.sum_union (siteIns_bonds_insert_disjoint Γ y hy),
    Finset.sum_image fun a _ b _ h ↦ hinj h, zero_mul, add_zero]
  congr 2
  simp only [sub_add_cancel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- The two configurations of the new spin: for `S ⊆ Γ`, the weights of `S` (new spin `+1`) and
of `S ∪ {y}` (new spin `-1`) in `Γ ∪ {y}` are the weight of `S` in `Γ` times
`exp(± K Σ_{d ∈ N} σ_{y - e_d})`. -/
theorem siteIns_boltzmann_insert_pair (Γ : Finset Site) (y : Site) (hy : y ∉ Γ)
    (hsucc : ∀ d : Fin 3, y + unitVec d ∉ Γ) (K : ℝ) {S : Finset Site} (hS : S ⊆ Γ) :
    boltzmann (insert y Γ) (fun _ ↦ K) 0 S =
        boltzmann Γ (fun _ ↦ K) 0 S *
          Real.exp (K * ∑ d ∈ siteIns_nbrs Γ y, spin S (y - unitVec d)) ∧
      boltzmann (insert y Γ) (fun _ ↦ K) 0 (insert y S) =
        boltzmann Γ (fun _ ↦ K) 0 S *
          Real.exp (-(K * ∑ d ∈ siteIns_nbrs Γ y, spin S (y - unitVec d))) := by
  have hyS : y ∉ S := fun h ↦ hy (hS h)
  have hΓ : boltzmann Γ (fun _ ↦ K) 0 S =
      Real.exp (∑ b ∈ bonds Γ, K * spin S b.1 * spin S (b.1 + unitVec b.2)) := by
    simp only [boltzmann, zero_mul, add_zero]
  have hne : ∀ x ∈ Γ, spin (insert y S) x = spin S x := fun x hx ↦
    spin_insert_of_ne S fun h ↦ hy (h ▸ hx)
  constructor
  · rw [siteIns_boltzmann_insert Γ y hy hsucc, hΓ, ← Real.exp_add]
    congr 2
    simp [spin, hyS]
  · rw [siteIns_boltzmann_insert Γ y hy hsucc, hΓ, ← Real.exp_add]
    congr 1
    have hb : ∑ b ∈ bonds Γ, K * spin (insert y S) b.1 * spin (insert y S) (b.1 + unitVec b.2) =
        ∑ b ∈ bonds Γ, K * spin S b.1 * spin S (b.1 + unitVec b.2) :=
      Finset.sum_congr rfl fun b hb ↦ by
        rw [hne _ (mem_bonds_iff.1 hb).1, hne _ (mem_bonds_iff.1 hb).2]
    have hd : ∑ d ∈ siteIns_nbrs Γ y, spin (insert y S) (y - unitVec d) =
        ∑ d ∈ siteIns_nbrs Γ y, spin S (y - unitVec d) :=
      Finset.sum_congr rfl fun d hd ↦ hne _ (Finset.mem_filter.1 hd).2
    have hy1 : spin (insert y S) y = -1 := by simp [spin]
    rw [hb, hd, hy1]
    ring

/-- **One-site trace.** Let `Γ` be a finite region and `y ∉ Γ` a site none of whose successors
`y + e_d` lies in `Γ`; let `N` be the set of directions `d` with `y - e_d ∈ Γ`. Then adding `y`
multiplies the free partition function by `2 cosh^{|N|} K (1 + tanh² K Σ ⟨σ σ⟩_Γ)`, the sum
over the unordered pairs of present predecessor neighbours. -/
theorem siteIns_insert_ratio (Γ : Finset Site) (y : Site) (hy : y ∉ Γ)
    (hsucc : ∀ d : Fin 3, y + unitVec d ∉ Γ) (K : ℝ) :
    partitionFn (insert y Γ) (fun _ ↦ K) 0 =
      partitionFn Γ (fun _ ↦ K) 0 *
        (2 * Real.cosh K ^ (Finset.univ.filter fun d : Fin 3 ↦ y - unitVec d ∈ Γ).card *
          (1 + Real.tanh K ^ 2 *
            ∑ p ∈ (Finset.univ.filter fun d : Fin 3 ↦ y - unitVec d ∈ Γ).powersetCard 2,
              gibbs Γ (fun _ ↦ K) 0
                (fun S ↦ ∏ x ∈ p.image (fun d ↦ y - unitVec d), spin S x))) := by
  change _ = _ * (2 * Real.cosh K ^ (siteIns_nbrs Γ y).card * (1 + Real.tanh K ^ 2 *
    ∑ p ∈ (siteIns_nbrs Γ y).powersetCard 2, gibbs Γ (fun _ ↦ K) 0
      (fun S ↦ ∏ x ∈ p.image (fun d ↦ y - unitVec d), spin S x)))
  set N := siteIns_nbrs Γ y with hN
  have hZ := partitionFn_pos Γ (fun _ ↦ K) 0
  have key : ∀ S ∈ Γ.powerset,
      boltzmann (insert y Γ) (fun _ ↦ K) 0 S +
          boltzmann (insert y Γ) (fun _ ↦ K) 0 (insert y S) =
        2 * Real.cosh K ^ N.card * (boltzmann Γ (fun _ ↦ K) 0 S +
          Real.tanh K ^ 2 * ∑ p ∈ N.powersetCard 2,
            (∏ d ∈ p, spin S (y - unitVec d)) * boltzmann Γ (fun _ ↦ K) 0 S) := by
    intro S hS
    obtain ⟨h1, h2⟩ :=
      siteIns_boltzmann_insert_pair Γ y hy hsucc K (Finset.mem_powerset.1 hS)
    rw [h1, h2, ← mul_add, siteIns_trace_identity K N (fun d ↦ spin S (y - unitVec d))
      fun d _ ↦ siteIns_spin_eq_one_or_neg_one S _, ← Finset.sum_mul]
    ring
  have hg : ∀ p ∈ N.powersetCard 2,
      ∑ S ∈ Γ.powerset, (∏ d ∈ p, spin S (y - unitVec d)) * boltzmann Γ (fun _ ↦ K) 0 S =
        gibbs Γ (fun _ ↦ K) 0 (fun S ↦ ∏ x ∈ p.image (fun d ↦ y - unitVec d), spin S x) *
          partitionFn Γ (fun _ ↦ K) 0 := by
    intro p _
    rw [gibbs, div_mul_cancel₀ _ hZ.ne']
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_image fun a _ b _ h ↦ siteIns_sub_unitVec_injective y h]
  rw [partitionFn, Finset.sum_powerset_insert hy, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_comm, Finset.sum_congr rfl hg, ← Finset.sum_mul, ← partitionFn]
  ring

/-- The one-site trace in terms of the site factor: `Z_{Γ ∪ {y}} = Z_Γ · q(Γ, y)`. -/
theorem siteIns_partitionFn_insert (Γ : Finset Site) (y : Site) (hy : y ∉ Γ)
    (hsucc : ∀ d : Fin 3, y + unitVec d ∉ Γ) (K : ℝ) :
    partitionFn (insert y Γ) (fun _ ↦ K) 0 =
      partitionFn Γ (fun _ ↦ K) 0 * siteIns_q Γ y K :=
  siteIns_insert_ratio Γ y hy hsucc K

end Ising3D
