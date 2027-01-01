import Ising.Shared.LowTemperature.PolymerExpansion.Definitions

/-!
# Abstract hard-core gases: recursion and the gas of connected components

General facts on the hard-core partition function `combQL_gasXi inc w Λ` of `CombQLDefs.lean`,
used for the site polymers (audit entry PM1), the boundary contours (CT2, CT3) and the
Kotecký-Preiss criterion (KP).

* `combQL_gasXi_erase_add`: the polymer recursion
  `Ξ(Λ) = Ξ(Λ ∖ {γ}) + w(γ) Ξ({γ' ∈ Λ : γ' compatible with γ})`.
* `combQL_comps_bijOn`: let `𝒟` be a finite class of finite vertex sets of a graph `G` which
  contains the connected components of its members and the union of every family of pairwise
  separated connected members. Then `D ↦ {connected components of D}` is a bijection from `𝒟`
  onto the families of pairwise compatible connected members of `𝒟` (two sets being
  incompatible when they overlap or an edge joins them).
* `combQL_gasXi_comps`: consequently the hard-core gas of the connected members of `𝒟` has the
  partition function `Σ_{D ∈ 𝒟} ∏_{C component of D} w C`.
-/

set_option autoImplicit false

namespace Ising3D

variable {P : Type*}

/-- Membership in the families of pairwise compatible polymers of `Λ`. -/
theorem combQL_mem_gasFam {inc : P → P → Prop} {Λ F : Finset P} :
    F ∈ combQL_gasFam inc Λ ↔ F ⊆ Λ ∧ ∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → ¬inc γ γ' := by
  simp only [combQL_gasFam, Finset.mem_filter, Finset.mem_powerset]

/-- The empty polymer set has partition function `1`. -/
theorem combQL_gasXi_empty {R : Type*} [CommSemiring R] (inc : P → P → Prop) (w : P → R) :
    combQL_gasXi inc w ∅ = 1 := by
  have h : combQL_gasFam inc (∅ : Finset P) = {∅} := by
    ext F
    rw [combQL_mem_gasFam, Finset.mem_singleton, Finset.subset_empty]
    constructor
    · exact fun h ↦ h.1
    · rintro rfl
      simp
  rw [combQL_gasXi, h, Finset.sum_singleton, Finset.prod_empty]

open Classical in
/-- **Polymer recursion.** Splitting the compatible families of `Λ` according to whether they
contain `γ`: `Ξ(Λ) = Ξ(Λ ∖ {γ}) + w(γ) · Ξ({γ' ∈ Λ : γ' compatible with γ})`, for a polymer `γ`
incompatible with itself and an incompatibility relation symmetric at `γ`. -/
theorem combQL_gasXi_erase_add {R : Type*} [CommSemiring R] {inc : P → P → Prop}
    (w : P → R) {Λ : Finset P} {γ : P} (hγ : γ ∈ Λ) (hs : ∀ γ' ∈ Λ, inc γ' γ → inc γ γ')
    (hr : inc γ γ) :
    combQL_gasXi inc w Λ = combQL_gasXi inc w (Λ.erase γ) +
      w γ * combQL_gasXi inc w (Λ.filter fun γ' ↦ ¬inc γ γ') := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (combQL_gasFam inc Λ) (fun F ↦ γ ∉ F)
    (fun F ↦ ∏ γ' ∈ F, w γ')
  have h1 : (combQL_gasFam inc Λ).filter (fun F ↦ γ ∉ F) = combQL_gasFam inc (Λ.erase γ) := by
    ext F
    simp only [Finset.mem_filter, combQL_mem_gasFam, Finset.subset_erase]
    tauto
  have h2 : ∑ F ∈ (combQL_gasFam inc Λ).filter (fun F ↦ ¬γ ∉ F), ∏ γ' ∈ F, w γ' =
      w γ * combQL_gasXi inc w (Λ.filter fun γ' ↦ ¬inc γ γ') := by
    rw [combQL_gasXi, Finset.mul_sum]
    refine Finset.sum_nbij' (fun F ↦ F.erase γ) (fun F' ↦ insert γ F') ?_ ?_ ?_ ?_ ?_
    · intro F hF
      obtain ⟨hF, hγF⟩ := Finset.mem_filter.1 hF
      rw [not_not] at hγF
      obtain ⟨h1, h2⟩ := combQL_mem_gasFam.1 hF
      refine combQL_mem_gasFam.2 ⟨fun γ' hγ' ↦ ?_, fun γ' hγ' γ'' hγ'' ↦
        h2 γ' (Finset.mem_of_mem_erase hγ') γ'' (Finset.mem_of_mem_erase hγ'')⟩
      obtain ⟨hne, hγ'F⟩ := Finset.mem_erase.1 hγ'
      exact Finset.mem_filter.2 ⟨h1 hγ'F, h2 γ hγF γ' hγ'F hne.symm⟩
    · intro F' hF'
      obtain ⟨h1, h2⟩ := combQL_mem_gasFam.1 hF'
      have hfar : ∀ γ' ∈ F', γ' ∈ Λ ∧ ¬inc γ γ' := fun γ' hγ' ↦ Finset.mem_filter.1 (h1 hγ')
      refine Finset.mem_filter.2 ⟨combQL_mem_gasFam.2 ⟨?_, ?_⟩,
        not_not.2 (Finset.mem_insert_self γ F')⟩
      · intro γ' hγ'
        rcases Finset.mem_insert.1 hγ' with h | hγ'
        · rw [h]
          exact hγ
        · exact (hfar γ' hγ').1
      · intro γ' hγ' γ'' hγ'' hne
        rcases Finset.mem_insert.1 hγ' with h | hγ'
        · rcases Finset.mem_insert.1 hγ'' with h' | hγ''
          · exact absurd (h.trans h'.symm) hne
          · rw [h]
            exact (hfar γ'' hγ'').2
        · rcases Finset.mem_insert.1 hγ'' with h' | hγ''
          · rw [h']
            exact fun hi ↦ (hfar γ' hγ').2 (hs γ' (hfar γ' hγ').1 hi)
          · exact h2 γ' hγ' γ'' hγ'' hne
    · intro F hF
      exact Finset.insert_erase (not_not.1 (Finset.mem_filter.1 hF).2)
    · intro F' hF'
      refine Finset.erase_insert fun hγF' ↦ ?_
      exact (Finset.mem_filter.1 ((combQL_mem_gasFam.1 hF').1 hγF')).2 hr
    · intro F hF
      exact (Finset.mul_prod_erase F w (not_not.1 (Finset.mem_filter.1 hF).2)).symm
  rw [combQL_gasXi, ← hsplit, h1, h2]
  rfl

/-! ### The gas of connected components -/

variable {V : Type*}

open Classical in
/-- **Decomposition into connected components as a bijection.** Let `𝒟` be a finite class of
finite vertex sets of a graph `G` containing the connected components of its members and the
union of every family of pairwise separated connected members. Then `D ↦ magGermComps G D` is a
bijection from `𝒟` onto the families of pairwise compatible connected members of `𝒟`. -/
theorem combQL_comps_bijOn [DecidableEq V] (G : SimpleGraph V) (𝒟 : Finset (Finset V))
    (h1 : ∀ D ∈ 𝒟, ∀ C ∈ magGermComps G D, C ∈ 𝒟)
    (h2 : ∀ F : Finset (Finset V), (∀ γ ∈ F, γ ∈ 𝒟 ∧ (G.induce (γ : Set V)).Connected) →
      (∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → ottPolymer_sep G γ γ') → (F.biUnion fun γ ↦ γ) ∈ 𝒟) :
    Set.BijOn (magGermComps G) (𝒟 : Set (Finset V))
      (combQL_gasFam (fun γ γ' ↦ ¬ottPolymer_sep G γ γ')
        (𝒟.filter fun γ ↦ (G.induce (γ : Set V)).Connected) : Set (Finset (Finset V))) := by
  refine ⟨fun D hD ↦ ?_, fun D hD D' hD' h ↦ ?_, fun F hF ↦ ?_⟩
  · refine Finset.mem_coe.2 (combQL_mem_gasFam.2 ⟨fun C hC ↦ ?_, fun C hC C' hC' hne ↦ ?_⟩)
    · exact Finset.mem_filter.2 ⟨h1 D hD C hC, (magGerm_mem_comps.1 hC).2.1⟩
    · exact not_not.2 (magGermComps_sep hC hC' hne)
  · have h' := congrArg (fun F : Finset (Finset V) ↦ F.biUnion fun γ ↦ γ) h
    simpa only [magGermComps_biUnion] using h'
  · obtain ⟨hF1, hF2⟩ := combQL_mem_gasFam.1 (Finset.mem_coe.1 hF)
    have hconn : ∀ γ ∈ F, (G.induce (γ : Set V)).Connected := fun γ hγ ↦
      (Finset.mem_filter.1 (hF1 hγ)).2
    have hsep : ∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → ottPolymer_sep G γ γ' := fun γ hγ γ' hγ' hne ↦
      not_not.1 (hF2 γ hγ γ' hγ' hne)
    exact ⟨F.biUnion fun γ ↦ γ,
      h2 F (fun γ hγ ↦ ⟨(Finset.mem_filter.1 (hF1 hγ)).1, hconn γ hγ⟩) hsep,
      magGermComps_biUnion_of_sep hconn hsep⟩

open Classical in
/-- **The gas of connected components.** In the situation of `combQL_comps_bijOn`, the
hard-core gas of the connected members of `𝒟` has partition function
`Σ_{D ∈ 𝒟} ∏_{C component of D} w C`. -/
theorem combQL_gasXi_comps [DecidableEq V] {R : Type*} [CommSemiring R] (G : SimpleGraph V)
    (𝒟 : Finset (Finset V)) (h1 : ∀ D ∈ 𝒟, ∀ C ∈ magGermComps G D, C ∈ 𝒟)
    (h2 : ∀ F : Finset (Finset V), (∀ γ ∈ F, γ ∈ 𝒟 ∧ (G.induce (γ : Set V)).Connected) →
      (∀ γ ∈ F, ∀ γ' ∈ F, γ ≠ γ' → ottPolymer_sep G γ γ') → (F.biUnion fun γ ↦ γ) ∈ 𝒟)
    (w : Finset V → R) :
    combQL_gasXi (fun γ γ' ↦ ¬ottPolymer_sep G γ γ') w
        (𝒟.filter fun γ ↦ (G.induce (γ : Set V)).Connected) =
      ∑ D ∈ 𝒟, ∏ C ∈ magGermComps G D, w C := by
  have hb := combQL_comps_bijOn G 𝒟 h1 h2
  rw [combQL_gasXi]
  symm
  exact Finset.sum_nbij (magGermComps G) (fun D hD ↦ hb.mapsTo (Finset.mem_coe.2 hD))
    hb.injOn hb.surjOn fun D _ ↦ rfl

end Ising3D
