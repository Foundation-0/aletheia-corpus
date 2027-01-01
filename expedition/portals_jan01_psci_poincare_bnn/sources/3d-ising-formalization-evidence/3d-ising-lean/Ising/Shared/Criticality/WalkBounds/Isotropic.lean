import Ising.Shared.Criticality.WalkBounds.GKS
import Ising.Shared.Criticality.PlusStates.Main

/-!
# EVAL-HT part A: the anisotropic plus states at isotropic couplings

Consistency of the definitions of `QuickEvalHtDefs` with the library. At isotropic couplings
`K = (β, β, β)` the anisotropic plus-boundary magnetization `quickEvalHt_plusMag` is the
library's plus state (ghost graph, equivalently the boundary field `β · #(outside neighbours)`),
and the plus spontaneous magnetization `quickEvalHt_spontMag` is the library's
`spontaneousMagnetization`, the right derivative of the pressure in the field.

* `quickEvalHt_energy_iso`: the plus-boundary energy is the lattice energy of `Λ` plus the
  boundary field `adcsPlusField β Λ`;
* `quickEvalHt_plusMag_iso`: `⟨σ_0⟩⁺_{[-M,M]³, (β,β,β)} = adcsPlusMag β M`;
* `quickEvalHt_spontMag_iso`: `m*(β, β, β) = spontaneousMagnetization β` for `β ≥ 0`.

The isotropic case of part A, `quickEvalHt_spontaneousMagnetization_eq_zero`, is in
`QuickEvalHtMain`.
-/

open Finset Filter Topology

namespace Ising3D

/-- The plus bonds of `Λ` are the pairs `(x, d)` with `x ∈ Λ` and, disjointly, the pairs
`(x - e_d, d)` with `x ∈ Λ` and `x - e_d ∉ Λ`. -/
theorem quickEvalHt_sum_plusBonds (Λ : Finset Site) (f : Site × Fin 3 → ℝ) :
    ∑ b ∈ quickEvalHt_plusBonds Λ, f b = ∑ b ∈ Λ ×ˢ (univ : Finset (Fin 3)), f b +
      ∑ b ∈ (Λ ×ˢ (univ : Finset (Fin 3))).filter (fun b ↦ b.1 - unitVec b.2 ∉ Λ),
        f (b.1 - unitVec b.2, b.2) := by
  have hg : Function.Injective fun b : Site × Fin 3 ↦ (b.1 - unitVec b.2, b.2) := by
    rintro ⟨x, d⟩ ⟨y, d'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    rw [sub_left_inj] at h1
    rw [h1]
  have hset : quickEvalHt_plusBonds Λ = (Λ ×ˢ (univ : Finset (Fin 3))) ∪
      ((Λ ×ˢ (univ : Finset (Fin 3))).filter (fun b ↦ b.1 - unitVec b.2 ∉ Λ)).image
        (fun b ↦ (b.1 - unitVec b.2, b.2)) := by
    ext ⟨y, d⟩
    simp only [quickEvalHt_plusBonds, mem_union, mem_product, mem_univ, and_true, mem_image,
      mem_filter, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro (h | ⟨x, d', hx, rfl, rfl⟩)
      · exact Or.inl h
      · by_cases h : x - unitVec d' ∈ Λ
        · exact Or.inl h
        · exact Or.inr ⟨x, d', ⟨hx, h⟩, rfl, rfl⟩
    · rintro (h | ⟨x, d', ⟨hx, _⟩, rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, d', hx, rfl, rfl⟩
  have hdisj : Disjoint (Λ ×ˢ (univ : Finset (Fin 3)))
      (((Λ ×ˢ (univ : Finset (Fin 3))).filter (fun b ↦ b.1 - unitVec b.2 ∉ Λ)).image
        (fun b ↦ (b.1 - unitVec b.2, b.2))) := by
    rw [Finset.disjoint_left]
    rintro ⟨y, d⟩ h1 h2
    simp only [mem_product, mem_univ, and_true, mem_image, mem_filter, Prod.mk.injEq,
      Prod.exists] at h1 h2
    obtain ⟨x, d', ⟨_, hn⟩, rfl, rfl⟩ := h2
    exact hn h1
  rw [hset, Finset.sum_union hdisj, Finset.sum_image fun a _ b _ h ↦ hg h]

/-- `d ↦ x - e_d` is injective. -/
theorem quickEvalHt_sub_unitVec_injective (x : Site) :
    Function.Injective fun d : Fin 3 ↦ x - unitVec d := by
  intro d d' h
  have h1 : unitVec d = unitVec d' := sub_right_inj.1 h
  exact siteField_add_unitVec_injective 0 (by simp only [zero_add]; exact h1)

/-- The number of nearest neighbours of `x` outside `Λ`, direction by direction. -/
theorem quickEvalHt_adcsNExt_eq (Λ : Finset Site) (x : Site) :
    adcsNExt Λ x = (univ.filter fun d : Fin 3 ↦ x + unitVec d ∉ Λ).card +
      (univ.filter fun d : Fin 3 ↦ x - unitVec d ∉ Λ).card := by
  have hdisj : Disjoint (univ.image fun d : Fin 3 ↦ x + unitVec d)
      (univ.image fun d : Fin 3 ↦ x - unitVec d) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [mem_image, mem_univ, true_and] at hy hy'
    obtain ⟨d, rfl⟩ := hy
    obtain ⟨d', hd'⟩ := hy'
    have h := congrFun hd' d
    by_cases hdd : d' = d
    · subst hdd
      simp [unitVec] at h
      omega
    · simp [unitVec, hdd] at h
  unfold adcsNExt bubbleNbrs
  rw [Finset.union_sdiff_distrib, Finset.card_union_of_disjoint
    (hdisj.mono Finset.sdiff_subset Finset.sdiff_subset), Finset.sdiff_eq_filter,
    Finset.sdiff_eq_filter, Finset.filter_image, Finset.filter_image,
    Finset.card_image_of_injective _ (siteField_add_unitVec_injective x),
    Finset.card_image_of_injective _ (quickEvalHt_sub_unitVec_injective x)]

/-- `Σ_{(x, d) ∈ Λ × dirs, P(x, d)} c σ_x = Σ_{x ∈ Λ} #{d : P(x, d)} c σ_x`. -/
theorem quickEvalHt_sum_filter_product (Λ : Finset Site) (P : Site → Fin 3 → Prop)
    [∀ x d, Decidable (P x d)] (g : Site → ℝ) :
    ∑ b ∈ (Λ ×ˢ (univ : Finset (Fin 3))).filter (fun b ↦ P b.1 b.2), g b.1 =
      ∑ x ∈ Λ, ((univ.filter fun d ↦ P x d).card : ℝ) * g x := by
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- **Isotropic plus-boundary energy.** For `S ⊆ Λ`, the energy of the bonds meeting `Λ` at the
couplings `(β, β, β)` is the lattice energy of `Λ` plus the boundary field
`β · #(outside neighbours)`. -/
theorem quickEvalHt_energy_iso (Λ : Finset Site) (β : ℝ) {S : Finset Site}
    (hS : S ∈ Λ.powerset) :
    quickEvalHt_energy (quickEvalHt_plusBonds Λ) (fun _ ↦ β) S =
      siteField_energy Λ (siteField_latticeCoupling β) (adcsPlusField β Λ) S := by
  have hR : siteField_energy Λ (siteField_latticeCoupling β) (adcsPlusField β Λ) S =
      siteField_energy Λ (siteField_latticeCoupling β) 0 S +
        ∑ x ∈ Λ, adcsPlusField β Λ x * spin S x := by
    simp [siteField_energy]
  have hout : ∀ z, z ∉ Λ → spin S z = 1 := fun z hz ↦ quickEvalHt_spin_of_notMem hS hz
  rw [hR, siteField_latticeCoupling_energy, quickEvalHt_energy, quickEvalHt_sum_plusBonds,
    ← Finset.sum_filter_add_sum_filter_not (Λ ×ˢ (univ : Finset (Fin 3)))
      (fun b ↦ b.1 + unitVec b.2 ∈ Λ)]
  have h1 : ∑ b ∈ (Λ ×ˢ (univ : Finset (Fin 3))).filter (fun b ↦ b.1 + unitVec b.2 ∈ Λ),
      β * (spin S b.1 * spin S (b.1 + unitVec b.2)) =
      ∑ b ∈ bonds Λ, β * spin S b.1 * spin S (b.1 + unitVec b.2) :=
    Finset.sum_congr rfl fun b _ ↦ by ring
  have h2 : ∑ b ∈ (Λ ×ˢ (univ : Finset (Fin 3))).filter (fun b ↦ b.1 + unitVec b.2 ∉ Λ),
      β * (spin S b.1 * spin S (b.1 + unitVec b.2)) =
      ∑ b ∈ (Λ ×ˢ (univ : Finset (Fin 3))).filter (fun b ↦ b.1 + unitVec b.2 ∉ Λ),
        β * spin S b.1 := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [hout _ (Finset.mem_filter.1 hb).2, mul_one]
  have h3 : ∑ b ∈ (Λ ×ˢ (univ : Finset (Fin 3))).filter (fun b ↦ b.1 - unitVec b.2 ∉ Λ),
      β * (spin S (b.1 - unitVec b.2) * spin S (b.1 - unitVec b.2 + unitVec b.2)) =
      ∑ b ∈ (Λ ×ˢ (univ : Finset (Fin 3))).filter (fun b ↦ b.1 - unitVec b.2 ∉ Λ),
        β * spin S b.1 := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [hout _ (Finset.mem_filter.1 hb).2, sub_add_cancel, one_mul]
  rw [h1, h2, h3,
    quickEvalHt_sum_filter_product Λ (fun x d ↦ x + unitVec d ∉ Λ) (fun x ↦ β * spin S x),
    quickEvalHt_sum_filter_product Λ (fun x d ↦ x - unitVec d ∉ Λ) (fun x ↦ β * spin S x),
    add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [adcsPlusField, quickEvalHt_adcsNExt_eq]
  push_cast
  ring

/-- At isotropic couplings the anisotropic plus state is the library's boundary-field plus
state: `⟨σ_y⟩⁺_{Λ,(β,β,β)}` equals
`siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ) y`. -/
theorem quickEvalHt_plusMag_iso_eq (β : ℝ) (Λ : Finset Site) (y : Site) :
    quickEvalHt_plusMag (fun _ ↦ β) Λ y =
      siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ) y := by
  have h1 : quickEvalHt_sum Λ (quickEvalHt_plusBonds Λ) (fun _ ↦ β) (fun S ↦ spin S y) =
      siteField_sum Λ (siteField_latticeCoupling β) (adcsPlusField β Λ) (fun S ↦ spin S y) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [siteField_weight, quickEvalHt_energy_iso Λ β hS]
  have h2 : quickEvalHt_sum Λ (quickEvalHt_plusBonds Λ) (fun _ ↦ β) (fun _ ↦ 1) =
      siteField_partition Λ (siteField_latticeCoupling β) (adcsPlusField β Λ) :=
    Finset.sum_congr rfl fun S hS ↦ by
      rw [one_mul, siteField_weight, quickEvalHt_energy_iso Λ β hS]
  rw [quickEvalHt_plusMag, quickEvalHt_gibbs, h1, h2]
  rfl

/-- **Isotropic plus state of a cube.** `⟨σ_0⟩⁺_{[-M,M]³, (β,β,β)} = adcsPlusMag β M`, the
library's plus-boundary magnetization (ghost graph). -/
theorem quickEvalHt_plusMag_iso (β : ℝ) (M : ℕ) :
    quickEvalHt_plusMag (fun _ ↦ β) (cube M) 0 = adcsPlusMag β M := by
  rw [adcsPlusMag_eq_siteField, quickEvalHt_plusMag_iso_eq]

/-- **Isotropic plus spontaneous magnetization.** For `β ≥ 0`,
`m*(β, β, β) = spontaneousMagnetization β`, the library's right derivative of the pressure in the
field at `h = 0`. -/
theorem quickEvalHt_spontMag_iso {β : ℝ} (hβ : 0 ≤ β) :
    quickEvalHt_spontMag (fun _ ↦ β) = spontaneousMagnetization β := by
  unfold quickEvalHt_spontMag
  simp only [quickEvalHt_plusMag_iso]
  exact (tendsto_adcsPlusMag hβ).limUnder_eq

end Ising3D
