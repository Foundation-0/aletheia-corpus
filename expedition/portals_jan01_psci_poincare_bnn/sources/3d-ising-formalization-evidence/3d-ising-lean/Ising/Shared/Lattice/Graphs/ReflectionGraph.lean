import Ising.Shared.Lattice.Graphs.GraphGriffiths

/-!
# Reflection monotonicity of correlations on a mirror-symmetric graph

The Messager–Miracle-Solé inequality, reduced to the first Griffiths inequality by the change of
variables `σ_x = ε_x`, `σ_{θ x} = ε_x δ_x` on the mirror pairs.
-/

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- A site of `L` lies in `A ∪ θ B` (with `B ⊆ L`) iff it lies in `A`. -/
theorem mem_union_image_iff_left {θ : V → V} {L A B : Finset V} (hL : ∀ x ∈ L, θ x ∉ L)
    (hB : B ⊆ L) {x : V} (hx : x ∈ L) : x ∈ A ∪ B.image θ ↔ x ∈ A := by
  rw [Finset.mem_union, or_iff_left]
  intro hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
  exact hL y (hB hy) hx

/-- The mirror image `θ x` of a site `x ∈ L` lies in `A ∪ θ B` (with `A ⊆ L`) iff `x ∈ B`. -/
theorem mem_union_image_iff_right {θ : V → V} (hθ : Function.Involutive θ) {L A B : Finset V}
    (hL : ∀ x ∈ L, θ x ∉ L) (hA : A ⊆ L) {x : V} (hx : x ∈ L) :
    θ x ∈ A ∪ B.image θ ↔ x ∈ B := by
  rw [Finset.mem_union, hθ.injective.mem_finset_image, or_iff_right]
  exact fun h ↦ hL x hx (hA h)

/-- Configurations on `L ∪ θ L` reparametrised by pairs `(D, A)` of subsets of `L`: `A` is the
set of minus spins on `L` and `D` the set of `x ∈ L` whose spin differs from that at `θ x`. -/
theorem sum_powerset_mirror (θ : V → V) (hθ : Function.Involutive θ) (L : Finset V)
    (hL : ∀ x ∈ L, θ x ∉ L) (F : Finset V → ℝ) :
    ∑ S ∈ (L ∪ L.image θ).powerset, F S =
      ∑ D ∈ L.powerset, ∑ A ∈ L.powerset, F (A ∪ (symmDiff A D).image θ) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p ↦ p.2 ∪ (symmDiff p.2 p.1).image θ)
    (fun S ↦ (symmDiff (S ∩ L) (L.filter fun x ↦ θ x ∈ S), S ∩ L)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨D, A⟩ hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.2 (Finset.image_subset_image
      (Finset.symmDiff_subset_union.trans (Finset.union_subset hp.2 hp.1)))
  · intro S _
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.symmDiff_subset_union.trans (Finset.union_subset Finset.inter_subset_right
      (Finset.filter_subset _ _)), Finset.inter_subset_right⟩
  · rintro ⟨D, A⟩ hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have hB : symmDiff A D ⊆ L := Finset.symmDiff_subset_union.trans (Finset.union_subset hp.2 hp.1)
    have h1 : (A ∪ (symmDiff A D).image θ) ∩ L = A := by
      ext y
      rw [Finset.mem_inter]
      exact ⟨fun h ↦ (mem_union_image_iff_left hL hB h.2).1 h.1,
        fun h ↦ ⟨Finset.mem_union_left _ h, hp.2 h⟩⟩
    have h2 : (L.filter fun x ↦ θ x ∈ A ∪ (symmDiff A D).image θ) = symmDiff A D := by
      ext x
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ (mem_union_image_iff_right hθ hL hp.2 h.1).1 h.2,
        fun h ↦ ⟨hB h, (mem_union_image_iff_right hθ hL hp.2 (hB h)).2 h⟩⟩
    simp only [h1, h2, symmDiff_symmDiff_cancel_left]
  · intro S hS
    simp only [Finset.mem_powerset] at hS
    simp only [symmDiff_symmDiff_cancel_left]
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | ⟨x, ⟨_, hx⟩, rfl⟩)
      · exact hy
      · exact hx
    · intro hy
      rcases Finset.mem_union.1 (hS hy) with hyL | hyL
      · exact Or.inl ⟨hy, hyL⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hyL
        exact Or.inr ⟨x, ⟨hx, hy⟩, rfl⟩

/-- `σ_{A Δ D} = σ_A σ_D` pointwise. -/
theorem spin_symmDiff (A D : Finset V) (x : V) :
    spin (symmDiff A D) x = spin A x * spin D x := by
  by_cases hA : x ∈ A <;> by_cases hD : x ∈ D <;> simp [spin, Finset.mem_symmDiff, hA, hD]

/-- The bond sum on the mirror-symmetric graph splits into the bonds of `L`, their mirror images
and the crossing bonds. -/
theorem sum_mirror_edges {θ : V → V} (hθ : Function.Involutive θ) {L : Finset V}
    (hL : ∀ x ∈ L, θ x ∉ L) {EL : Finset (Sym2 V)} (hEL : ∀ e ∈ EL, ∀ v ∈ e, v ∈ L)
    {C : Finset V} (hC : C ⊆ L) (f : Sym2 V → ℝ) :
    ∑ e ∈ EL ∪ EL.image (Sym2.map θ) ∪ C.image (fun x ↦ s(x, θ x)), f e =
      ∑ e ∈ EL, f e + ∑ e ∈ EL, f (Sym2.map θ e) + ∑ x ∈ C, f s(x, θ x) := by
  have hmap : ∀ e ∈ EL.image (Sym2.map θ), ∀ w ∈ e, θ w ∈ L := by
    intro e he w hw
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hw
    rw [hθ y]
    exact hEL e' he' y hy
  have h1 : Disjoint EL (EL.image (Sym2.map θ)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    induction e using Sym2.ind with
    | _ x y => exact hL x (hEL _ he x (Sym2.mem_mk_left x y)) (hmap _ he' x (Sym2.mem_mk_left x y))
  have h2 : Disjoint (EL ∪ EL.image (Sym2.map θ)) (C.image fun x ↦ s(x, θ x)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he'
    rcases Finset.mem_union.1 he with he | he
    · exact hL x (hC hx) (hEL _ he (θ x) (Sym2.mem_mk_right x (θ x)))
    · exact hL x (hC hx) (hmap _ he x (Sym2.mem_mk_left x (θ x)))
  have hinj : Set.InjOn (fun x ↦ s(x, θ x)) C := by
    intro x hx y hy hxy
    rcases Sym2.eq_iff.1 hxy with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · have hx' : x ∈ L := hC hx
      rw [h] at hx'
      exact (hL y (hC hy) hx').elim
  rw [Finset.sum_union h2, Finset.sum_union h1,
    Finset.sum_image (Sym2.map.injective hθ.injective).injOn, Finset.sum_image hinj]

/-- The energy of the configuration `(D, A)` on the mirror-symmetric graph: crossing bonds see
only `D`, and the bonds of `L` with their mirror images act on `A` with couplings
`β (1 + σ_D(e)) ≥ 0`. -/
theorem sum_pairSpin_mirror {θ : V → V} (hθ : Function.Involutive θ) {L : Finset V}
    (hL : ∀ x ∈ L, θ x ∉ L) {EL : Finset (Sym2 V)} (hEL : ∀ e ∈ EL, ∀ v ∈ e, v ∈ L)
    {C : Finset V} (hC : C ⊆ L) (β : ℝ) {A D : Finset V} (hA : A ⊆ L) (hD : D ⊆ L) :
    ∑ e ∈ EL ∪ EL.image (Sym2.map θ) ∪ C.image (fun x ↦ s(x, θ x)),
        β * pairSpin (A ∪ (symmDiff A D).image θ) e =
      ∑ x ∈ C, β * spin D x + ∑ e ∈ EL, β * (1 + pairSpin D e) * pairSpin A e := by
  have hB : symmDiff A D ⊆ L := Finset.symmDiff_subset_union.trans (Finset.union_subset hA hD)
  have hl : ∀ x ∈ L, spin (A ∪ (symmDiff A D).image θ) x = spin A x := fun x hx ↦ by
    simp only [spin, mem_union_image_iff_left hL hB hx]
  have hr : ∀ x ∈ L, spin (A ∪ (symmDiff A D).image θ) (θ x) = spin A x * spin D x :=
    fun x hx ↦ by
      rw [← spin_symmDiff]
      simp only [spin, mem_union_image_iff_right hθ hL hA hx]
  have hsq : ∀ x, spin A x * spin A x = 1 := fun x ↦ by unfold spin; split_ifs <;> norm_num
  rw [sum_mirror_edges hθ hL hEL hC, add_comm, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [pairSpin, Sym2.lift_mk]
    rw [hl x (hC hx), hr x (hC hx)]
    linear_combination β * spin D x * hsq x
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      have hx := hEL _ he x (Sym2.mem_mk_left x y)
      have hy := hEL _ he y (Sym2.mem_mk_right x y)
      simp only [pairSpin, Sym2.lift_mk, Sym2.map_mk]
      rw [hl x hx, hl y hy, hr x hx, hr y hy]
      ring

/-- First Griffiths inequality for a two-point function, in unnormalised form. -/
theorem sum_spin_mul_spin_mul_exp_nonneg (Vs : Finset V) (E : Finset (Sym2 V))
    (J : Sym2 V → ℝ) (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e)
    {u v : V} (hu : u ∈ Vs) (hv : v ∈ Vs) :
    0 ≤ ∑ S ∈ Vs.powerset, spin S u * spin S v * Real.exp (∑ e ∈ E, J e * pairSpin S e) := by
  by_cases huv : u = v
  · subst huv
    exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
  · have h := sum_prod_spin_mul_exp_eq Vs E J hE hJ {u, v}
      (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv))
    simp only [Finset.prod_pair huv] at h
    rw [h]
    exact mul_nonneg (by positivity) (currentSum_nonneg E J hJ _)

/-- **Reflection monotonicity.** Let the graph consist of a half `L`, its mirror image under an
involution `θ`, the bonds `EL` inside `L`, their mirror images, and crossing bonds `{x, θ x}`
for `x ∈ C ⊆ L`, all with the same coupling `β ≥ 0`. Then for `u, v ∈ L`,
`⟨σ_u σ_{θ v}⟩ ≤ ⟨σ_u σ_v⟩`. -/
theorem graphGibbs_reflect_le (θ : V → V) (hθ : Function.Involutive θ) (L : Finset V)
    (hL : ∀ x ∈ L, θ x ∉ L) (EL : Finset (Sym2 V))
    (hEL : ∀ e ∈ EL, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ L) (C : Finset V) (hC : C ⊆ L) (β : ℝ)
    (hβ : 0 ≤ β) (u v : V) (hu : u ∈ L) (hv : v ∈ L) :
    graphGibbs (L ∪ L.image θ) (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x))
        (fun _ ↦ β) (fun S ↦ spin S u * spin S (θ v)) ≤
      graphGibbs (L ∪ L.image θ) (EL ∪ EL.image (Sym2.map θ) ∪ C.image fun x ↦ s(x, θ x))
        (fun _ ↦ β) (fun S ↦ spin S u * spin S v) := by
  have hEL' : ∀ e ∈ EL, ∀ w ∈ e, w ∈ L := fun e he ↦ (hEL e he).2
  unfold graphGibbs
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun S _ ↦ (Real.exp_pos _).le)
  rw [← sub_nonneg, ← Finset.sum_sub_distrib, sum_powerset_mirror θ hθ L hL]
  refine Finset.sum_nonneg fun D hD ↦ ?_
  rw [Finset.mem_powerset] at hD
  refine le_of_le_of_eq (b := ∑ A ∈ L.powerset, (1 - spin D v) *
      Real.exp (∑ x ∈ C, β * spin D x) * (spin A u * spin A v *
        Real.exp (∑ e ∈ EL, β * (1 + pairSpin D e) * pairSpin A e))) ?_
    (Finset.sum_congr rfl fun A hA ↦ ?_)
  · rw [← Finset.mul_sum]
    refine mul_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) ?_
    · linarith [le_abs_self (spin D v), abs_spin D v]
    · exact sum_spin_mul_spin_mul_exp_nonneg L EL (fun e ↦ β * (1 + pairSpin D e)) hEL
        (fun e _ ↦ mul_nonneg hβ (by linarith [neg_abs_le (pairSpin D e), abs_pairSpin D e]))
        hu hv
  · rw [Finset.mem_powerset] at hA
    have hB : symmDiff A D ⊆ L := Finset.symmDiff_subset_union.trans (Finset.union_subset hA hD)
    have h1 : spin (A ∪ (symmDiff A D).image θ) u = spin A u := by
      simp only [spin, mem_union_image_iff_left hL hB hu]
    have h2 : spin (A ∪ (symmDiff A D).image θ) v = spin A v := by
      simp only [spin, mem_union_image_iff_left hL hB hv]
    have h3 : spin (A ∪ (symmDiff A D).image θ) (θ v) = spin A v * spin D v := by
      rw [← spin_symmDiff]
      simp only [spin, mem_union_image_iff_right hθ hL hA hv]
    simp only [h1, h2, h3, sum_pairSpin_mirror hθ hL hEL' hC β hA hD, Real.exp_add]
    ring

end Ising3D
