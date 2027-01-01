import Ising.PaperI.Anisotropic.ComparisonTrees.TreeComp
import Ising.PaperI.Anisotropic.Transfer.Elem

/-!
# The local-order families and the six orders at a vertex (audit gap G1(c), G1(d))

`manuscript/ising_obstructions_combined.tex`, l.2753-2781 (proof of Lemma
`aniso:tree-amplitude`). `J` is an all-odd tree on `2r` sites with degrees `1` or `3` and `lab`
distinct integer labels of its edges.

* `combQ2A_tree_sortEnum`: the three edges at a trivalent vertex listed by increasing label
  ("relabelling its incident edges so that their labels satisfy `1 < 2 < 3`", l.2758).
* `combQ2A_tree_ord J S lab σ`: the family of local orders attached to a choice
  `σ_v ∈ S₃` at every trivalent vertex `v` (the local order of `v` lists the edges of label ranks
  `σ_v 0, σ_v 1, σ_v 2`); `combQ2A_tree_isLocalOrder`, and every family of local orders is of
  this form for exactly one `σ` (`combQ2A_tree_family_param`): the local-order families are
  indexed by the `6^{r-1}` independent local choices.
* `combQ2A_tree_existsUnique_family` (G1(c), l.2753): every integer time assignment (in
  particular the block index of every ordered partition) realises, with ties broken by labels,
  the local orders of exactly one family; `combQ2A_tree_existsUnique_localOrder` is the same
  statement for arbitrary families of local orders (unique at the trivalent vertices).
* `combQ2A_tree_prod_arcs`: a product over the comparison arcs is a product over the trivalent
  vertices of the factors of their two arcs.
* `combQ2A_tree_arc_factor` (l.2742-2747, l.2757-2763): for `v_e = ζ^{α_e}` the two arc factors
  `U_a^{ε_a} / (1 - U_a)` at a trivalent vertex with local order `σ_v` multiply to the summand
  of `aniso:six-orders` for the order `(σ_v 0, σ_v 1, σ_v 2)` and `u_a = ζ^{t_a}`
  (`combQA_sixTerm`).
* `combQ2A_tree_local_sum` (G1(d), l.2779-2781): `u₁u₂u₃ = ζ^{r+1} = ζ`, and the local sum over
  the six orders is `-2(1 - ζ) / ∏_a (1 - ζ^{t_a})`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Sorting by labels -/

/-- The elements of a set of three bonds listed by increasing label (junk if the labels are not
three distinct values). -/
noncomputable def combQ2A_tree_sortEnum (s : Finset Bond) (lab : Bond → ℤ) (i : Fin 3) : Bond :=
  if h : (s.image lab).card = 3 then
    (Finset.mem_image.1 ((s.image lab).orderEmbOfFin_mem h i)).choose
  else ((0 : Site), (0 : Fin 3))

section Sorting

variable {s : Finset Bond} {lab : Bond → ℤ}

/-- For a set of three bonds with distinct labels, the labels form a set of three integers. -/
theorem combQ2A_tree_card_image (hs : s.card = 3) (hlab : Set.InjOn lab s) :
    (s.image lab).card = 3 := by
  rw [Finset.card_image_of_injOn hlab, hs]

/-- The sorted enumeration lists elements of `s` with the sorted labels. -/
theorem combQ2A_tree_sortEnum_spec (hs : s.card = 3) (hlab : Set.InjOn lab s) (i : Fin 3) :
    combQ2A_tree_sortEnum s lab i ∈ s ∧
      lab (combQ2A_tree_sortEnum s lab i) =
        (s.image lab).orderEmbOfFin (combQ2A_tree_card_image hs hlab) i := by
  have h := combQ2A_tree_card_image hs hlab
  unfold combQ2A_tree_sortEnum
  simp only [h, ↓reduceDIte]
  exact (Finset.mem_image.1 ((s.image lab).orderEmbOfFin_mem h i)).choose_spec

/-- The labels of the sorted enumeration increase strictly. -/
theorem combQ2A_tree_sortEnum_strictMono (hs : s.card = 3) (hlab : Set.InjOn lab s) :
    StrictMono fun i ↦ lab (combQ2A_tree_sortEnum s lab i) := by
  intro i j hij
  dsimp only
  rw [(combQ2A_tree_sortEnum_spec hs hlab i).2, (combQ2A_tree_sortEnum_spec hs hlab j).2]
  exact ((s.image lab).orderEmbOfFin (combQ2A_tree_card_image hs hlab)).strictMono hij

/-- The sorted enumeration is injective. -/
theorem combQ2A_tree_sortEnum_injective (hs : s.card = 3) (hlab : Set.InjOn lab s) :
    Function.Injective (combQ2A_tree_sortEnum s lab) := fun _ _ h ↦
  (combQ2A_tree_sortEnum_strictMono hs hlab).injective (congrArg lab h)

/-- Every element of `s` is listed by the sorted enumeration. -/
theorem combQ2A_tree_sortEnum_surj (hs : s.card = 3) (hlab : Set.InjOn lab s) {b : Bond}
    (hb : b ∈ s) : ∃ i, combQ2A_tree_sortEnum s lab i = b := by
  have h := combQ2A_tree_card_image hs hlab
  have hmem : lab b ∈ Set.range ((s.image lab).orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem lab hb)
  obtain ⟨i, hi⟩ := hmem
  refine ⟨i, hlab (combQ2A_tree_sortEnum_spec hs hlab i).1 hb ?_⟩
  rw [(combQ2A_tree_sortEnum_spec hs hlab i).2, hi]

/-- A product over a set of three bonds with distinct labels is the product over its sorted
enumeration. -/
theorem combQ2A_tree_prod_sortEnum {M : Type*} [CommMonoid M] (hs : s.card = 3)
    (hlab : Set.InjOn lab s) (f : Bond → M) :
    ∏ b ∈ s, f b = ∏ i : Fin 3, f (combQ2A_tree_sortEnum s lab i) := by
  symm
  refine Finset.prod_nbij (combQ2A_tree_sortEnum s lab)
    (fun i _ ↦ (combQ2A_tree_sortEnum_spec hs hlab i).1)
    (fun _ _ _ _ h ↦ combQ2A_tree_sortEnum_injective hs hlab h) (fun b hb ↦ ?_)
    (fun _ _ ↦ rfl)
  obtain ⟨i, hi⟩ := combQ2A_tree_sortEnum_surj hs hlab (Finset.mem_coe.1 hb)
  exact ⟨i, Finset.mem_coe.2 (Finset.mem_univ i), hi⟩

end Sorting

/-! ### Permutations -/

/-- For an injective `f : Fin n → α` into a linear order, exactly one permutation `π` makes
`f ∘ π` strictly increasing (the sorting permutation). -/
theorem combQ2A_tree_existsUnique_sort {α : Type*} [LinearOrder α] {n : ℕ} {f : Fin n → α}
    (hf : Function.Injective f) : ∃! π : Equiv.Perm (Fin n), StrictMono (f ∘ π) := by
  refine ⟨Tuple.sort f, (Tuple.monotone_sort f).strictMono_of_injective
    (hf.comp (Tuple.sort f).injective), fun π hπ ↦ ?_⟩
  have h := Tuple.unique_monotone hπ.monotone (Tuple.monotone_sort f)
  exact Equiv.ext fun i ↦ hf (congrFun h i)

/-- Two injective enumerations of the same set differ by exactly one permutation. -/
theorem combQ2A_tree_existsUnique_perm {α : Type*} {n : ℕ} {f g : Fin n → α}
    (hf : Function.Injective f) (hg : Function.Injective g) (hr : ∀ i, ∃ j, f j = g i) :
    ∃! π : Equiv.Perm (Fin n), ∀ i, f (π i) = g i := by
  choose p hp using hr
  have hpinj : Function.Injective p := fun i j h ↦ hg (by rw [← hp i, ← hp j, h])
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 hpinj), fun i ↦ hp i,
    fun π hπ ↦ Equiv.ext fun i ↦ hf ?_⟩
  rw [hπ i, Equiv.ofBijective_apply, hp i]

/-- Independent unique choices: if every `i` has exactly one `b` with `P i b`, then exactly one
function `σ` has `P i (σ i)` for all `i`. -/
theorem combQ2A_tree_existsUnique_pi {ι β : Type*} (P : ι → β → Prop) (h : ∀ i, ∃! b, P i b) :
    ∃! σ : ι → β, ∀ i, P i (σ i) := by
  choose σ hσ hu using h
  exact ⟨σ, hσ, fun τ hτ ↦ funext fun i ↦ hu i (τ i) (hτ i)⟩

/-! ### The local-order families -/

/-- The family of local orders attached to `σ`: at a trivalent vertex `v` the local order lists
the bonds at `v` of label ranks `σ_v 0, σ_v 1, σ_v 2`. -/
noncomputable def combQ2A_tree_ord (J : Finset Bond) (S : Finset Site) (lab : Bond → ℤ)
    (σ : combA_trivalent J S → Equiv.Perm (Fin 3)) (v : Site) (i : Fin 3) : Bond :=
  if h : v ∈ combA_trivalent J S then
    combQ2A_tree_sortEnum (combA_incident J v) lab (σ ⟨v, h⟩ i)
  else combQ2A_tree_sortEnum (combA_incident J v) lab i

section Families

variable {J : Finset Bond} {S : Finset Site} {lab : Bond → ℤ}

/-- A trivalent vertex has three incident bonds. -/
theorem combQ2A_tree_card_incident {v : Site} (hv : v ∈ combA_trivalent J S) :
    (combA_incident J v).card = 3 := by
  rw [combA_card_incident]
  exact (Finset.mem_filter.1 hv).2

/-- Distinct labels on `J` are distinct on the bonds at a vertex. -/
theorem combQ2A_tree_injOn_incident (hlab : Set.InjOn lab J) (v : Site) :
    Set.InjOn lab (combA_incident J v) :=
  hlab.mono fun _ hb ↦ (combA_mem_incident.1 hb).1

/-- The family attached to `σ` at a trivalent vertex. -/
theorem combQ2A_tree_ord_tri (σ : combA_trivalent J S → Equiv.Perm (Fin 3)) {v : Site}
    (hv : v ∈ combA_trivalent J S) (i : Fin 3) :
    combQ2A_tree_ord J S lab σ v i =
      combQ2A_tree_sortEnum (combA_incident J v) lab (σ ⟨v, hv⟩ i) := by
  simp only [combQ2A_tree_ord, hv, ↓reduceDIte]

/-- The family attached to `σ` is a family of local orders. -/
theorem combQ2A_tree_isLocalOrder (hlab : Set.InjOn lab J)
    (σ : combA_trivalent J S → Equiv.Perm (Fin 3)) :
    combQA_IsLocalOrder J S (combQ2A_tree_ord J S lab σ) := by
  intro v hv
  have hs := combQ2A_tree_card_incident hv
  have hl := combQ2A_tree_injOn_incident hlab v
  refine ⟨fun i j h ↦ ?_, fun b ↦ ⟨fun hb ↦ ?_, ?_⟩⟩
  · rw [combQ2A_tree_ord_tri σ hv, combQ2A_tree_ord_tri σ hv] at h
    exact (σ ⟨v, hv⟩).injective (combQ2A_tree_sortEnum_injective hs hl h)
  · obtain ⟨j, hj⟩ := combQ2A_tree_sortEnum_surj hs hl hb
    refine ⟨(σ ⟨v, hv⟩).symm j, ?_⟩
    rw [combQ2A_tree_ord_tri σ hv, Equiv.apply_symm_apply, hj]
  · rintro ⟨i, rfl⟩
    rw [combQ2A_tree_ord_tri σ hv]
    exact (combQ2A_tree_sortEnum_spec hs hl _).1

/-- The local-order families are indexed by the local choices: every family of local orders
agrees at the trivalent vertices with the family attached to exactly one `σ`. -/
theorem combQ2A_tree_family_param (hlab : Set.InjOn lab J) {ord : Site → Fin 3 → Bond}
    (hord : combQA_IsLocalOrder J S ord) :
    ∃! σ : combA_trivalent J S → Equiv.Perm (Fin 3),
      ∀ v ∈ combA_trivalent J S, ord v = combQ2A_tree_ord J S lab σ v := by
  have key : ∀ v : combA_trivalent J S, ∃! π : Equiv.Perm (Fin 3),
      ∀ i, combQ2A_tree_sortEnum (combA_incident J v.1) lab (π i) = ord v.1 i := by
    intro v
    have hs := combQ2A_tree_card_incident v.2
    have hl := combQ2A_tree_injOn_incident hlab v.1
    exact combQ2A_tree_existsUnique_perm (combQ2A_tree_sortEnum_injective hs hl)
      (hord v.1 v.2).1 fun i ↦ combQ2A_tree_sortEnum_surj hs hl
        (((hord v.1 v.2).2 (ord v.1 i)).2 ⟨i, rfl⟩)
  refine (existsUnique_congr fun σ ↦ ?_).1 (combQ2A_tree_existsUnique_pi _ key)
  constructor
  · intro h v hv
    funext i
    rw [combQ2A_tree_ord_tri σ hv, h ⟨v, hv⟩ i]
  · intro h v i
    rw [h v.1 v.2, combQ2A_tree_ord_tri σ v.2]

/-- **G1(c): every ordered partition belongs to a unique local-order family** (l.2753). Every
integer time assignment `T` (for an ordered partition: the index of the block of each edge)
realises, with ties broken by the distinct labels, the local orders of exactly one family
`σ`. -/
theorem combQ2A_tree_existsUnique_family (hlab : Set.InjOn lab J) (T : Bond → ℤ) :
    ∃! σ : combA_trivalent J S → Equiv.Perm (Fin 3),
      combQ2A_tree_Realises J S (combQ2A_tree_ord J S lab σ) lab T := by
  have key : ∀ v : combA_trivalent J S, ∃! π : Equiv.Perm (Fin 3),
      StrictMono ((fun j ↦ toLex (T (combQ2A_tree_sortEnum (combA_incident J v.1) lab j),
        lab (combQ2A_tree_sortEnum (combA_incident J v.1) lab j))) ∘ π) := by
    intro v
    have hs := combQ2A_tree_card_incident v.2
    have hl := combQ2A_tree_injOn_incident hlab v.1
    refine combQ2A_tree_existsUnique_sort fun i j h ↦ ?_
    have h2 : lab (combQ2A_tree_sortEnum (combA_incident J v.1) lab i) =
        lab (combQ2A_tree_sortEnum (combA_incident J v.1) lab j) :=
      congrArg (fun x ↦ (ofLex x).2) h
    exact (combQ2A_tree_sortEnum_strictMono hs hl).injective h2
  refine (existsUnique_congr fun σ ↦ ?_).1 (combQ2A_tree_existsUnique_pi _ key)
  constructor
  · intro h v hv
    have := h ⟨v, hv⟩
    simpa only [combQ2A_tree_ord_tri σ hv, Function.comp_def] using this
  · intro h v
    have := h v.1 v.2
    simpa only [combQ2A_tree_ord_tri σ v.2, Function.comp_def, Subtype.coe_eta] using this

/-- **G1(c), intrinsic form.** For every integer time assignment `T` there is a family of local
orders realised by `T` with ties broken by labels, and two such families agree at every
trivalent vertex. -/
theorem combQ2A_tree_existsUnique_localOrder (hlab : Set.InjOn lab J) (T : Bond → ℤ) :
    (∃ ord, combQA_IsLocalOrder J S ord ∧ combQ2A_tree_Realises J S ord lab T) ∧
      ∀ ord₁ ord₂, combQA_IsLocalOrder J S ord₁ → combQA_IsLocalOrder J S ord₂ →
        combQ2A_tree_Realises J S ord₁ lab T → combQ2A_tree_Realises J S ord₂ lab T →
          ∀ v ∈ combA_trivalent J S, ord₁ v = ord₂ v := by
  obtain ⟨σ, hσ, hu⟩ := combQ2A_tree_existsUnique_family (S := S) hlab T
  refine ⟨⟨_, combQ2A_tree_isLocalOrder hlab σ, hσ⟩, fun o₁ o₂ h₁ h₂ hr₁ hr₂ v hv ↦ ?_⟩
  obtain ⟨σ₁, hσ₁, -⟩ := combQ2A_tree_family_param hlab h₁
  obtain ⟨σ₂, hσ₂, -⟩ := combQ2A_tree_family_param hlab h₂
  have hR : ∀ (o : Site → Fin 3 → Bond) (τ : combA_trivalent J S → Equiv.Perm (Fin 3)),
      (∀ v ∈ combA_trivalent J S, o v = combQ2A_tree_ord J S lab τ v) →
        combQ2A_tree_Realises J S o lab T →
          combQ2A_tree_Realises J S (combQ2A_tree_ord J S lab τ) lab T := by
    intro o τ ho hr w hw
    rw [← ho w hw]
    exact hr w hw
  have e₁ := hu σ₁ (hR o₁ σ₁ hσ₁ hr₁)
  have e₂ := hu σ₂ (hR o₂ σ₂ hσ₂ hr₂)
  rw [hσ₁ v hv, hσ₂ v hv, e₁, e₂]

end Families

/-! ### Products over the comparison arcs -/

/-- A product over the comparison arcs is the product over the trivalent vertices `v` of the
factors of the two arcs `ord v 0 → ord v 1` and `ord v 1 → ord v 2`. -/
theorem combQ2A_tree_prod_arcs {M : Type*} [CommMonoid M] {J : Finset Bond} {S : Finset Site}
    {ord : Site → Fin 3 → Bond} (hord : combQA_IsLocalOrder J S ord) (F : Bond × Bond → M) :
    ∏ a ∈ combQA_arcs J S ord, F a =
      ∏ v ∈ combA_trivalent J S, (F (ord v 0, ord v 1) * F (ord v 1, ord v 2)) := by
  classical
  unfold combQA_arcs
  rw [Finset.prod_union, Finset.prod_image, Finset.prod_image, Finset.prod_mul_distrib]
  · intro v hv w hw h
    simp only [Prod.mk.injEq] at h
    exact (combQA_ord_index_eq hord (Finset.mem_coe.1 hv) (Finset.mem_coe.1 hw) (by decide)
      h.1 h.2).1
  · intro v hv w hw h
    simp only [Prod.mk.injEq] at h
    exact (combQA_ord_index_eq hord (Finset.mem_coe.1 hv) (Finset.mem_coe.1 hw) (by decide)
      h.1 h.2).1
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha1
    obtain ⟨w, hw, h⟩ := Finset.mem_image.1 ha2
    simp only [Prod.mk.injEq] at h
    exact absurd (combQA_ord_index_eq hord hw hv (by decide) h.1 h.2).2.1 (by decide)

/-- The arc factor `U_a^{ε_a} / (1 - U_a)` of the specialisation `v_e = ζ^{α_e}` of the local
orders `ord`, with `U_a` the product over the arc cut. -/
noncomputable def combQ2A_tree_arcFactor (J : Finset Bond) (S : Finset Site)
    (ord : Site → Fin 3 → Bond) (lab : Bond → ℤ) (ζ : ℂ) (a : Bond × Bond) : ℂ :=
  (∏ z ∈ combQA_arcCut J S ord a.1 a.2, ζ ^ combQA_alpha J S ord z) ^ combQ2A_tree_eps lab a /
    (1 - ∏ z ∈ combQA_arcCut J S ord a.1 a.2, ζ ^ combQA_alpha J S ord z)

/-- The local variables `u_a = ζ^{t_a}`, `t_a = (b_a + 1)/2`, at a vertex `v`, indexed by the
label ranks of the bonds at `v`. -/
noncomputable def combQ2A_tree_u (J : Finset Bond) (lab : Bond → ℤ) (ζ : ℂ) (v : Site)
    (p : Fin 3) : ℂ :=
  ζ ^ (((combA_branch J v (combQ2A_tree_sortEnum (combA_incident J v) lab p)).card + 1) / 2)

/-- **The two arc factors at a vertex** (l.2742-2747, l.2757-2763). For `v_e = ζ^{α_e}`, `ζ` a
primitive `r`-th root of unity, and the family attached to `σ`, the factors of the arcs
`e_i → e_j` and `e_j → e_k` at a trivalent vertex with local order `(i, j, k) = σ_v` (label
ranks) multiply to the summand of `aniso:six-orders`:
`u_i^{1_{i>j}}/(1 - u_i) · u_k^{-1_{j>k}}/(1 - u_k⁻¹)`, `u = ζ^{t}`. -/
theorem combQ2A_tree_arc_factor {J : Finset Bond} {S : Finset Site} {r : ℕ}
    (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {lab : Bond → ℤ}
    (hlab : Set.InjOn lab J) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    (σ : combA_trivalent J S → Equiv.Perm (Fin 3)) {v : Site} (hv : v ∈ combA_trivalent J S) :
    combQ2A_tree_arcFactor J S (combQ2A_tree_ord J S lab σ) lab ζ
        (combQ2A_tree_ord J S lab σ v 0, combQ2A_tree_ord J S lab σ v 1) *
      combQ2A_tree_arcFactor J S (combQ2A_tree_ord J S lab σ) lab ζ
        (combQ2A_tree_ord J S lab σ v 1, combQ2A_tree_ord J S lab σ v 2) =
      combQA_sixTerm (combQ2A_tree_u J lab ζ v) (σ ⟨v, hv⟩ 0) (σ ⟨v, hv⟩ 1) (σ ⟨v, hv⟩ 2) := by
  have hord := combQ2A_tree_isLocalOrder (S := S) hlab σ
  obtain ⟨h01, h12⟩ := combQA_arc_weight hJ hS hdeg hord hv hζ
  have hs := combQ2A_tree_card_incident hv
  have hl := combQ2A_tree_injOn_incident hlab v
  have hmono := combQ2A_tree_sortEnum_strictMono hs hl
  have he : ∀ i j : Fin 3, combQ2A_tree_eps lab
      (combQ2A_tree_ord J S lab σ v i, combQ2A_tree_ord J S lab σ v j) =
        if σ ⟨v, hv⟩ j < σ ⟨v, hv⟩ i then 1 else 0 := by
    intro i j
    rw [combQ2A_tree_eps, combQ2A_tree_ord_tri σ hv, combQ2A_tree_ord_tri σ hv]
    simp only [hmono.lt_iff_lt]
  unfold combQ2A_tree_arcFactor combQA_sixTerm combQ2A_tree_u
  simp only [he]
  rw [h01, h12]
  simp only [combQ2A_tree_ord_tri σ hv]

/-- **G1(d): the local sum at a trivalent vertex** (l.2757-2781). With `u_a = ζ^{t_a(v)}`:
`u₁u₂u₃ = ζ^{r+1} = ζ`, and the sum of the summands of `aniso:six-orders` over the six local
orders is `-2(1 - ζ) / ∏_{b at v} (1 - ζ^{t_b(v)})`. -/
theorem combQ2A_tree_local_sum {J : Finset Bond} {S : Finset Site} {r : ℕ}
    (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r)
    (hdeg : ∀ v ∈ S, bondDegree J v = 1 ∨ bondDegree J v = 3) {lab : Bond → ℤ}
    (hlab : Set.InjOn lab J) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) {v : Site}
    (hv : v ∈ combA_trivalent J S) :
    combQ2A_tree_u J lab ζ v 0 * combQ2A_tree_u J lab ζ v 1 * combQ2A_tree_u J lab ζ v 2 = ζ ∧
      ∑ π : Equiv.Perm (Fin 3), combQA_sixTerm (combQ2A_tree_u J lab ζ v) (π 0) (π 1) (π 2) =
        -2 * (1 - ζ) / ∏ b ∈ combA_incident J v,
          (1 - ζ ^ (((combA_branch J v b).card + 1) / 2)) := by
  have hs := combQ2A_tree_card_incident hv
  have hl := combQ2A_tree_injOn_incident hlab v
  have hdeg3 : ∀ v ∈ S, bondDegree J v ≤ 3 := fun v hv ↦ by
    rcases hdeg v hv with h | h <;> omega
  obtain ⟨hb, hsum⟩ := combA_branch_t_bounds hJ hS hdeg3 hv
  have hmem := fun p ↦ (combQ2A_tree_sortEnum_spec hs hl p).1
  have hr : 2 ≤ r := by
    obtain ⟨b, hb0⟩ : (combA_incident J v).Nonempty := Finset.card_pos.1 (by omega)
    have := hb b hb0
    omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h0 : ∀ p, combQ2A_tree_u J lab ζ v p ≠ 0 := fun p ↦ pow_ne_zero _ hζ0
  have h1 : ∀ p, combQ2A_tree_u J lab ζ v p ≠ 1 := by
    intro p
    obtain ⟨-, hlo, hhi⟩ := hb _ (hmem p)
    exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hprod : combQ2A_tree_u J lab ζ v 0 * combQ2A_tree_u J lab ζ v 1 *
      combQ2A_tree_u J lab ζ v 2 = ζ := by
    have h := combQ2A_tree_prod_sortEnum hs hl
      (fun b ↦ ζ ^ (((combA_branch J v b).card + 1) / 2))
    rw [Finset.prod_pow_eq_pow_sum, hsum, Fin.prod_univ_three] at h
    unfold combQ2A_tree_u
    rw [← h, pow_succ, hζ.pow_eq_one, one_mul]
  refine ⟨hprod, ?_⟩
  rw [combQA_six_orders _ h0 h1, hprod]
  congr 1
  rw [combQ2A_tree_prod_sortEnum hs hl, Fin.prod_univ_three]
  rfl

end Ising3D
