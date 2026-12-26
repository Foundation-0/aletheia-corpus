import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Component interpolation: the region `x, y ≥ 1`, `(x - 1) (y - 1) < 2`

This module proves part of `results/random-cluster-regular/`. `log_Wz_limit` gives the limit of
`|V|⁻¹ log` of `E ∏_X (1 + c)` for `-1 < c < 1` on locally tree-like regular graphs, following the
component interpolation of `pressure.md`. `log_limit_closed` deduces that
`|V|⁻¹ log T(G; x, y)` converges for `x ≥ 1`, `y ≥ 1` with `(x - 1) (y - 1) < 2`; the boundary
lines `x = 1` and `y = 1` are reached by monotonicity of the polynomial in `x` and `y`.
The module also contains the definitions `tutteValue` and `shortFraction`.
-/

open Filter SimpleGraph Finset
open scoped Classical Topology

set_option linter.unusedSectionVars false

namespace RandomClusterRegular

/-! ## Components of a spanning subgraph -/

section Comp

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The graph with edge set `A`. -/
abbrev gr (A : Finset (Sym2 V)) : SimpleGraph V := fromEdgeSet (A : Set (Sym2 V))

/-- The vertex set of the component of `u` in `(V, A)`. -/
noncomputable def comp (A : Finset (Sym2 V)) (u : V) : Finset V :=
  univ.filter fun v => (gr A).Reachable u v

/-- The vertex sets of the components meeting `U`. -/
noncomputable def comps (A : Finset (Sym2 V)) (U : Finset V) : Finset (Finset V) :=
  U.image (comp A)

@[simp] lemma mem_comp {A : Finset (Sym2 V)} {u v : V} :
    v ∈ comp A u ↔ (gr A).Reachable u v := by simp [comp]

lemma self_mem_comp (A : Finset (Sym2 V)) (u : V) : u ∈ comp A u := by simp

lemma comp_eq_iff {A : Finset (Sym2 V)} {u v : V} :
    comp A u = comp A v ↔ (gr A).Reachable u v := by
  constructor
  · intro h
    have : v ∈ comp A u := by rw [h]; exact self_mem_comp A v
    simpa using this
  · intro h
    ext w
    simp only [mem_comp]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

lemma comp_of_mem_comps {A : Finset (Sym2 V)} {U : Finset V} {X : Finset V}
    (hX : X ∈ comps A U) {x : V} (hx : x ∈ X) : X = comp A x := by
  obtain ⟨u, _, rfl⟩ := mem_image.1 hX
  exact comp_eq_iff.2 (mem_comp.1 hx)

lemma comps_pos {A : Finset (Sym2 V)} {U X : Finset V} (hX : X ∈ comps A U) : 1 ≤ X.card := by
  obtain ⟨u, _, rfl⟩ := mem_image.1 hX
  exact card_pos.2 ⟨u, self_mem_comp A u⟩

lemma comps_pairwiseDisjoint (A : Finset (Sym2 V)) (U : Finset V) :
    (comps A U : Set (Finset V)).PairwiseDisjoint id := by
  intro X hX Y hY h
  refine Finset.disjoint_left.2 fun x hxX hxY => h ?_
  rw [comp_of_mem_comps hX hxX, comp_of_mem_comps hY hxY]

lemma sum_comps_card (A : Finset (Sym2 V)) (F : Finset V → ℝ) :
    ∑ v, F (comp A v) = ∑ X ∈ comps A univ, (X.card : ℝ) * F X := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := comps A univ) (g := comp A)
    (fun v _ => mem_image_of_mem _ (mem_univ v))]
  refine sum_congr rfl fun X hX => ?_
  have : univ.filter (fun v => comp A v = X) = X := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro rfl
      exact self_mem_comp A v
    · intro hv
      exact (comp_of_mem_comps hX hv).symm
  rw [this, sum_congr rfl (g := fun _ => F X), sum_const, nsmul_eq_mul]
  intro v hv
  rw [← comp_of_mem_comps hX hv]

end Comp

/-! ## Weighted sums over edge subsets -/

section Sums

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The product weight of the subset `A` of `E`. -/
noncomputable def wt {α : Type*} [DecidableEq α] (p : ℝ) (E A : Finset α) : ℝ :=
  p ^ A.card * (1 - p) ^ (E \ A).card

lemma wt_pos {α : Type*} [DecidableEq α] {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (E A : Finset α) :
    0 < wt p E A := mul_pos (pow_pos h0 _) (pow_pos (by linarith) _)

lemma sum_wt {α : Type*} [DecidableEq α] (p : ℝ) (E : Finset α) :
    ∑ A ∈ E.powerset, wt p E A = 1 := by
  have h := sum_pow_mul_eq_add_pow p (1 - p) E
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [← h]
  refine sum_congr rfl fun A hA => ?_
  rw [wt, card_sdiff_of_subset (mem_powerset.1 hA)]

lemma sum_powerset_union' {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {s t : Finset α} (h : Disjoint s t) (f : Finset α → M) :
    ∑ A ∈ (s ∪ t).powerset, f A = ∑ B ∈ s.powerset, ∑ C ∈ t.powerset, f (B ∪ C) := by
  rw [← sum_product' s.powerset t.powerset fun B C => f (B ∪ C)]
  refine sum_nbij' (fun A => (A ∩ s, A ∩ t)) (fun P => P.1 ∪ P.2) ?_ ?_ ?_ ?_ ?_
  · intro A _
    simp [inter_subset_right]
  · intro P hP
    simp only [mem_product, mem_powerset] at hP ⊢
    exact union_subset_union hP.1 hP.2
  · intro A hA
    simp only [mem_powerset] at hA
    simp only [← inter_union_distrib_left]
    exact inter_eq_left.2 hA
  · rintro ⟨B, C⟩ hP
    simp only [mem_product, mem_powerset] at hP
    refine Prod.ext ?_ ?_
    · ext x
      have h1 := @hP.1 x
      have h2 := @hP.2 x
      have : x ∈ s → x ∉ t := fun h1 => Finset.disjoint_left.1 h h1
      simp only [mem_inter, mem_union]
      tauto
    · ext x
      have h1 := @hP.1 x
      have h2 := @hP.2 x
      have : x ∈ s → x ∉ t := fun h1 => Finset.disjoint_left.1 h h1
      simp only [mem_inter, mem_union]
      tauto
  · intro A hA
    simp only [mem_powerset] at hA
    simp only [← inter_union_distrib_left]
    rw [inter_eq_left.2 hA]

lemma wt_union {α : Type*} [DecidableEq α] (p : ℝ) {s t B C : Finset α} (h : Disjoint s t)
    (hB : B ⊆ s) (hC : C ⊆ t) : wt p (s ∪ t) (B ∪ C) = wt p s B * wt p t C := by
  have hBC : Disjoint B C := h.mono hB hC
  have e : (s ∪ t) \ (B ∪ C) = (s \ B) ∪ (t \ C) := by
    ext x
    have h1 := @hB x
    have h2 := @hC x
    have : x ∈ s → x ∉ t := fun h1 => Finset.disjoint_left.1 h h1
    simp only [Finset.mem_sdiff, mem_union]
    tauto
  have hd : Disjoint (s \ B) (t \ C) := h.mono sdiff_subset sdiff_subset
  rw [wt, wt, wt, e, card_union_of_disjoint hBC, card_union_of_disjoint hd, pow_add, pow_add]
  ring

/-- Summing the edges at a deleted vertex factorizes over disjoint blocks. -/
lemma sum_star {p : ℝ} (C : Finset (Finset V)) (hC : (C : Set (Finset V)).PairwiseDisjoint id)
    (α β : Finset V → ℝ) :
    ∀ N : Finset V, N ⊆ C.biUnion id →
      ∑ S ∈ N.powerset, wt p N S * ∏ X ∈ C, (if Disjoint X S then α X else β X)
        = ∏ X ∈ C, ((1 - p) ^ (N ∩ X).card * α X + (1 - (1 - p) ^ (N ∩ X).card) * β X) := by
  induction C using Finset.induction_on with
  | empty =>
    intro N hN
    have : N = ∅ := by simpa using hN
    subst this
    simp [wt]
  | insert X0 C hX0 ih =>
    intro N hN
    have hC' : (C : Set (Finset V)).PairwiseDisjoint id :=
      hC.subset (by simp)
    have hdisj : ∀ X ∈ C, Disjoint X0 X := fun X hX =>
      hC (by simp) (by simp [hX]) (fun h => hX0 (h ▸ hX))
    have hsplit : N = (N ∩ X0) ∪ (N \ X0) := by
      rw [union_comm, sdiff_union_inter]
    have hd : Disjoint (N ∩ X0) (N \ X0) :=
      Finset.disjoint_left.2 fun x h1 h2 => (Finset.mem_sdiff.1 h2).2 (mem_inter.1 h1).2
    have hsub : N \ X0 ⊆ C.biUnion id := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      have := hN hx.1
      rw [biUnion_insert, mem_union] at this
      exact this.resolve_left hx.2
    have key : ∀ T ∈ (N ∩ X0).powerset, ∀ S ∈ (N \ X0).powerset,
        wt p N (T ∪ S) * ∏ X ∈ insert X0 C, (if Disjoint X (T ∪ S) then α X else β X)
          = (wt p (N ∩ X0) T * (if T = ∅ then α X0 else β X0)) *
            (wt p (N \ X0) S * ∏ X ∈ C, (if Disjoint X S then α X else β X)) := by
      intro T hT S hS
      rw [mem_powerset] at hT hS
      have h1 : wt p N (T ∪ S) = wt p (N ∩ X0) T * wt p (N \ X0) S := by
        conv_lhs => rw [hsplit]
        exact wt_union p hd hT hS
      have h2 : Disjoint X0 (T ∪ S) ↔ T = ∅ := by
        constructor
        · intro h
          refine eq_empty_of_forall_notMem fun x hx => ?_
          exact Finset.disjoint_left.1 h (mem_inter.1 (hT hx)).2 (mem_union_left _ hx)
        · rintro rfl
          rw [empty_union]
          exact Finset.disjoint_left.2 fun x hx hxS => (Finset.mem_sdiff.1 (hS hxS)).2 hx
      have h3 : ∀ X ∈ C, (Disjoint X (T ∪ S) ↔ Disjoint X S) := by
        intro X hX
        rw [disjoint_union_right]
        refine and_iff_right (Finset.disjoint_left.2 fun x hx hxT => ?_)
        exact Finset.disjoint_left.1 (hdisj X hX) (mem_inter.1 (hT hxT)).2 hx
      rw [prod_insert hX0, h1]
      have h4 : ∏ X ∈ C, (if Disjoint X (T ∪ S) then α X else β X)
          = ∏ X ∈ C, (if Disjoint X S then α X else β X) :=
        prod_congr rfl fun X hX => by simp only [h3 X hX]
      rw [h4]
      simp only [h2]
      ring
    have hsum0 : ∑ T ∈ (N ∩ X0).powerset, wt p (N ∩ X0) T * (if T = ∅ then α X0 else β X0)
        = (1 - p) ^ (N ∩ X0).card * α X0 + (1 - (1 - p) ^ (N ∩ X0).card) * β X0 := by
      have e : ∀ T ∈ (N ∩ X0).powerset,
          wt p (N ∩ X0) T * (if T = ∅ then α X0 else β X0)
            = wt p (N ∩ X0) T * β X0
              + (if T = ∅ then wt p (N ∩ X0) T * (α X0 - β X0) else 0) := by
        intro T _
        split <;> ring
      rw [sum_congr rfl e, sum_add_distrib, ← sum_mul, sum_wt, sum_ite_eq' (N ∩ X0).powerset,
        ite_eq_left (empty_mem_powerset _)]
      simp only [wt, card_empty, pow_zero, sdiff_empty, one_mul]
      ring
    have hrest : ∀ X ∈ C, (N \ X0) ∩ X = N ∩ X := by
      intro X hX
      ext x
      have : x ∈ X0 → x ∉ X := fun h1 => Finset.disjoint_left.1 (hdisj X hX) h1
      simp only [mem_inter, Finset.mem_sdiff]
      tauto
    calc ∑ S ∈ N.powerset, wt p N S * ∏ X ∈ insert X0 C, (if Disjoint X S then α X else β X)
        = ∑ T ∈ (N ∩ X0).powerset, ∑ S ∈ (N \ X0).powerset,
            wt p N (T ∪ S) * ∏ X ∈ insert X0 C, (if Disjoint X (T ∪ S) then α X else β X) := by
          have := sum_powerset_union' hd
            (fun S => wt p N S * ∏ X ∈ insert X0 C, (if Disjoint X S then α X else β X))
          rw [← hsplit] at this
          exact this
      _ = (∑ T ∈ (N ∩ X0).powerset, wt p (N ∩ X0) T * (if T = ∅ then α X0 else β X0)) *
            ∑ S ∈ (N \ X0).powerset,
              wt p (N \ X0) S * ∏ X ∈ C, (if Disjoint X S then α X else β X) := by
          rw [sum_mul_sum]
          exact sum_congr rfl fun T hT => sum_congr rfl fun S hS => key T hT S hS
      _ = _ := by
          rw [hsum0, ih hC' _ hsub, prod_insert hX0]
          congr 1
          exact prod_congr rfl fun X hX => by rw [hrest X hX]

/-- The expectation over edge subsets of the product of the component factors. -/
noncomputable def Z (p : ℝ) (E : Finset (Sym2 V)) (U : Finset V) (g : Finset V → ℝ) : ℝ :=
  ∑ A ∈ E.powerset, wt p E A * ∏ X ∈ comps A U, g X

/-- Product of the factors of the components other than that of `v`. -/
noncomputable def others (A : Finset (Sym2 V)) (U : Finset V) (g : Finset V → ℝ) (v : V) : ℝ :=
  ∏ X ∈ (comps A U).erase (comp A v), g X

noncomputable def Z0 (p : ℝ) (E : Finset (Sym2 V)) (U : Finset V) (g : Finset V → ℝ) (v : V) :
    ℝ := ∑ A ∈ E.powerset, wt p E A * others A U g v

noncomputable def Z1 (p z : ℝ) (E : Finset (Sym2 V)) (U : Finset V) (g : Finset V → ℝ) (v : V) :
    ℝ := ∑ A ∈ E.powerset, wt p E A * (others A U g v * z ^ (comp A v).card)

lemma Z_eq_Z0_add {p z a : ℝ} {E : Finset (Sym2 V)} {U : Finset V} {g : Finset V → ℝ} {v : V}
    (hv : v ∈ U) (hg : ∀ X, v ∈ X → g X = 1 + a * z ^ X.card) :
    Z p E U g = Z0 p E U g v + a * Z1 p z E U g v := by
  rw [Z, Z0, Z1, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  have hmem : comp A v ∈ comps A U := mem_image_of_mem _ hv
  rw [← mul_prod_erase _ _ hmem, hg _ (self_mem_comp A v), others]
  ring

/-! ## Deleting a vertex -/

/-- The neighbours of `v` in the edge set `E`. -/
noncomputable def nbr (E : Finset (Sym2 V)) (v : V) : Finset V :=
  univ.filter fun u => (gr E).Adj v u

/-- The edges of `E` not touching `v`. -/
noncomputable def del (E : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) :=
  E.filter fun e => v ∉ e

lemma mem_nbr {E : Finset (Sym2 V)} {u v : V} : u ∈ nbr E v ↔ s(v, u) ∈ E ∧ v ≠ u := by
  simp [nbr]

lemma del_adj {E : Finset (Sym2 V)} {v a b : V} :
    (gr (del E v)).Adj a b ↔ (gr E).Adj a b ∧ a ≠ v ∧ b ≠ v := by
  simp only [fromEdgeSet_adj, del, coe_filter, Set.mem_ofPred_eq, Sym2.mem_iff, not_or, mem_coe]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, h4⟩, fun h => h2 h.symm, fun h => h3 h.symm⟩
  · rintro ⟨⟨h1, h4⟩, h2, h3⟩
    exact ⟨⟨h1, fun h => h2 h.symm, fun h => h3 h.symm⟩, h4⟩

lemma not_reach_iso {A : Finset (Sym2 V)} {v x : V} (hA : ∀ e ∈ A, v ∉ e)
    (h : (gr A).Reachable v x) : x = v := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hadj ih =>
    subst ih
    exact absurd (Sym2.mem_mk_left _ _) (hA _ ((fromEdgeSet_adj _).1 hadj).1)

section Delete

variable {A : Finset (Sym2 V)} {v : V} {S : Finset V}

/-- Edge set obtained by joining `v` to the vertices of `S`. -/
noncomputable def joinv (A : Finset (Sym2 V)) (v : V) (S : Finset V) : Finset (Sym2 V) :=
  A ∪ S.image fun u => s(v, u)

/-- The component of `v` after joining. -/
noncomputable def Cv (A : Finset (Sym2 V)) (v : V) (S : Finset V) : Finset V :=
  insert v (S.biUnion (comp A))

lemma reach_joinv (hA : ∀ e ∈ A, v ∉ e) (hS : v ∉ S) (x y : V) :
    (gr (joinv A v S)).Reachable x y ↔
      (gr A).Reachable x y ∨ (x ∈ Cv A v S ∧ y ∈ Cv A v S) := by
  have hmono : gr A ≤ gr (joinv A v S) :=
    fromEdgeSet_mono (by exact_mod_cast subset_union_left)
  have hv : ∀ x ∈ Cv A v S, (gr (joinv A v S)).Reachable v x := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · rfl
    obtain ⟨u, hu, hux⟩ := mem_biUnion.1 hx
    have hadj : (gr (joinv A v S)).Adj v u := by
      rw [fromEdgeSet_adj]
      refine ⟨mem_coe.2 (mem_union_right _ (mem_image_of_mem _ hu)), ?_⟩
      rintro rfl
      exact hS hu
    exact hadj.reachable.trans ((mem_comp.1 hux).mono hmono)
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl (Reachable.refl _)
    | @tail b c _ hadj ih =>
      rw [fromEdgeSet_adj] at hadj
      obtain ⟨he, hne⟩ := hadj
      rcases mem_union.1 (mem_coe.1 he) with he | he
      · have hbc : (gr A).Reachable b c :=
          Adj.reachable ((fromEdgeSet_adj _).2 ⟨mem_coe.2 he, hne⟩)
        rcases ih with ih | ⟨h1, h2⟩
        · exact Or.inl (ih.trans hbc)
        refine Or.inr ⟨h1, ?_⟩
        rcases mem_insert.1 h2 with h2 | h2
        · exact absurd (h2 ▸ Sym2.mem_mk_left b c) (hA _ he)
        · obtain ⟨u, hu, hub⟩ := mem_biUnion.1 h2
          exact mem_insert_of_mem (mem_biUnion.2 ⟨u, hu, mem_comp.2 ((mem_comp.1 hub).trans hbc)⟩)
      · obtain ⟨u, hu, hue⟩ := mem_image.1 he
        have huC : u ∈ Cv A v S :=
          mem_insert_of_mem (mem_biUnion.2 ⟨u, hu, self_mem_comp A u⟩)
        have hvC : v ∈ Cv A v S := mem_insert_self _ _
        have hbc : (b = v ∨ b = u) ∧ b ∈ Cv A v S ∧ c ∈ Cv A v S := by
          rcases Sym2.eq_iff.1 hue with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨Or.inl h1.symm, h1 ▸ hvC, h2 ▸ huC⟩
          · exact ⟨Or.inr h2.symm, h2 ▸ huC, h1 ▸ hvC⟩
        obtain ⟨hb, hbC, hcC⟩ := hbc
        refine Or.inr ⟨?_, hcC⟩
        rcases ih with ih | ⟨h1, _⟩
        · rcases hb with hb | hb
          · rw [hb] at ih
            rw [not_reach_iso hA ih.symm]
            exact hvC
          · rw [hb] at ih
            exact mem_insert_of_mem (mem_biUnion.2 ⟨u, hu, mem_comp.2 ih.symm⟩)
        · exact h1
  · rintro (h | ⟨h1, h2⟩)
    · exact h.mono hmono
    · exact (hv x h1).symm.trans (hv y h2)

variable {U : Finset V}

lemma comp_joinv_of_mem (hA : ∀ e ∈ A, v ∉ e) (hS : v ∉ S) {x : V} (hx : x ∈ Cv A v S) :
    comp (joinv A v S) x = Cv A v S := by
  ext y
  rw [mem_comp, reach_joinv hA hS]
  constructor
  · rintro (h | ⟨_, h⟩)
    · rcases mem_insert.1 hx with h1 | h1
      · rw [h1] at h
        rw [not_reach_iso hA h]
        exact mem_insert_self _ _
      · obtain ⟨u, hu, hux⟩ := mem_biUnion.1 h1
        exact mem_insert_of_mem (mem_biUnion.2 ⟨u, hu, mem_comp.2 ((mem_comp.1 hux).trans h)⟩)
    · exact h
  · exact fun h => Or.inr ⟨hx, h⟩

lemma comp_joinv_of_notMem (hA : ∀ e ∈ A, v ∉ e) (hS : v ∉ S) {x : V} (hx : x ∉ Cv A v S) :
    comp (joinv A v S) x = comp A x := by
  ext y
  rw [mem_comp, mem_comp, reach_joinv hA hS]
  exact ⟨fun h => h.resolve_right fun h' => hx h'.1, Or.inl⟩

lemma mem_Cv_iff {x : V} (hxv : x ≠ v) : x ∈ Cv A v S ↔ ¬ Disjoint (comp A x) S := by
  rw [Cv, mem_insert, or_iff_right hxv, mem_biUnion, not_disjoint_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u, mem_comp.2 (mem_comp.1 h).symm, hu⟩
  · rintro ⟨u, h, hu⟩
    exact ⟨u, hu, mem_comp.2 (mem_comp.1 h).symm⟩

/-- The product over the other components, and the size of the component of `v`, after
joining `v` to `S`. -/
lemma others_joinv (hA : ∀ e ∈ A, v ∉ e) (hSU : S ⊆ U)
    (hS : v ∉ S) (g : Finset V → ℝ) (z : ℝ) :
    others (joinv A v S) U g v
        = ∏ X ∈ comps A (U.erase v), (if Disjoint X S then g X else 1) ∧
      z ^ (comp (joinv A v S) v).card
        = z * ∏ X ∈ comps A (U.erase v), (if Disjoint X S then 1 else z ^ X.card) := by
  have hcv : comp (joinv A v S) v = Cv A v S :=
    comp_joinv_of_mem hA hS (mem_insert_self _ _)
  have hnv : ∀ X ∈ comps A (U.erase v), v ∉ X := by
    intro X hX hvX
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hX
    exact (mem_erase.1 hu).1 (not_reach_iso hA (mem_comp.1 hvX).symm)
  have herase : (comps (joinv A v S) U).erase (comp (joinv A v S) v)
      = (comps A (U.erase v)).filter (fun X => Disjoint X S) := by
    rw [hcv]
    ext X
    simp only [mem_erase, mem_filter, comps, mem_image]
    constructor
    · rintro ⟨hne, x, hx, rfl⟩
      have hxC : x ∉ Cv A v S := fun h => hne (comp_joinv_of_mem hA hS h)
      have hxv : x ≠ v := fun h => hxC (h ▸ mem_insert_self _ _)
      rw [comp_joinv_of_notMem hA hS hxC]
      refine ⟨⟨x, ⟨hxv, hx⟩, rfl⟩, ?_⟩
      by_contra h
      exact hxC ((mem_Cv_iff hxv).2 h)
    · rintro ⟨⟨x, ⟨hxv, hx⟩, rfl⟩, hd⟩
      have hxC : x ∉ Cv A v S := fun h => (mem_Cv_iff hxv).1 h hd
      refine ⟨fun h => hxC (h ▸ self_mem_comp A x), x, hx, comp_joinv_of_notMem hA hS hxC⟩
  constructor
  · rw [others, herase, prod_filter]
  · have hCv : Cv A v S
        = insert v (((comps A (U.erase v)).filter (fun X => ¬ Disjoint X S)).biUnion id) := by
      rw [Cv]
      refine congrArg (insert v) ?_
      ext y
      simp only [mem_biUnion, mem_filter, comps, mem_image, id]
      constructor
      · rintro ⟨u, hu, huy⟩
        have huv : u ≠ v := fun h => hS (h ▸ hu)
        exact ⟨comp A u, ⟨⟨u, mem_erase.2 ⟨huv, hSU hu⟩, rfl⟩,
          not_disjoint_iff.2 ⟨u, self_mem_comp A u, hu⟩⟩, huy⟩
      · rintro ⟨X, ⟨⟨x, _, rfl⟩, hd⟩, hy⟩
        obtain ⟨u, hu1, hu2⟩ := not_disjoint_iff.1 hd
        exact ⟨u, hu2, mem_comp.2 ((mem_comp.1 hu1).symm.trans (mem_comp.1 hy))⟩
    have hnot : v ∉ ((comps A (U.erase v)).filter (fun X => ¬ Disjoint X S)).biUnion id := by
      rw [mem_biUnion]
      rintro ⟨X, hX, hvX⟩
      exact hnv X (mem_filter.1 hX).1 hvX
    rw [hcv, hCv, card_insert_of_notMem hnot, card_biUnion
      ((comps_pairwiseDisjoint A (U.erase v)).subset (by rw [coe_filter]; exact fun X hX => hX.1)), pow_succ']
    congr 1
    simp only [id]
    rw [← prod_pow_eq_pow_sum, prod_filter]
    exact prod_congr rfl fun X _ => by split <;> simp_all

end Delete

/-- Deleting the vertex `v`: a general identity for sums rooted at `v`. -/
lemma root_split {p : ℝ} {E : Finset (Sym2 V)} {U : Finset V} {v : V}
    (hE : ∀ e ∈ E, ∀ y ∈ e, y ∈ U) (hloop : ∀ e ∈ E, ¬ e.IsDiag)
    (F : Finset (Sym2 V) → ℝ) (c0 : ℝ) (a b : Finset V → ℝ)
    (hF : ∀ A' ∈ (del E v).powerset, ∀ S ∈ (nbr E v).powerset,
      F (joinv A' v S) = c0 * ∏ X ∈ comps A' (U.erase v), (if Disjoint X S then a X else b X)) :
    ∑ A ∈ E.powerset, wt p E A * F A
      = c0 * Z p (del E v) (U.erase v)
          (fun X => (1 - p) ^ (nbr E v ∩ X).card * a X
            + (1 - (1 - p) ^ (nbr E v ∩ X).card) * b X) := by
  set N := nbr E v with hN
  have hvN : v ∉ N := fun h => (mem_nbr.1 h).2 rfl
  have hinj : Set.InjOn (fun u => s(v, u)) (N : Set V) := by
    intro x _ y _ h
    exact Sym2.congr_right.1 h
  have hdis : Disjoint (del E v) (N.image fun u => s(v, u)) := by
    refine Finset.disjoint_left.2 fun e he h => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.1 h
    exact (mem_filter.1 he).2 (Sym2.mem_mk_left _ _)
  have hEq : E = del E v ∪ N.image (fun u => s(v, u)) := by
    ext e
    simp only [del, mem_union, mem_filter, mem_image]
    constructor
    · intro he
      by_cases h : v ∈ e
      · obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 h
        refine Or.inr ⟨u, mem_nbr.2 ⟨he, ?_⟩, rfl⟩
        exact fun h => hloop _ he (Sym2.mk_isDiag_iff.2 h)
      · exact Or.inl ⟨he, h⟩
    · rintro (⟨he, _⟩ | ⟨u, hu, rfl⟩)
      · exact he
      · exact (mem_nbr.1 hu).1
  have himg : ∀ G : Finset (Sym2 V) → ℝ,
      ∑ C ∈ (N.image fun u => s(v, u)).powerset, G C
        = ∑ S ∈ N.powerset, G (S.image fun u => s(v, u)) := by
    intro G
    rw [powerset_image, sum_image]
    intro x hx y hy h
    rw [mem_coe, mem_powerset] at hx hy
    have := congrArg (fun t : Finset (Sym2 V) => (t : Set (Sym2 V))) h
    simp only [coe_image] at this
    exact_mod_cast (Set.InjOn.image_eq_image_iff hinj (by exact_mod_cast hx)
      (by exact_mod_cast hy)).1 this
  have hwt : ∀ A' ∈ (del E v).powerset, ∀ S ∈ N.powerset,
      wt p E (joinv A' v S) = wt p (del E v) A' * wt p N S := by
    intro A' hA' S hS
    rw [mem_powerset] at hA' hS
    conv_lhs => rw [hEq]
    rw [joinv, wt_union p hdis hA' (image_subset_image hS)]
    congr 1
    rw [wt, wt, ← image_sdiff_of_injOn hinj hS,
      card_image_of_injOn (hinj.mono (by exact_mod_cast hS)),
      card_image_of_injOn (hinj.mono (by exact_mod_cast sdiff_subset))]
  calc ∑ A ∈ E.powerset, wt p E A * F A
      = ∑ A' ∈ (del E v).powerset, ∑ S ∈ N.powerset,
          wt p E (joinv A' v S) * F (joinv A' v S) := by
        rw [show E.powerset = (del E v ∪ N.image fun u => s(v, u)).powerset by rw [← hEq],
          sum_powerset_union' hdis]
        exact sum_congr rfl fun A' _ => himg _
    _ = ∑ A' ∈ (del E v).powerset, c0 * (wt p (del E v) A' *
          ∑ S ∈ N.powerset, wt p N S *
            ∏ X ∈ comps A' (U.erase v), (if Disjoint X S then a X else b X)) := by
        refine sum_congr rfl fun A' hA' => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun S hS => ?_
        rw [hwt A' hA' S hS, hF A' hA' S hS]
        ring
    _ = _ := by
        rw [Z, ← mul_sum]
        congr 1
        refine sum_congr rfl fun A' hA' => ?_
        congr 1
        refine sum_star _ (comps_pairwiseDisjoint _ _) a b N fun u hu => ?_
        have huv : u ≠ v := fun h => hvN (h ▸ hu)
        have huU : u ∈ U := hE _ (mem_nbr.1 hu).1 _ (Sym2.mem_mk_right _ _)
        exact mem_biUnion.2 ⟨comp A' u, mem_image_of_mem _ (mem_erase.2 ⟨huv, huU⟩),
          self_mem_comp _ _⟩

end Sums

/-! ## Two-sided multiplicative estimates -/

/-- `x` and `y` agree up to the factor `μ`. -/
def Close (μ x y : ℝ) : Prop := x ≤ μ * y ∧ y ≤ μ * x

lemma Close.refl {x : ℝ} (hx : 0 ≤ x) {μ : ℝ} (hμ : 1 ≤ μ) : Close μ x x :=
  ⟨le_mul_of_one_le_left hx hμ, le_mul_of_one_le_left hx hμ⟩

lemma Close.trans {μ ν x y z : ℝ} (h : Close μ x y) (h' : Close ν y z) (hμ : 0 ≤ μ)
    (hν : 0 ≤ ν) : Close (μ * ν) x z := by
  constructor
  · calc x ≤ μ * y := h.1
      _ ≤ μ * (ν * z) := mul_le_mul_of_nonneg_left h'.1 hμ
      _ = μ * ν * z := by ring
  · calc z ≤ ν * y := h'.2
      _ ≤ ν * (μ * x) := mul_le_mul_of_nonneg_left h.2 hν
      _ = μ * ν * x := by ring

lemma Close.sum {ι : Type*} {s : Finset ι} {μ : ℝ} {w f g : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, Close μ (f i) (g i)) :
    Close μ (∑ i ∈ s, w i * f i) (∑ i ∈ s, w i * g i) := by
  constructor <;> rw [mul_sum] <;> refine sum_le_sum fun i hi => ?_
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h i hi).1 (hw i hi)
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h i hi).2 (hw i hi)

lemma Close.prod_le {ι : Type*} {s : Finset ι} {μ : ℝ} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) (h : ∀ i ∈ s, Close μ (f i) (g i)) :
    Close (μ ^ s.card) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  constructor
  · rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ hf fun i hi => (h i hi).1
  · rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ hg fun i hi => (h i hi).2

/-- Factors that differ on at most `k` indices. -/
lemma Close.prod_of_bad {ι : Type*} {s D : Finset ι} {μ : ℝ} {f g : ι → ℝ} {k : ℕ}
    (hμ : 1 ≤ μ) (hD : D.card ≤ k) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i)
    (h : ∀ i ∈ s, i ∈ D → Close μ (f i) (g i)) (he : ∀ i ∈ s, i ∉ D → f i = g i) :
    Close (μ ^ k) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  have h1 : Close (μ ^ (s.filter (· ∈ D)).card) (∏ i ∈ s.filter (· ∈ D), f i)
      (∏ i ∈ s.filter (· ∈ D), g i) :=
    Close.prod_le (fun i hi => hf i (mem_filter.1 hi).1)
      (fun i hi => hg i (mem_filter.1 hi).1)
      (fun i hi => h i (mem_filter.1 hi).1 (mem_filter.1 hi).2)
  have hcard : (s.filter (· ∈ D)).card ≤ k :=
    (card_le_card fun i hi => (mem_filter.1 hi).2).trans hD
  have h2 : ∏ i ∈ s.filter (· ∉ D), f i = ∏ i ∈ s.filter (· ∉ D), g i :=
    prod_congr rfl fun i hi => he i (mem_filter.1 hi).1 (mem_filter.1 hi).2
  have hpow : μ ^ (s.filter (· ∈ D)).card ≤ μ ^ k := pow_le_pow_right₀ hμ hcard
  have hf1 : 0 ≤ ∏ i ∈ s.filter (· ∈ D), f i :=
    prod_nonneg fun i hi => hf i (mem_filter.1 hi).1
  have hg1 : 0 ≤ ∏ i ∈ s.filter (· ∈ D), g i :=
    prod_nonneg fun i hi => hg i (mem_filter.1 hi).1
  have hg2 : 0 ≤ ∏ i ∈ s.filter (· ∉ D), g i :=
    prod_nonneg fun i hi => hg i (mem_filter.1 hi).1
  rw [← prod_filter_mul_prod_filter_not s (· ∈ D) f,
    ← prod_filter_mul_prod_filter_not s (· ∈ D) g, h2]
  constructor
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h1.1.trans (mul_le_mul_of_nonneg_right hpow hg1)) hg2
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h1.2.trans (mul_le_mul_of_nonneg_right hpow hf1)) hg2

/-! ## Component factors -/

section Rec

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The component factor `1 + a_X z ^ |X|`. -/
noncomputable def fac (z : ℝ) (a : Finset V → ℝ) : Finset V → ℝ := fun X => 1 + a X * z ^ X.card

lemma one_sub_le_fac {z α : ℝ} {n : ℕ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hn : 1 ≤ n) (hα : -1 ≤ α) :
    1 - z ≤ 1 + α * z ^ n := by
  have h1 : z ^ n ≤ z := by
    simpa using pow_le_pow_of_le_one hz0 hz1 hn
  have h2 := mul_le_mul_of_nonneg_right hα (pow_nonneg hz0 n)
  linarith

lemma fac_close {z α β K : ℝ} {n R : ℕ} (hz0 : 0 ≤ z) (hz1 : z < 1) (hn : 1 ≤ n) (hR : R ≤ n)
    (hα : -1 ≤ α) (hβ : -1 ≤ β) (hαK : |α| ≤ K) (hβK : |β| ≤ K) :
    Close (1 + 2 * K * z ^ R / (1 - z)) (1 + α * z ^ n) (1 + β * z ^ n) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hαK
  have h1z : 0 < 1 - z := by linarith
  have hzn : z ^ n ≤ z ^ R := pow_le_pow_of_le_one hz0 hz1.le hR
  have key : ∀ x y : ℝ, -1 ≤ y → |x| ≤ K → |y| ≤ K →
      1 + x * z ^ n ≤ (1 + 2 * K * z ^ R / (1 - z)) * (1 + y * z ^ n) := by
    intro x y hy hx hy'
    have h1 := one_sub_le_fac hz0 hz1.le hn hy
    have h2 : (x - y) * z ^ n ≤ 2 * K * z ^ R := by
      have : x - y ≤ 2 * K := by
        have := le_abs_self x
        have := neg_abs_le y
        linarith
      exact (mul_le_mul_of_nonneg_right this (pow_nonneg hz0 n)).trans
        (mul_le_mul_of_nonneg_left hzn (by linarith))
    have h3 : 2 * K * z ^ R / (1 - z) * (1 - z)
        ≤ 2 * K * z ^ R / (1 - z) * (1 + y * z ^ n) :=
      mul_le_mul_of_nonneg_left h1
        (div_nonneg (mul_nonneg (by linarith) (pow_nonneg hz0 R)) h1z.le)
    rw [div_mul_cancel₀ _ h1z.ne'] at h3
    linear_combination h2 + h3
  exact ⟨key α β hβ hαK hβK, key β α hα hβK hαK⟩

/-- Admissible coefficient families with marked set `M`. -/
def Adm (p c : ℝ) (M : Finset V) (a : Finset V → ℝ) : Prop :=
  ∀ X, -1 ≤ a X ∧ a X ≤ 1 + p / (1 - p) ∧ (Disjoint X M → a X = c)

section Pos

variable {p z : ℝ} {E : Finset (Sym2 V)} {U : Finset V} {a : Finset V → ℝ} {v : V}

lemma fac_pos (hz0 : 0 ≤ z) (hz1 : z < 1) (ha : ∀ X, -1 ≤ a X) {A : Finset (Sym2 V)}
    {X : Finset V} (hX : X ∈ comps A U) : 0 < fac z a X :=
  lt_of_lt_of_le (by linarith) (one_sub_le_fac hz0 hz1.le (comps_pos hX) (ha X))

lemma others_pos (hz0 : 0 ≤ z) (hz1 : z < 1) (ha : ∀ X, -1 ≤ a X) (A : Finset (Sym2 V)) :
    0 < others A U (fac z a) v :=
  prod_pos fun _ hX => fac_pos hz0 hz1 ha (mem_of_mem_erase hX)

lemma Z0_pos (hp0 : 0 < p) (hp1 : p < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) (ha : ∀ X, -1 ≤ a X) :
    0 < Z0 p E U (fac z a) v :=
  sum_pos (fun A _ => mul_pos (wt_pos hp0 hp1 _ _) (others_pos hz0 hz1 ha A))
    ⟨∅, empty_mem_powerset _⟩

lemma Z_pos (hp0 : 0 < p) (hp1 : p < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) (ha : ∀ X, -1 ≤ a X) :
    0 < Z p E U (fac z a) :=
  sum_pos (fun _ _ => mul_pos (wt_pos hp0 hp1 _ _) (prod_pos fun _ hX => fac_pos hz0 hz1 ha hX))
    ⟨∅, empty_mem_powerset _⟩

/-- The ratio `ρ(E, v)`. -/
noncomputable def rho (p z : ℝ) (E : Finset (Sym2 V)) (U : Finset V) (g : Finset V → ℝ) (v : V) :
    ℝ := Z1 p z E U g v / Z0 p E U g v

lemma rho_mem (hp0 : 0 < p) (hp1 : p < 1) (hz0 : 0 ≤ z) (hz1 : z < 1) (ha : ∀ X, -1 ≤ a X) :
    0 ≤ rho p z E U (fac z a) v ∧ rho p z E U (fac z a) v ≤ z := by
  have h0 := Z0_pos (E := E) (U := U) (v := v) hp0 hp1 hz0 hz1 ha
  refine ⟨div_nonneg (sum_nonneg fun A _ => ?_) h0.le, ?_⟩
  · exact mul_nonneg (wt_pos hp0 hp1 _ _).le
      (mul_nonneg (others_pos hz0 hz1 ha A).le (pow_nonneg hz0 _))
  rw [rho, div_le_iff₀ h0, Z1, Z0, mul_sum]
  refine sum_le_sum fun A _ => ?_
  have h1 : z ^ (comp A v).card ≤ z := by
    simpa using pow_le_pow_of_le_one hz0 hz1.le (card_pos.2 ⟨v, self_mem_comp A v⟩)
  have := mul_le_mul_of_nonneg_left h1
    (mul_nonneg (wt_pos hp0 hp1 E A).le (others_pos (U := U) (v := v) hz0 hz1 ha A).le)
  linear_combination this

end Pos

/-- A bound for `∏ g` over the components, when `g` and `g'` differ only on components meeting
`N`. -/
lemma Z_close {p lam : ℝ} {E : Finset (Sym2 V)} {U N : Finset V} {g g' : Finset V → ℝ} {k : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (hlam : 1 ≤ lam) (hk : N.card ≤ k)
    (h : ∀ A ∈ E.powerset, ∀ X ∈ comps A U, 0 ≤ g X ∧ 0 ≤ g' X ∧
      (Disjoint X N → g X = g' X) ∧ Close lam (g X) (g' X)) :
    Close (lam ^ k) (Z p E U g) (Z p E U g') := by
  refine Close.sum (fun A _ => (wt_pos hp0 hp1 _ _).le) fun A hA => ?_
  refine Close.prod_of_bad (D := (comps A U).filter fun X => ¬ Disjoint X N) hlam ?_
    (fun X hX => (h A hA X hX).1) (fun X hX => (h A hA X hX).2.1)
    (fun X hX _ => (h A hA X hX).2.2.2)
    (fun X hX hXD => (h A hA X hX).2.2.1 (by
      by_contra hd
      exact hXD (mem_filter.2 ⟨hX, hd⟩)))
  refine le_trans ?_ hk
  refine card_le_card_of_forall_subsingleton (fun X u => u ∈ X) (fun X hX => ?_) fun u _ => ?_
  · obtain ⟨u, hu1, hu2⟩ := not_disjoint_iff.1 (mem_filter.1 hX).2
    exact ⟨u, hu2, hu1⟩
  · intro X hX Y hY
    rw [comp_of_mem_comps (mem_filter.1 hX.1).1 hX.2, comp_of_mem_comps (mem_filter.1 hY.1).1 hY.2]

/-! ## The tree-ball hypothesis -/

/-- Tree-ball hypothesis at `v`: `E` consists of edges of `G` inside `U`, `v` has degree `k` in
`E`, every other vertex within distance `R` of `v` has degree `d`, and no cycle of `G` of length at
most `2R + 2` passes through a vertex within distance `R` of `v`. -/
structure Good (G : SimpleGraph V) (d : ℕ) (E : Finset (Sym2 V)) (U : Finset V) (v : V)
    (k R : ℕ) : Prop where
  sub : ∀ e ∈ E, e ∈ G.edgeSet
  within : ∀ e ∈ E, ∀ y ∈ e, y ∈ U
  mem : v ∈ U
  deg_root : (nbr E v).card = k
  deg : ∀ w, w ≠ v → ∀ q : (gr E).Walk v w, q.length ≤ R → (nbr E w).card = d
  cyc : ∀ w, ∀ q : (gr E).Walk v w, q.length ≤ R → ∀ c : G.Walk w w, c.IsCycle → 2 * R + 2 < c.length

/-- Every walk from `v` to a marked vertex has length at least `R`. -/
def Far (E : Finset (Sym2 V)) (M : Finset V) (v : V) (R : ℕ) : Prop :=
  ∀ m ∈ M, ∀ q : (gr E).Walk v m, R ≤ q.length

section Geom

variable {G : SimpleGraph V} {d k R : ℕ} {E : Finset (Sym2 V)} {U M : Finset V} {v : V}

lemma del_le (E : Finset (Sym2 V)) (v : V) : gr (del E v) ≤ gr E :=
  fromEdgeSet_mono (by exact_mod_cast filter_subset _ _)

lemma nbr_adj {u : V} (hu : u ∈ nbr E v) : (gr E).Adj v u := (mem_filter.1 hu).2

lemma sep_nbr (hG : Good G d E U v k R) {u u' : V} (hu : u ∈ nbr E v) (hu' : u' ∈ nbr E v)
    (hne : u ≠ u') (q : (gr (del E v)).Walk u u') : R ≤ q.length := by
  by_contra hlt
  have hav := nbr_adj hu
  have hav' := nbr_adj hu'
  have hle : gr (del E v) ≤ G := by
    intro a b hab
    have h := (del_adj.1 hab).1
    exact hG.sub _ ((fromEdgeSet_adj _).1 h).1
  have hGav : G.Adj v u := hG.sub _ ((fromEdgeSet_adj _).1 hav).1
  have hGav' : G.Adj v u' := hG.sub _ ((fromEdgeSet_adj _).1 hav').1
  set r := q.bypass with hr
  have hrp : r.IsPath := q.bypass_isPath
  have hrl : r.length ≤ q.length := q.length_bypass_le_length
  have hvr : v ∉ r.support := by
    intro h
    have : ∀ {a b : V} (s : (gr (del E v)).Walk a b), v ∈ s.support → a ≠ v → False := by
      intro a b s
      induction s with
      | nil => intro h ha; simp at h; exact ha h.symm
      | cons hadj s ih =>
        intro h ha
        rcases List.mem_cons.1 h with h | h
        · exact ha h.symm
        · exact ih h (del_adj.1 hadj).2.2
    exact this r h hav.ne'
  set r' := r.mapLe hle with hr'
  have hr'p : r'.IsPath := (Walk.isPath_mapLe hle).2 hrp
  have hsupp : r'.support = r.support := Walk.support_mapLe_eq_support hle r
  have hlen : r'.length = r.length := Walk.length_map _ _
  have hpath : (r'.concat hGav'.symm).IsPath :=
    (Walk.isPath_concat _).2 ⟨hr'p, by rwa [hsupp]⟩
  have hcyc : (Walk.cons hGav (r'.concat hGav'.symm)).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hpath, fun h => ?_⟩
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · exact hvr (hsupp ▸ Walk.fst_mem_support_of_mem_edges _ h)
    · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hav'.ne h1
      · exact hne h2
  have := hG.cyc v Walk.nil (Nat.zero_le _) _ hcyc
  rw [Walk.length_cons, Walk.length_concat, hlen] at this
  omega

/-- Components of the graph with `v` deleted that meet two neighbours of `v`, or one neighbour and
a marked vertex, have at least `R` vertices. -/
lemma big_comp (hG : Good G d E U v k R) (hM : Far E M v R) {A : Finset (Sym2 V)}
    (hA : A ⊆ del E v) {X : Finset V} (hX : X ∈ comps A (U.erase v))
    (h : 2 ≤ (nbr E v ∩ X).card ∨ ((nbr E v ∩ X).Nonempty ∧ ¬ Disjoint X M)) : R ≤ X.card := by
  have hle : gr A ≤ gr (del E v) := fromEdgeSet_mono (by exact_mod_cast hA)
  have path : ∀ a ∈ X, ∀ b ∈ X, ∃ q : (gr (del E v)).Walk a b, q.length + 1 ≤ X.card := by
    intro a ha b hb
    have hab : (gr A).Reachable a b := by
      rw [← mem_comp, ← comp_of_mem_comps hX ha]
      exact hb
    obtain ⟨q, hq⟩ := hab.exists_isPath
    refine ⟨q.mapLe hle, ?_⟩
    rw [Walk.length_map, ← Walk.length_support, ← List.toFinset_card_of_nodup hq.support_nodup]
    refine card_le_card fun y hy => ?_
    rw [comp_of_mem_comps hX ha, mem_comp]
    exact ⟨q.takeUntil y (List.mem_toFinset.1 hy)⟩
  rcases h with h | ⟨⟨u, hu⟩, hd⟩
  · obtain ⟨u, hu, u', hu', hne⟩ := one_lt_card.1 h
    rw [mem_inter] at hu hu'
    obtain ⟨q, hq⟩ := path u hu.2 u' hu'.2
    have := sep_nbr hG hu.1 hu'.1 hne q
    omega
  · rw [mem_inter] at hu
    obtain ⟨m, hm1, hm2⟩ := not_disjoint_iff.1 hd
    obtain ⟨q, hq⟩ := path u hu.2 m hm1
    have := hM m hm2 (Walk.cons (nbr_adj hu.1) (q.mapLe (del_le E v)))
    rw [Walk.length_cons, Walk.length_map] at this
    omega

/-- The hypotheses pass to the neighbours of `v` after deleting `v`. -/
lemma Good.step (hG : Good G d E U v k (R + 1)) (hM : Far E M v (R + 1)) {u : V}
    (hu : u ∈ nbr E v) :
    Good G d (del E v) (U.erase v) u (d - 1) R ∧ Far (del E v) (M ∪ (nbr E v).erase u) u R := by
  have hav := nbr_adj hu
  have huv : u ≠ v := hav.ne'
  have lift : ∀ {w : V} (q : (gr (del E v)).Walk u w), q.length ≤ R →
      ∃ q' : (gr E).Walk v w, q'.length ≤ R + 1 := by
    intro w q hq
    exact ⟨Walk.cons hav (q.mapLe (del_le E v)), by
      rw [Walk.length_cons, Walk.length_map]; omega⟩
  have hdegu : (nbr E u).card = d := hG.deg u huv (Walk.cons hav Walk.nil) (by simp)
  have hnv : ∀ {w : V} (q : (gr (del E v)).Walk u w), w ≠ v := by
    intro w q h
    have : ∀ e ∈ del E v, v ∉ e := fun e he => (mem_filter.1 he).2
    exact huv (not_reach_iso this (h ▸ q.reverse.reachable))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun e he => hG.sub e (mem_filter.1 he).1
  · intro e he y hy
    refine mem_erase.2 ⟨fun h => (mem_filter.1 he).2 (h ▸ hy), ?_⟩
    exact hG.within e (mem_filter.1 he).1 y hy
  · refine mem_erase.2 ⟨huv, ?_⟩
    exact hG.within _ ((fromEdgeSet_adj _).1 hav).1 _ (Sym2.mem_mk_right _ _)
  · have : nbr (del E v) u = (nbr E u).erase v := by
      ext w
      simp only [nbr, mem_filter, mem_univ, true_and, mem_erase, del_adj]
      exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, huv, h.1⟩⟩
    rw [this, card_erase_of_mem, hdegu]
    exact mem_filter.2 ⟨mem_univ _, hav.symm⟩
  · intro w hwu q hq
    have hwv := hnv q
    obtain ⟨q', hq'⟩ := lift q hq
    have : nbr (del E v) w = nbr E w := by
      ext y
      simp only [nbr, mem_filter, mem_univ, true_and, del_adj]
      refine ⟨fun h => h.1, fun h => ⟨h, hwv, fun hy => ?_⟩⟩
      subst hy
      have hw : w ∈ nbr E y := mem_filter.2 ⟨mem_univ _, h.symm⟩
      have := sep_nbr hG hu hw hwu.symm q
      omega
    rw [this]
    exact hG.deg w hwv q' hq'
  · intro w q hq c hc
    obtain ⟨q', hq'⟩ := lift q hq
    have := hG.cyc w q' hq' c hc
    omega
  · intro m hm q
    rcases mem_union.1 hm with hm | hm
    · have := hM m hm (Walk.cons hav (q.mapLe (del_le E v)))
      rw [Walk.length_cons, Walk.length_map] at this
      omega
    · have h := mem_erase.1 hm
      have := sep_nbr hG hu h.2 h.1.symm q
      omega

end Geom

/-! ## The recursion -/

/-- The boundary map `f`. -/
noncomputable def fm (p c t : ℝ) : ℝ := (1 - p + ((1 - p) * c + p) * t) / (1 + (1 - p) * c * t)

/-- The error factor at radius `R`. -/
noncomputable def lam (p z : ℝ) (d R : ℕ) : ℝ :=
  1 + 2 * (1 + p / (1 - p) + ((1 - p) ^ d)⁻¹) * z ^ R / (1 - z)

structure Par (p c z : ℝ) : Prop where
  p0 : 0 < p
  p1 : p < 1
  c0 : -1 < c
  c1 : c < 1
  z0 : 0 ≤ z
  z1 : z < 1

section Fm

variable {p c z t : ℝ}

lemma den_pos (h : Par p c z) (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 < 1 + (1 - p) * c * t := by
  have hb : 0 < 1 - p := by linarith [h.p1]
  have h1 : (1 - p) * t ≤ 1 - p := mul_le_of_le_one_right hb.le t1
  have h2 := mul_le_mul_of_nonneg_right h.c0.le (mul_nonneg hb.le t0)
  linarith [h.p0, show (1 - p) * c * t = c * ((1 - p) * t) by ring]

lemma num_pos (h : Par p c z) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    0 < 1 - p + ((1 - p) * c + p) * t := by
  have hb : 0 < 1 - p := by linarith [h.p1]
  have h1 : 0 < 1 + c * t := by
    have h2 := mul_le_mul_of_nonneg_right h.c0.le t0
    rcases eq_or_lt_of_le t1 with rfl | ht
    · linarith [h.c0]
    · linarith
  have h3 := mul_pos hb h1
  have h4 := mul_nonneg h.p0.le t0
  linarith [show 1 - p + ((1 - p) * c + p) * t = (1 - p) * (1 + c * t) + p * t by ring]

lemma fm_sub (h : Par p c z) {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    fm p c y - fm p c x = p * (1 + (1 - p) * c) * (y - x)
      / ((1 + (1 - p) * c * x) * (1 + (1 - p) * c * y)) := by
  have hx := (den_pos h x0 x1).ne'
  have hy := (den_pos h y0 y1).ne'
  rw [fm, fm, div_sub_div _ _ hy hx]
  congr 1
  · ring
  · ring

lemma slope_num_pos (h : Par p c z) : 0 < p * (1 + (1 - p) * c) := by
  have := den_pos h zero_le_one le_rfl
  rw [mul_one] at this
  exact mul_pos h.p0 this

lemma fm_mono (h : Par p c z) {x y : ℝ} (x0 : 0 ≤ x) (hxy : x ≤ y) (y1 : y ≤ 1) :
    fm p c x ≤ fm p c y := by
  have hs := fm_sub h x0 (hxy.trans y1) (x0.trans hxy) y1
  have : 0 ≤ p * (1 + (1 - p) * c) * (y - x)
      / ((1 + (1 - p) * c * x) * (1 + (1 - p) * c * y)) :=
    div_nonneg (mul_nonneg (slope_num_pos h).le (by linarith))
      (mul_pos (den_pos h x0 (hxy.trans y1)) (den_pos h (x0.trans hxy) y1)).le
  linarith

lemma fm_one (h : Par p c z) : fm p c 1 = 1 := by
  have := (den_pos h zero_le_one le_rfl).ne'
  rw [fm, div_eq_one_iff_eq this]
  ring

lemma fm_pos (h : Par p c z) (t0 : 0 ≤ t) (t1 : t ≤ 1) : 0 < fm p c t :=
  div_pos (num_pos h t0 t1) (den_pos h t0 t1)

lemma fm_le_one (h : Par p c z) (t0 : 0 ≤ t) (t1 : t ≤ 1) : fm p c t ≤ 1 :=
  (fm_mono h t0 t1 le_rfl).trans_eq (fm_one h)

lemma fm_continuousAt (h : Par p c z) (t0 : 0 ≤ t) (t1 : t ≤ 1) : ContinuousAt (fm p c) t := by
  unfold fm
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (den_pos h t0 t1).ne'

lemma lam_ge_one (h : Par p c z) (d R : ℕ) : 1 ≤ lam p z d R := by
  have hb : 0 < 1 - p := by linarith [h.p1]
  have h1 : 0 ≤ p / (1 - p) := div_nonneg h.p0.le hb.le
  have h2 : 0 ≤ ((1 - p) ^ d)⁻¹ := inv_nonneg.2 (pow_nonneg hb.le _)
  have h3 : 0 ≤ 1 - z := by linarith [h.z1]
  have h4 := pow_nonneg h.z0 R
  unfold lam
  refine le_add_of_nonneg_right (div_nonneg (mul_nonneg ?_ h4) h3)
  linarith

lemma lam_tendsto (h : Par p c z) (d m : ℕ) :
    Tendsto (fun R => lam p z d (R + m)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun R => z ^ (R + m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one h.z0 h.z1).comp (tendsto_add_atTop_nat m)
  have := ((h1.const_mul (2 * (1 + p / (1 - p) + ((1 - p) ^ d)⁻¹))).div_const (1 - z)).const_add 1
  simpa [lam] using this

end Fm

section Step

variable {G : SimpleGraph V} {d k R : ℕ} {E : Finset (Sym2 V)} {U M : Finset V} {v : V}
  {p c z : ℝ} {a : Finset V → ℝ}

/-- The coefficients after deleting the vertex, with the neighbours in `T` in numerator mode. -/
noncomputable def aT (p c : ℝ) (a : Finset V → ℝ) (N T : Finset V) : Finset V → ℝ := fun X =>
  if Disjoint X N then a X else if Disjoint X T then (1 - p) * c else c + p / (1 - p)

lemma coef_bounds (h : Par p c z) :
    -1 ≤ (1 - p) * c ∧ (1 - p) * c ≤ 1 + p / (1 - p) ∧ -1 ≤ c + p / (1 - p) ∧
      c + p / (1 - p) ≤ 1 + p / (1 - p) ∧ -1 ≤ c ∧ c ≤ 1 + p / (1 - p) := by
  have hb : 0 < 1 - p := by linarith [h.p1]
  have h1 : 0 ≤ p / (1 - p) := div_nonneg h.p0.le hb.le
  have h2 := mul_le_mul_of_nonneg_left h.c0.le hb.le
  have h3 := mul_le_mul_of_nonneg_left h.c1.le hb.le
  have h4 := h.p0
  have h5 := h.c0
  have h6 := h.c1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma aT_bounds (h : Par p c z) (ha : Adm p c M a) (N T X : Finset V) :
    -1 ≤ aT p c a N T X ∧ aT p c a N T X ≤ 1 + p / (1 - p) := by
  obtain ⟨b1, b2, b3, b4, _, _⟩ := coef_bounds h
  unfold aT
  split_ifs
  exacts [⟨(ha X).1, (ha X).2.1⟩, ⟨b1, b2⟩, ⟨b3, b4⟩]

theorem step (h : Par p c z) (hG : Good G d E U v k (R + 1)) (hM : Far E M v (R + 1)) (hk : k ≤ d)
    (ha : Adm p c M a) :
    ∃ r : V → ℝ, (∀ u ∈ nbr E v, ∃ (M' : Finset V) (a' : Finset V → ℝ), Adm p c M' a' ∧
        Far (del E v) M' u R ∧ r u = rho p z (del E v) (U.erase v) (fac z a') u) ∧
      Close (lam p z d (R + 1) ^ (3 * k)) (rho p z E U (fac z a) v)
        (z * ∏ u ∈ nbr E v, fm p c (r u)) := by
  have hb : 0 < 1 - p := by linarith [h.p1]
  have hb1 : 1 - p ≤ 1 := by linarith [h.p0]
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := coef_bounds h
  set N := nbr E v with hN
  set E' := del E v with hE'
  set U' := U.erase v with hU'
  set b := 1 - p with hbdef
  have hNk : N.card = k := hG.deg_root
  have hNU : ∀ u ∈ N, u ∈ U' := by
    intro u hu
    refine mem_erase.2 ⟨(nbr_adj hu).ne', ?_⟩
    exact hG.within _ (mem_nbr.1 hu).1 _ (Sym2.mem_mk_right _ _)
  set lm := lam p z d (R + 1) with hlm
  have hlm1 : 1 ≤ lm := lam_ge_one h d (R + 1)
  have hlm0 : 0 ≤ lm := by linarith
  set K0 := 1 + p / b + (b ^ d)⁻¹ with hK0
  have hpb : 0 ≤ p / b := div_nonneg h.p0.le hb.le
  have hbd1 : 1 ≤ (b ^ d)⁻¹ := (one_le_inv₀ (pow_pos hb d)).2 (pow_le_one₀ hb.le hb1)
  have habs : ∀ x : ℝ, -1 ≤ x → x ≤ K0 → |x| ≤ K0 := by
    intro x h1 h2
    rw [abs_le]
    exact ⟨by rw [hK0]; linarith, h2⟩
  have hsmall : ∀ x : ℝ, x ≤ 1 + p / b → x ≤ K0 := fun x hx => by rw [hK0]; linarith
  have hfac : ∀ (x y : ℝ) (X : Finset V), 1 ≤ X.card → R + 1 ≤ X.card → -1 ≤ x → -1 ≤ y →
      x ≤ K0 → y ≤ K0 → Close lm (1 + x * z ^ X.card) (1 + y * z ^ X.card) := by
    intro x y X h1 h2 h3 h4 h5 h6
    exact fac_close h.z0 h.z1 h1 h2 h3 h4 (habs x h3 h5) (habs y h4 h6)
  have hpos : ∀ (x : ℝ) (X : Finset V), 1 ≤ X.card → -1 ≤ x → 0 ≤ 1 + x * z ^ X.card := by
    intro x X h1 h2
    have := one_sub_le_fac h.z0 h.z1.le h1 h2
    linarith [h.z1]
  -- the coefficients obtained from the deletion identity
  set α0 : Finset V → ℝ := fun X => b ^ (N ∩ X).card * a X with hα0
  set α1 : Finset V → ℝ := fun X => a X + (b ^ (N ∩ X).card)⁻¹ - 1 with hα1
  have hjoin : ∀ A' ∈ E'.powerset, ∀ S ∈ N.powerset,
      others (joinv A' v S) U (fac z a) v
          = ∏ X ∈ comps A' U', (if Disjoint X S then fac z a X else 1) ∧
        z ^ (comp (joinv A' v S) v).card
          = z * ∏ X ∈ comps A' U', (if Disjoint X S then 1 else z ^ X.card) := by
    intro A' hA' S hS
    rw [mem_powerset] at hA' hS
    refine others_joinv (fun e he => (mem_filter.1 (hA' he)).2)
      (fun u hu => mem_of_mem_erase (hNU u (hS hu)))
      (fun hv => (nbr_adj (hS hv)).ne rfl) _ _
  have hloop : ∀ e ∈ E, ¬ e.IsDiag := fun e he => G.not_isDiag_of_mem_edgeSet (hG.sub e he)
  have hZ0 : Z0 p E U (fac z a) v = Z p E' U' (fac z α0) := by
    have := root_split (p := p) hG.within hloop (fun A => others A U (fac z a) v) 1
      (fac z a) (fun _ => 1) (fun A' hA' S hS => by rw [one_mul]; exact (hjoin A' hA' S hS).1)
    rw [one_mul] at this
    rw [Z0, this]
    congr 1
    funext X
    simp only [fac, hα0, ← hbdef, ← hN]
    ring
  have hZ1 : Z1 p z E U (fac z a) v = z * b ^ k * Z p E' U' (fac z α1) := by
    have := root_split (p := p) hG.within hloop
      (fun A => others A U (fac z a) v * z ^ (comp A v).card) z
      (fac z a) (fun X => z ^ X.card) (fun A' hA' S hS => by
        rw [(hjoin A' hA' S hS).1, (hjoin A' hA' S hS).2, mul_left_comm, ← prod_mul_distrib]
        congr 1
        exact prod_congr rfl fun X _ => by split <;> simp)
    rw [Z1, this, mul_assoc]
    congr 1
    rw [Z, Z, mul_sum]
    refine sum_congr rfl fun A' hA' => ?_
    rw [mul_left_comm]
    congr 1
    have hsum : ∑ X ∈ comps A' U', (N ∩ X).card = k := by
      rw [← hNk, ← card_biUnion]
      · congr 1
        ext u
        simp only [mem_biUnion, mem_inter]
        constructor
        · rintro ⟨_, _, hu, _⟩
          exact hu
        · intro hu
          exact ⟨comp A' u, mem_image_of_mem _ (hNU u hu), hu, self_mem_comp _ _⟩
      · exact fun X hX Y hY hne => (comps_pairwiseDisjoint A' U' hX hY hne).mono
          inter_subset_right inter_subset_right
    rw [← hsum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun X _ => ?_
    have : b ^ (N ∩ X).card ≠ 0 := (pow_pos hb _).ne'
    simp only [fac, hα1, ← hbdef, ← hN]
    field_simp
    ring
  -- bounds on the two families
  have hN1 : ∀ X : Finset V, (N ∩ X).card ≤ d := fun X =>
    (card_le_card inter_subset_left).trans (hNk.le.trans hk)
  have hα0b : ∀ X, -1 ≤ α0 X ∧ α0 X ≤ K0 := by
    intro X
    have h1 : 0 < b ^ (N ∩ X).card := pow_pos hb _
    have h2 : b ^ (N ∩ X).card ≤ 1 := pow_le_one₀ hb.le hb1
    have h3 := mul_le_mul_of_nonneg_left (ha X).1 h1.le
    have h4 : b ^ (N ∩ X).card * a X ≤ b ^ (N ∩ X).card * (1 + p / b) :=
      mul_le_mul_of_nonneg_left (ha X).2.1 h1.le
    have h5 : b ^ (N ∩ X).card * (1 + p / b) ≤ 1 * (1 + p / b) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    exact ⟨by simp only [hα0]; linarith, hsmall _ (by simp only [hα0]; linarith)⟩
  have hα1b : ∀ X, -1 ≤ α1 X ∧ α1 X ≤ K0 := by
    intro X
    have h1 : 0 < b ^ (N ∩ X).card := pow_pos hb _
    have h2 : 1 ≤ (b ^ (N ∩ X).card)⁻¹ := (one_le_inv₀ h1).2 (pow_le_one₀ hb.le hb1)
    have h3 : (b ^ (N ∩ X).card)⁻¹ ≤ (b ^ d)⁻¹ :=
      inv_anti₀ (pow_pos hb d) (pow_le_pow_of_le_one hb.le hb1 (hN1 X))
    have h4 := (ha X).1
    have h5 := (ha X).2.1
    constructor
    · simp only [hα1]; linarith
    · simp only [hα1, hK0]; linarith
  have haTK : ∀ T X, -1 ≤ aT p c a N T X ∧ aT p c a N T X ≤ K0 := fun T X =>
    ⟨(aT_bounds h ha N T X).1, hsmall _ (aT_bounds h ha N T X).2⟩
  have cmp : ∀ (α : Finset V → ℝ) (T : Finset V), (∀ X, -1 ≤ α X ∧ α X ≤ K0) →
      (∀ A' ∈ E'.powerset, ∀ X ∈ comps A' U',
        Disjoint X N → α X = aT p c a N T X) →
      (∀ X : Finset V, (N ∩ X).card = 1 → Disjoint X M → α X = aT p c a N T X) →
      Close (lm ^ k) (Z p E' U' (fac z α)) (Z p E' U' (fac z (aT p c a N T))) := by
    intro α T hα h0 h1
    refine Z_close (N := N) h.p0 h.p1 hlm1 hNk.le fun A' hA' X hX => ?_
    have hc := comps_pos hX
    refine ⟨hpos _ _ hc (hα X).1, hpos _ _ hc (haTK T X).1,
      fun hd => by simp only [fac, h0 A' hA' X hX hd], ?_⟩
    by_cases hd : Disjoint X N
    · simp only [fac, h0 A' hA' X hX hd]
      exact Close.refl (hpos _ _ hc (haTK T X).1) hlm1
    by_cases hone : (N ∩ X).card = 1 ∧ Disjoint X M
    · simp only [fac, h1 X hone.1 hone.2]
      exact Close.refl (hpos _ _ hc (haTK T X).1) hlm1
    refine hfac _ _ X hc (big_comp hG hM (mem_powerset.1 hA') hX ?_) (hα X).1 (haTK T X).1
      (hα X).2 (haTK T X).2
    have hne : (N ∩ X).Nonempty := by
      obtain ⟨u, hu1, hu2⟩ := not_disjoint_iff.1 hd
      exact ⟨u, mem_inter.2 ⟨hu2, hu1⟩⟩
    rcases Nat.lt_or_ge (N ∩ X).card 2 with h2 | h2
    · have h3 := card_pos.2 hne
      exact Or.inr ⟨hne, fun hm => hone ⟨by omega, hm⟩⟩
    · exact Or.inl h2
  have hnd : ∀ X : Finset V, (N ∩ X).card = 1 → ¬ Disjoint X N := by
    intro X h1 hd
    obtain ⟨u, hu⟩ := card_pos.1 (show 0 < (N ∩ X).card by omega)
    rw [mem_inter] at hu
    exact Finset.disjoint_left.1 hd hu.2 hu.1
  have c0' : Close (lm ^ k) (Z p E' U' (fac z α0)) (Z p E' U' (fac z (aT p c a N ∅))) := by
    refine cmp α0 ∅ hα0b (fun _ _ X _ hd => ?_) (fun X h1 hm => ?_)
    · have : N ∩ X = ∅ := disjoint_iff_inter_eq_empty.1 hd.symm
      simp [hα0, aT, hd, this]
    · have := (ha X).2.2 hm
      simp [hα0, aT, hnd X h1, h1, this, hbdef]
  have c1' : Close (lm ^ k) (Z p E' U' (fac z α1)) (Z p E' U' (fac z (aT p c a N N))) := by
    refine cmp α1 N hα1b (fun _ _ X _ hd => ?_) (fun X h1 hm => ?_)
    · have : N ∩ X = ∅ := disjoint_iff_inter_eq_empty.1 hd.symm
      simp [hα1, aT, hd, this]
    · have := (ha X).2.2 hm
      have hb0 := hb.ne'
      simp only [hα1, aT, ite_eq_right (hnd X h1), h1, this, pow_one, ← hbdef]
      field_simp
      rw [hbdef]
      ring
  -- change one neighbour at a time
  set a'' : V → Finset V → Finset V → ℝ := fun u T X => if u ∈ X then c else aT p c a N T X
    with ha''
  have ha''b : ∀ u T X, -1 ≤ a'' u T X := by
    intro u T X
    simp only [ha'']
    split
    · exact b5
    · exact (haTK T X).1
  set rr : V → Finset V → ℝ := fun u T => rho p z E' U' (fac z (a'' u T)) u with hrr
  have hrr01 : ∀ u T, 0 ≤ rr u T ∧ rr u T ≤ 1 := by
    intro u T
    have := rho_mem (E := E') (U := U') (v := u) h.p0 h.p1 h.z0 h.z1 (ha''b u T)
    exact ⟨this.1, this.2.trans h.z1.le⟩
  have one : ∀ (T : Finset V) (u : V), T ⊆ N → u ∈ N → u ∉ T →
      Close lm (b * Z p E' U' (fac z (aT p c a N (insert u T))))
        (Z p E' U' (fac z (aT p c a N T)) * fm p c (rr u T)) := by
    intro T u hTN hu huT
    have huN : ∀ A : Finset (Sym2 V), ¬ Disjoint (comp A u) N := fun A =>
      not_disjoint_iff.2 ⟨u, self_mem_comp _ _, hu⟩
    have hoth : ∀ (A : Finset (Sym2 V)) (X : Finset V),
        X ∈ (comps A U').erase (comp A u) → u ∉ X := by
      intro A X hX huX
      rw [mem_erase] at hX
      exact hX.1 (comp_of_mem_comps hX.2 huX)
    set W0 := Z0 p E' U' (fac z (a'' u T)) u with hW0
    set W1 := Z1 p z E' U' (fac z (a'' u T)) u with hW1
    have hW0pos : 0 < W0 := Z0_pos h.p0 h.p1 h.z0 h.z1 (ha''b u T)
    have hW1r : W1 = rr u T * W0 := by
      exact (div_mul_cancel₀ W1 hW0pos.ne').symm
    have e1 : Z p E' U' (fac z (aT p c a N (insert u T))) = W0 + (c + p / b) * W1 := by
      rw [Z_eq_Z0_add (z := z) (a := c + p / b) (v := u) (hNU u hu)]
      swap
      · intro X hX
        have h1 : ¬ Disjoint X N := not_disjoint_iff.2 ⟨u, hX, hu⟩
        have h2 : ¬ Disjoint X (insert u T) :=
          not_disjoint_iff.2 ⟨u, hX, mem_insert_self _ _⟩
        simp only [fac, aT, ite_eq_right h1, ite_eq_right h2, ← hbdef]
      have hcongr : ∀ A : Finset (Sym2 V),
          others A U' (fac z (aT p c a N (insert u T))) u = others A U' (fac z (a'' u T)) u := by
        intro A
        refine prod_congr rfl fun X hX => ?_
        have h1 := hoth A X hX
        simp only [fac, ha'', ite_eq_right h1, aT, disjoint_insert_right, h1,
          not_false_eq_true, true_and]
      simp only [hW0, hW1, Z0, Z1, hcongr]
    set g2 : Finset V → ℝ := fun X =>
      if u ∈ X then 1 + b * c * z ^ X.card else fac z (a'' u T) X with hg2
    have e2 : Z p E' U' g2 = W0 + b * c * W1 := by
      rw [Z_eq_Z0_add (z := z) (a := b * c) (v := u) (hNU u hu)]
      swap
      · intro X hX
        simp only [hg2, ite_eq_left hX]
      have hcongr : ∀ A : Finset (Sym2 V),
          others A U' g2 u = others A U' (fac z (a'' u T)) u := by
        intro A
        refine prod_congr rfl fun X hX => ?_
        simp only [hg2, ite_eq_right (hoth A X hX)]
      simp only [hW0, hW1, Z0, Z1, hcongr]
    have c2 : Close (lm ^ 1) (Z p E' U' g2) (Z p E' U' (fac z (aT p c a N T))) := by
      refine Z_close (N := {u}) h.p0 h.p1 hlm1 (card_singleton u).le fun A' hA' X hX => ?_
      have hc := comps_pos hX
      have hR := hpos _ X hc (haTK T X).1
      by_cases huX : u ∈ X
      · have h1 : ¬ Disjoint X N := not_disjoint_iff.2 ⟨u, huX, hu⟩
        refine ⟨by simp only [hg2, ite_eq_left huX]; exact hpos _ X hc b1, hR,
          fun hd => absurd huX (disjoint_singleton_right.1 hd), ?_⟩
        by_cases hT : Disjoint X T
        · have : g2 X = fac z (aT p c a N T) X := by
            simp only [hg2, ite_eq_left huX, fac, aT, ite_eq_right h1, ite_eq_left hT, ← hbdef]
          rw [this]
          exact Close.refl hR hlm1
        · simp only [hg2, ite_eq_left huX, fac]
          obtain ⟨t, ht1, ht2⟩ := not_disjoint_iff.1 hT
          have htN : t ∈ N := hTN ht2
          refine hfac _ _ X hc (big_comp hG hM (mem_powerset.1 hA') hX (Or.inl ?_)) b1
            (haTK T X).1 (hsmall _ b2) (haTK T X).2
          refine one_lt_card.2 ⟨u, mem_inter.2 ⟨hu, huX⟩, t, mem_inter.2 ⟨htN, ht1⟩, ?_⟩
          rintro rfl
          exact huT ht2
      · have : g2 X = fac z (aT p c a N T) X := by
          simp only [hg2, ite_eq_right huX, fac, ha'']
        rw [this]
        exact ⟨hR, hR, fun _ => rfl, Close.refl hR hlm1⟩
    rw [pow_one, e2] at c2
    have hr := hrr01 u T
    have hf : 0 ≤ fm p c (rr u T) := (fm_pos h hr.1 hr.2).le
    have key : b * Z p E' U' (fac z (aT p c a N (insert u T)))
        = (W0 + b * c * W1) * fm p c (rr u T) := by
      have hden : (1 + b * c * rr u T) ≠ 0 := (den_pos h hr.1 hr.2).ne'
      have hb0 := hb.ne'
      rw [e1, hW1r]
      simp only [fm, ← hbdef]
      field_simp
    rw [key]
    exact ⟨by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right c2.1 hf,
      by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right c2.2 hf⟩
  have hZpos : ∀ T, 0 < Z p E' U' (fac z (aT p c a N T)) := fun T =>
    Z_pos h.p0 h.p1 h.z0 h.z1 (fun X => (haTK T X).1)
  -- choose the ratios along an enumeration of the neighbours
  have tel : ∀ T ⊆ N, ∃ r : V → ℝ, (∀ u ∈ T, ∃ T' : Finset V, r u = rr u T') ∧
      Close (lm ^ T.card) (b ^ T.card * Z p E' U' (fac z (aT p c a N T)))
        (Z p E' U' (fac z (aT p c a N ∅)) * ∏ u ∈ T, fm p c (r u)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨0, by simp, ?_⟩
      simp only [card_empty, pow_zero, one_mul, prod_empty, mul_one]
      exact Close.refl (hZpos ∅).le le_rfl
    | insert u T huT ih =>
      intro hsub
      have hTN : T ⊆ N := (subset_insert _ _).trans hsub
      have huN : u ∈ N := hsub (mem_insert_self _ _)
      obtain ⟨r, hr, hc⟩ := ih hTN
      refine ⟨Function.update r u (rr u T), ?_, ?_⟩
      · intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · exact ⟨T, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne (fun h' : w = u => huT (h' ▸ hw))]
          exact hr w hw
      have hprod : ∏ w ∈ insert u T, fm p c (Function.update r u (rr u T) w)
          = fm p c (rr u T) * ∏ w ∈ T, fm p c (r w) := by
        rw [prod_insert huT, Function.update_self]
        congr 1
        exact prod_congr rfl fun w hw => by
          rw [Function.update_of_ne (fun h' : w = u => huT (h' ▸ hw))]
      rw [hprod, card_insert_of_notMem huT]
      have h1 := one T u hTN huN huT
      have hr01 := hrr01 u T
      have hf : 0 ≤ fm p c (rr u T) := (fm_pos h hr01.1 hr01.2).le
      have hbk : 0 ≤ b ^ T.card := pow_nonneg hb.le _
      have h2 : Close lm (b ^ (T.card + 1) * Z p E' U' (fac z (aT p c a N (insert u T))))
          (b ^ T.card * Z p E' U' (fac z (aT p c a N T)) * fm p c (rr u T)) := by
        constructor
        · have := mul_le_mul_of_nonneg_left h1.1 hbk
          rw [pow_succ]
          linear_combination this
        · have := mul_le_mul_of_nonneg_left h1.2 hbk
          rw [pow_succ]
          linear_combination this
      have h3 : Close (lm ^ T.card)
          (b ^ T.card * Z p E' U' (fac z (aT p c a N T)) * fm p c (rr u T))
          (Z p E' U' (fac z (aT p c a N ∅)) * (fm p c (rr u T) * ∏ w ∈ T, fm p c (r w))) := by
        constructor
        · have := mul_le_mul_of_nonneg_right hc.1 hf
          linear_combination this
        · have := mul_le_mul_of_nonneg_right hc.2 hf
          linear_combination this
      rw [pow_succ']
      exact h2.trans h3 hlm0 (pow_nonneg hlm0 _)
  obtain ⟨r, hr, hc⟩ := tel N Subset.rfl
  refine ⟨r, fun u hu => ?_, ?_⟩
  · obtain ⟨T, hT⟩ := hr u hu
    refine ⟨M ∪ N.erase u, a'' u T, fun X => ?_, (hG.step hM hu).2, hT⟩
    refine ⟨ha''b u T X, ?_, fun hd => ?_⟩
    · simp only [ha'']
      split
      · exact b6
      · exact (aT_bounds h ha N T X).2
    · simp only [ha'']
      split
      · rfl
      rename_i huX
      rw [disjoint_union_right] at hd
      have hXN : Disjoint X N := by
        refine Finset.disjoint_left.2 fun x hx hxN => ?_
        exact Finset.disjoint_left.1 hd.2 hx (mem_erase.2 ⟨fun h' => huX (h' ▸ hx), hxN⟩)
      simp only [aT, ite_eq_left hXN]
      exact (ha X).2.2 hd.1
  rw [hNk] at hc
  have hA := hZpos ∅
  have hD : 0 < Z p E' U' (fac z α0) :=
    Z_pos h.p0 h.p1 h.z0 h.z1 (fun X => (hα0b X).1)
  set Pf := ∏ u ∈ N, fm p c (r u) with hPf
  have hPf0 : 0 ≤ Pf := by
    refine prod_nonneg fun u hu => ?_
    obtain ⟨T, hT⟩ := hr u hu
    have := hrr01 u T
    exact (fm_pos h (hT ▸ this.1) (hT ▸ this.2)).le
  -- assemble
  have s1 : Close (lm ^ k) (b ^ k * Z p E' U' (fac z α1))
      (b ^ k * Z p E' U' (fac z (aT p c a N N))) := by
    have hbk : 0 ≤ b ^ k := pow_nonneg hb.le _
    constructor
    · have := mul_le_mul_of_nonneg_left c1'.1 hbk
      linear_combination this
    · have := mul_le_mul_of_nonneg_left c1'.2 hbk
      linear_combination this
  have s3 : Close (lm ^ k) (Z p E' U' (fac z (aT p c a N ∅)) * Pf)
      (Z p E' U' (fac z α0) * Pf) := by
    constructor
    · have := mul_le_mul_of_nonneg_right c0'.2 hPf0
      linear_combination this
    · have := mul_le_mul_of_nonneg_right c0'.1 hPf0
      linear_combination this
  have hlk := pow_nonneg hlm0 k
  have s4 := (s1.trans hc hlk hlk).trans s3 (mul_nonneg hlk hlk) hlk
  have e3 : lm ^ k * lm ^ k * lm ^ k = lm ^ (3 * k) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [e3] at s4
  have hρ : rho p z E U (fac z a) v = z * (b ^ k * Z p E' U' (fac z α1)) / Z p E' U' (fac z α0) := by
    rw [rho, hZ0, hZ1, mul_assoc]
  have hfin : z * Pf = z * (Z p E' U' (fac z α0) * Pf) / Z p E' U' (fac z α0) := by
    field_simp
  have hz := h.z0
  rw [hρ, hfin]
  constructor
  · rw [mul_div_assoc', div_le_div_iff_of_pos_right hD]
    have := mul_le_mul_of_nonneg_left s4.1 hz
    linear_combination this
  · rw [mul_div_assoc', div_le_div_iff_of_pos_right hD]
    have := mul_le_mul_of_nonneg_left s4.2 hz
    linear_combination this

end Step

end Rec

/-! ## The scalar fixed point -/

/-- The scalar recursion `t ↦ z f(t)^k`. -/
noncomputable def hm (p c z : ℝ) (k : ℕ) (t : ℝ) : ℝ := z * fm p c t ^ k

section Fixed

variable {p c z : ℝ} {k : ℕ}

lemma hm_mem (h : Par p c z) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    0 ≤ hm p c z k t ∧ hm p c z k t ≤ z := by
  have h1 := (fm_pos h t0 t1).le
  exact ⟨mul_nonneg h.z0 (pow_nonneg h1 _),
    mul_le_of_le_one_right h.z0 (pow_le_one₀ h1 (fm_le_one h t0 t1))⟩

lemma hm_mono (h : Par p c z) {x y : ℝ} (x0 : 0 ≤ x) (hxy : x ≤ y) (y1 : y ≤ 1) :
    hm p c z k x ≤ hm p c z k y :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fm_pos h x0 (hxy.trans y1)).le
    (fm_mono h x0 hxy y1) _) h.z0

lemma unique_nonpos (h : Par p c z) (hc : c ≤ 0) {l m : ℝ} (l0 : 0 ≤ l) (lm : l < m)
    (m1 : m ≤ z) (hl : hm p c z k l = l) (hm' : hm p c z k m = m) : False := by
  have hz1 := h.z1
  have m1' : m ≤ 1 := by linarith
  have l1 : l ≤ 1 := by linarith
  have m0 : 0 ≤ m := by linarith
  have hb : 0 < 1 - p := by linarith [h.p1]
  set C := p * (1 + (1 - p) * c) with hC
  have hC0 : 0 < C := slope_num_pos h
  set D : ℝ → ℝ := fun t => 1 + (1 - p) * c * t with hD
  have hDpos : ∀ t, 0 ≤ t → t ≤ 1 → 0 < D t := fun t t0 t1 => den_pos h t0 t1
  have hDanti : ∀ x y : ℝ, x ≤ y → D y ≤ D x := by
    intro x y hxy
    have : (1 - p) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le hc
    have := mul_le_mul_of_nonpos_left hxy this
    simp only [hD]; linarith
  -- divided differences of `z f ^ k`
  have slope : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      hm p c z k y - hm p c z k x
        = z * ((∑ i ∈ range k, fm p c y ^ i * fm p c x ^ (k - 1 - i)) * (C / (D x * D y)))
          * (y - x) := by
    intro x y x0 x1 y0 y1
    rw [hm, hm, ← mul_sub, ← geom_sum₂_mul, fm_sub h x0 x1 y0 y1]
    simp only [hD, hC]
    ring
  have m1'' : m < 1 := by linarith
  have hs1 := slope l m l0 l1 m0 m1'
  have hs2 := slope m 1 m0 m1' zero_le_one le_rfl
  have h11 : hm p c z k 1 = z := by rw [hm, fm_one h, one_pow, mul_one]
  rw [hl, hm'] at hs1
  rw [h11, hm'] at hs2
  have e1 : z * ((∑ i ∈ range k, fm p c m ^ i * fm p c l ^ (k - 1 - i)) * (C / (D l * D m)))
      = 1 := by
    have : (m - l) ≠ 0 := by
      intro h0; linarith
    exact mul_right_cancel₀ this (by rw [one_mul]; exact hs1.symm)
  have e2 : z * ((∑ i ∈ range k, fm p c m ^ i * fm p c l ^ (k - 1 - i)) * (C / (D l * D m)))
      ≤ z * ((∑ i ∈ range k, fm p c 1 ^ i * fm p c m ^ (k - 1 - i)) * (C / (D m * D 1))) := by
    have f0 : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ fm p c t := fun t t0 t1 => (fm_pos h t0 t1).le
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ ?_ ?_) h.z0
    · refine sum_le_sum fun i _ => ?_
      exact mul_le_mul (pow_le_pow_left₀ (f0 _ m0 m1') (fm_mono h m0 m1' le_rfl) _)
        (pow_le_pow_left₀ (f0 _ l0 l1) (fm_mono h l0 lm.le m1') _)
        (pow_nonneg (f0 _ l0 l1) _) (pow_nonneg (f0 _ zero_le_one le_rfl) _)
    · refine div_le_div_of_nonneg_left hC0.le
        (mul_pos (hDpos m m0 m1') (hDpos 1 zero_le_one le_rfl)) ?_
      rw [mul_comm (D l)]
      exact mul_le_mul_of_nonneg_left (hDanti l 1 l1) (hDpos m m0 m1').le
    · exact div_nonneg hC0.le (mul_pos (hDpos l l0 l1) (hDpos m m0 m1')).le
    · exact sum_nonneg fun i _ => mul_nonneg (pow_nonneg (f0 _ zero_le_one le_rfl) _)
        (pow_nonneg (f0 _ m0 m1') _)
  rw [e1] at e2
  have := mul_le_mul_of_nonneg_right e2 (show 0 ≤ 1 - m by linarith)
  rw [one_mul, ← hs2] at this
  linarith

lemma unique_pos (h : Par p c z) (hc : 0 < c) (hz : 0 < z) {l m : ℝ} (l0 : 0 < l) (lm : l < m)
    (m1 : m ≤ z) (hl : hm p c z k l = l) (hm' : hm p c z k m = m) : False := by
  have hz1 := h.z1
  have m1' : m < 1 := by linarith
  have hb : 0 < 1 - p := by linarith [h.p1]
  set b := 1 - p with hbdef
  set Q : ℝ → ℝ := fun t =>
    (b + (b * c + p) * t) * (1 + b * c * t) - (k : ℝ) * (p * (1 + b * c)) * t with hQ
  set ψ : ℝ → ℝ := fun t => Real.log t - k * Real.log (fm p c t) with hψ
  have hder : ∀ t, 0 < t → t ≤ 1 → HasDerivAt ψ
      (Q t / (t * (b + (b * c + p) * t) * (1 + b * c * t))) t := by
    intro t t0 t1
    have hD : (0 : ℝ) < 1 + b * c * t := den_pos h t0.le t1
    have hN : (0 : ℝ) < b + (b * c + p) * t := num_pos h t0.le t1
    have h1 : HasDerivAt (fun t : ℝ => b + (b * c + p) * t) (b * c + p) t := by
      simpa using ((hasDerivAt_id t).const_mul (b * c + p)).const_add b
    have h2 : HasDerivAt (fun t : ℝ => 1 + b * c * t) (b * c) t := by
      simpa using ((hasDerivAt_id t).const_mul (b * c)).const_add 1
    have h3 : HasDerivAt (fm p c)
        (((b * c + p) * (1 + b * c * t) - (b + (b * c + p) * t) * (b * c))
          / (1 + b * c * t) ^ 2) t := h1.div h2 hD.ne'
    have h4 := (Real.hasDerivAt_log t0.ne').sub
      ((h3.log (fm_pos h t0.le t1).ne').const_mul (k : ℝ))
    refine h4.congr_deriv ?_
    have e : fm p c t = (b + (b * c + p) * t) / (1 + b * c * t) := rfl
    have alg : ∀ N D A B : ℝ, N ≠ 0 → D ≠ 0 →
        t⁻¹ - (k : ℝ) * ((A * D - N * B) / D ^ 2 / (N / D))
          = (N * D - k * (A * D - N * B) * t) / (t * N * D) := by
      intro N D A B hN0 hD0
      have ht := t0.ne'
      field_simp
    have num : (b * c + p) * (1 + b * c * t) - (b + (b * c + p) * t) * (b * c)
        = p * (1 + b * c) := by
      rw [hbdef]; ring
    rw [e, alg _ _ _ _ hN.ne' hD.ne', num]
  have val : ∀ t, 0 < t → t ≤ 1 → hm p c z k t = t → ψ t = Real.log z := by
    intro t t0 t1 ht
    have hf := fm_pos h t0.le t1
    have : Real.log (hm p c z k t) = Real.log t := by rw [ht]
    rw [hm, Real.log_mul hz.ne' (pow_pos hf _).ne', Real.log_pow] at this
    simp only [hψ]; linarith
  have vl := val l l0 (by linarith) hl
  have vm := val m (by linarith) m1'.le hm'
  have v1 : ψ 1 = 0 := by simp [hψ, fm_one h]
  have hcont : ∀ x y : ℝ, 0 < x → y ≤ 1 → ContinuousOn ψ (Set.Icc x y) := by
    intro x y x0 y1 t ht
    exact (hder t (lt_of_lt_of_le x0 ht.1) (ht.2.trans y1)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hd⟩ := exists_hasDerivAt_eq_zero lm (hcont l m l0 m1'.le) (vl.trans vm.symm)
    (fun t ht => hder t (l0.trans ht.1) (ht.2.le.trans m1'.le))
  have t0 : 0 < t := l0.trans ht.1
  have t1 : t < 1 := ht.2.trans m1'
  have hQt : Q t = 0 := by
    have hD : (0 : ℝ) < 1 + b * c * t := den_pos h t0.le t1.le
    have hN : (0 : ℝ) < b + (b * c + p) * t := num_pos h t0.le t1.le
    rcases div_eq_zero_iff.1 hd with h' | h'
    · exact h'
    · exact absurd h' (mul_pos (mul_pos t0 hN) hD).ne'
  have hQneg : ∀ s, t ≤ s → s ≤ 1 → Q s ≤ 0 := by
    intro s hts s1
    have e : Q s * t = (s - t) * ((b * c * (b * c + p)) * s * t - b) + Q t * s := by
      simp only [hQ]; ring
    rw [hQt, zero_mul, add_zero] at e
    have hbcp : b * c + p ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h.c1.le hb.le
      linarith
    have hbcp0 : 0 ≤ b * c + p := by
      have := mul_nonneg hb.le hc.le
      linarith [h.p0]
    have hmul : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx y0 y1 =>
      (mul_le_mul_of_nonneg_right hx y0).trans (by rwa [one_mul])
    have h1 : c * (b * c + p) ≤ 1 := hmul _ _ h.c1.le hbcp0 hbcp
    have h2 : c * (b * c + p) * (s * t) ≤ 1 :=
      hmul _ _ h1 (mul_nonneg (by linarith) t0.le) (hmul _ _ s1 t0.le t1.le)
    have h3 := mul_le_mul_of_nonneg_left h2 hb.le
    have h4 : (b * c * (b * c + p)) * s * t - b ≤ 0 := by linear_combination h3
    have h5 : Q s * t ≤ 0 := e ▸ mul_nonpos_of_nonneg_of_nonpos (by linarith) h4
    exact nonpos_of_mul_nonpos_left h5 t0
  have hanti : AntitoneOn ψ (Set.Icc t 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (hcont t 1 t0 le_rfl)
      (f' := fun s => Q s / (s * (b + (b * c + p) * s) * (1 + b * c * s))) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hder s (t0.trans hs.1) hs.2.le).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have s0 : 0 < s := t0.trans hs.1
      have hD : (0 : ℝ) < 1 + b * c * s := den_pos h s0.le hs.2.le
      have hN : (0 : ℝ) < b + (b * c + p) * s := num_pos h s0.le hs.2.le
      exact div_nonpos_of_nonpos_of_nonneg (hQneg s hs.1.le hs.2.le)
        (mul_pos (mul_pos s0 hN) hD).le
  have := hanti ⟨ht.2.le, m1'.le⟩ ⟨t1.le, le_rfl⟩ m1'.le
  rw [v1, vm] at this
  have := Real.log_neg hz hz1
  linarith

/-- The iterations from `0` and from `1` have a common limit. -/
lemma fixed_limit (h : Par p c z) (hz : 0 < z) (k : ℕ) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ z ∧ Tendsto (fun s => (hm p c z k)^[s] 0) atTop (𝓝 l) ∧
      Tendsto (fun s => (hm p c z k)^[s] 1) atTop (𝓝 l) := by
  set g := hm p c z k with hg
  have mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ s, 0 ≤ g^[s] x ∧ g^[s] x ≤ 1 := by
    intro x x0 x1 s
    induction s with
    | zero => exact ⟨x0, x1⟩
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      have := hm_mem (k := k) h ih.1 ih.2
      exact ⟨this.1, this.2.trans h.z1.le⟩
  have gmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → g x ≤ g y := fun x y => hm_mono h
  have step0 : ∀ s, g^[s] 0 ≤ g^[s + 1] 0 := by
    intro s
    induction s with
    | zero => exact (hm_mem h le_rfl zero_le_one).1
    | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' g (s + 1)]
      exact gmono _ _ (mem 0 le_rfl zero_le_one s).1 ih (mem 0 le_rfl zero_le_one (s + 1)).2
  have step1 : ∀ s, g^[s + 1] 1 ≤ g^[s] 1 := by
    intro s
    induction s with
    | zero => exact (hm_mem h zero_le_one le_rfl).2.trans h.z1.le
    | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' g s]
      have a1 := (mem 1 zero_le_one le_rfl (s + 1)).1
      rw [Function.iterate_succ_apply'] at a1
      exact gmono _ _ a1 (by rwa [Function.iterate_succ_apply'] at ih) (mem 1 zero_le_one le_rfl s).2
  have lim : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ l, Tendsto (fun s => g^[s] x) atTop (𝓝 l) →
      0 ≤ l ∧ l ≤ z ∧ g l = l := by
    intro x x0 x1 l hl
    have l0 : 0 ≤ l := ge_of_tendsto' hl fun s => (mem x x0 x1 s).1
    have l1 : l ≤ 1 := le_of_tendsto' hl fun s => (mem x x0 x1 s).2
    have hc : ContinuousAt g l :=
      continuousAt_const.mul ((fm_continuousAt h l0 l1).pow k)
    have h1 : Tendsto (fun s => g^[s + 1] x) atTop (𝓝 l) := hl.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun s => g^[s + 1] x) atTop (𝓝 (g l)) := by
      simp_rw [Function.iterate_succ_apply']
      exact hc.tendsto.comp hl
    have e := tendsto_nhds_unique h2 h1
    exact ⟨l0, e ▸ (hm_mem h l0 l1).2, e⟩
  have h0 := tendsto_atTop_ciSup (monotone_nat_of_le_succ step0)
    ⟨(1 : ℝ), by rintro _ ⟨s, rfl⟩; exact (mem 0 le_rfl zero_le_one s).2⟩
  have h1 := tendsto_atTop_ciInf (antitone_nat_of_succ_le step1)
    ⟨(0 : ℝ), by rintro _ ⟨s, rfl⟩; exact (mem 1 zero_le_one le_rfl s).1⟩
  set l := ⨆ s, g^[s] 0
  set m := ⨅ s, g^[s] 1
  obtain ⟨l0, lz, gl⟩ := lim 0 le_rfl zero_le_one l h0
  obtain ⟨m0, mz, gm⟩ := lim 1 zero_le_one le_rfl m h1
  have hlm : l ≤ m := by
    refine le_of_tendsto_of_tendsto' h0 h1 fun s => ?_
    induction s with
    | zero => exact zero_le_one
    | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact gmono _ _ (mem 0 le_rfl zero_le_one s).1 ih (mem 1 zero_le_one le_rfl s).2
  have heq : l = m := by
    refine le_antisymm hlm (not_lt.1 fun hlt => ?_)
    rcases le_or_gt c 0 with hc | hc
    · exact unique_nonpos h hc l0 hlt mz gl gm
    · have l0' : 0 < l := by
        rw [← gl]
        exact mul_pos hz (pow_pos (fm_pos h l0 (lz.trans h.z1.le)) _)
      exact unique_pos h hc hz l0' hlt mz gl gm
  exact ⟨l, l0, lz, h0, heq ▸ h1⟩

end Fixed

/-! ## Convergence of the root ratio -/

section Conv

variable {p c z : ℝ} {d : ℕ}

/-- Bounds for `ρ` given bounds for the ratios at the neighbours. -/
lemma rho_bounds {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {E : Finset (Sym2 V)} {U M : Finset V} {v : V} {a : Finset V → ℝ} {k R : ℕ} {lo hi : ℝ}
    (h : Par p c z) (hG : Good G d E U v k (R + 1)) (hM : Far E M v (R + 1)) (hk : k ≤ d)
    (ha : Adm p c M a)
    (ih : ∀ u ∈ nbr E v, ∀ (M' : Finset V) (a' : Finset V → ℝ), Adm p c M' a' →
      Far (del E v) M' u R → lo ≤ rho p z (del E v) (U.erase v) (fac z a') u ∧
        rho p z (del E v) (U.erase v) (fac z a') u ≤ hi) :
    z * fm p c (max 0 lo) ^ k / lam p z d (R + 1) ^ (3 * k) ≤ rho p z E U (fac z a) v ∧
      rho p z E U (fac z a) v ≤ lam p z d (R + 1) ^ (3 * k) * (z * fm p c (min 1 hi) ^ k) := by
  obtain ⟨r, hr, hc⟩ := step h hG hM hk ha
  have hlm : 0 < lam p z d (R + 1) ^ (3 * k) :=
    pow_pos (lt_of_lt_of_le one_pos (lam_ge_one h d (R + 1))) _
  have hb : ∀ u ∈ nbr E v, 0 ≤ r u ∧ r u ≤ 1 ∧ lo ≤ r u ∧ r u ≤ hi := by
    intro u hu
    obtain ⟨M', a', ha', hM', e⟩ := hr u hu
    have h1 := ih u hu M' a' ha' hM'
    have h2 := rho_mem (E := del E v) (U := U.erase v) (v := u) h.p0 h.p1 h.z0 h.z1
      (fun X => (ha' X).1)
    rw [e]
    exact ⟨h2.1, h2.2.trans h.z1.le, h1.1, h1.2⟩
  have hcard : (nbr E v).card = k := hG.deg_root
  have low : fm p c (max 0 lo) ^ k ≤ ∏ u ∈ nbr E v, fm p c (r u) := by
    rw [← hcard, ← prod_const]
    refine prod_le_prod₀ (fun u hu => ?_) fun u hu => ?_
    · have := hb u hu
      exact (fm_pos h (le_max_left _ _) ((max_le this.1 this.2.2.1).trans this.2.1)).le
    · have := hb u hu
      exact fm_mono h (le_max_left _ _) (max_le this.1 this.2.2.1) this.2.1
  have high : ∏ u ∈ nbr E v, fm p c (r u) ≤ fm p c (min 1 hi) ^ k := by
    rw [← hcard, ← prod_const]
    refine prod_le_prod₀ (fun u hu => ?_) fun u hu => ?_
    · have := hb u hu
      exact (fm_pos h this.1 this.2.1).le
    · have := hb u hu
      exact fm_mono h this.1 (le_min this.2.1 this.2.2.2) (min_le_left _ _)
  constructor
  · rw [div_le_iff₀ hlm, mul_comm (rho p z E U (fac z a) v)]
    exact (mul_le_mul_of_nonneg_left low h.z0).trans hc.2
  · exact hc.1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left high h.z0) hlm.le)

lemma bounds_tendsto (h : Par p c z) (k m : ℕ) {lo hi : ℕ → ℝ} {l₀ l₁ : ℝ}
    (hlo : Tendsto lo atTop (𝓝 l₀)) (hhi : Tendsto hi atTop (𝓝 l₁)) (h₀ : 0 ≤ l₀)
    (h₀' : l₀ ≤ 1) (h₁ : 0 ≤ l₁) (h₁' : l₁ ≤ 1) :
    Tendsto (fun R => z * fm p c (max 0 (lo R)) ^ k / lam p z d (R + m) ^ (3 * k)) atTop
        (𝓝 (hm p c z k l₀)) ∧
      Tendsto (fun R => lam p z d (R + m) ^ (3 * k) * (z * fm p c (min 1 (hi R)) ^ k)) atTop
        (𝓝 (hm p c z k l₁)) := by
  have hL := (lam_tendsto h d m).pow (3 * k)
  have e0 : Tendsto (fun R => max 0 (lo R)) atTop (𝓝 l₀) := by
    simpa [max_eq_right h₀] using (tendsto_const_nhds (x := (0 : ℝ))).max hlo
  have e1 : Tendsto (fun R => min 1 (hi R)) atTop (𝓝 l₁) := by
    simpa [min_eq_right h₁'] using (tendsto_const_nhds (x := (1 : ℝ))).min hhi
  have f0 := (((fm_continuousAt h h₀ h₀').tendsto.comp e0).pow k).const_mul z
  have f1 := (((fm_continuousAt h h₁ h₁').tendsto.comp e1).pow k).const_mul z
  refine ⟨?_, ?_⟩
  · have := f0.div hL (by simp)
    rw [one_pow, div_one] at this
    exact this
  · have := hL.mul f1
    rw [one_pow, one_mul] at this
    exact this

/-- Uniform bounds for ratios at vertices of degree `d - 1` with tree balls. -/
lemma depth (h : Par p c z) (s : ℕ) :
    ∃ lo hi : ℕ → ℝ, Tendsto lo atTop (𝓝 ((hm p c z (d - 1))^[s] 0)) ∧
      Tendsto hi atTop (𝓝 ((hm p c z (d - 1))^[s] 1)) ∧
      ∀ (R : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (E : Finset (Sym2 V))
        (U M : Finset V) (v : V) (a : Finset V → ℝ), Good G d E U v (d - 1) (R + s) →
        Far E M v (R + s) → Adm p c M a →
        lo R ≤ rho p z E U (fac z a) v ∧ rho p z E U (fac z a) v ≤ hi R := by
  induction s with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 1, tendsto_const_nhds, tendsto_const_nhds, ?_⟩
    intro R V _ _ G E U M v a _ _ ha
    have := rho_mem (E := E) (U := U) (v := v) h.p0 h.p1 h.z0 h.z1 (fun X => (ha X).1)
    exact ⟨this.1, this.2.trans h.z1.le⟩
  | succ s ih =>
    obtain ⟨lo, hi, hlo, hhi, H⟩ := ih
    have mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        0 ≤ (hm p c z (d - 1))^[s] x ∧ (hm p c z (d - 1))^[s] x ≤ 1 := by
      intro x x0 x1
      clear hlo hhi H
      induction s with
      | zero => exact ⟨x0, x1⟩
      | succ s ih =>
        rw [Function.iterate_succ_apply']
        have := hm_mem (k := d - 1) h ih.1 ih.2
        exact ⟨this.1, this.2.trans h.z1.le⟩
    have m0 := mem 0 le_rfl zero_le_one
    have m1 := mem 1 zero_le_one le_rfl
    have T := bounds_tendsto (d := d) h (d - 1) (s + 1) hlo hhi m0.1 m0.2 m1.1 m1.2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨_, _, T.1, T.2, ?_⟩
    intro R V _ _ G E U M v a hG hM ha
    have := rho_bounds (lo := lo R) (hi := hi R) (R := R + s) h hG hM (Nat.sub_le _ _) ha
      (fun u hu M' a' ha' hM' => H R V G _ _ M' u a' (hG.step hM hu).1 hM' ha')
    exact this

/-- The ratio at a vertex of degree `d` with a large tree ball is close to a constant. -/
lemma root_conv (h : Par p c z) (hz : 0 < z) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ z ∧ ∀ ε > 0, ∃ R : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (E : Finset (Sym2 V)) (U : Finset V) (v : V),
        Good G d E U v d R →
        |rho p z E U (fac z fun _ => c) v - hm p c z d l| < ε := by
  obtain ⟨l, l0, lz, h0, h1⟩ := fixed_limit h hz (d - 1)
  refine ⟨l, l0, lz, fun ε hε => ?_⟩
  have l1 : l ≤ 1 := lz.trans h.z1.le
  have hc : ContinuousAt (hm p c z d) l :=
    continuousAt_const.mul ((fm_continuousAt h l0 l1).pow d)
  have ev0 := Metric.tendsto_nhds.1 (hc.tendsto.comp h0) (ε / 2) (by linarith)
  have ev1 := Metric.tendsto_nhds.1 (hc.tendsto.comp h1) (ε / 2) (by linarith)
  obtain ⟨s, hs0, hs1⟩ := (ev0.and ev1).exists
  obtain ⟨lo, hi, hlo, hhi, H⟩ := depth (d := d) h s
  have mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      0 ≤ (hm p c z (d - 1))^[s] x ∧ (hm p c z (d - 1))^[s] x ≤ 1 := by
    intro x x0 x1
    clear hs0 hs1 hlo hhi H
    induction s with
    | zero => exact ⟨x0, x1⟩
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      have := hm_mem (k := d - 1) h ih.1 ih.2
      exact ⟨this.1, this.2.trans h.z1.le⟩
  have m0 := mem 0 le_rfl zero_le_one
  have m1 := mem 1 zero_le_one le_rfl
  have T := bounds_tendsto (d := d) h d (s + 1) hlo hhi m0.1 m0.2 m1.1 m1.2
  have t0 := Metric.tendsto_nhds.1 T.1 (ε / 2) (by linarith)
  have t1 := Metric.tendsto_nhds.1 T.2 (ε / 2) (by linarith)
  obtain ⟨R, r0, r1⟩ := (t0.and t1).exists
  refine ⟨R + s + 1, fun V _ _ G E U v hG => ?_⟩
  have ha : Adm p c (∅ : Finset V) (fun _ => c) := by
    intro X
    have := coef_bounds h
    exact ⟨this.2.2.2.2.1, this.2.2.2.2.2, fun _ => rfl⟩
  have hM : Far E (∅ : Finset V) v (R + s + 1) := fun m hm => absurd hm (notMem_empty m)
  have B := rho_bounds (lo := lo R) (hi := hi R) (R := R + s) h hG hM le_rfl ha
    (fun u hu M' a' ha' hM' => H R V G _ _ M' u a' (hG.step hM hu).1 hM' ha')
  have e : R + s + 1 = R + (s + 1) := by omega
  rw [e] at B
  rw [Real.dist_eq, abs_lt] at r0 r1 hs0 hs1
  simp only [Function.comp] at hs0 hs1
  rw [abs_lt]
  constructor <;> linarith [B.1, B.2, r0.1, r0.2, r1.1, r1.2, hs0.1, hs0.2, hs1.1, hs1.2]

end Conv

/-! ## The finite graph statements (the definitions of the mission goal) -/

/-- The number of connected components of the spanning graph with edge set `S`. -/
noncomputable def components {n : ℕ} (S : Finset (Sym2 (Fin n))) : ℕ :=
  Nat.card (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).ConnectedComponent

/-- The Tutte polynomial by the subset expansion. -/
noncomputable def tutteValue {n : ℕ} (G : SimpleGraph (Fin n)) (x y : ℝ) : ℝ :=
  ∑ A ∈ G.edgeFinset.powerset,
    (x-1)^(components A - components G.edgeFinset) * (y-1)^(A.card + components A - n)

/-- The fraction of vertices on a cycle of length at most `L`. -/
noncomputable def shortFraction {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) : ℝ :=
  ((Finset.univ.filter fun x => ∃ w : G.Walk x x, w.IsCycle ∧ w.length ≤ L).card : ℝ) / n

/-- A sequence of `d`-regular graphs with few short cycles. -/
structure LargeGirthSeq (d : ℕ) (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))) : Prop where
  top : Tendsto n atTop atTop
  reg : ∀ i v, (G i).degree v = d
  short : ∀ L : ℕ, Tendsto (fun i => shortFraction (G i) L) atTop (𝓝 0)

/-! ### Vertices with a tree ball -/

section Ball

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The vertices reachable from `w` in at most `r` steps. -/
noncomputable def ball (G : SimpleGraph V) (w : V) : ℕ → Finset V
  | 0 => {w}
  | r + 1 => ball G w r ∪ (ball G w r).biUnion fun u => G.neighborFinset u

lemma mem_ball (G : SimpleGraph V) {w v : V} (q : G.Walk w v) :
    ∀ r, q.length ≤ r → v ∈ ball G w r := by
  have mono : ∀ r s, r ≤ s → ball G w r ⊆ ball G w s := by
    intro r s h
    induction h with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans subset_union_left
  have main : ∀ {a b : V} (p : G.Walk a b), b = w → a ∈ ball G w p.length := by
    intro a b p
    induction p with
    | nil => rintro rfl; simp [ball]
    | cons hadj p ih =>
      intro hb
      rw [Walk.length_cons, ball]
      exact mem_union_right _ (mem_biUnion.2 ⟨_, ih hb, by simpa using hadj.symm⟩)
  intro r hr
  have h1 := main q.reverse rfl
  rw [Walk.length_reverse] at h1
  exact mono _ _ hr h1

lemma card_ball {G : SimpleGraph V} {d : ℕ} (hd : ∀ u, G.degree u = d) (w : V) (r : ℕ) :
    (ball G w r).card ≤ (d + 1) ^ r := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    rw [ball, pow_succ]
    refine (card_union_le _ _).trans ?_
    have : ((ball G w r).biUnion fun u => G.neighborFinset u).card ≤ (ball G w r).card * d := by
      exact card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun u _ => by
        rw [card_neighborFinset_eq_degree, hd])
    calc (ball G w r).card + ((ball G w r).biUnion fun u => G.neighborFinset u).card
        ≤ (ball G w r).card * (d + 1) := by rw [mul_add, mul_one, add_comm]; omega
      _ ≤ (d + 1) ^ r * (d + 1) := Nat.mul_le_mul_right _ ih

/-- Vertices on a cycle of length at most `L`. -/
noncomputable def shortSet (G : SimpleGraph V) (L : ℕ) : Finset V :=
  univ.filter fun x => ∃ w : G.Walk x x, w.IsCycle ∧ w.length ≤ L

/-- Vertices within distance `R` of a short cycle. -/
noncomputable def badSet (G : SimpleGraph V) (R : ℕ) : Finset V :=
  (shortSet G (2 * R + 2)).biUnion fun w => ball G w R

lemma card_badSet {G : SimpleGraph V} {d : ℕ} (hd : ∀ u, G.degree u = d) (R : ℕ) :
    (badSet G R).card ≤ (shortSet G (2 * R + 2)).card * (d + 1) ^ R := by
  exact card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun u _ => card_ball hd u R)

lemma good_of_notMem {G : SimpleGraph V} {d R : ℕ} (hd : ∀ u, G.degree u = d) {v : V}
    (hv : v ∉ badSet G R) : Good G d G.edgeFinset univ v d R := by
  have hgr : gr G.edgeFinset = G := by
    rw [gr, coe_edgeFinset, fromEdgeSet_edgeSet]
  have hnbr : ∀ u, (nbr G.edgeFinset u).card = d := by
    intro u
    rw [← hd u, ← card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp [nbr, hgr]
  refine ⟨fun e he => mem_edgeFinset.1 he, fun _ _ y _ => mem_univ y, mem_univ _, hnbr v,
    fun w _ _ _ => hnbr w, fun w q hq c hc => ?_⟩
  by_contra h
  apply hv
  refine mem_biUnion.2 ⟨w, mem_filter.2 ⟨mem_univ _, c, hc, not_lt.1 h⟩, ?_⟩
  refine mem_ball G (q.reverse.mapLe hgr.le) R ?_
  rw [Walk.length_map, Walk.length_reverse]
  exact hq

end Ball

/-! ### The interpolating sum and its derivative -/

section Deriv

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `W(z)` for a finite graph with edge set `E`. -/
noncomputable def Wz (p c : ℝ) (E : Finset (Sym2 V)) (z : ℝ) : ℝ := Z p E univ (fac z fun _ => c)

noncomputable def Wd (p c : ℝ) (E : Finset (Sym2 V)) (z : ℝ) : ℝ :=
  ∑ A ∈ E.powerset, wt p E A * ∑ X ∈ comps A univ,
    (∏ Y ∈ (comps A univ).erase X, fac z (fun _ => c) Y) * (c * (X.card * z ^ (X.card - 1)))

lemma hasDerivAt_Wz (p c : ℝ) (E : Finset (Sym2 V)) (z : ℝ) :
    HasDerivAt (Wz p c E) (Wd p c E z) z := by
  have : ∀ A ∈ E.powerset, HasDerivAt
      (fun z => wt p E A * ∏ X ∈ comps A univ, fac z (fun _ => c) X)
      (wt p E A * ∑ X ∈ comps A univ,
        (∏ Y ∈ (comps A univ).erase X, fac z (fun _ => c) Y) * (c * (X.card * z ^ (X.card - 1))))
      z := by
    intro A _
    refine HasDerivAt.const_mul _ ?_
    have := HasDerivAt.finsetProd (u := comps A univ)
      (f := fun X z => fac z (fun _ => c) X)
      (f' := fun X => c * (X.card * z ^ (X.card - 1))) (x := z)
      (fun X _ => ((hasDerivAt_pow X.card z).const_mul c).const_add 1)
    simp only [smul_eq_mul] at this
    convert this using 1
    funext y
    simp
  exact HasDerivAt.fun_sum this

lemma continuous_Wd (p c : ℝ) (E : Finset (Sym2 V)) : Continuous (Wd p c E) := by
  unfold Wd fac
  fun_prop

lemma Wd_eq (p c : ℝ) (E : Finset (Sym2 V)) {z : ℝ} (hz : z ≠ 0) :
    Wd p c E z = ∑ v, c / z * Z1 p z E univ (fac z fun _ => c) v := by
  simp only [Wd, Z1]
  rw [← mul_sum, sum_comm, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_sum, mul_left_comm]
  congr 1
  have := sum_comps_card A (fun X =>
    (∏ Y ∈ (comps A univ).erase X, fac z (fun _ => c) Y) * z ^ X.card)
  simp only [others]
  rw [this, mul_sum]
  refine sum_congr rfl fun X hX => ?_
  have h1 := comps_pos hX
  have e : z ^ X.card = z ^ (X.card - 1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel h1]
  rw [e]
  field_simp

lemma Wd_div (p c : ℝ) (E : Finset (Sym2 V)) {z : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hz : 0 < z)
    (hz1 : z < 1) (hc : -1 ≤ c) :
    Wd p c E z / Wz p c E z
      = ∑ v, c * rho p z E univ (fac z fun _ => c) v
          / (z * (1 + c * rho p z E univ (fac z fun _ => c) v)) := by
  rw [Wd_eq p c E hz.ne', sum_div]
  refine sum_congr rfl fun v _ => ?_
  have h0 := Z0_pos (E := E) (U := univ) (v := v) hp0 hp1 hz.le hz1 (a := fun _ => c)
    (fun _ => hc)
  have hr := rho_mem (E := E) (U := univ) (v := v) hp0 hp1 hz.le hz1 (a := fun _ => c)
    (fun _ => hc)
  have hW : Wz p c E z = Z0 p E univ (fac z fun _ => c) v
      + c * Z1 p z E univ (fac z fun _ => c) v :=
    Z_eq_Z0_add (mem_univ v) (fun _ _ => rfl)
  have h1 : Z1 p z E univ (fac z fun _ => c) v
      = rho p z E univ (fac z fun _ => c) v * Z0 p E univ (fac z fun _ => c) v := by
    rw [rho, div_mul_cancel₀ _ h0.ne']
  set r := rho p z E univ (fac z fun _ => c) v
  have h2 : 0 < 1 + c * r := by
    have := mul_le_mul_of_nonneg_right hc hr.1
    linarith [hr.2]
  rw [hW, h1]
  have := h0.ne'
  have := h2.ne'
  have := hz.ne'
  have e : Z0 p E univ (fac z fun _ => c) v + c * (r * Z0 p E univ (fac z fun _ => c) v)
      = Z0 p E univ (fac z fun _ => c) v * (1 + c * r) := by ring
  rw [e]
  field_simp

/-- The per-vertex term of the derivative is bounded. -/
lemma term_bound {c z r : ℝ} (hc : -1 ≤ c) (hc1 : c ≤ 1) (hz : 0 < z) (hz1 : z < 1)
    (r0 : 0 ≤ r) (rz : r ≤ z) : |c * r / (z * (1 + c * r))| ≤ 1 / (1 - z) := by
  have h2 : 1 - z ≤ 1 + c * r := by
    have := mul_le_mul_of_nonneg_right hc r0
    linarith
  have h3 : 0 < 1 + c * r := lt_of_lt_of_le (by linarith) h2
  have h4 : |c * r| ≤ z := by
    rw [abs_mul, abs_of_nonneg r0]
    exact le_trans (mul_le_of_le_one_left r0 (abs_le.2 ⟨hc, hc1⟩)) rz
  rw [abs_div, abs_of_pos (mul_pos hz h3), div_le_div_iff₀ (mul_pos hz h3) (by linarith),
    one_mul]
  exact mul_le_mul h4 h2 (by linarith) hz.le

end Deriv

/-! ### The limit of the derivative -/

/-- A sequence squeezed by convergent sequences with vanishing error. -/
lemma limit_of_approx {a : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {t e : ℕ → ℝ}
    (hab : ∀ m, ∀ᶠ i in atTop, |a i - b m i| ≤ e m) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ m, Tendsto (b m) atTop (𝓝 (t m))) :
    Tendsto a atTop (𝓝 (limUnder atTop t)) := by
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := (he.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by linarith))).exists
    have h1 := Metric.tendsto_nhds.1 (hb m) (ε / 4) (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hab m).and h1)
    refine ⟨N, fun i hi => ?_⟩
    have A := hN i hi
    have B := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at A B ⊢
    rw [abs_le] at A B
    constructor <;> linarith [A.1.1, A.1.2, A.2.1, A.2.2, B.1.1, B.1.2, B.2.1, B.2.2]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have ht : Tendsto t atTop (𝓝 L) := by
    have h1 : ∀ m, |L - t m| ≤ e m := fun m =>
      le_of_tendsto ((hL.sub (hb m)).abs) (hab m)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) he
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact h1 m
  rwa [ht.limUnder_eq]

lemma deriv_limit {d : ℕ} {p c z : ℝ} (h : Par p c z) (hz : 0 < z) :
    ∃ Λ : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      Tendsto (fun i => Wd p c (G i).edgeFinset z / Wz p c (G i).edgeFinset z / n i)
        atTop (𝓝 Λ) := by
  obtain ⟨l, l0, lz, hroot⟩ := root_conv (d := d) h hz
  set rs := hm p c z d l with hrs
  have hrs0 := hm_mem (k := d) h l0 (lz.trans h.z1.le)
  set φ : ℝ → ℝ := fun r => c * r / (z * (1 + c * r)) with hφ
  refine ⟨φ rs, fun n G hG => ?_⟩
  have h1z : (0 : ℝ) < 1 - z := by linarith [h.z1]
  have hcont : ContinuousAt φ rs := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (mul_pos hz ?_).ne'
    have := mul_le_mul_of_nonneg_right h.c0.le hrs0.1
    have := hrs0.2
    linarith [h.z1]
  have hrsb : |φ rs| ≤ 1 / (1 - z) := term_bound h.c0.le h.c1.le hz h.z1 hrs0.1 hrs0.2
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hcont (ε / 3) (by linarith)
  obtain ⟨R, hR⟩ := hroot δ hδ
  set C : ℝ := 2 / (1 - z) * (d + 1) ^ R with hC
  have hC0 : 0 < C := mul_pos (div_pos two_pos h1z) (pow_pos (by positivity) _)
  have hs := (hG.short (2 * R + 2)).const_mul C
  rw [mul_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by linarith)),
    hG.top.eventually_ge_atTop 1] with i hi hn
  have hn' : (0 : ℝ) < n i := by exact_mod_cast hn
  have hreg : ∀ u, (G i).degree u = d := fun u => hG.reg i u
  set ρ : Fin (n i) → ℝ := fun v => rho p z (G i).edgeFinset univ (fac z fun _ => c) v with hρ
  have hρb : ∀ v, 0 ≤ ρ v ∧ ρ v ≤ z := fun v =>
    rho_mem h.p0 h.p1 h.z0 h.z1 (fun _ => h.c0.le)
  have hsum : Wd p c (G i).edgeFinset z / Wz p c (G i).edgeFinset z = ∑ v, φ (ρ v) :=
    Wd_div p c _ h.p0 h.p1 hz h.z1 h.c0.le
  have hterm : ∀ v, |φ (ρ v) - φ rs|
      ≤ ε / 3 + (if v ∈ badSet (G i) R then 2 / (1 - z) else 0) := by
    intro v
    split_ifs with hv
    · have h1 := term_bound h.c0.le h.c1.le hz h.z1 (hρb v).1 (hρb v).2
      have h2 := abs_sub (φ (ρ v)) (φ rs)
      have e : 2 / (1 - z) = 1 / (1 - z) + 1 / (1 - z) := by ring
      linarith
    · rw [add_zero]
      have := hR _ (G i) (G i).edgeFinset univ v (good_of_notMem hreg hv)
      exact (hδ' (by rw [Real.dist_eq]; exact this)).le
  have htot : |∑ v, φ (ρ v) - n i * φ rs|
      ≤ n i * (ε / 3) + (badSet (G i) R).card * (2 / (1 - z)) := by
    have e : ∑ v, φ (ρ v) - n i * φ rs = ∑ v, (φ (ρ v) - φ rs) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v _ => hterm v).trans ?_)
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_mem,
      univ_inter, sum_const, nsmul_eq_mul]
  have hbad : ((badSet (G i) R).card : ℝ) * (2 / (1 - z)) ≤ C * shortFraction (G i) (2 * R + 2)
      * n i := by
    have h1 : ((badSet (G i) R).card : ℝ)
        ≤ (shortSet (G i) (2 * R + 2)).card * (d + 1) ^ R := by
      exact_mod_cast card_badSet hreg R
    have h2 : shortFraction (G i) (2 * R + 2)
        = (shortSet (G i) (2 * R + 2)).card / (n i : ℝ) := rfl
    have e : C * ((shortSet (G i) (2 * R + 2)).card / (n i : ℝ)) * n i
        = (shortSet (G i) (2 * R + 2)).card * (d + 1) ^ R * (2 / (1 - z)) := by
      rw [hC]; field_simp
    rw [h2, e]
    exact mul_le_mul_of_nonneg_right h1 (div_nonneg two_pos.le h1z.le)
  rw [hsum, Real.dist_eq]
  have e : (∑ v, φ (ρ v)) / n i - φ rs = (∑ v, φ (ρ v) - n i * φ rs) / n i := by
    field_simp
  rw [e, abs_div, abs_of_pos hn', div_lt_iff₀ hn']
  refine lt_of_le_of_lt (htot.trans (add_le_add le_rfl hbad)) ?_
  have := mul_lt_mul_of_pos_right hi hn'
  have := mul_pos hε hn'
  linarith

/-! ### Passing to `z = 1` -/

lemma close_factor {c z : ℝ} {s : ℕ} (hc : |c| < 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    Close (Real.exp (|c| / (1 - |c|) * (1 - z) * s)) (1 + c * z ^ s) (1 + c) := by
  have h1 : (0 : ℝ) < 1 - |c| := by linarith
  have hzs : z ^ s ≤ 1 := pow_le_one₀ z0 z1
  have hb : 1 - z ^ s ≤ s * (1 - z) := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ z - 1 by linarith) s
    rw [add_sub_cancel] at this
    linarith
  set δ := |c| / (1 - |c|) * (1 - z) * s with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg (mul_nonneg (div_nonneg (abs_nonneg _) h1.le) (by linarith))
    (Nat.cast_nonneg _)
  have low : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → 1 - |c| ≤ 1 + c * w := by
    intro w w0 w1
    have h2 := mul_le_mul_of_nonneg_right (neg_abs_le c) w0
    have h3 := mul_le_of_le_one_right (abs_nonneg c) w1
    linarith
  have key : ∀ u w : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ w → w ≤ 1 → |u - w| ≤ s * (1 - z) →
      1 + c * u ≤ Real.exp δ * (1 + c * w) := by
    intro u w _ _ w0 w1 huw
    have h2 := low w w0 w1
    have h3 : c * (u - w) ≤ δ * (1 - |c|) := by
      have e : δ * (1 - |c|) = |c| * (s * (1 - z)) := by
        rw [hδ]; field_simp
      rw [e]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left huw (abs_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left h2 hδ0
    have h5 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp δ) (h1.le.trans h2)
    linear_combination h3 + h4 + h5
  have hz0' : 0 ≤ z ^ s := pow_nonneg z0 s
  have d1 : |z ^ s - 1| ≤ s * (1 - z) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hb
  refine ⟨?_, ?_⟩
  · simpa using key (z ^ s) 1 hz0' hzs zero_le_one le_rfl d1
  · simpa using key 1 (z ^ s) zero_le_one le_rfl hz0' hzs (by rw [abs_sub_comm]; exact d1)

lemma Wz_close {V : Type} [Fintype V] [DecidableEq V] {p c z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc : |c| < 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) (E : Finset (Sym2 V)) :
    Close (Real.exp (|c| / (1 - |c|) * (1 - z) * Fintype.card V)) (Wz p c E z) (Wz p c E 1) := by
  refine Close.sum (fun A _ => (wt_pos hp0 hp1 _ _).le) fun A _ => ?_
  have hsum : ∑ X ∈ comps A (univ : Finset V), (X.card : ℝ) = Fintype.card V := by
    have := sum_comps_card A (fun _ => (1 : ℝ))
    simpa using this.symm
  have hexp : Real.exp (|c| / (1 - |c|) * (1 - z) * Fintype.card V)
      = ∏ X ∈ comps A (univ : Finset V), Real.exp (|c| / (1 - |c|) * (1 - z) * X.card) := by
    rw [← Real.exp_sum, ← mul_sum, hsum]
  have hc' := abs_lt.1 hc
  have nn : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → ∀ s : ℕ, 0 ≤ 1 + c * w ^ s := by
    intro w w0 w1 s
    have h1 : w ^ s ≤ 1 := pow_le_one₀ w0 w1
    have h2 := mul_le_mul_of_nonneg_right hc'.1.le (pow_nonneg w0 s)
    linarith
  unfold fac
  rw [hexp]
  constructor
  · rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun X _ => nn z z0 z1 _) fun X _ => ?_
    simpa using (close_factor (s := X.card) hc z0 z1).1
  · rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun X _ => nn 1 zero_le_one le_rfl _) fun X _ => ?_
    simpa using (close_factor (s := X.card) hc z0 z1).2

lemma Wz_pos {V : Type} [Fintype V] [DecidableEq V] {p c z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc : |c| < 1) (z0 : 0 ≤ z) (z1 : z ≤ 1) (E : Finset (Sym2 V)) : 0 < Wz p c E z := by
  have hc' := abs_lt.1 hc
  refine sum_pos (fun A _ => mul_pos (wt_pos hp0 hp1 _ _) (prod_pos fun X _ => ?_))
    ⟨∅, empty_mem_powerset _⟩
  have h1 : z ^ X.card ≤ 1 := pow_le_one₀ z0 z1
  have h2 := mul_le_mul_of_nonneg_right hc'.1.le (pow_nonneg z0 X.card)
  unfold fac
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h, mul_one]; linarith
  · linarith

lemma Wz_zero {V : Type} [Fintype V] [DecidableEq V] (p c : ℝ) (E : Finset (Sym2 V)) :
    Wz p c E 0 = 1 := by
  rw [Wz, Z, ← sum_wt p E]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_eq_one, mul_one]
  intro X hX
  simp [fac, zero_pow (Nat.one_le_iff_ne_zero.1 (comps_pos hX))]

/-- **The component interpolation limit.** For `0 < p < 1` and `-1 < c < 1` the normalised
logarithm of `W(1)` has a limit that does not depend on the sequence of graphs. -/
theorem log_Wz_limit (d : ℕ) (p c : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hc : |c| < 1) :
    ∃ L : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      Tendsto (fun i => Real.log (Wz p c (G i).edgeFinset 1) / n i) atTop (𝓝 L) := by
  have hc' := abs_lt.1 hc
  have par : ∀ z, 0 ≤ z → z < 1 → Par p c z := fun z z0 z1 =>
    ⟨hp0, hp1, hc'.1, hc'.2, z0, z1⟩
  have hΛ : ∀ z : ℝ, ∃ Λ : ℝ, 0 < z → z < 1 → ∀ (n : ℕ → ℕ)
      (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      Tendsto (fun i => Wd p c (G i).edgeFinset z / Wz p c (G i).edgeFinset z / n i)
        atTop (𝓝 Λ) := by
    intro z
    by_cases h : 0 < z ∧ z < 1
    · obtain ⟨Λ, hΛ⟩ := deriv_limit (d := d) (par z h.1.le h.2) h.1
      exact ⟨Λ, fun _ _ => hΛ⟩
    · exact ⟨0, fun h0 h1 => absurd ⟨h0, h1⟩ h⟩
  choose Λ hΛ using hΛ
  set zs : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2) with hzs
  have hzs01 : ∀ m, 0 < zs m ∧ zs m < 1 := by
    intro m
    have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h3 : 1 / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one h2]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h4 : 0 < 1 / ((m : ℝ) + 2) := div_pos one_pos h2
    simp only [hzs]
    constructor <;> linarith
  refine ⟨limUnder atTop fun m => ∫ z in (0 : ℝ)..zs m, Λ z, fun n G hG => ?_⟩
  set κ := |c| / (1 - |c|) with hκ
  refine limit_of_approx (b := fun m i => Real.log (Wz p c (G i).edgeFinset (zs m)) / n i)
    (e := fun m => κ * (1 - zs m)) (fun m => ?_) ?_ (fun m => ?_)
  · filter_upwards [hG.top.eventually_ge_atTop 1] with i hn
    have hn' : (0 : ℝ) < n i := by exact_mod_cast hn
    have z0 := (hzs01 m).1.le
    have z1 := (hzs01 m).2.le
    have C := Wz_close hp0 hp1 hc z0 z1 (G i).edgeFinset
    rw [Fintype.card_fin] at C
    have a := Wz_pos hp0 hp1 hc z0 z1 (G i).edgeFinset
    have b := Wz_pos hp0 hp1 hc zero_le_one le_rfl (G i).edgeFinset
    have l1 := Real.log_le_log a C.1
    have l2 := Real.log_le_log b C.2
    rw [Real.log_mul (Real.exp_ne_zero _) b.ne', Real.log_exp] at l1
    rw [Real.log_mul (Real.exp_ne_zero _) a.ne', Real.log_exp] at l2
    rw [← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn', abs_le]
    constructor <;> linarith
  · have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun m => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]
      ring
    have := h1.const_mul κ
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    simp only [hzs]; ring
  · have z0 := (hzs01 m).1
    have z1 := (hzs01 m).2
    set F' : ℕ → ℝ → ℝ := fun i z =>
      Wd p c (G i).edgeFinset z / Wz p c (G i).edgeFinset z / n i with hF'
    have pos : ∀ (i : ℕ) (z : ℝ), z ∈ Set.Icc 0 (zs m) → 0 < Wz p c (G i).edgeFinset z :=
      fun i z hz => Wz_pos hp0 hp1 hc hz.1 (hz.2.trans z1.le) _
    have cont : ∀ i, ContinuousOn (F' i) (Set.Icc 0 (zs m)) := by
      intro i
      refine ContinuousOn.div_const (ContinuousOn.div (continuous_Wd _ _ _).continuousOn ?_
        fun z hz => (pos i z hz).ne') _
      exact fun z _ => (hasDerivAt_Wz p c _ z).continuousAt.continuousWithinAt
    have ftc : ∀ i, ∫ z in (0 : ℝ)..zs m, F' i z
        = Real.log (Wz p c (G i).edgeFinset (zs m)) / n i := by
      intro i
      have der : ∀ z ∈ Set.uIcc 0 (zs m),
          HasDerivAt (fun z => Real.log (Wz p c (G i).edgeFinset z) / n i) (F' i z) z := by
        intro z hz
        rw [Set.uIcc_of_le z0.le] at hz
        exact ((hasDerivAt_Wz p c _ z).log (pos i z hz).ne').div_const _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der
        ((cont i).intervalIntegrable_of_Icc z0.le), Wz_zero, Real.log_one, zero_div, sub_zero]
    refine Tendsto.congr ftc ?_
    have hbound : ∀ i, ∀ z ∈ Set.Ioc 0 (zs m), ‖F' i z‖ ≤ 1 / (1 - zs m) := by
      intro i z hz
      have hz1 : z < 1 := lt_of_le_of_lt hz.2 z1
      have e : Wd p c (G i).edgeFinset z / Wz p c (G i).edgeFinset z
          = ∑ v, c * rho p z (G i).edgeFinset univ (fac z fun _ => c) v
              / (z * (1 + c * rho p z (G i).edgeFinset univ (fac z fun _ => c) v)) :=
        Wd_div p c _ hp0 hp1 hz.1 hz1 hc'.1.le
      have hle : |Wd p c (G i).edgeFinset z / Wz p c (G i).edgeFinset z|
          ≤ n i * (1 / (1 - zs m)) := by
        rw [e]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ v : Fin (n i), |c * rho p z (G i).edgeFinset univ (fac z fun _ => c) v
            / (z * (1 + c * rho p z (G i).edgeFinset univ (fac z fun _ => c) v))|
            ≤ 1 / (1 - zs m) := by
          intro v
          have r := rho_mem (E := (G i).edgeFinset) (U := univ) (v := v) hp0 hp1 hz.1.le hz1
            (a := fun _ => c) (fun _ => hc'.1.le)
          exact (term_bound hc'.1.le hc'.2.le hz.1 hz1 r.1 r.2).trans
            (one_div_le_one_div_of_le (by linarith) (by linarith [hz.2]))
        refine (sum_le_sum fun v _ => this v).trans ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : (0 : ℝ) ≤ 1 / (1 - zs m) := div_nonneg zero_le_one (by linarith)
      rw [Real.norm_eq_abs]
      simp only [hF']
      rw [abs_div, Nat.abs_cast]
      rcases (Nat.cast_nonneg (n i) : (0 : ℝ) ≤ n i).eq_or_lt with h0 | h0
      · rw [← h0, div_zero]; exact h1
      · rw [div_le_iff₀ h0, mul_comm]; exact hle
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 1 / (1 - zs m)) (Eventually.of_forall fun i => ?_)
      (Eventually.of_forall fun i => Eventually.of_forall fun z hz => ?_)
      intervalIntegrable_const (Eventually.of_forall fun z hz => ?_)
    · rw [Set.uIoc_of_le z0.le]
      exact ((cont i).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · rw [Set.uIoc_of_le z0.le] at hz
      exact hbound i z hz
    · rw [Set.uIoc_of_le z0.le] at hz
      exact hΛ z hz.1 (lt_of_le_of_lt hz.2 z1) n G hG

/-! ## Component counting -/

section Count

variable {n : ℕ}

/-- The number of components, as the number of component vertex sets. -/
noncomputable def kc (A : Finset (Sym2 (Fin n))) : ℕ := (comps A univ).card

lemma components_eq (A : Finset (Sym2 (Fin n))) : components A = kc A := by
  have hwd : ∀ (u v : Fin n), (gr A).Reachable u v → comp A u = comp A v :=
    fun u v h => comp_eq_iff.2 h
  let f : (gr A).ConnectedComponent → {X // X ∈ comps A univ} :=
    fun C => C.lift (fun u => ⟨comp A u, mem_image_of_mem _ (mem_univ u)⟩)
      (fun u v p _ => Subtype.ext (hwd u v p.reachable))
  have hf : Function.Bijective f := by
    constructor
    · intro C D
      induction C using ConnectedComponent.ind with | _ u =>
      induction D using ConnectedComponent.ind with | _ v =>
      intro h
      exact ConnectedComponent.sound (comp_eq_iff.1 (congrArg Subtype.val h))
    · rintro ⟨X, hX⟩
      obtain ⟨u, _, rfl⟩ := mem_image.1 hX
      exact ⟨(gr A).connectedComponentMk u, rfl⟩
  unfold components kc
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe]

lemma reach_mono {A B : Finset (Sym2 (Fin n))} (h : A ⊆ B) {x y : Fin n}
    (hr : (gr A).Reachable x y) : (gr B).Reachable x y :=
  hr.mono (fromEdgeSet_mono (by exact_mod_cast h))

/-- A coarser labelling has at most as many classes. -/
lemma kc_le_of {A B : Finset (Sym2 (Fin n))} (h : ∀ x y, comp A x = comp A y → comp B x = comp B y) :
    kc B ≤ kc A := by
  refine card_le_card_of_forall_subsingleton (fun Y X => ∃ x, comp B x = Y ∧ comp A x = X)
    (fun Y hY => ?_) fun X _ => ?_
  · obtain ⟨x, _, rfl⟩ := mem_image.1 hY
    exact ⟨comp A x, mem_image_of_mem _ (mem_univ x), x, rfl, rfl⟩
  · rintro Y ⟨_, x, hx, hxX⟩ Y' ⟨_, y, hy, hyX⟩
    rw [← hx, ← hy]
    exact h x y (hxX.trans hyX.symm)

lemma kc_anti {A B : Finset (Sym2 (Fin n))} (h : A ⊆ B) : kc B ≤ kc A :=
  kc_le_of fun _ _ e => comp_eq_iff.2 (reach_mono h (comp_eq_iff.1 e))

lemma reach_insert {A : Finset (Sym2 (Fin n))} {a b x y : Fin n}
    (h : (gr (insert s(a, b) A)).Reachable x y) :
    (gr A).Reachable x y ∨ (((gr A).Reachable x a ∨ (gr A).Reachable x b) ∧
      ((gr A).Reachable y a ∨ (gr A).Reachable y b)) := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl (Reachable.refl _)
  | @tail u w _ hadj ih =>
    rw [fromEdgeSet_adj] at hadj
    obtain ⟨he, hne⟩ := hadj
    rcases mem_insert.1 (mem_coe.1 he) with he | he
    · have hu : (u = a ∧ w = b) ∨ (u = b ∧ w = a) := Sym2.eq_iff.1 he
      have hx : (gr A).Reachable x a ∨ (gr A).Reachable x b := by
        rcases ih with ih | ⟨ih, _⟩
        · rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl ih
          · exact Or.inr ih
        · exact ih
      refine Or.inr ⟨hx, ?_⟩
      rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (Reachable.refl _)
      · exact Or.inl (Reachable.refl _)
    · have huw : (gr A).Reachable u w :=
        Adj.reachable ((fromEdgeSet_adj _).2 ⟨mem_coe.2 he, hne⟩)
      rcases ih with ih | ⟨h1, h2⟩
      · exact Or.inl (ih.trans huw)
      refine Or.inr ⟨h1, ?_⟩
      exact h2.imp (fun h => huw.symm.trans h) (fun h => huw.symm.trans h)

lemma kc_insert_reach {A : Finset (Sym2 (Fin n))} {a b : Fin n} (h : (gr A).Reachable a b) :
    kc (insert s(a, b) A) = kc A := by
  refine le_antisymm (kc_anti (subset_insert _ _)) (kc_le_of fun x y e => ?_)
  rw [comp_eq_iff] at e ⊢
  rcases reach_insert e with e | ⟨hx, hy⟩
  · exact e
  have hx' : (gr A).Reachable x a := hx.elim id fun hx => hx.trans h.symm
  have hy' : (gr A).Reachable y a := hy.elim id fun hy => hy.trans h.symm
  exact hx'.trans hy'.symm

lemma kc_le_insert (A : Finset (Sym2 (Fin n))) (a b : Fin n) :
    kc A ≤ kc (insert s(a, b) A) + 1 := by
  have key : ((comps A univ).erase (comp A a)).card ≤ kc (insert s(a, b) A) := by
    refine card_le_card_of_forall_subsingleton
      (fun X Y => ∃ x, comp A x = X ∧ comp (insert s(a, b) A) x = Y)
      (fun X hX => ?_) fun Y _ => ?_
    · obtain ⟨x, _, rfl⟩ := mem_image.1 (mem_of_mem_erase hX)
      exact ⟨_, mem_image_of_mem _ (mem_univ x), x, rfl, rfl⟩
    · rintro X ⟨hX, x, hx, hxY⟩ X' ⟨hX', y, hy, hyY⟩
      rw [← hx, ← hy, comp_eq_iff]
      rcases reach_insert (comp_eq_iff.1 (hxY.trans hyY.symm)) with e | ⟨h1, h2⟩
      · exact e
      have nx : ¬ (gr A).Reachable x a := fun h =>
        (mem_erase.1 hX).1 (hx.symm.trans (comp_eq_iff.2 h))
      have ny : ¬ (gr A).Reachable y a := fun h =>
        (mem_erase.1 hX').1 (hy.symm.trans (comp_eq_iff.2 h))
      exact (h1.resolve_left nx).trans (h2.resolve_left ny).symm
  have hm : comp A a ∈ comps A univ := mem_image_of_mem _ (mem_univ a)
  rw [card_erase_of_mem hm] at key
  unfold kc at key ⊢
  omega

lemma kc_insert_lt {A : Finset (Sym2 (Fin n))} {a b : Fin n} (h : ¬ (gr A).Reachable a b) :
    kc (insert s(a, b) A) + 1 = kc A := by
  refine le_antisymm ?_ (kc_le_insert A a b)
  have hab : a ≠ b := fun e => h (e ▸ Reachable.refl _)
  have hr : (gr (insert s(a, b) A)).Reachable a b :=
    Adj.reachable ((fromEdgeSet_adj _).2 ⟨mem_coe.2 (mem_insert_self _ _), hab⟩)
  have key : kc (insert s(a, b) A) ≤ ((comps A univ).erase (comp A b)).card := by
    refine card_le_card_of_forall_subsingleton
      (fun Y X => ∃ x, comp (insert s(a, b) A) x = Y ∧ comp A x = X)
      (fun Y hY => ?_) fun X _ => ?_
    · obtain ⟨x, _, rfl⟩ := mem_image.1 hY
      by_cases hx : comp A x = comp A b
      · refine ⟨comp A a, mem_erase.2 ⟨fun e => h (comp_eq_iff.1 e),
          mem_image_of_mem _ (mem_univ a)⟩, a, ?_, rfl⟩
        rw [comp_eq_iff]
        exact hr.trans (reach_mono (subset_insert _ _) (comp_eq_iff.1 hx).symm)
      · exact ⟨comp A x, mem_erase.2 ⟨hx, mem_image_of_mem _ (mem_univ x)⟩, x, rfl, rfl⟩
    · rintro Y ⟨_, x, hx, hxX⟩ Y' ⟨_, y, hy, hyX⟩
      rw [← hx, ← hy, comp_eq_iff]
      exact reach_mono (subset_insert _ _) (comp_eq_iff.1 (hxX.trans hyX.symm))
  have hm : comp A b ∈ comps A univ := mem_image_of_mem _ (mem_univ b)
  rw [card_erase_of_mem hm] at key
  have := card_pos.2 ⟨_, hm⟩
  unfold kc at key ⊢
  omega

lemma kc_empty : kc (∅ : Finset (Sym2 (Fin n))) = n := by
  have h : ∀ u : Fin n, comp (∅ : Finset (Sym2 (Fin n))) u = {u} := by
    intro u
    ext v
    rw [mem_comp, mem_singleton]
    constructor
    · intro h
      exact not_reach_iso (by simp) h
    · rintro rfl
      exact Reachable.refl _
  unfold kc comps
  rw [card_image_of_injective _ fun u v e => ?_, card_univ, Fintype.card_fin]
  rwa [h, h, singleton_inj] at e

/-- A spanning forest inside `A`: removing `|A| + k(A) - n` edges keeps the components. -/
lemma exists_remove (A : Finset (Sym2 (Fin n))) :
    ∃ R ⊆ A, R.card + n = A.card + kc A ∧ kc (A \ R) = kc A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp [kc_empty], by simp⟩
  | insert e A he ih =>
    obtain ⟨R, hR, h1, h2⟩ := ih
    induction e using Sym2.ind with | _ a b =>
    by_cases hr : (gr A).Reachable a b
    · have k := kc_insert_reach hr
      refine ⟨insert s(a, b) R, insert_subset_insert _ hR, ?_, ?_⟩
      · rw [card_insert_of_notMem (fun h => he (hR h)), card_insert_of_notMem he, k]
        omega
      · have : insert s(a, b) A \ insert s(a, b) R = A \ R := by
          ext x
          have : x = s(a, b) → x ∉ A := fun h => h ▸ he
          simp only [Finset.mem_sdiff, mem_insert]
          tauto
        rw [this, h2, k]
    · have k := kc_insert_lt hr
      have heR : s(a, b) ∉ R := fun h => he (hR h)
      refine ⟨R, hR.trans (subset_insert _ _), ?_, ?_⟩
      · rw [card_insert_of_notMem he]
        omega
      · have hr' : ¬ (gr (A \ R)).Reachable a b := fun h => hr (reach_mono sdiff_subset h)
        have k' := kc_insert_lt hr'
        rw [insert_sdiff_of_notMem _ heR]
        omega

/-- Edges of `E` that can be added to `A` to reach the component count of `E`. -/
lemma exists_add {E A : Finset (Sym2 (Fin n))} (hA : A ⊆ E) :
    ∃ S ⊆ E, Disjoint S A ∧ kc (A ∪ S) = kc E ∧ kc (A ∪ S) + S.card = kc A := by
  induction hk : kc A using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    by_cases hE : ∀ a b, s(a, b) ∈ E → (gr A).Reachable a b
    · have : kc A ≤ kc E := by
        refine kc_le_of fun x y e => comp_eq_iff.2 ?_
        have e' := comp_eq_iff.1 e
        rw [reachable_iff_reflTransGen] at e'
        induction e' with
        | refl => exact Reachable.refl _
        | tail _ hadj ih' =>
          exact (ih' (comp_eq_iff.2 (by
            rwa [reachable_iff_reflTransGen]))).trans
              (hE _ _ (mem_coe.1 ((fromEdgeSet_adj _).1 hadj).1))
      have := kc_anti hA
      exact ⟨∅, empty_subset _, disjoint_empty_left _, by rw [union_empty]; omega,
        by rw [union_empty, card_empty]; omega⟩
    · push Not at hE
      obtain ⟨a, b, hab, hr⟩ := hE
      have h1 := kc_insert_lt hr
      have haA : s(a, b) ∉ A := by
        intro h
        refine hr (Adj.reachable ((fromEdgeSet_adj _).2 ⟨mem_coe.2 h, fun e => ?_⟩))
        exact hr (e ▸ Reachable.refl _)
      obtain ⟨S, hS, hd, h2, h3⟩ := ih (kc (insert s(a, b) A)) (by omega)
        (insert_subset hab hA) rfl
      rw [disjoint_insert_right] at hd
      have e : A ∪ insert s(a, b) S = insert s(a, b) A ∪ S := by
        rw [union_insert, insert_union]
      refine ⟨insert s(a, b) S, insert_subset hab hS,
        disjoint_insert_left.2 ⟨haA, hd.2⟩, e ▸ h2, ?_⟩
      rw [e, card_insert_of_notMem hd.1]
      omega

lemma kc_union_ge (A I : Finset (Sym2 (Fin n))) : kc A ≤ kc (A ∪ I) + I.card := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert e I he ih =>
    induction e using Sym2.ind with | _ a b =>
    have := kc_le_insert (A ∪ I) a b
    rw [union_insert, card_insert_of_notMem he]
    omega

end Count

/-! ## The Tutte polynomial -/

section Tutte

variable {n : ℕ}

/-- The term of the subset expansion belonging to `A`. -/
noncomputable def term (E : Finset (Sym2 (Fin n))) (x y : ℝ) (A : Finset (Sym2 (Fin n))) : ℝ :=
  (x - 1) ^ (kc A - kc E) * (y - 1) ^ (A.card + kc A - n)

noncomputable def T (E : Finset (Sym2 (Fin n))) (x y : ℝ) : ℝ := ∑ A ∈ E.powerset, term E x y A

lemma tutteValue_eq (G : SimpleGraph (Fin n)) (x y : ℝ) : tutteValue G x y = T G.edgeFinset x y := by
  unfold tutteValue T term
  simp only [components_eq]

lemma term_nonneg (E A : Finset (Sym2 (Fin n))) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    0 ≤ term E x y A :=
  mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

lemma T_mono (E : Finset (Sym2 (Fin n))) {x y x' y' : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hx' : x ≤ x')
    (hy' : y ≤ y') : T E x y ≤ T E x' y' :=
  sum_le_sum fun A _ => mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (pow_le_pow_left₀ (by linarith) (by linarith) _) (pow_nonneg (by linarith) _)
    (pow_nonneg (by linarith) _)

/-- A double counting bound. -/
lemma sum_expand_le (E : Finset (Sym2 (Fin n))) {ε : ℝ} (hε : 0 ≤ ε)
    (t : Finset (Sym2 (Fin n)) → ℝ) (ht : ∀ B, 0 ≤ t B)
    (C : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)))
    (φ : Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)))
    (hC : ∀ A ∈ E.powerset, C A ⊆ E)
    (hφ : ∀ A ∈ E.powerset, ∀ I ∈ (C A).powerset, φ A I ⊆ E)
    (hinj : ∀ A ∈ E.powerset, ∀ I ∈ (C A).powerset, ∀ A' ∈ E.powerset, ∀ I' ∈ (C A').powerset,
      φ A I = φ A' I' → I = I' → A = A') :
    ∑ A ∈ E.powerset, ∑ I ∈ (C A).powerset, ε ^ I.card * t (φ A I)
      ≤ (1 + ε) ^ E.card * ∑ B ∈ E.powerset, t B := by
  have hrhs : (1 + ε) ^ E.card * ∑ B ∈ E.powerset, t B
      = ∑ P ∈ E.powerset ×ˢ E.powerset, ε ^ P.2.card * t P.1 := by
    have h := sum_pow_mul_eq_add_pow ε 1 E
    simp only [one_pow, mul_one] at h
    rw [add_comm, ← h, sum_product, sum_mul_sum, sum_comm]
  rw [hrhs, sum_sigma']
  refine sum_le_sum_of_injOn (fun q => (φ q.1 q.2, q.2)) ?_ ?_ (fun _ _ => le_rfl)
    (fun P _ _ => mul_nonneg (pow_nonneg hε _) (ht _))
  · rintro ⟨A, I⟩ h ⟨A', I'⟩ h' e
    rw [mem_coe, mem_sigma] at h h'
    rw [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    cases hinj A h.1 I h.2 A' h'.1 I' h'.2 e1 e2
    cases e2
    rfl
  · intro P hP
    obtain ⟨⟨A, I⟩, h, rfl⟩ := mem_image.1 hP
    rw [mem_sigma] at h
    exact mem_product.2 ⟨mem_powerset.2 (hφ A h.1 I h.2),
      mem_powerset.2 ((mem_powerset.1 h.2).trans (hC A h.1))⟩

lemma T_le_x (E : Finset (Sym2 (Fin n))) {x y ε : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hε : 0 ≤ ε) :
    T E (x + ε) y ≤ (1 + ε) ^ E.card * T E x y := by
  have H : ∀ A : Finset (Sym2 (Fin n)), ∃ S : Finset (Sym2 (Fin n)), A ⊆ E →
      S ⊆ E ∧ Disjoint S A ∧ kc (A ∪ S) = kc E ∧ kc (A ∪ S) + S.card = kc A := by
    intro A
    by_cases h : A ⊆ E
    · obtain ⟨S, hS⟩ := exists_add h
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose S hS using H
  have exp : ∀ A ∈ E.powerset, term E (x + ε) y A
      = ∑ I ∈ (S A).powerset, ε ^ I.card * term E x y (A ∪ I) := by
    intro A hA
    rw [mem_powerset] at hA
    obtain ⟨_, hd, h1, h2⟩ := hS A hA
    have hj : kc A - kc E = (S A).card := by omega
    rw [term, hj, show x + ε - 1 = ε + (x - 1) by ring,
      ← sum_pow_mul_eq_add_pow ε (x - 1) (S A), sum_mul]
    refine sum_congr rfl fun I hI => ?_
    rw [mem_powerset] at hI
    have hdI : Disjoint A I := (hd.mono_left hI).symm
    have l1 := kc_union_ge A I
    have l2 := kc_union_ge (A ∪ I) (S A \ I)
    rw [union_assoc, union_sdiff_of_subset hI, card_sdiff_of_subset hI] at l2
    have l3 := card_le_card hI
    have e1 : kc (A ∪ I) - kc E = (S A).card - I.card := by omega
    have e2 : (A ∪ I).card + kc (A ∪ I) = A.card + kc A := by
      rw [card_union_of_disjoint hdI]; omega
    rw [term, e1, e2]
    ring
  rw [T, sum_congr rfl exp]
  refine sum_expand_le E hε _ (fun B => term_nonneg E B hx hy) S (fun A I => A ∪ I)
    (fun A hA => (hS A (mem_powerset.1 hA)).1) (fun A hA I hI => ?_) ?_
  · exact union_subset (mem_powerset.1 hA)
      ((mem_powerset.1 hI).trans (hS A (mem_powerset.1 hA)).1)
  · intro A hA I hI A' hA' I' hI' e e'
    subst e'
    have d1 : Disjoint A I := ((hS A (mem_powerset.1 hA)).2.1.mono_left (mem_powerset.1 hI)).symm
    have d2 : Disjoint A' I := ((hS A' (mem_powerset.1 hA')).2.1.mono_left (mem_powerset.1 hI')).symm
    rw [← union_sdiff_cancel_right d1, e, union_sdiff_cancel_right d2]

lemma T_le_y (E : Finset (Sym2 (Fin n))) {x y ε : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hε : 0 ≤ ε) :
    T E x (y + ε) ≤ (1 + ε) ^ E.card * T E x y := by
  choose R hR h1 h2 using fun A : Finset (Sym2 (Fin n)) => exists_remove A
  have exp : ∀ A ∈ E.powerset, term E x (y + ε) A
      = ∑ I ∈ (R A).powerset, ε ^ I.card * term E x y (A \ I) := by
    intro A _
    have hr : A.card + kc A - n = (R A).card := by have := h1 A; omega
    rw [term, hr, show y + ε - 1 = ε + (y - 1) by ring,
      ← sum_pow_mul_eq_add_pow ε (y - 1) (R A), mul_sum]
    refine sum_congr rfl fun I hI => ?_
    rw [mem_powerset] at hI
    have hIA : I ⊆ A := hI.trans (hR A)
    have e1 : kc (A \ I) = kc A :=
      le_antisymm ((kc_anti (sdiff_subset_sdiff Subset.rfl hI)).trans (h2 A).le)
        (kc_anti sdiff_subset)
    have e2 : (A \ I).card + kc (A \ I) - n = (R A).card - I.card := by
      rw [e1, card_sdiff_of_subset hIA]
      have := h1 A
      have := card_le_card hI
      have := card_le_card hIA
      omega
    rw [term, e1] at *
    rw [e2]
    ring
  rw [T, sum_congr rfl exp]
  refine sum_expand_le E hε _ (fun B => term_nonneg E B hx hy) R (fun A I => A \ I)
    (fun A hA => (hR A).trans (mem_powerset.1 hA))
    (fun A hA _ _ => sdiff_subset.trans (mem_powerset.1 hA)) ?_
  intro A _ I hI A' _ I' hI' e e'
  subst e'
  rw [← sdiff_union_of_subset ((mem_powerset.1 hI).trans (hR A)), e,
    sdiff_union_of_subset ((mem_powerset.1 hI').trans (hR A'))]

lemma le_card_add_kc (A : Finset (Sym2 (Fin n))) : n ≤ A.card + kc A := by
  obtain ⟨R, hR, h1, _⟩ := exists_remove A
  have := card_le_card hR
  omega

/-- The conversion to the random-cluster sum. -/
lemma T_eq_Wz (E : Finset (Sym2 (Fin n))) {x w : ℝ} (hx : 1 < x) (hw : 0 < w) :
    T E x (1 + w) * ((x - 1) ^ kc E * w ^ n)
      = (1 + w) ^ E.card * Wz (w / (1 + w)) ((x - 1) * w - 1) E 1 := by
  have h1w : (0 : ℝ) < 1 + w := by linarith
  have hx' : x - 1 ≠ 0 := by intro h; linarith
  rw [T, Wz, Z, sum_mul, mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [mem_powerset] at hA
  have hk := kc_anti hA
  have hn := le_card_add_kc A
  have hprod : ∏ X ∈ comps A univ, fac 1 (fun _ => (x - 1) * w - 1) X
      = ((x - 1) * w) ^ kc A := by
    rw [kc, ← prod_const]
    refine prod_congr rfl fun X _ => ?_
    simp [fac]
  have hwt : (1 + w) ^ E.card * wt (w / (1 + w)) E A = w ^ A.card := by
    have hb : 1 - w / (1 + w) = 1 / (1 + w) := by field_simp; ring
    have hc : (E \ A).card + A.card = E.card := card_sdiff_add_card_eq_card hA
    rw [wt, hb, ← hc, pow_add, div_pow, div_pow, one_pow]
    have := h1w.ne'
    field_simp
  rw [hprod, ← mul_assoc ((1 + w) ^ E.card), hwt, term, show 1 + w - 1 = w by ring, mul_pow]
  have e1 : (x - 1) ^ (kc A - kc E) * (x - 1) ^ kc E = (x - 1) ^ kc A := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have e2 : w ^ (A.card + kc A - n) * w ^ n = w ^ A.card * w ^ kc A := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hn]
  calc (x - 1) ^ (kc A - kc E) * w ^ (A.card + kc A - n) * ((x - 1) ^ kc E * w ^ n)
      = ((x - 1) ^ (kc A - kc E) * (x - 1) ^ kc E)
          * (w ^ (A.card + kc A - n) * w ^ n) := by ring
    _ = w ^ A.card * ((x - 1) ^ kc A * w ^ kc A) := by rw [e1, e2]; ring

end Tutte

/-! ## Regular graphs with few short cycles -/

lemma exists_cycle_component {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {d : ℕ}
    (hd : 2 ≤ d) (hreg : ∀ v, G.degree v = d) (u : V) :
    ∃ w, G.Reachable u w ∧ ∃ c : G.Walk w w, c.IsCycle ∧
      c.length ≤ (univ.filter fun v => G.Reachable u v).card := by
  set C := G.connectedComponentMk u with hC
  set H := C.toSimpleGraph with hH
  have hmem : ∀ v, v ∈ C.supp ↔ G.Reachable u v := by
    intro v
    rw [ConnectedComponent.mem_supp_iff, hC, ConnectedComponent.eq]
    exact ⟨Reachable.symm, Reachable.symm⟩
  have hcard : Fintype.card C = (univ.filter fun v => G.Reachable u v).card := by
    exact Fintype.card_of_subtype _ fun v => by
      rw [mem_filter]
      simp only [mem_univ, true_and]
      exact (hmem v).symm
  have hdeg : ∀ v : C, H.degree v = d := by
    intro v
    rw [← hreg v.1, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine card_bij (fun w _ => w.1) (fun w hw => ?_) (fun a _ b _ h => Subtype.ext h)
      fun w hw => ?_
    · rw [mem_neighborFinset] at hw ⊢
      exact hw
    · rw [mem_neighborFinset] at hw
      have : w ∈ C.supp := (hmem w).2 (((hmem v.1).1 v.2).trans hw.reachable)
      exact ⟨⟨w, this⟩, by rw [mem_neighborFinset]; exact hw, rfl⟩
  have hnot : ¬ H.IsAcyclic := by
    intro h
    have htree : H.IsTree := ⟨C.connected_toSimpleGraph, h⟩
    have h1 := htree.card_edgeFinset
    have h2 := H.sum_degrees_eq_twice_card_edges
    rw [sum_congr rfl fun v _ => hdeg v, sum_const, card_univ, smul_eq_mul] at h2
    have h3 := Nat.mul_le_mul_left (Fintype.card C) hd
    omega
  unfold IsAcyclic at hnot
  push Not at hnot
  obtain ⟨w, c, hc⟩ := hnot
  refine ⟨w.1, (hmem w.1).1 w.2, c.map C.toSimpleGraph_hom,
    hc.map (fun a b h => Subtype.ext h), ?_⟩
  refine le_of_eq_of_le (Walk.length_map _ _) ?_
  rw [← hcard]
  have h1 := hc.support_nodup.length_le_card
  rw [List.length_tail, Walk.length_support] at h1
  omega

lemma kc_edge_le {n d : ℕ} (G : SimpleGraph (Fin n)) (hd : 2 ≤ d) (hreg : ∀ v, G.degree v = d)
    (L : ℕ) : (kc G.edgeFinset : ℝ) ≤ (shortSet G L).card + n / (L + 1) := by
  have hgr : gr G.edgeFinset = G := by
    rw [gr, coe_edgeFinset, fromEdgeSet_edgeSet]
  set K := comps G.edgeFinset (univ : Finset (Fin n)) with hK
  set K1 := K.filter fun X => ¬ Disjoint X (shortSet G L) with hK1
  set K2 := K.filter fun X => Disjoint X (shortSet G L) with hK2
  have h1 : K1.card ≤ (shortSet G L).card := by
    refine card_le_card_of_forall_subsingleton (fun X u => u ∈ X) (fun X hX => ?_) fun u _ => ?_
    · obtain ⟨u, hu1, hu2⟩ := not_disjoint_iff.1 (mem_filter.1 hX).2
      exact ⟨u, hu2, hu1⟩
    · intro X hX Y hY
      rw [comp_of_mem_comps (mem_filter.1 hX.1).1 hX.2,
        comp_of_mem_comps (mem_filter.1 hY.1).1 hY.2]
  have big : ∀ X ∈ K2, L + 1 ≤ X.card := by
    intro X hX
    rw [hK2, mem_filter] at hX
    obtain ⟨u, _, hu⟩ := mem_image.1 hX.1
    obtain ⟨w, huw, c, hc, hlen⟩ := exists_cycle_component G hd hreg u
    have hXe : X = univ.filter fun v => G.Reachable u v := by
      rw [← hu, comp, hgr]
    rw [← hXe] at hlen
    by_contra h
    have hwX : w ∈ X := by
      rw [hXe]; exact mem_filter.2 ⟨mem_univ _, huw⟩
    exact Finset.disjoint_left.1 hX.2 hwX
      (mem_filter.2 ⟨mem_univ _, c, hc, by omega⟩)
  have h2 : K2.card * (L + 1) ≤ n := by
    have hdis : (K2 : Set (Finset (Fin n))).PairwiseDisjoint id :=
      (comps_pairwiseDisjoint G.edgeFinset univ).subset (by
        rw [hK2, coe_filter]; exact fun X hX => hX.1)
    calc K2.card * (L + 1) = ∑ _X ∈ K2, (L + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ X ∈ K2, X.card := sum_le_sum big
      _ = (K2.biUnion id).card := (card_biUnion hdis).symm
      _ ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hsum : K2.card + K1.card = K.card := card_filter_add_card_filter_not _
  have h3 : (K2.card : ℝ) ≤ n / (L + 1) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h2
  have h4 : (kc G.edgeFinset : ℝ) = K2.card + K1.card := by
    rw [kc, ← hK, ← hsum, Nat.cast_add]
  have h5 : (K1.card : ℝ) ≤ (shortSet G L).card := by exact_mod_cast h1
  rw [h4]; linarith

lemma kc_div_tendsto {d : ℕ} (hd : 2 ≤ d) {n : ℕ → ℕ} {G : (i : ℕ) → SimpleGraph (Fin (n i))}
    (hG : LargeGirthSeq d n G) :
    Tendsto (fun i => (kc (G i).edgeFinset : ℝ) / n i) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨L, hL⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 2 by linarith)
  filter_upwards [(hG.short L).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)),
    hG.top.eventually_ge_atTop 1] with i hi hn
  have hn' : (0 : ℝ) < n i := by exact_mod_cast hn
  have h := kc_edge_le (G i) hd (fun v => hG.reg i v) L
  have h2 : shortFraction (G i) L = (shortSet (G i) L).card / (n i : ℝ) := rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn'.le)]
  have h3 : (kc (G i).edgeFinset : ℝ) / n i ≤ shortFraction (G i) L + 1 / (L + 1) := by
    rw [h2, div_le_iff₀ hn']
    refine h.trans_eq ?_
    field_simp
  linarith

lemma card_edges {d : ℕ} {n : ℕ → ℕ} {G : (i : ℕ) → SimpleGraph (Fin (n i))}
    (hG : LargeGirthSeq d n G) (i : ℕ) : 2 * (G i).edgeFinset.card = n i * d := by
  have := (G i).sum_degrees_eq_twice_card_edges
  rw [sum_congr rfl fun v _ => hG.reg i v, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at this
  exact this.symm

/-- The limit in the open region `x > 1`, `y > 1`, `(x - 1) (y - 1) < 2`. -/
lemma log_limit_interior (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) (hx : 1 < x) (hy : 1 < y)
    (hxy : (x - 1) * (y - 1) < 2) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      (∀ i, 0 < T (G i).edgeFinset x y) ∧
      Tendsto (fun i => Real.log (T (G i).edgeFinset x y) / n i) atTop (𝓝 t) := by
  obtain ⟨w, hw, rfl⟩ : ∃ w : ℝ, 0 < w ∧ y = 1 + w := ⟨y - 1, by linarith, by ring⟩
  rw [show 1 + w - 1 = w by ring] at hxy
  have h1w : (0 : ℝ) < 1 + w := by linarith
  set p := w / (1 + w) with hp
  set c := (x - 1) * w - 1 with hc
  have hq : 0 < (x - 1) * w := mul_pos (by linarith) hw
  have hp0 : 0 < p := div_pos hw h1w
  have hp1 : p < 1 := by rw [hp, div_lt_one h1w]; linarith
  have hc1 : |c| < 1 := by rw [abs_lt]; constructor <;> (rw [hc]; linarith)
  obtain ⟨L, hL⟩ := log_Wz_limit d p c hp0 hp1 hc1
  refine ⟨(d : ℝ) / 2 * Real.log (1 + w) + L - Real.log w, fun n G hG => ?_⟩
  have pos : ∀ i, 0 < (x - 1) ^ kc (G i).edgeFinset * w ^ n i := fun i =>
    mul_pos (pow_pos (by linarith) _) (pow_pos hw _)
  have Wpos : ∀ i, 0 < Wz p c (G i).edgeFinset 1 := fun i =>
    Wz_pos hp0 hp1 hc1 zero_le_one le_rfl _
  have eq : ∀ i, T (G i).edgeFinset x (1 + w)
      = (1 + w) ^ (G i).edgeFinset.card * Wz p c (G i).edgeFinset 1
        / ((x - 1) ^ kc (G i).edgeFinset * w ^ n i) := by
    intro i
    rw [eq_div_iff (pos i).ne']
    exact T_eq_Wz _ hx hw
  have Tpos : ∀ i, 0 < T (G i).edgeFinset x (1 + w) := fun i => by
    rw [eq i]
    exact div_pos (mul_pos (pow_pos h1w _) (Wpos i)) (pos i)
  refine ⟨Tpos, ?_⟩
  have lim : Tendsto (fun i => (d : ℝ) / 2 * Real.log (1 + w)
      + Real.log (Wz p c (G i).edgeFinset 1) / n i
      - (kc (G i).edgeFinset : ℝ) / n i * Real.log (x - 1) - Real.log w) atTop
      (𝓝 ((d : ℝ) / 2 * Real.log (1 + w) + L - 0 * Real.log (x - 1) - Real.log w)) :=
    (((hL n G hG).const_add _).sub ((kc_div_tendsto hd hG).mul_const _)).sub_const _
  rw [zero_mul, sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [hG.top.eventually_ge_atTop 1] with i hn
  have hn' : (n i : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n i := by exact_mod_cast hn
    exact this.ne'
  have hm : ((G i).edgeFinset.card : ℝ) = n i * d / 2 := by
    have : (2 : ℝ) * (G i).edgeFinset.card = n i * d := by exact_mod_cast card_edges hG i
    linarith
  have hx' : (0 : ℝ) < x - 1 := by linarith
  rw [eq i, Real.log_div (mul_pos (pow_pos h1w _) (Wpos i)).ne' (pos i).ne',
    Real.log_mul (pow_pos h1w _).ne' (Wpos i).ne',
    Real.log_mul (pow_pos hx' _).ne' (pow_pos hw _).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, hm]
  field_simp
  ring

/-- The limit of the normalised logarithm in the region `x ≥ 1`, `y ≥ 1`,
`(x - 1) (y - 1) < 2`. -/
lemma log_limit_closed (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hxy : (x - 1) * (y - 1) < 2) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))), LargeGirthSeq d n G →
      (∀ i, 0 < T (G i).edgeFinset x y) ∧
      Tendsto (fun i => Real.log (T (G i).edgeFinset x y) / n i) atTop (𝓝 t) := by
  have hab : 0 ≤ (x - 1) * (y - 1) := mul_nonneg (by linarith) (by linarith)
  have hden : (0 : ℝ) < 2 * (x + y) := by linarith
  set δ := min 1 ((2 - (x - 1) * (y - 1)) / (2 * (x + y))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos (by linarith) hden)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (2 * (x + y)) ≤ 2 - (x - 1) * (y - 1) := by
    rw [← le_div_iff₀ hden]; exact min_le_right _ _
  set ε : ℕ → ℝ := fun m => δ / ((m : ℝ) + 1) with hε
  have hε0 : ∀ m, 0 < ε m := fun m => div_pos hδ0 (by positivity)
  have hεδ : ∀ m, ε m ≤ δ := fun m =>
    div_le_self hδ0.le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hreg : ∀ m, (x + ε m - 1) * (y + ε m - 1) < 2 := by
    intro m
    have h1 : (x + ε m - 1) * (y + ε m - 1) ≤ (x + δ - 1) * (y + δ - 1) :=
      mul_le_mul (by linarith [hεδ m]) (by linarith [hεδ m]) (by linarith [hε0 m])
        (by linarith)
    have h2 : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ0.le
    have h3 : 0 < δ * (x + y + 1) := mul_pos hδ0 (by linarith)
    linarith [show (x + δ - 1) * (y + δ - 1)
      = (x - 1) * (y - 1) + δ * (x + y - 2) + δ * δ by ring]
  have inner := fun m => log_limit_interior d hd (x + ε m) (y + ε m)
    (by linarith [hε0 m]) (by linarith [hε0 m]) (hreg m)
  choose t ht using inner
  refine ⟨limUnder atTop t, fun n G hG => ?_⟩
  -- comparison of the value at `(x, y)` with the nearby interior values
  have cmp : ∀ (m i : ℕ), 0 < T (G i).edgeFinset x y ∧
      Real.log (T (G i).edgeFinset x y) ≤ Real.log (T (G i).edgeFinset (x + ε m) (y + ε m)) ∧
      Real.log (T (G i).edgeFinset (x + ε m) (y + ε m))
        ≤ (n i * d : ℕ) * Real.log (1 + ε m) + Real.log (T (G i).edgeFinset x y) := by
    intro m i
    set E := (G i).edgeFinset
    have he := (hε0 m).le
    have h1 : (0 : ℝ) < 1 + ε m := by linarith
    have up : T E (x + ε m) (y + ε m) ≤ (1 + ε m) ^ (n i * d) * T E x y := by
      have a := T_le_x E hx (show 1 ≤ y + ε m by linarith) he
      have b := T_le_y E hx hy he
      have := a.trans (mul_le_mul_of_nonneg_left b (pow_nonneg h1.le _))
      rw [← mul_assoc, ← pow_add, ← two_mul, card_edges hG i] at this
      exact this
    have pos := (ht m n G hG).1 i
    have pos' : 0 < T E x y :=
      pos_of_mul_pos_right (pos.trans_le up) (pow_nonneg h1.le _)
    refine ⟨pos', Real.log_le_log pos' (T_mono E hx hy (by linarith) (by linarith)), ?_⟩
    have := Real.log_le_log pos up
    rwa [Real.log_mul (pow_pos h1 _).ne' pos'.ne', Real.log_pow] at this
  have lim : Tendsto (fun i => Real.log (T (G i).edgeFinset x y) / n i) atTop
      (𝓝 (limUnder atTop t)) := by
    refine limit_of_approx
      (b := fun m i => Real.log (T (G i).edgeFinset (x + ε m) (y + ε m)) / n i)
      (e := fun m => d * Real.log (1 + ε m)) (fun m => ?_) ?_ (fun m => (ht m n G hG).2)
    · filter_upwards [hG.top.eventually_ge_atTop 1] with i hn
      have hn' : (0 : ℝ) < n i := by exact_mod_cast hn
      obtain ⟨_, l1, l2⟩ := cmp m i
      push_cast at l2
      rw [← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn', abs_le]
      have : 0 ≤ (d : ℝ) * Real.log (1 + ε m) * n i :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by linarith [hε0 m]))) hn'.le
      constructor
      · linear_combination l2
      · linear_combination l1 + this
    · have h1 : Tendsto ε atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
        rw [mul_zero] at this
        refine this.congr fun m => ?_
        simp only [hε]; ring
      have h2 : Tendsto (fun m => Real.log (1 + ε m)) atTop (𝓝 0) := by
        have := (h1.const_add 1).log (by norm_num)
        simpa using this
      simpa using h2.const_mul (d : ℝ)
  exact ⟨fun i => (cmp 0 i).1, lim⟩

/-- From the limit of the normalised logarithm to the limit of the root. -/
lemma tutte_root_limit {x y t : ℝ} {n : ℕ → ℕ} {G : (i : ℕ) → SimpleGraph (Fin (n i))}
    (h : (∀ i, 0 < T (G i).edgeFinset x y) ∧
      Tendsto (fun i => Real.log (T (G i).edgeFinset x y) / n i) atTop (𝓝 t)) :
    Tendsto (fun i => tutteValue (G i) x y ^ (1 / (n i : ℝ))) atTop (𝓝 (Real.exp t)) := by
  refine (Real.continuous_exp.tendsto _ |>.comp h.2).congr fun i => ?_
  simp only [Function.comp]
  rw [tutteValue_eq, Real.rpow_def_of_pos (h.1 i), mul_one_div]

end RandomClusterRegular
