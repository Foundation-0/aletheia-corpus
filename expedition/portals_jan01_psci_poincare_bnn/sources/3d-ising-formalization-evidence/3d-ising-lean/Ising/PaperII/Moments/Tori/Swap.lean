import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAH: locality of rooted ratios on an arbitrary graph (the component swap)

Generic combinatorics behind the locality statements of section 3.3 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex 540-549: "a
monomial of the multivariate logarithm has connected support ... a monomial of total degree `m`
containing `o` thus lies in the graph-distance ball of radius `m - 1`. Its coefficient is
unchanged by deleting all other activities").

Setting: a vertex type `W` with an adjacency relation `adj` (used symmetrically), a commutative
ring `R` and a set weight `ω : Finset W → R` that is multiplicative over unions of two sets
joined by no edge. For a finite vertex set `V` and a root `o` put

* `exAH_gen ω V = Σ_{S ⊆ V} ω(S) t^{|S|}`,
* `exAH_genRoot ω V o = Σ_{o ∈ S ⊆ V} ω(S) t^{|S|}`.

**Swap lemma** (`exAH_swap_coeff`). If `V' ⊆ V` contains every vertex of `V` that can be reached
from `o` in at most `m - 1` steps, then
`genRoot V o · gen V' ≡ genRoot V' o · gen V` modulo `t^{m+1}`.
The proof is a weight-preserving involution on pairs `(S, S')`: exchange the two sets on the
complement of the connected component of `o` in the graph induced on `S ∪ S'`. That component has
at most `|S| + |S'| ≤ m` vertices, so it lies inside `V'`, and no edge joins it to the rest of
`S ∪ S'`.

Consequently (`exAH_swap_ratio`) the rooted ratios `genRoot V o / gen V` and
`genRoot V' o / gen V'`, computed as power series in `t`, agree through order `t^m`.

No logarithm and no division by the volume occurs.
-/

open Finset

set_option autoImplicit false

namespace Ising3D

noncomputable section

variable {W : Type*} [DecidableEq W]

/-! ### Reachability in a bounded number of steps -/

/-- `exAH_reach adj j o v`: the vertex `v` can be reached from `o` in at most `j` steps along
edges of the (symmetrised) adjacency relation `adj`. -/
def exAH_reach (adj : W → W → Prop) : ℕ → W → W → Prop
  | 0, o, v => v = o
  | j + 1, o, v => exAH_reach adj j o v ∨ ∃ u, exAH_reach adj j o u ∧ (adj u v ∨ adj v u)

omit [DecidableEq W] in
/-- A vertex is reached from itself in any number of steps. -/
theorem exAH_reach_self (adj : W → W → Prop) (j : ℕ) (o : W) : exAH_reach adj j o o := by
  induction j with
  | zero => rfl
  | succ j ih => exact Or.inl ih

omit [DecidableEq W] in
/-- Reachability in at most `j` steps is monotone in `j`. -/
theorem exAH_reach_mono (adj : W → W → Prop) {j k : ℕ} (hjk : j ≤ k) {o v : W}
    (h : exAH_reach adj j o v) : exAH_reach adj k o v := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact Or.inl ih

omit [DecidableEq W] in
/-- Prepending a step: if `o` and `x` are adjacent and `v` is reached from `x` in at most `j`
steps, then `v` is reached from `o` in at most `j + 1` steps. -/
theorem exAH_reach_head (adj : W → W → Prop) {o x : W} (hox : adj o x ∨ adj x o) :
    ∀ (j : ℕ) (v : W), exAH_reach adj j x v → exAH_reach adj (j + 1) o v := by
  intro j
  induction j with
  | zero =>
    intro v hv
    have hv' : v = x := hv
    subst hv'
    exact Or.inr ⟨o, rfl, hox⟩
  | succ j ih =>
    intro v hv
    rcases hv with hv | ⟨u, hu, huv⟩
    · exact Or.inl (ih v hv)
    · exact Or.inr ⟨u, ih u hu, huv⟩

/-! ### The connected component of the root inside a finite vertex set -/

open Classical in
/-- The connected component of `o` in the graph induced on the finite vertex set `U`: the
vertices of `U` that can be reached from `o` by a path all of whose steps end in `U`. -/
def exAH_comp (adj : W → W → Prop) (U : Finset W) (o : W) : Finset W :=
  U.filter fun v ↦ Relation.ReflTransGen (fun a b ↦ (adj a b ∨ adj b a) ∧ b ∈ U) o v

omit [DecidableEq W] in
/-- The component is a subset of the vertex set. -/
theorem exAH_comp_subset (adj : W → W → Prop) (U : Finset W) (o : W) :
    exAH_comp adj U o ⊆ U := by
  classical
  exact Finset.filter_subset _ _

omit [DecidableEq W] in
/-- The root lies in its component as soon as it lies in the vertex set. -/
theorem exAH_mem_comp_self (adj : W → W → Prop) {U : Finset W} {o : W} (ho : o ∈ U) :
    o ∈ exAH_comp adj U o := by
  classical
  exact Finset.mem_filter.2 ⟨ho, Relation.ReflTransGen.refl⟩

omit [DecidableEq W] in
/-- No edge joins the component to the rest of the vertex set. -/
theorem exAH_comp_closed (adj : W → W → Prop) {U : Finset W} {o a b : W}
    (ha : a ∈ exAH_comp adj U o) (hb : b ∈ U) (hab : adj a b ∨ adj b a) :
    b ∈ exAH_comp adj U o := by
  classical
  exact Finset.mem_filter.2 ⟨hb, (Finset.mem_filter.1 ha).2.tail ⟨hab, hb⟩⟩

/-- Peeling the root: a vertex reached from `o` inside `U` is `o` itself, or it is reached inside
`U \ {o}` from a neighbour of `o`. -/
theorem exAH_rtg_peel (adj : W → W → Prop) (U : Finset W) (o v : W)
    (h : Relation.ReflTransGen (fun a b ↦ (adj a b ∨ adj b a) ∧ b ∈ U) o v) :
    v = o ∨ ∃ x, (adj o x ∨ adj x o) ∧ x ∈ U.erase o ∧
      Relation.ReflTransGen (fun a b ↦ (adj a b ∨ adj b a) ∧ b ∈ U.erase o) x v := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c _ hbc ih =>
    by_cases hc : c = o
    · exact Or.inl hc
    · have hcU : c ∈ U.erase o := Finset.mem_erase.2 ⟨hc, hbc.2⟩
      rcases ih with hb | ⟨x, hox, hx, hxb⟩
      · subst hb
        exact Or.inr ⟨c, hbc.1, hcU, Relation.ReflTransGen.refl⟩
      · exact Or.inr ⟨x, hox, hx, hxb.tail ⟨hbc.1, hcU⟩⟩

/-- A vertex reached from `o` inside a set of at most `n + 1` vertices containing `o` is
reached in at most `n` steps. -/
theorem exAH_rtg_reach (adj : W → W → Prop) :
    ∀ (n : ℕ) (U : Finset W) (o v : W), o ∈ U → U.card ≤ n + 1 →
      Relation.ReflTransGen (fun a b ↦ (adj a b ∨ adj b a) ∧ b ∈ U) o v →
      exAH_reach adj n o v := by
  intro n
  induction n with
  | zero =>
    intro U o v ho hU h
    rcases exAH_rtg_peel adj U o v h with hv | ⟨x, -, hx, -⟩
    · exact hv
    · exfalso
      have h1 : 0 < (U.erase o).card := Finset.card_pos.2 ⟨x, hx⟩
      have h3 := Finset.card_erase_of_mem ho
      omega
  | succ n ih =>
    intro U o v ho hU h
    rcases exAH_rtg_peel adj U o v h with hv | ⟨x, hox, hx, hxv⟩
    · subst hv
      exact exAH_reach_self adj _ _
    · refine exAH_reach_head adj hox n v (ih (U.erase o) x v hx ?_ hxv)
      have := Finset.card_erase_of_mem ho
      omega

/-- Every vertex of the component of `o` in a set of at most `m` vertices is reached from `o`
in at most `m - 1` steps. -/
theorem exAH_comp_reach (adj : W → W → Prop) {U : Finset W} {o v : W} {m : ℕ} (ho : o ∈ U)
    (hU : U.card ≤ m) (hv : v ∈ exAH_comp adj U o) : exAH_reach adj (m - 1) o v := by
  classical
  have hpos : 0 < U.card := Finset.card_pos.2 ⟨o, ho⟩
  exact exAH_rtg_reach adj (m - 1) U o v ho (by omega) (Finset.mem_filter.1 hv).2

/-! ### The swap -/

/-- The swap of two vertex sets `A`, `B` outside a set `C`: the pair
`((A ∩ C) ∪ (B \ C), (B ∩ C) ∪ (A \ C))`. -/
def exAH_sw (C A B : Finset W) : Finset W × Finset W :=
  ((A ∩ C) ∪ (B \ C), (B ∩ C) ∪ (A \ C))

/-- The swap does not change the union. -/
theorem exAH_sw_union (C A B : Finset W) :
    (exAH_sw C A B).1 ∪ (exAH_sw C A B).2 = A ∪ B := by
  ext x
  simp only [exAH_sw, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

/-- The swap is an involution. -/
theorem exAH_sw_sw (C A B : Finset W) :
    exAH_sw C (exAH_sw C A B).1 (exAH_sw C A B).2 = (A, B) := by
  refine Prod.ext ?_ ?_ <;>
  · ext x
    simp only [exAH_sw, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto

/-- The swap does not change the total number of vertices. -/
theorem exAH_sw_card (C A B : Finset W) :
    (exAH_sw C A B).1.card + (exAH_sw C A B).2.card = A.card + B.card := by
  have h1 : Disjoint (A ∩ C) (B \ C) :=
    Finset.disjoint_left.2 fun x hx hx' ↦
      (Finset.mem_sdiff.1 hx').2 (Finset.mem_inter.1 hx).2
  have h2 : Disjoint (B ∩ C) (A \ C) :=
    Finset.disjoint_left.2 fun x hx hx' ↦
      (Finset.mem_sdiff.1 hx').2 (Finset.mem_inter.1 hx).2
  have h3 := Finset.card_inter_add_card_sdiff A C
  have h4 := Finset.card_inter_add_card_sdiff B C
  simp only [exAH_sw]
  rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h2]
  omega

/-- The swap outside a set `C` that is joined by no edge to the rest of `A ∪ B` does not change
the product of the weights, for a weight multiplicative over unions of sets joined by no
edge. -/
theorem exAH_sw_weight {R : Type*} [CommRing R] (adj : W → W → Prop) (ω : Finset W → R)
    (hmul : ∀ A B : Finset W, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬adj a b ∧ ¬adj b a) →
      ω (A ∪ B) = ω A * ω B)
    (C A B : Finset W)
    (hC : ∀ a ∈ C, ∀ b ∈ A ∪ B, b ∉ C → ¬adj a b ∧ ¬adj b a) :
    ω (exAH_sw C A B).1 * ω (exAH_sw C A B).2 = ω A * ω B := by
  have hsep : ∀ X Y : Finset W, X ⊆ A ∪ B → Y ⊆ A ∪ B →
      ∀ a ∈ X ∩ C, ∀ b ∈ Y \ C, ¬adj a b ∧ ¬adj b a := fun X Y _ hY a ha b hb ↦
    hC a (Finset.mem_inter.1 ha).2 b (hY (Finset.mem_sdiff.1 hb).1) (Finset.mem_sdiff.1 hb).2
  have hdis : ∀ X Y : Finset W, Disjoint (X ∩ C) (Y \ C) := fun X Y ↦
    Finset.disjoint_left.2 fun x hx hx' ↦
      (Finset.mem_sdiff.1 hx').2 (Finset.mem_inter.1 hx).2
  have hA : ω A = ω (A ∩ C) * ω (A \ C) := by
    have hsplit : A = (A ∩ C) ∪ (A \ C) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    conv_lhs => rw [hsplit]
    exact hmul _ _ (hdis A A)
      (hsep A A Finset.subset_union_left Finset.subset_union_left)
  have hB : ω B = ω (B ∩ C) * ω (B \ C) := by
    have hsplit : B = (B ∩ C) ∪ (B \ C) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    conv_lhs => rw [hsplit]
    exact hmul _ _ (hdis B B)
      (hsep B B Finset.subset_union_right Finset.subset_union_right)
  simp only [exAH_sw]
  rw [hmul _ _ (hdis A B) (hsep A B Finset.subset_union_left Finset.subset_union_right),
    hmul _ _ (hdis B A) (hsep B A Finset.subset_union_right Finset.subset_union_left), hA, hB]
  ring

/-! ### Generating polynomials of a set weight -/

/-- The generating polynomial `Σ_{S ⊆ V} ω(S) t^{|S|}` of a set weight `ω` on the subsets of a
finite vertex set `V`. -/
def exAH_gen {R : Type*} [CommRing R] (ω : Finset W → R) (V : Finset W) : Polynomial R :=
  ∑ S ∈ V.powerset, Polynomial.monomial S.card (ω S)

/-- The rooted generating polynomial `Σ_{o ∈ S ⊆ V} ω(S) t^{|S|}`. -/
def exAH_genRoot {R : Type*} [CommRing R] (ω : Finset W → R) (V : Finset W) (o : W) :
    Polynomial R :=
  ∑ S ∈ V.powerset.filter (fun S ↦ o ∈ S), Polynomial.monomial S.card (ω S)

/-- The coefficients of a product of two sums of monomials. -/
theorem exAH_coeff_mul_sum {R ι κ : Type*} [CommRing R] (s : Finset ι) (t : Finset κ)
    (f : ι → ℕ) (g : κ → ℕ) (a : ι → R) (b : κ → R) (k : ℕ) :
    ((∑ i ∈ s, Polynomial.monomial (f i) (a i)) *
        (∑ j ∈ t, Polynomial.monomial (g j) (b j))).coeff k =
      ∑ p ∈ (s ×ˢ t).filter (fun p ↦ f p.1 + g p.2 = k), a p.1 * b p.2 := by
  rw [Finset.sum_mul_sum, Finset.sum_filter, Finset.sum_product, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial_apply]

omit [DecidableEq W] in
/-- The constant coefficient of the generating polynomial is `ω(∅)`. -/
theorem exAH_gen_coeff_zero {R : Type*} [CommRing R] (ω : Finset W → R) (V : Finset W) :
    (exAH_gen ω V).coeff 0 = ω ∅ := by
  rw [exAH_gen, Polynomial.finsetSum_coeff, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    exact Polynomial.coeff_monomial_of_ne _ fun h ↦ hS (Finset.card_eq_zero.mp h.symm)
  · exact fun h ↦ absurd (Finset.empty_mem_powerset V) h

/-- **Swap lemma.** Let the weight `ω` be multiplicative over unions of two sets joined by no
edge, let `V' ⊆ V` and suppose that `V'` contains every vertex of `V` reached from the root `o`
in at most `m - 1` steps. Then
`genRoot V o · gen V' ≡ genRoot V' o · gen V` modulo `t^{m+1}`. -/
theorem exAH_swap_coeff {R : Type*} [CommRing R] (adj : W → W → Prop) (ω : Finset W → R)
    (hmul : ∀ A B : Finset W, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬adj a b ∧ ¬adj b a) →
      ω (A ∪ B) = ω A * ω B)
    (V V' : Finset W) (o : W) (m : ℕ) (hVV : V' ⊆ V)
    (hloc : ∀ v ∈ V, exAH_reach adj (m - 1) o v → v ∈ V') (k : ℕ) (hk : k ≤ m) :
    (exAH_genRoot ω V o * exAH_gen ω V').coeff k =
      (exAH_genRoot ω V' o * exAH_gen ω V).coeff k := by
  classical
  rw [exAH_genRoot, exAH_gen, exAH_genRoot, exAH_gen, exAH_coeff_mul_sum, exAH_coeff_mul_sum]
  set σ : Finset W × Finset W → Finset W × Finset W := fun p ↦
    exAH_sw (exAH_comp adj (p.1 ∪ p.2) o) p.1 p.2 with hσ
  -- the component used by the swap lies in `V'` and is closed
  have hcomp : ∀ A B : Finset W, o ∈ A → A ⊆ V → B ⊆ V → A.card + B.card = k →
      exAH_comp adj (A ∪ B) o ⊆ V' := by
    intro A B hoA hA hB hcard v hv
    have hU : (A ∪ B).card ≤ m := (Finset.card_union_le A B).trans (by omega)
    exact hloc v (Finset.union_subset hA hB (exAH_comp_subset adj _ _ hv))
      (exAH_comp_reach adj (Finset.mem_union_left B hoA) hU hv)
  have hclosed : ∀ A B : Finset W, ∀ a ∈ exAH_comp adj (A ∪ B) o, ∀ b ∈ A ∪ B,
      b ∉ exAH_comp adj (A ∪ B) o → ¬adj a b ∧ ¬adj b a := by
    intro A B a ha b hb hbC
    exact ⟨fun h ↦ hbC (exAH_comp_closed adj ha hb (Or.inl h)),
      fun h ↦ hbC (exAH_comp_closed adj ha hb (Or.inr h))⟩
  have hinv : ∀ p : Finset W × Finset W, σ (σ p) = p := by
    intro p
    simp only [hσ]
    rw [exAH_sw_union]
    exact exAH_sw_sw _ _ _
  refine Finset.sum_nbij' σ σ ?_ ?_ (fun p _ ↦ hinv p) (fun p _ ↦ hinv p) ?_
  · rintro ⟨A, B⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    obtain ⟨⟨⟨hA, hoA⟩, hB⟩, hcard⟩ := hp
    have hC := hcomp A B hoA hA (hB.trans hVV) hcard
    have hoC : o ∈ exAH_comp adj (A ∪ B) o :=
      exAH_mem_comp_self adj (Finset.mem_union_left B hoA)
    simp only [hσ, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact Finset.union_subset (Finset.inter_subset_right.trans hC)
        (Finset.sdiff_subset.trans hB)
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hoA, hoC⟩)
    · exact Finset.union_subset (Finset.inter_subset_left.trans (hB.trans hVV))
        (Finset.sdiff_subset.trans hA)
    · rw [exAH_sw_card]
      exact hcard
  · rintro ⟨A, B⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    obtain ⟨⟨⟨hA, hoA⟩, hB⟩, hcard⟩ := hp
    have hC := hcomp A B hoA (hA.trans hVV) hB hcard
    have hoC : o ∈ exAH_comp adj (A ∪ B) o :=
      exAH_mem_comp_self adj (Finset.mem_union_left B hoA)
    simp only [hσ, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact Finset.union_subset (Finset.inter_subset_left.trans (hA.trans hVV))
        (Finset.sdiff_subset.trans hB)
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hoA, hoC⟩)
    · exact Finset.union_subset (Finset.inter_subset_right.trans hC)
        (Finset.sdiff_subset.trans hA)
    · rw [exAH_sw_card]
      exact hcard
  · rintro ⟨A, B⟩ _
    exact (exAH_sw_weight adj ω hmul _ A B (hclosed A B)).symm

/-! ### Rooted ratios as power series -/

/-- If two power series agree through order `m`, so do their products with a third one. -/
theorem exAH_coeff_mul_congr {R : Type*} [CommRing R] {F G : PowerSeries R} (H : PowerSeries R)
    (m : ℕ) (h : ∀ k ≤ m, PowerSeries.coeff k F = PowerSeries.coeff k G) (k : ℕ) (hk : k ≤ m) :
    PowerSeries.coeff k (F * H) = PowerSeries.coeff k (G * H) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [h p.1 (by omega)]

/-- Cross-multiplication: if `A · B' ≡ A' · B` modulo `t^{m+1}` and `B`, `B'` have constant
term `1`, then `A / B ≡ A' / B'` modulo `t^{m+1}`. -/
theorem exAH_ratio_congr {R : Type*} [CommRing R] (A B A' B' : PowerSeries R)
    (hB : PowerSeries.constantCoeff B = 1) (hB' : PowerSeries.constantCoeff B' = 1) (m : ℕ)
    (h : ∀ k ≤ m, PowerSeries.coeff k (A * B') = PowerSeries.coeff k (A' * B)) (k : ℕ)
    (hk : k ≤ m) :
    PowerSeries.coeff k (A * PowerSeries.invOfUnit B 1) =
      PowerSeries.coeff k (A' * PowerSeries.invOfUnit B' 1) := by
  have h1 : B * PowerSeries.invOfUnit B 1 = 1 := PowerSeries.mul_invOfUnit B 1 (by simp [hB])
  have h2 : B' * PowerSeries.invOfUnit B' 1 = 1 :=
    PowerSeries.mul_invOfUnit B' 1 (by simp [hB'])
  have e1 : A * PowerSeries.invOfUnit B 1 =
      A * B' * (PowerSeries.invOfUnit B' 1 * PowerSeries.invOfUnit B 1) := by
    calc A * PowerSeries.invOfUnit B 1
        = A * PowerSeries.invOfUnit B 1 * (B' * PowerSeries.invOfUnit B' 1) := by
          rw [h2, mul_one]
      _ = _ := by ring
  have e2 : A' * PowerSeries.invOfUnit B' 1 =
      A' * B * (PowerSeries.invOfUnit B' 1 * PowerSeries.invOfUnit B 1) := by
    calc A' * PowerSeries.invOfUnit B' 1
        = A' * PowerSeries.invOfUnit B' 1 * (B * PowerSeries.invOfUnit B 1) := by
          rw [h1, mul_one]
      _ = _ := by ring
  rw [e1, e2]
  exact exAH_coeff_mul_congr _ m h k hk

/-- **Locality of the rooted ratio.** Under the hypotheses of the swap lemma and `ω(∅) = 1`,
the rooted ratios `genRoot V o / gen V` and `genRoot V' o / gen V'`, computed as power series in
`t`, have the same coefficients through order `t^m`. -/
theorem exAH_swap_ratio {R : Type*} [CommRing R] (adj : W → W → Prop) (ω : Finset W → R)
    (hω : ω ∅ = 1)
    (hmul : ∀ A B : Finset W, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬adj a b ∧ ¬adj b a) →
      ω (A ∪ B) = ω A * ω B)
    (V V' : Finset W) (o : W) (m : ℕ) (hVV : V' ⊆ V)
    (hloc : ∀ v ∈ V, exAH_reach adj (m - 1) o v → v ∈ V') (k : ℕ) (hk : k ≤ m) :
    PowerSeries.coeff k ((exAH_genRoot ω V o : PowerSeries R) *
        PowerSeries.invOfUnit (exAH_gen ω V : PowerSeries R) 1) =
      PowerSeries.coeff k ((exAH_genRoot ω V' o : PowerSeries R) *
        PowerSeries.invOfUnit (exAH_gen ω V' : PowerSeries R) 1) := by
  have hc : ∀ U : Finset W,
      PowerSeries.constantCoeff ((exAH_gen ω U : Polynomial R) : PowerSeries R) = 1 := by
    intro U
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      exAH_gen_coeff_zero, hω]
  refine exAH_ratio_congr _ _ _ _ (hc V) (hc V') m (fun j hj ↦ ?_) k hk
  rw [← Polynomial.coe_mul, ← Polynomial.coe_mul, Polynomial.coeff_coe, Polynomial.coeff_coe]
  exact exAH_swap_coeff adj ω hmul V V' o m hVV hloc j hj

end

end Ising3D
