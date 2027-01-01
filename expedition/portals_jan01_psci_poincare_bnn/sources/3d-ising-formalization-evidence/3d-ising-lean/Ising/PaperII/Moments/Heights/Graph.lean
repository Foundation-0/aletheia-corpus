import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAE: the spin-sum (high-temperature) identity of a finite graph in a field

Generic combinatorics behind the divisibility `(1 - y)^n ∣ C_n` of Theorem ons:height of
`cubic_ising_onsager.tex` (tex 563-570; the paper's proof, tex 3910-3916, uses tori; the formal
proof uses free-boundary boxes, for which the same finite identity holds).

A finite multigraph is given by a finite set `V` of vertices, a finite set `E` of edge labels
and two endpoint maps `s t : ι → α` (loops and multiple edges are allowed). For a set `S ⊆ V` of
minus spins, `exAE_gr_cut E s t S` is the number of edges with exactly one end in `S`; for a set
`A ⊆ E` of edges, `exAE_gr_odd V A s t` is the number of vertices of odd degree in `A`.

* `exAE_gr_spin_sum`: in every commutative ring,
  `2^{|E|} Σ_{S ⊆ V} z^{|S|} w^{cut(S)} =
    Σ_{A ⊆ E} (1-w)^{|A|} (1+w)^{|E|-|A|} (1-z)^{odd(A)} (1+z)^{|V|-odd(A)}`;
* `exAE_gr_odd_even`, `exAE_gr_odd_le`: the number of odd vertices is even and at most `2|A|`
  (handshake lemma).
-/

set_option autoImplicit false

namespace Ising3D

variable {α ι : Type*} [DecidableEq α]

/-- The number of edges of `E` with exactly one end in `S` (the cut bonds of the set `S` of minus
spins). -/
def exAE_gr_cut (E : Finset ι) (s t : ι → α) (S : Finset α) : ℕ :=
  (E.filter fun e ↦ ¬(s e ∈ S ↔ t e ∈ S)).card

/-- The degree of the vertex `x` in the edge set `A` (a loop counts twice). -/
def exAE_gr_deg (A : Finset ι) (s t : ι → α) (x : α) : ℕ :=
  (A.filter fun e ↦ s e = x).card + (A.filter fun e ↦ t e = x).card

/-- The number of vertices of `V` of odd degree in the edge set `A`. -/
def exAE_gr_odd (V : Finset α) (A : Finset ι) (s t : ι → α) : ℕ :=
  (V.filter fun x ↦ Odd (exAE_gr_deg A s t x)).card

/-- One edge. With the spins `σ_x = -1` for `x ∈ S` and `σ_x = +1` otherwise, an edge `e`
contributes `2 w^{[e is cut by S]} = (1 - w) σ_{s e} σ_{t e} + (1 + w)`. -/
theorem exAE_gr_edge_factor {R : Type*} [CommRing R] (s t : ι → α) (S : Finset α) (w : R)
    (e : ι) :
    2 * (if ¬(s e ∈ S ↔ t e ∈ S) then w else 1) =
      (1 - w) * ((if s e ∈ S then (-1 : R) else 1) * (if t e ∈ S then (-1 : R) else 1)) +
        (1 + w) := by
  by_cases h1 : s e ∈ S <;> by_cases h2 : t e ∈ S <;> simp [h1, h2] <;> ring

/-- High-temperature expansion of one configuration: with `σ_x = -1` on `S` and `+1` off `S`,
`2^{|E|} w^{cut(S)} = Σ_{A ⊆ E} (1-w)^{|A|} (1+w)^{|E|-|A|} Π_{e ∈ A} σ_{s e} σ_{t e}`. -/
theorem exAE_gr_two_pow_cut {R : Type*} [CommRing R] (E : Finset ι) (s t : ι → α)
    (S : Finset α) (w : R) :
    (2 : R) ^ E.card * w ^ exAE_gr_cut E s t S =
      ∑ A ∈ E.powerset, (1 - w) ^ A.card * (1 + w) ^ (E.card - A.card) *
        ∏ e ∈ A, ((if s e ∈ S then (-1 : R) else 1) * (if t e ∈ S then (-1 : R) else 1)) := by
  classical
  have h1 : (2 : R) ^ E.card * w ^ exAE_gr_cut E s t S =
      ∏ e ∈ E, (2 * (if ¬(s e ∈ S ↔ t e ∈ S) then w else 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_filter, Finset.prod_const]
    rfl
  rw [h1, Finset.prod_congr rfl fun e _ ↦ exAE_gr_edge_factor s t S w e, Finset.prod_add]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hA)]
  ring

/-- Regrouping a product over edges by endpoints: if the ends of the edges of `A` lie in `V`,
then `Π_{e ∈ A} f(s e) f(t e) = Π_{x ∈ V} f(x)^{deg_A(x)}` in a commutative monoid. -/
theorem exAE_gr_prod_ends {M : Type*} [CommMonoid M] (V : Finset α) (A : Finset ι)
    (s t : ι → α) (hs : ∀ e ∈ A, s e ∈ V) (ht : ∀ e ∈ A, t e ∈ V) (f : α → M) :
    ∏ e ∈ A, (f (s e) * f (t e)) = ∏ x ∈ V, f x ^ exAE_gr_deg A s t x := by
  have h : ∀ g : ι → α, (∀ e ∈ A, g e ∈ V) →
      ∏ e ∈ A, f (g e) = ∏ x ∈ V, f x ^ (A.filter fun e ↦ g e = x).card := by
    intro g hg
    rw [← Finset.prod_fiberwise_of_maps_to hg]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
  rw [Finset.prod_mul_distrib, h s hs, h t ht, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ ↦ (pow_add _ _ _).symm

/-- The sum over the spin configurations for a fixed degree function `d`: with `σ_x = -1` on
`S` and `+1` off `S`,
`Σ_{S ⊆ V} z^{|S|} Π_{x ∈ V} σ_x^{d x} = Π_{x ∈ V} (1 + z (-1)^{d x}) = (1-z)^k (1+z)^{|V|-k}`,
where `k` is the number of `x ∈ V` with `d x` odd. -/
theorem exAE_gr_vertex_sum {R : Type*} [CommRing R] (V : Finset α) (d : α → ℕ) (z : R) :
    ∑ S ∈ V.powerset, z ^ S.card * ∏ x ∈ V, (if x ∈ S then (-1 : R) else 1) ^ d x =
      (1 - z) ^ (V.filter fun x ↦ Odd (d x)).card *
        (1 + z) ^ (V.card - (V.filter fun x ↦ Odd (d x)).card) := by
  have h1 : ∀ S ∈ V.powerset,
      z ^ S.card * ∏ x ∈ V, (if x ∈ S then (-1 : R) else 1) ^ d x =
        ∏ x ∈ S, z * (-1) ^ d x := by
    intro S hS
    have hSV : V ∩ S = S := Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS)
    have h3 : ∀ x ∈ V, (if x ∈ S then (-1 : R) else 1) ^ d x =
        if x ∈ S then (-1 : R) ^ d x else 1 := by
      intro x _
      split_ifs <;> simp
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_congr rfl h3,
      ← Finset.prod_filter, Finset.filter_mem_eq_inter, hSV]
  have h2 : ∀ x ∈ V, 1 + z * (-1) ^ d x = if Odd (d x) then 1 - z else 1 + z := by
    intro x _
    split_ifs with h
    · rw [h.neg_one_pow]
      ring
    · rw [(Nat.not_odd_iff_even.mp h).neg_one_pow]
      ring
  have h4 := Finset.card_filter_add_card_filter_not (s := V) (fun x ↦ Odd (d x))
  have h5 : (V.filter fun x ↦ ¬Odd (d x)).card =
      V.card - (V.filter fun x ↦ Odd (d x)).card := by
    omega
  rw [Finset.sum_congr rfl h1, ← Finset.prod_one_add, Finset.prod_congr rfl h2,
    Finset.prod_ite, Finset.prod_const, Finset.prod_const, h5]

/-- **Spin-sum identity.** For a finite multigraph with vertex set `V` and edges `E` (ends in
`V`) and elements `w, z` of a commutative ring,
`2^{|E|} Σ_{S ⊆ V} z^{|S|} w^{cut(S)} =
  Σ_{A ⊆ E} (1-w)^{|A|} (1+w)^{|E|-|A|} (1-z)^{odd(A)} (1+z)^{|V|-odd(A)}`. -/
theorem exAE_gr_spin_sum {R : Type*} [CommRing R] (V : Finset α) (E : Finset ι) (s t : ι → α)
    (hs : ∀ e ∈ E, s e ∈ V) (ht : ∀ e ∈ E, t e ∈ V) (w z : R) :
    (2 : R) ^ E.card * ∑ S ∈ V.powerset, z ^ S.card * w ^ exAE_gr_cut E s t S =
      ∑ A ∈ E.powerset, (1 - w) ^ A.card * (1 + w) ^ (E.card - A.card) *
        ((1 - z) ^ exAE_gr_odd V A s t * (1 + z) ^ (V.card - exAE_gr_odd V A s t)) := by
  have h1 : ∀ S ∈ V.powerset, (2 : R) ^ E.card * (z ^ S.card * w ^ exAE_gr_cut E s t S) =
      ∑ A ∈ E.powerset, (1 - w) ^ A.card * (1 + w) ^ (E.card - A.card) *
        (z ^ S.card * ∏ x ∈ V, (if x ∈ S then (-1 : R) else 1) ^ exAE_gr_deg A s t x) := by
    intro S _
    rw [mul_left_comm, exAE_gr_two_pow_cut, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAE := Finset.mem_powerset.mp hA
    rw [exAE_gr_prod_ends V A s t (fun e he ↦ hs e (hAE he)) (fun e he ↦ ht e (hAE he))
      (fun x ↦ if x ∈ S then (-1 : R) else 1)]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.mul_sum, exAE_gr_vertex_sum]
  rfl

/-- The degree sum is at most `2|A|`: `Σ_{x ∈ V} deg_A(x) ≤ 2|A|` (each of the two fibre sums
counts the edges of `A` whose corresponding end lies in `V`). -/
theorem exAE_gr_deg_sum_le (V : Finset α) (A : Finset ι) (s t : ι → α) :
    ∑ x ∈ V, exAE_gr_deg A s t x ≤ 2 * A.card := by
  have h1 := Finset.card_filter_le A (fun e ↦ s e ∈ V)
  have h2 := Finset.card_filter_le A (fun e ↦ t e ∈ V)
  unfold exAE_gr_deg
  rw [Finset.sum_add_distrib, Finset.sum_card_fiberwise_eq_card_filter,
    Finset.sum_card_fiberwise_eq_card_filter]
  omega

/-- Handshake lemma: if the ends of the edges of `A` lie in `V`, then
`Σ_{x ∈ V} deg_A(x) = 2|A|`. -/
theorem exAE_gr_deg_sum (V : Finset α) (A : Finset ι) (s t : ι → α)
    (hs : ∀ e ∈ A, s e ∈ V) (ht : ∀ e ∈ A, t e ∈ V) :
    ∑ x ∈ V, exAE_gr_deg A s t x = 2 * A.card := by
  unfold exAE_gr_deg
  rw [Finset.sum_add_distrib, Finset.sum_card_fiberwise_eq_card_filter,
    Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem hs,
    Finset.filter_true_of_mem ht, two_mul]

/-- Handshake lemma, parity: the number of vertices of odd degree is even. -/
theorem exAE_gr_odd_even (V : Finset α) (A : Finset ι) (s t : ι → α)
    (hs : ∀ e ∈ A, s e ∈ V) (ht : ∀ e ∈ A, t e ∈ V) : Even (exAE_gr_odd V A s t) := by
  unfold exAE_gr_odd
  rw [← Finset.even_sum_iff_even_card_odd, exAE_gr_deg_sum V A s t hs ht]
  exact even_two_mul _

/-- Handshake lemma, size: there are at most `2|A|` vertices of odd degree. -/
theorem exAE_gr_odd_le (V : Finset α) (A : Finset ι) (s t : ι → α) :
    exAE_gr_odd V A s t ≤ 2 * A.card := by
  calc exAE_gr_odd V A s t
      = ∑ _x ∈ V.filter (fun x ↦ Odd (exAE_gr_deg A s t x)), 1 := by
        simp [exAE_gr_odd]
    _ ≤ ∑ x ∈ V.filter (fun x ↦ Odd (exAE_gr_deg A s t x)), exAE_gr_deg A s t x :=
        Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2.pos
    _ ≤ ∑ x ∈ V, exAE_gr_deg A s t x :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ 2 * A.card := exAE_gr_deg_sum_le V A s t

end Ising3D
