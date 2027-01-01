import Ising.Shared.Foundations.Prelude

/-!
# The even-subgraph enumerator and the adjacency / degree matrices of a finite graph

A finite graph on the vertex type `V` is given by its edge set `E : Finset (Sym2 V)` (no
diagonal elements are assumed where it matters). This file defines

* `evenDetEnum R E`: the even-subgraph enumerator `∑_S X ^ |S| ∈ R[X]`, the sum running over the
  sets `S ⊆ E` in which every vertex has even degree;
* `evenDetAdj R E`: the adjacency matrix, with entry `1` at `(a, b)` iff `s(a, b) ∈ E`;
* `evenDetDeg R E`: the diagonal degree matrix, with entry `#{e ∈ E | a ∈ e}` at `(a, a)`;

and records their compatibility with ring homomorphisms.
-/

open Finset Polynomial

namespace Ising3D

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The even-subgraph enumerator of the graph `(V, E)` over `R`: the polynomial
`∑_S X ^ |S|`, where `S` runs over the subsets of `E` in which every vertex has even degree. -/
noncomputable def evenDetEnum (R : Type*) [CommRing R] (E : Finset (Sym2 V)) : Polynomial R :=
  ∑ S ∈ E.powerset.filter (fun S ↦ ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card),
    (Polynomial.X : Polynomial R) ^ S.card

/-- The adjacency matrix of the graph `(V, E)` over `R`: the entry at `(a, b)` is `1` if
`s(a, b) ∈ E` and `0` otherwise. -/
def evenDetAdj (R : Type*) [CommRing R] (E : Finset (Sym2 V)) : Matrix V V R :=
  Matrix.of fun a b ↦ if s(a, b) ∈ E then 1 else 0

/-- The degree matrix of the graph `(V, E)` over `R`: the diagonal matrix whose entry at
`(a, a)` is the number of edges of `E` containing `a`. -/
def evenDetDeg (R : Type*) [CommRing R] (E : Finset (Sym2 V)) : Matrix V V R :=
  Matrix.diagonal fun a ↦ ((E.filter (fun e ↦ a ∈ e)).card : R)

/-- The even-subgraph enumerator is compatible with ring homomorphisms: mapping the
coefficients of `evenDetEnum R E` along `f : R →+* S` gives `evenDetEnum S E`. -/
theorem evenDetEnum_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Sym2 V)) : (evenDetEnum R E).map f = evenDetEnum S E := by
  simp [evenDetEnum, Polynomial.map_sum]

omit [Fintype V] in
/-- The adjacency matrix is compatible with ring homomorphisms. -/
theorem evenDetAdj_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Sym2 V)) : (evenDetAdj R E).map f = evenDetAdj S E := by
  ext a b
  by_cases h : s(a, b) ∈ E <;> simp [evenDetAdj, h]

omit [Fintype V] in
/-- The degree matrix is compatible with ring homomorphisms. -/
theorem evenDetDeg_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Sym2 V)) : (evenDetDeg R E).map f = evenDetDeg S E := by
  ext a b
  by_cases h : a = b <;> simp [evenDetDeg, h]

omit [Fintype V] in
/-- In characteristic two the degree matrix vanishes as soon as every vertex has even degree. -/
theorem evenDetDeg_eq_zero_of_even (R : Type*) [CommRing R] [CharP R 2] (E : Finset (Sym2 V))
    (hdeg : ∀ a : V, Even (E.filter (fun e ↦ a ∈ e)).card) : evenDetDeg R E = 0 := by
  ext a b
  by_cases h : a = b
  · subst h
    simp only [evenDetDeg, Matrix.diagonal_apply_eq, Matrix.zero_apply]
    exact (CharP.cast_eq_zero_iff R 2 _).mpr (even_iff_two_dvd.mp (hdeg a))
  · simp [evenDetDeg, h]

end Ising3D
