import Ising.Shared.Criticality.InfraredBounds.Torus
import Ising.Shared.Lattice.Determinants.Main

/-!
# Bulk identity modulo two: the cubic torus as a six-regular graph

The torus `X_L = (ℤ/L)³` (`InfraSite L`, with the bonds `infraEdges L`) is, for `L ≥ 3`, a
loopless six-regular graph with `L³` vertices and `3 L³` edges:

* `bulkModTwo_card_site`: `|V| = L³`;
* `bulkModTwo_card_edges`: `|E| = 3 L³` for `L ≥ 3`;
* `bulkModTwo_degree`: every vertex lies on exactly `6` bonds for `L ≥ 3`
  (`bulkModTwo_star_eq`, `bulkModTwo_star_injective`: the bonds at `a` are the `s(a, a + e_i)`
  and the `s(a - e_i, a)`, `i = 1, 2, 3`, and these six bonds are distinct).

Consequently the characteristic-two determinant identity of `EvenDetMain` reads, on the torus,

`D(X)² (1 + X²) ^ (L³) = (1 + X²) ^ (3 L³) det ((1 + X²) I + X A)`

over every commutative ring of characteristic two (`bulkModTwo_torus_det_identity`), where `D`
is the even-subgraph enumerator and `A` the adjacency matrix of the torus.
-/

open Polynomial

namespace Ising3D

/-- The torus `(ℤ/L)³` has `L³` sites. -/
theorem bulkModTwo_card_site (L : ℕ) [NeZero L] : Fintype.card (InfraSite L) = L ^ 3 := by
  rw [Fintype.card_pi_const, ZMod.card]

/-- The torus `(ℤ/L)³`, `L ≥ 3`, has `3 L³` bonds. -/
theorem bulkModTwo_card_edges (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (infraEdges L).card = 3 * L ^ 3 := by
  rw [infraEdges, Finset.card_image_of_injective _ (infra_bond_injective L hL), Finset.card_univ,
    Fintype.card_prod, bulkModTwo_card_site, Fintype.card_fin, mul_comm]

/-- The six oriented bonds at a site `a` of the torus, `(a, i)` (the bond from `a` to
`a + e_i`) and `(a - e_i, i)` (the bond from `a - e_i` to `a`), are distinct for `L ≥ 2`. -/
theorem bulkModTwo_star_injective (L : ℕ) (hL : 2 ≤ L) (a : InfraSite L) :
    Function.Injective
      (Sum.elim (fun i : Fin 3 ↦ (a, i)) (fun i : Fin 3 ↦ (a - infraUnit L i, i)) :
        Fin 3 ⊕ Fin 3 → InfraSite L × Fin 3) := by
  refine Function.Injective.sumElim (fun i j h ↦ (Prod.ext_iff.mp h).2)
    (fun i j h ↦ (Prod.ext_iff.mp h).2) (fun i j h ↦ ?_)
  have h1 : a = a - infraUnit L j := (Prod.ext_iff.mp h).1
  exact infraUnit_ne_zero hL j (sub_eq_self.mp h1.symm)

/-- The bonds of the torus containing the site `a` are the bonds `s(a, a + e_i)` and
`s(a - e_i, a)`, `i = 1, 2, 3`. -/
theorem bulkModTwo_star_eq (L : ℕ) [NeZero L] (a : InfraSite L) :
    (infraEdges L).filter (fun e ↦ a ∈ e) =
      Finset.univ.image ((fun p : InfraSite L × Fin 3 ↦ s(p.1, p.1 + infraUnit L p.2)) ∘
        Sum.elim (fun i : Fin 3 ↦ (a, i)) (fun i : Fin 3 ↦ (a - infraUnit L i, i))) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨he, hae⟩
    obtain ⟨⟨x, i⟩, -, rfl⟩ := Finset.mem_image.1 he
    rcases Sym2.mem_iff.mp hae with h | h
    · exact ⟨Sum.inl i, by simp [h]⟩
    · exact ⟨Sum.inr i, by simp [h]⟩
  · rintro ⟨q | i, rfl⟩
    · exact ⟨infraEdges_mk_add_mem L a q, Sym2.mem_mk_left _ _⟩
    · simp only [Sum.elim_inr, sub_add_cancel]
      have h := infraEdges_mk_add_mem L (a - infraUnit L i) i
      rw [sub_add_cancel] at h
      exact ⟨h, Sym2.mem_mk_right _ _⟩

/-- **The torus is six-regular.** For `L ≥ 3` every site of the torus `(ℤ/L)³` lies on
exactly six bonds. -/
theorem bulkModTwo_degree (L : ℕ) [NeZero L] (hL : 3 ≤ L) (a : InfraSite L) :
    ((infraEdges L).filter (fun e ↦ a ∈ e)).card = 6 := by
  rw [bulkModTwo_star_eq, Finset.card_image_of_injective _
    ((infra_bond_injective L hL).comp (bulkModTwo_star_injective L (by omega) a)),
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin]

/-- The bonds of the torus `(ℤ/L)³`, `L ≥ 2`, are not loops. -/
theorem bulkModTwo_edges_not_isDiag (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ∀ e ∈ infraEdges L, ¬ e.IsDiag :=
  fun e he ↦ (infraEdges_valid L hL e he).1

/-- **The determinant identity on the torus.** Over a commutative ring `R` of characteristic
two, the even-subgraph enumerator `D` and the adjacency matrix `A` of the torus `(ℤ/L)³`,
`L ≥ 3`, satisfy `D(X)² (1 + X²) ^ (L³) = (1 + X²) ^ (3 L³) det ((1 + X²) I + X A)` in
`R[X]`. -/
theorem bulkModTwo_torus_det_identity (R : Type*) [CommRing R] [CharP R 2] (L : ℕ) [NeZero L]
    (hL : 3 ≤ L) :
    evenDetEnum R (infraEdges L) ^ 2 * (1 + X ^ 2) ^ (L ^ 3) =
      (1 + X ^ 2) ^ (3 * L ^ 3) *
        (((1 : Polynomial R) + X ^ 2) • (1 : Matrix (InfraSite L) (InfraSite L) (Polynomial R)) +
          (X : Polynomial R) • evenDetAdj (Polynomial R) (infraEdges L)).det := by
  have h := evenDetEnum_sq_mul_of_regular R (infraEdges L)
    (bulkModTwo_edges_not_isDiag L (by omega)) 6 (by decide) (bulkModTwo_degree L hL)
  rwa [bulkModTwo_card_site, bulkModTwo_card_edges L hL] at h

end Ising3D
