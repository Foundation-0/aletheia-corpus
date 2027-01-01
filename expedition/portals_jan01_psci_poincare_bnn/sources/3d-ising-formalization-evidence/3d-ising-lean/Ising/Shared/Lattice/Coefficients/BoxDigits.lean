import Ising.Shared.Strips.Slices.StripEval
import Ising.Shared.Lattice.Coefficients.KroneckerDigits
import Ising.Shared.Foundations.BondsDensity

/-!
# The coefficients of the high-temperature polynomial of a box as digits
-/

namespace Ising3D

/-- The number of bonds of a box in direction `d` is the number of sites of the box whose side in
direction `d` is shortened by one. -/
theorem dirCount_bonds_box_eq_prod (L : Fin 3 → ℕ) (d : Fin 3) :
    dirCount (bonds (box L)) d = ∏ i, (L i - if i = d then 1 else 0) := by
  have h : (bonds (box L)).filter (fun b ↦ b.2 = d) =
      ((box L).filter fun x ↦ x + unitVec d ∈ box L) ×ˢ {d} := by
    ext ⟨x, d'⟩
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx, hxd⟩, rfl⟩
      exact ⟨⟨hx, hxd⟩, rfl⟩
    · rintro ⟨⟨hx, hxd⟩, rfl⟩
      exact ⟨⟨hx, hxd⟩, rfl⟩
  rw [dirCount, h, Finset.card_product, Finset.card_singleton, mul_one, filter_box_add_unitVec,
    card_box_eq_prod]

/-- The number of bonds of a box. -/
theorem card_bonds_box_le_boxNb (L W W' : ℕ) :
    (bonds (box ![L, W, W'])).card ≤ boxNb L W W' := by
  rw [card_bonds_box]
  simp [Fin.sum_univ_three, Fin.prod_univ_three, boxNb]

/-- The number of bonds of a box in each direction is below `boxD`. -/
theorem dirCount_bonds_box_lt_boxD (L W W' : ℕ) (d : Fin 3) :
    dirCount (bonds (box ![L, W, W'])) d < boxD L W W' := by
  rw [dirCount_bonds_box_eq_prod, boxD, Nat.lt_succ_iff]
  fin_cases d <;> simp [Fin.prod_univ_three]

/-- The coefficients of the high-temperature polynomial of a box are the base-`boxB` digits of
`boxZ`. -/
theorem coeff_htPolynomial_box_eq_digitAt (L W W' : ℕ) (k : Fin 3 →₀ ℕ) :
    (htPolynomial (box ![L, W, W'])).coeff k =
      ((digitAt (boxZ L W W') (boxB L W W') (boxD L W W') (k 0) (k 1) (k 2) : ℕ) : ℤ) := by
  set Λ := box ![L, W, W'] with hΛ
  set B := boxB L W W' with hBdef
  set D := boxD L W W' with hDdef
  set Q : MvPolynomial (Fin 3) ℕ := ∑ E ∈ evenSubgraphs Λ, ∏ b ∈ E, MvPolynomial.X b.2
    with hQ
  have hmap : MvPolynomial.map (Nat.castRingHom ℤ) Q = htPolynomial Λ := by
    simp [hQ, htPolynomial, map_sum, map_prod]
  have heval : ∀ w : Fin 3 → ℕ,
      MvPolynomial.eval (fun d ↦ ((w d : ℕ) : ℤ)) (htPolynomial Λ) =
        ((MvPolynomial.eval w Q : ℕ) : ℤ) := by
    intro w
    simp [hQ, htPolynomial, map_sum, map_prod]
  have hZ : MvPolynomial.eval ![B, B ^ D, B ^ (D * D)] Q = boxZ L W W' := by
    have h := eval_htPolynomial_box_eq_stripModel L W W' ![B, B ^ D, B ^ (D * D)]
    rw [← hΛ, heval] at h
    exact_mod_cast h
  have hBk : ∀ k, Q.coeff k < B := by
    intro k
    have h1 := coeff_pow_le_eval_one_pow Q 1 k
    rw [pow_one, pow_one] at h1
    have h2 : MvPolynomial.eval (fun _ ↦ 1) Q = (evenSubgraphs Λ).card := by
      simp [hQ]
    have h3 : (evenSubgraphs Λ).card ≤ 2 ^ (bonds Λ).card := by
      rw [← Finset.card_powerset]
      exact Finset.card_filter_le _ _
    calc Q.coeff k ≤ 2 ^ (bonds Λ).card := h1.trans (h2 ▸ h3)
      _ ≤ 2 ^ boxNb L W W' := Nat.pow_le_pow_right two_pos (card_bonds_box_le_boxNb L W W')
      _ < B := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
  have hDk : ∀ k ∈ Q.support, ∀ d, k d < D := by
    intro k hk d
    obtain ⟨E, hE, hkE⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hk)
    have hprod : ∏ b ∈ E, (MvPolynomial.X b.2 : MvPolynomial (Fin 3) ℕ) =
        MvPolynomial.monomial (∑ b ∈ E, Finsupp.single b.2 1) 1 := by
      rw [MvPolynomial.monomial_sum_one]
      rfl
    rw [hprod] at hkE
    rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hkE)]
    have hE' : E ⊆ bonds Λ := Finset.mem_powerset.1 (Finset.mem_filter.1 hE).1
    calc (∑ b ∈ E, Finsupp.single b.2 1) d = dirCount E d := by
          rw [Finsupp.finsetSum_apply, dirCount, Finset.card_filter]
          exact Finset.sum_congr rfl fun b _ ↦ by simp [Finsupp.single_apply]
      _ ≤ dirCount (bonds Λ) d := Finset.card_le_card (Finset.filter_subset_filter _ hE')
      _ < D := dirCount_bonds_box_lt_boxD L W W' d
  rw [← hmap, MvPolynomial.coeff_map, coeff_eq_digitAt_eval Q B D hBk hDk k, hZ]
  rfl

end Ising3D
