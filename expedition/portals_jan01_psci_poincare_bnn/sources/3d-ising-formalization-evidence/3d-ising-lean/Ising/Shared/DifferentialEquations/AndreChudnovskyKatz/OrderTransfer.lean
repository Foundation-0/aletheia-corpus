import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.ResDefs

/-!
# André–Chudnovsky–Katz over `ℚ`, stage D: orders at an algebraic point and their reductions

Let `m ∈ ℤ[X]` be irreducible with `m(a) = 0`, `a ∈ ℂ`. Then

* `ack_int_dvd_iff_aeval_eq_zero` (L-D0): `m ∣ g ↔ g(a) = 0` for `g ∈ ℤ[X]`;
* `ackOrdRes_ne_zero`: the integer `Res(m, g^{[e]})`, `e = ord_a g`, is nonzero;
* `ack_le_rootMultiplicity_map` (L-D0): at every root `α` of `m` in any field `K`,
  `ord_a g ≤ ord_α g`;
* `ack_rootMultiplicity_map_eq` (L-D1): equality holds as soon as `Res(m, g^{[e]})` is nonzero
  in `K`.
-/

open Polynomial

namespace Ising3D

/-- A complex number annihilated by a nonzero integer polynomial is a root of an irreducible
element of `ℤ[X]`. -/
theorem ack_exists_irreducible_int (a : ℂ) (f : ℤ[X]) (hf : f ≠ 0) (ha : aeval a f = 0) :
    ∃ m : ℤ[X], Irreducible m ∧ aeval a m = 0 := by
  obtain ⟨s, hs, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf
  have h0 : aeval a s.prod * aeval a (u : ℤ[X]) = 0 := by rw [← map_mul, hu, ha]
  rcases mul_eq_zero.mp h0 with h | h
  · rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
    obtain ⟨m, hm, hm0⟩ := h
    exact ⟨m, (hs m hm).irreducible, hm0⟩
  · exact absurd h (u.isUnit.map (aeval a)).ne_zero

/-- An irreducible element of `ℤ[X]` with a complex root is not constant. -/
theorem ack_natDegree_ne_zero_of_irreducible (m : ℤ[X]) (hm : Irreducible m) (a : ℂ)
    (hma : aeval a m = 0) : m.natDegree ≠ 0 := by
  intro h0
  have hC := eq_C_of_natDegree_eq_zero h0
  rw [hC, aeval_C] at hma
  have h00 : m.coeff 0 = 0 := by simpa using hma
  exact hm.ne_zero (by rw [hC, h00, C_0])

/-- **L-D0 (divisibility).** For `m ∈ ℤ[X]` irreducible with `m(a) = 0`: an integer polynomial
vanishes at `a` iff `m` divides it in `ℤ[X]` (`m` is primitive and, by Gauss' lemma, generates
the kernel of evaluation at `a`). -/
theorem ack_int_dvd_iff_aeval_eq_zero (m : ℤ[X]) (hm : Irreducible m) (a : ℂ)
    (hma : aeval a m = 0) (g : ℤ[X]) : m ∣ g ↔ aeval a g = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    rw [map_mul, hma, zero_mul]
  · intro hg
    have hprim : m.IsPrimitive :=
      hm.isPrimitive (ack_natDegree_ne_zero_of_irreducible m hm a hma)
    have hirrQ : Irreducible (m.map (Int.castRingHom ℚ)) :=
      (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hm
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast m g hprim]
    have hmQ : aeval a (m.map (Int.castRingHom ℚ)) = 0 := by
      rw [← algebraMap_int_eq, aeval_map_algebraMap, hma]
    have hgQ : aeval a (g.map (Int.castRingHom ℚ)) = 0 := by
      rw [← algebraMap_int_eq, aeval_map_algebraMap, hg]
    have hint : IsIntegral ℚ a := IsAlgebraic.isIntegral ⟨_, hirrQ.ne_zero, hmQ⟩
    exact ((minpoly.irreducible hint).associated_of_dvd hirrQ (minpoly.dvd ℚ a hmQ)).symm.dvd.trans
      (minpoly.dvd ℚ a hgQ)

/-- `Res(m, g^{[e]}) ≠ 0` for `e = ord_a g`, `g ≠ 0`: over `ℚ`, the irreducible `m` does not
divide `g^{[e]}` (which does not vanish at `a`), so the two are coprime; use
`Polynomial.resultant_eq_zero_iff` over `ℚ` and `Polynomial.resultant_map_map`. -/
theorem ackOrdRes_ne_zero (m : ℤ[X]) (hm : Irreducible m) (a : ℂ) (hma : aeval a m = 0)
    (g : ℤ[X]) (hg : g ≠ 0) : ackOrdRes m g a ≠ 0 := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _
  have hgC : g.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int (Int.castRingHom ℂ))).mpr hg
  have hev : aeval a (hasseDeriv ((g.map (Int.castRingHom ℂ)).rootMultiplicity a) g) ≠ 0 := by
    rw [← ack_eval_map_intCast, ← hasseDeriv_map]
    exact ack_eval_hasseDeriv_rootMultiplicity_ne_zero _ hgC a
  have hprim : m.IsPrimitive :=
    hm.isPrimitive (ack_natDegree_ne_zero_of_irreducible m hm a hma)
  have hirrQ : Irreducible (m.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hm
  have hnd : ¬ m.map (Int.castRingHom ℚ) ∣
      (hasseDeriv ((g.map (Int.castRingHom ℂ)).rootMultiplicity a) g).map (Int.castRingHom ℚ) :=
    fun h ↦ hev ((ack_int_dvd_iff_aeval_eq_zero m hm a hma _).mp
      ((IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast m _ hprim).mpr h))
  have hcop := hirrQ.coprime_iff_not_dvd.mpr hnd
  intro h0
  have h1 : resultant (m.map (Int.castRingHom ℚ))
      ((hasseDeriv ((g.map (Int.castRingHom ℂ)).rootMultiplicity a) g).map (Int.castRingHom ℚ))
      (m.map (Int.castRingHom ℚ)).natDegree
      ((hasseDeriv ((g.map (Int.castRingHom ℂ)).rootMultiplicity a) g).map
        (Int.castRingHom ℚ)).natDegree = 0 := by
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, resultant_map_map]
    rw [ackOrdRes] at h0
    rw [h0, map_zero]
  exact (resultant_eq_zero_iff.mp h1).2 hcop

/-- **L-D0 (orders do not drop).** At every root `α` of `m` in a field `K`, the order of `g`
(read in `K`, and assumed nonzero there) is at least `ord_a g`: the Hasse derivatives of `g` of
order `< ord_a g` vanish at `a`, hence are divisible by `m`. -/
theorem ack_le_rootMultiplicity_map (m : ℤ[X]) (hm : Irreducible m) (a : ℂ)
    (hma : aeval a m = 0) (g : ℤ[X]) {K : Type*} [Field K] (α : K)
    (hα : eval α (m.map (Int.castRingHom K)) = 0) (hgK : g.map (Int.castRingHom K) ≠ 0) :
    (g.map (Int.castRingHom ℂ)).rootMultiplicity a ≤
      (g.map (Int.castRingHom K)).rootMultiplicity α := by
  refine ack_le_rootMultiplicity_of_hasseDeriv _ hgK α _ fun j hj ↦ ?_
  have h0 : aeval a (hasseDeriv j g) = 0 := by
    rw [← ack_eval_map_intCast, ← hasseDeriv_map]
    exact ack_eval_hasseDeriv_eq_zero_of_lt _ a j hj
  obtain ⟨k, hk⟩ := (ack_int_dvd_iff_aeval_eq_zero m hm a hma _).mpr h0
  rw [hasseDeriv_map, hk, Polynomial.map_mul, eval_mul, hα, zero_mul]

/-- **L-D1 (orders are preserved at good characteristics).** If `Res(m, g^{[e]})`, `e = ord_a g`,
is nonzero in the field `K`, then at every root `α` of `m` in `K` the polynomial `g` is nonzero
in `K` and `ord_α g = ord_a g` (Bezout identity
`Polynomial.exists_mul_add_mul_eq_C_resultant`, mapped to `K` and evaluated at `α`). -/
theorem ack_rootMultiplicity_map_eq (m : ℤ[X]) (hm : Irreducible m) (a : ℂ)
    (hma : aeval a m = 0) (g : ℤ[X]) {K : Type*} [Field K] (α : K)
    (hα : eval α (m.map (Int.castRingHom K)) = 0) (hρ : ((ackOrdRes m g a : ℤ) : K) ≠ 0) :
    g.map (Int.castRingHom K) ≠ 0 ∧
      (g.map (Int.castRingHom K)).rootMultiplicity α =
        (g.map (Int.castRingHom ℂ)).rootMultiplicity a := by
  have hdeg := ack_natDegree_ne_zero_of_irreducible m hm a hma
  obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant m
    (hasseDeriv ((g.map (Int.castRingHom ℂ)).rootMultiplicity a) g) (m := m.natDegree)
    (n := (hasseDeriv ((g.map (Int.castRingHom ℂ)).rootMultiplicity a) g).natDegree)
    le_rfl le_rfl (Or.inl hdeg)
  have hev : eval α (hasseDeriv ((g.map (Int.castRingHom ℂ)).rootMultiplicity a)
      (g.map (Int.castRingHom K))) ≠ 0 := by
    intro h0
    rw [hasseDeriv_map] at h0
    have h1 := congrArg (fun q : ℤ[X] ↦ eval α (q.map (Int.castRingHom K))) hPQ
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hα, h0, zero_mul,
      add_zero, eq_intCast, Polynomial.map_intCast, eval_intCast] at h1
    exact hρ h1.symm
  have hgK : g.map (Int.castRingHom K) ≠ 0 := by
    intro h
    rw [h, map_zero, eval_zero] at hev
    exact hev rfl
  refine ⟨hgK, le_antisymm ?_ (ack_le_rootMultiplicity_map m hm a hma g α hα hgK)⟩
  by_contra hlt
  exact hev (ack_eval_hasseDeriv_eq_zero_of_lt _ α _ (not_le.mp hlt))

end Ising3D
