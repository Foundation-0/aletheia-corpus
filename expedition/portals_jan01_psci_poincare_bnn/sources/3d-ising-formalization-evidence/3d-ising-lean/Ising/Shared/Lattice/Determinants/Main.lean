import Ising.Shared.Lattice.Determinants.Graph
import Ising.Shared.Lattice.Determinants.Haf

/-!
# The characteristic-two determinant identity for the even-subgraph enumerator

For a finite graph `X = (V, E)` without loops, with `v = |V|` vertices and `e = |E|` edges, let
`D_X(z) = ∑_S z ^ |S|` be the even-subgraph enumerator (`evenDetEnum`), `A_X` the adjacency
matrix (`evenDetAdj`) and `Δ_X` the diagonal degree matrix (`evenDetDeg`). Over every
commutative ring `R` of characteristic two,

`D_X(z)² (1 + z²) ^ v = (1 + z²) ^ e det ((1 + z²) I + z A_X + z² Δ_X)` in `R[z]`

(`evenDetEnum_sq_mul`). This is the identity `D̄_X² = (1 + z²)^{e - v} det (…)` with the possibly
negative exponent cleared.

## Proof

Let `H` be the set of half-edges (`evenDetDart`), `J₀` the involution exchanging the two halves
of an edge and `U` the `H × V` incidence matrix, so that `Uᵗ J₀ U = A_X` and `Uᵗ U = Δ_X`. The
matrix `K = J₀ + z (1 + U Uᵗ)` is symmetric, and in characteristic two

* `det K = ∑_{S ⊆ E} z ^ (2 |S|) ∏_a (1 + deg_S a)` (`evenDet_det_flip_add_smul`): the
  determinant of a symmetric matrix is a sum over involutions, the half-edges not matched by
  `J₀` form the half-edges of a set `S` of edges, and the remaining sum is the determinant of
  `1 + U_S U_Sᵗ`, equal to `det (1 + U_Sᵗ U_S) = ∏_a (1 + deg_S a)`;
* `∏_a (1 + deg_S a)` is `1` if `S` is even and `0` otherwise, so that `det K = D_X(z)²` by the
  Frobenius endomorphism (`evenDet_sq_sum_even`);
* with `W = J₀ + z`, one has `W² = 1 + z²`, `det W = (1 + z²) ^ e`
  (`evenDet_det_flip_add_smul_one`) and `W K = (1 + z²) + z W U Uᵗ`, whence
  `(1 + z²) ^ v det W det K = (1 + z²) ^ (2 e) det ((1 + z²) + z Uᵗ W U)` (`evenDet_det_mul_det`)
  by the rectangular Sylvester identity `evenDet_det_smul_one_add_mul_comm`.

Since `1 + z²` is monic, it can be cancelled in `R[z]`.

## Variants

* `evenDet_identity_general`: the identity for an arbitrary element `z` of a commutative ring of
  characteristic two, with one more factor `(1 + z²) ^ e` on both sides (no cancellation);
* `evenDetEnum_sq_mul_of_even`, `evenDetEnum_sq_mul_of_regular`: if all degrees are even the
  degree term disappears;
* `evenDetEnum_sq_mul_map`, `evenDetEnum_int_sq_mul`, `evenDetEnum_int_sq_mul_map`: versions
  for coefficients reduced along a ring homomorphism to characteristic two, in particular for
  `evenDetEnum ℤ E` reduced modulo two.

The statement "determinant = square of the hafnian" for symmetric matrices with zero diagonal
in characteristic two is `evenDet_det_symm_eq_haf_sq` (file `EvenDetHaf`).
-/

open Finset Polynomial

namespace Ising3D

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*} [CommRing A]

/-- Rectangular Sylvester identity with a scalar: for `P` of size `m × n`, `Q` of size `n × m`
and a scalar `c`, `c ^ |n| * det (c • 1 + P Q) = c ^ |m| * det (c • 1 + Q P)`. -/
theorem evenDet_det_smul_one_add_mul_comm {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (c : A) (P : Matrix m n A) (Q : Matrix n m A) :
    c ^ Fintype.card n * (c • (1 : Matrix m m A) + P * Q).det =
      c ^ Fintype.card m * (c • (1 : Matrix n n A) + Q * P).det := by
  have h := congrArg (Polynomial.eval c) (Matrix.charpoly_mul_comm' (-P) Q)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.eval_charpoly] at h
  have h1 : Matrix.scalar m c - -P * Q = c • (1 : Matrix m m A) + P * Q := by
    rw [Matrix.neg_mul, sub_neg_eq_add, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have h2 : Matrix.scalar n c - Q * -P = c • (1 : Matrix n n A) + Q * P := by
    rw [Matrix.mul_neg, sub_neg_eq_add, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [h1, h2] at h
  exact h

/-- The linear algebra behind the identity. Let `J` be a square matrix with `J² = 1` over a
commutative ring of characteristic two, `U` a rectangular matrix and `W = J + z`. Then
`(1 + z²) ^ |V| * (det W * det (J + z (1 + U Uᵗ))) =
  (1 + z²) ^ |H| * det ((1 + z²) + z Uᵗ J U + z² Uᵗ U)`. -/
theorem evenDet_det_mul_det {H : Type*} [Fintype H] [DecidableEq H] [CharP A 2]
    (J : Matrix H H A) (hJ : J * J = 1) (U : Matrix H V A) (z : A) :
    (1 + z ^ 2) ^ Fintype.card V *
        ((J + z • (1 : Matrix H H A)).det * (J + z • (1 + U * U.transpose)).det) =
      (1 + z ^ 2) ^ Fintype.card H *
        ((1 + z ^ 2) • (1 : Matrix V V A) + z • (U.transpose * (J * U)) +
          z ^ 2 • (U.transpose * U)).det := by
  have hzz : z • J + z • J = 0 := by
    rw [← add_smul, CharTwo.add_self_eq_zero, zero_smul]
  have hWW : (J + z • (1 : Matrix H H A)) * (J + z • (1 : Matrix H H A)) =
      (1 + z ^ 2) • (1 : Matrix H H A) := by
    calc (J + z • (1 : Matrix H H A)) * (J + z • (1 : Matrix H H A))
        = 1 + (z • J + z • J) + (z * z) • (1 : Matrix H H A) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, hJ]
          abel
      _ = (1 + z ^ 2) • (1 : Matrix H H A) := by
          rw [hzz, add_zero, add_smul, one_smul, sq]
  have hK : J + z • (1 + U * U.transpose) =
      (J + z • (1 : Matrix H H A)) + z • (U * U.transpose) := by
    rw [smul_add, add_assoc]
  have hWK : (J + z • (1 : Matrix H H A)) * (J + z • (1 + U * U.transpose)) =
      (1 + z ^ 2) • (1 : Matrix H H A) +
        (z • ((J + z • (1 : Matrix H H A)) * U)) * U.transpose := by
    rw [hK, Matrix.mul_add, hWW, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hQP : U.transpose * (z • ((J + z • (1 : Matrix H H A)) * U)) =
      z • (U.transpose * (J * U)) + z ^ 2 • (U.transpose * U) := by
    rw [Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_smul, smul_add, smul_smul, sq]
  have h4 := evenDet_det_smul_one_add_mul_comm (1 + z ^ 2)
    (z • ((J + z • (1 : Matrix H H A)) * U)) U.transpose
  rw [← hWK, Matrix.det_mul, hQP, ← add_assoc] at h4
  exact h4

/-- In characteristic two the square of `∑_{S even} z ^ |S|` is
`∑_{S ⊆ E} z ^ (2 |S|) ∏_a (1 + deg_S a)`: squaring is additive, and the product
`∏_a (1 + deg_S a)` is `1` if all the degrees `deg_S a` are even and `0` otherwise. -/
theorem evenDet_sq_sum_even [CharP A 2] (E : Finset (Sym2 V)) (z : A) :
    (∑ S ∈ E.powerset.filter (fun S ↦ ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card),
        z ^ S.card) ^ 2 =
      ∑ S ∈ E.powerset,
        z ^ (2 * S.card) * ∏ a : V, (1 + ((S.filter (fun e ↦ a ∈ e)).card : A)) := by
  rw [sum_pow_char 2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs with h
  · have h1 : ∏ a : V, (1 + ((S.filter (fun e ↦ a ∈ e)).card : A)) = 1 := by
      refine Finset.prod_eq_one fun a _ ↦ ?_
      rw [(CharP.cast_eq_zero_iff A 2 _).mpr (even_iff_two_dvd.mp (h a)), add_zero]
    rw [h1, mul_one, ← pow_mul, mul_comm]
  · obtain ⟨a, ha⟩ := not_forall.mp h
    have h1 : ((S.filter (fun e ↦ a ∈ e)).card : A) = 1 := by
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp ha
      rw [hk]
      push_cast
      rw [CharTwo.two_eq_zero, zero_mul, zero_add]
    rw [Finset.prod_eq_zero (Finset.mem_univ a)
      (by rw [h1]; exact CharTwo.add_self_eq_zero 1), mul_zero]

/-- **The determinant identity for an arbitrary ring element.** For a finite graph `(V, E)`
without loops and an element `z` of a commutative ring of characteristic two,
`(∑_{S even} z ^ |S|)² (1 + z²) ^ |V| (1 + z²) ^ |E| =
  (1 + z²) ^ (2 |E|) det ((1 + z²) I + z A + z² Δ)`. -/
theorem evenDet_identity_general [CharP A 2] (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (z : A) :
    (∑ S ∈ E.powerset.filter (fun S ↦ ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card),
        z ^ S.card) ^ 2 * (1 + z ^ 2) ^ Fintype.card V * (1 + z ^ 2) ^ E.card =
      (1 + z ^ 2) ^ (2 * E.card) *
        ((1 + z ^ 2) • (1 : Matrix V V A) + z • evenDetAdj A E + z ^ 2 • evenDetDeg A E).det := by
  have h := evenDet_det_mul_det (evenDetPermMat A (evenDetFlip E))
    (evenDetPermMat_mul_self _ (evenDetFlip_invol E)) (evenDetInc A E univ) z
  rw [evenDet_det_flip_add_smul_one E hE, evenDet_det_flip_add_smul E hE,
    ← evenDet_sq_sum_even, evenDetInc_transpose_mul_flip_mul, evenDetInc_transpose_mul_univ,
    evenDetDart_card E hE] at h
  rw [← h]
  ring

/-- **Characteristic-two determinant identity for the even-subgraph enumerator.** For a
finite graph `(V, E)` without loops and a commutative ring `R` of characteristic two,
`D(X)² (1 + X²) ^ |V| = (1 + X²) ^ |E| det ((1 + X²) I + X A + X² Δ)` in `R[X]`, where `D` is
the even-subgraph enumerator, `A` the adjacency matrix and `Δ` the degree matrix. -/
theorem evenDetEnum_sq_mul (R : Type*) [CommRing R] [CharP R 2] (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    evenDetEnum R E ^ 2 * (1 + X ^ 2) ^ Fintype.card V =
      (1 + X ^ 2) ^ E.card *
        (((1 : Polynomial R) + X ^ 2) • (1 : Matrix V V (Polynomial R)) +
          (X : Polynomial R) • (evenDetAdj (Polynomial R) E) +
          (X : Polynomial R) ^ 2 • (evenDetDeg (Polynomial R) E)).det := by
  have h := evenDet_identity_general (A := Polynomial R) E hE X
  have hm : ((1 : Polynomial R) + X ^ 2).Monic := by
    have h1 := Polynomial.monic_X_pow_add_C (1 : R) (two_ne_zero (α := ℕ))
    rwa [Polynomial.C_1, add_comm] at h1
  have hreg : IsLeftRegular (((1 : Polynomial R) + X ^ 2) ^ E.card) := hm.isRegular.left.pow _
  apply hreg
  simp only [evenDetEnum]
  linear_combination h

/-- **Even-degree case.** If every vertex of the loopless graph `(V, E)` has even degree, the
degree term vanishes in characteristic two:
`D(X)² (1 + X²) ^ |V| = (1 + X²) ^ |E| det ((1 + X²) I + X A)`. -/
theorem evenDetEnum_sq_mul_of_even (R : Type*) [CommRing R] [CharP R 2] (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hdeg : ∀ a : V, Even (E.filter (fun e ↦ a ∈ e)).card) :
    evenDetEnum R E ^ 2 * (1 + X ^ 2) ^ Fintype.card V =
      (1 + X ^ 2) ^ E.card *
        (((1 : Polynomial R) + X ^ 2) • (1 : Matrix V V (Polynomial R)) +
          (X : Polynomial R) • (evenDetAdj (Polynomial R) E)).det := by
  have h := evenDetEnum_sq_mul R E hE
  rwa [evenDetDeg_eq_zero_of_even (Polynomial R) E hdeg, smul_zero, add_zero] at h

/-- **Regular case.** If the loopless graph `(V, E)` is `d`-regular with `d` even, then
`D(X)² (1 + X²) ^ |V| = (1 + X²) ^ |E| det ((1 + X²) I + X A)` in characteristic two. -/
theorem evenDetEnum_sq_mul_of_regular (R : Type*) [CommRing R] [CharP R 2]
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (d : ℕ) (hd : Even d)
    (hdeg : ∀ a : V, (E.filter (fun e ↦ a ∈ e)).card = d) :
    evenDetEnum R E ^ 2 * (1 + X ^ 2) ^ Fintype.card V =
      (1 + X ^ 2) ^ E.card *
        (((1 : Polynomial R) + X ^ 2) • (1 : Matrix V V (Polynomial R)) +
          (X : Polynomial R) • (evenDetAdj (Polynomial R) E)).det :=
  evenDetEnum_sq_mul_of_even R E hE fun a ↦ (hdeg a).symm ▸ hd

/-- The matrix `(1 + X²) I + X A + X² Δ` is compatible with ring homomorphisms. -/
theorem evenDet_matrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Sym2 V)) :
    (Polynomial.mapRingHom f).mapMatrix
        (((1 : Polynomial R) + X ^ 2) • (1 : Matrix V V (Polynomial R)) +
          (X : Polynomial R) • (evenDetAdj (Polynomial R) E) +
          (X : Polynomial R) ^ 2 • (evenDetDeg (Polynomial R) E)) =
      ((1 : Polynomial S) + X ^ 2) • (1 : Matrix V V (Polynomial S)) +
        (X : Polynomial S) • (evenDetAdj (Polynomial S) E) +
        (X : Polynomial S) ^ 2 • (evenDetDeg (Polynomial S) E) := by
  ext a b : 2
  rcases eq_or_ne a b with rfl | hab
  · by_cases hE : s(a, a) ∈ E <;> simp [evenDetAdj, evenDetDeg, hE]
  · by_cases hE : s(a, b) ∈ E <;> simp [evenDetAdj, evenDetDeg, hE, hab]

/-- **Reduction along a ring homomorphism.** Let `f : R →+* S` be a ring homomorphism to a
commutative ring of characteristic two. For a finite graph `(V, E)` without loops, the two
sides of the determinant identity, formed over `R`, have the same image in `S[X]`. -/
theorem evenDetEnum_sq_mul_map {R S : Type*} [CommRing R] [CommRing S] [CharP S 2]
    (f : R →+* S) (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    (evenDetEnum R E ^ 2 * (1 + X ^ 2) ^ Fintype.card V).map f =
      ((1 + X ^ 2) ^ E.card *
        (((1 : Polynomial R) + X ^ 2) • (1 : Matrix V V (Polynomial R)) +
          (X : Polynomial R) • (evenDetAdj (Polynomial R) E) +
          (X : Polynomial R) ^ 2 • (evenDetDeg (Polynomial R) E)).det).map f := by
  have hdet : ∀ M : Matrix V V (Polynomial R),
      M.det.map f = ((Polynomial.mapRingHom f).mapMatrix M).det := fun M ↦ by
    rw [← RingHom.map_det, Polynomial.coe_mapRingHom]
  rw [Polynomial.map_mul, Polynomial.map_mul, hdet, evenDet_matrix_map]
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
    evenDetEnum_map]
  exact evenDetEnum_sq_mul S E hE

/-- **Integer coefficients reduced modulo two, I.** For a finite graph `(V, E)` without loops,
the reduction modulo two `D̄` of the integer even-subgraph enumerator satisfies
`D̄(X)² (1 + X²) ^ |V| = (1 + X²) ^ |E| det ((1 + X²) I + X A + X² Δ)` in `(ZMod 2)[X]`. -/
theorem evenDetEnum_int_sq_mul (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    ((evenDetEnum ℤ E).map (Int.castRingHom (ZMod 2))) ^ 2 *
        (1 + X ^ 2) ^ Fintype.card V =
      (1 + X ^ 2) ^ E.card *
        (((1 : Polynomial (ZMod 2)) + X ^ 2) • (1 : Matrix V V (Polynomial (ZMod 2))) +
          (X : Polynomial (ZMod 2)) • (evenDetAdj (Polynomial (ZMod 2)) E) +
          (X : Polynomial (ZMod 2)) ^ 2 • (evenDetDeg (Polynomial (ZMod 2)) E)).det := by
  rw [evenDetEnum_map]
  exact evenDetEnum_sq_mul (ZMod 2) E hE

/-- **Integer coefficients reduced modulo two, II.** For a finite graph `(V, E)` without
loops, the integer polynomials `D(X)² (1 + X²) ^ |V|` and
`(1 + X²) ^ |E| det ((1 + X²) I + X A + X² Δ)` have the same reduction modulo two. -/
theorem evenDetEnum_int_sq_mul_map (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    (evenDetEnum ℤ E ^ 2 * (1 + X ^ 2) ^ Fintype.card V).map (Int.castRingHom (ZMod 2)) =
      ((1 + X ^ 2) ^ E.card *
        (((1 : Polynomial ℤ) + X ^ 2) • (1 : Matrix V V (Polynomial ℤ)) +
          (X : Polynomial ℤ) • (evenDetAdj (Polynomial ℤ) E) +
          (X : Polynomial ℤ) ^ 2 • (evenDetDeg (Polynomial ℤ) E)).det).map
        (Int.castRingHom (ZMod 2)) :=
  evenDetEnum_sq_mul_map (Int.castRingHom (ZMod 2)) E hE

end Ising3D
