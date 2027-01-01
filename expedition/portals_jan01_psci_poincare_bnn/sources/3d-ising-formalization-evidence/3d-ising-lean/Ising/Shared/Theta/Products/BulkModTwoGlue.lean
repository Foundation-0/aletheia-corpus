import Ising.Shared.Theta.Products.BulkModTwoSeries
import Ising.Shared.Theta.Products.BulkModTwoTorus

/-!
# Bulk identity modulo two: assembly from the two torus inputs

Let `E, Φ ∈ ℤ[[t]]` have constant term `1`, put `G(z) = E(z²)`, and let `X_L = (ℤ/L)³` be the
cubic torus with even-subgraph enumerator `D_L = evenDetEnum ℤ (infraEdges L)` and adjacency
matrix `A_L`. Assume, for a threshold function `N : ℕ → ℕ`, that for all `L ≥ 3` and all `k`
with `N k ≤ L`

* (Ht) `[z^k] D_L(z) = [z^k] G(z) ^ (L³)`,
* (Det) `[t^k] det (1 - t A_L) = [t^k] Φ(t) ^ (L³)`.

Then, bars denoting reduction modulo two, in `𝔽₂[[z]]`

`Ḡ(z)² = (1 + z²)³ Φ̄(z / (1 + z²))` (`bulkModTwo_of_torus`).

## Proof

Fix `m` and an odd `L ≥ 3` with `N k ≤ L` for all `k < m`; put `v = L³` (odd), `u = 1 + z²`
and `w = z / u`.

* The torus is six-regular with `v` vertices and `3 v` edges, so the characteristic-two
  determinant identity reads `D̄² u ^ v = u ^ (3 v) det (u + z Ā)`
  (`bulkModTwo_torus_det_identity`).
* Homogenisation (`bulkModTwo_det_homog`, `bulkModTwo_det_homog_series`,
  `bulkModTwo_det_adj_series`): with `P(t) = det (1 - t A)`, `det (u + z Ā) = u ^ v P̄(w)`,
  the sign being irrelevant in characteristic two. Cancelling `u ^ v` gives
  `D̄² = (u³) ^ v P̄(w)` (`bulkModTwo_torus_series_identity`).
* By (Ht) `D̄ ≡ Ḡ ^ v` and by (Det) `P̄ ≡ Φ̄ ^ v` modulo `z ^ m`, hence
  `P̄(w) ≡ Φ̄(w) ^ v`, and `(Ḡ²) ^ v ≡ (u³ Φ̄(w)) ^ v` modulo `z ^ m`.
* Odd powers are injective modulo `z ^ m` on series of constant term `1` in characteristic two
  (`bulkModTwo_X_pow_dvd_sub_of_odd_pow`), so `Ḡ² ≡ u³ Φ̄(w)` modulo `z ^ m`
  (`bulkModTwo_X_pow_dvd_glue`, `bulkModTwo_X_pow_dvd_of_torus`). As `m` is arbitrary, the
  identity follows.

## Corollaries

* `bulkModTwo_frobenius_of_torus`: `Ē(z⁴) = (1 + z²)³ Φ̄(z / (1 + z²))`, since
  `f(z)² = f(z²)` over `𝔽₂`;
* `bulkModTwo_sqrt_of_torus`: if `Φ(t) = Φ₁(t²)` with `Φ₁` integral, then
  `Ē(z²) = (1 + z)³ Φ̄₁(z / (1 + z²))`.
-/

open PowerSeries

namespace Ising3D

/-! ### Homogenisation of `det (1 - t B)` -/

section Homog

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Homogenisation.** Let `B` be a square matrix of size `|V|` over a commutative ring `R`
and `P(t) = det (1 - t B) ∈ R[t]`. For elements `u`, `w` of a commutative `R`-algebra,
`det (u - u w B) = u ^ |V| P(w)`. -/
theorem bulkModTwo_det_homog {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (B : Matrix V V R) (u w : S) :
    (u • (1 : Matrix V V S) - (u * w) • B.map (algebraMap R S)).det =
      u ^ Fintype.card V *
        Polynomial.aeval w
          ((1 : Matrix V V (Polynomial R)) -
            (Polynomial.X : Polynomial R) • B.map Polynomial.C).det := by
  have h1 : u • (1 : Matrix V V S) - (u * w) • B.map (algebraMap R S) =
      u • ((1 : Matrix V V S) - w • B.map (algebraMap R S)) := by
    rw [smul_sub, smul_smul]
  have h2 : (Polynomial.aeval w : Polynomial R →ₐ[R] S).toRingHom.mapMatrix
      ((1 : Matrix V V (Polynomial R)) - (Polynomial.X : Polynomial R) • B.map Polynomial.C) =
      (1 : Matrix V V S) - w • B.map (algebraMap R S) := by
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> exact mul_comm _ _
  rw [h1, Matrix.det_smul, ← h2, ← RingHom.map_det]
  rfl

/-- **Homogenisation in characteristic two, as formal power series.** Let `B` be a square
matrix of size `|V|` over a field `K` of characteristic two and `P(t) = det (1 - t B) ∈ K[t]`.
In `K[[z]]`, `det ((1 + z²) + z B) = (1 + z²) ^ |V| P(z / (1 + z²))`. -/
theorem bulkModTwo_det_homog_series {K : Type*} [Field K] [CharP K 2] (B : Matrix V V K) :
    (((1 : PowerSeries K) + X ^ 2) • (1 : Matrix V V (PowerSeries K)) +
        (X : PowerSeries K) • B.map (PowerSeries.C (R := K))).det =
      (1 + X ^ 2) ^ Fintype.card V *
        (((1 : Matrix V V (Polynomial K)) -
            (Polynomial.X : Polynomial K) • B.map Polynomial.C).det : PowerSeries K).subst
          (X * (1 + X ^ 2 : PowerSeries K)⁻¹) := by
  have hs : HasSubst (X * (1 + X ^ 2 : PowerSeries K)⁻¹) :=
    HasSubst.of_constantCoeff_zero' bulkModTwo_constantCoeff_ratio
  have : CharP (PowerSeries K) 2 := bulkModTwo_charP
  have h := bulkModTwo_det_homog (S := PowerSeries K) B (1 + X ^ 2)
    (X * (1 + X ^ 2 : PowerSeries K)⁻¹)
  rw [bulkModTwo_ratio_mul] at h
  rw [subst_coe hs, ← h, sub_eq_add_neg, ← neg_smul, CharTwo.neg_eq]
  rfl

/-- **Homogenisation for the adjacency matrix.** Let `A` be the adjacency matrix of the graph
`(V, E)` and `P(t) = det (1 - t A)`, a polynomial over a field `K` of characteristic two. In
`K[[z]]`, `det ((1 + z²) + z A) = (1 + z²) ^ |V| P(z / (1 + z²))`. -/
theorem bulkModTwo_det_adj_series {K : Type*} [Field K] [CharP K 2] (E : Finset (Sym2 V)) :
    (((1 : PowerSeries K) + X ^ 2) • (1 : Matrix V V (PowerSeries K)) +
        (X : PowerSeries K) • evenDetAdj (PowerSeries K) E).det =
      (1 + X ^ 2) ^ Fintype.card V *
        (((1 : Matrix V V (Polynomial K)) -
            (Polynomial.X : Polynomial K) • evenDetAdj (Polynomial K) E).det :
              PowerSeries K).subst (X * (1 + X ^ 2 : PowerSeries K)⁻¹) := by
  rw [← evenDetAdj_map (PowerSeries.C (R := K)) E, ← evenDetAdj_map (Polynomial.C (R := K)) E]
  exact bulkModTwo_det_homog_series (evenDetAdj K E)

/-- The polynomial `det ((1 + X²) + X A)`, `A` the adjacency matrix of the graph `(V, E)`,
viewed as a formal power series, is the determinant of the same matrix over the ring of formal
power series. -/
theorem bulkModTwo_coe_det_matrix {K : Type*} [CommRing K] (E : Finset (Sym2 V)) :
    (((((1 : Polynomial K) + Polynomial.X ^ 2) • (1 : Matrix V V (Polynomial K)) +
          (Polynomial.X : Polynomial K) • evenDetAdj (Polynomial K) E).det : Polynomial K) :
            PowerSeries K) =
      (((1 : PowerSeries K) + X ^ 2) • (1 : Matrix V V (PowerSeries K)) +
        (X : PowerSeries K) • evenDetAdj (PowerSeries K) E).det := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det]
  congr 1
  refine Matrix.ext fun a b ↦ ?_
  rcases eq_or_ne a b with rfl | hab
  · by_cases hE : s(a, a) ∈ E <;> simp [evenDetAdj, hE]
  · by_cases hE : s(a, b) ∈ E <;> simp [evenDetAdj, hE, hab]

/-- The polynomial `P(t) = det (1 - t A)`, `A` the adjacency matrix of the graph `(V, E)`, is
compatible with ring homomorphisms: mapping the coefficients of `P` formed over `R` along
`f : R →+* S` gives `P` formed over `S`. -/
theorem bulkModTwo_det_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (E : Finset (Sym2 V)) :
    (((1 : Matrix V V (Polynomial R)) -
        (Polynomial.X : Polynomial R) • evenDetAdj (Polynomial R) E).det).map f =
      ((1 : Matrix V V (Polynomial S)) -
        (Polynomial.X : Polynomial S) • evenDetAdj (Polynomial S) E).det := by
  rw [← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun a b ↦ ?_
  rcases eq_or_ne a b with rfl | hab
  · by_cases hE : s(a, a) ∈ E <;> simp [evenDetAdj, hE]
  · by_cases hE : s(a, b) ∈ E <;> simp [evenDetAdj, hE, hab]

end Homog

/-! ### The finite-volume identity -/

/-- **The finite-volume identity.** Over a field `K` of characteristic two, the
even-subgraph enumerator `D` of the torus `(ℤ/L)³`, `L ≥ 3`, and the polynomial
`P(t) = det (1 - t A)` of its adjacency matrix satisfy, in `K[[z]]`,
`D(z)² = ((1 + z²)³) ^ (L³) P(z / (1 + z²))`. -/
theorem bulkModTwo_torus_series_identity {K : Type*} [Field K] [CharP K 2] (L : ℕ) [NeZero L]
    (hL : 3 ≤ L) :
    ((evenDetEnum K (infraEdges L) : Polynomial K) : PowerSeries K) ^ 2 =
      ((1 + X ^ 2) ^ 3) ^ (L ^ 3) *
        (((1 : Matrix (InfraSite L) (InfraSite L) (Polynomial K)) -
            (Polynomial.X : Polynomial K) • evenDetAdj (Polynomial K) (infraEdges L)).det :
              PowerSeries K).subst (X * (1 + X ^ 2 : PowerSeries K)⁻¹) := by
  have h := congrArg (fun p : Polynomial K ↦ (p : PowerSeries K))
    (bulkModTwo_torus_det_identity K L hL)
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_X] at h
  rw [bulkModTwo_coe_det_matrix, bulkModTwo_det_adj_series, bulkModTwo_card_site] at h
  have hu : ((1 : PowerSeries K) + X ^ 2) ^ (L ^ 3) ≠ 0 :=
    pow_ne_zero _ fun h0 ↦ by simpa using congrArg constantCoeff h0
  apply mul_right_cancel₀ hu
  rw [h, ← pow_mul]
  ring

/-! ### The glue step -/

/-- **Abstract glue step.** Let `R` be a commutative ring of characteristic two, `v` odd, and
`G`, `u`, `Q` formal power series over `R` with constant term `1`. If `D² = (u³) ^ v W`,
`G ^ v ≡ D mod X ^ m` and `W ≡ Q ^ v mod X ^ m`, then `G² ≡ u³ Q mod X ^ m`: indeed
`(G²) ^ v ≡ (u³ Q) ^ v`, and odd powers are injective modulo `X ^ m`. -/
theorem bulkModTwo_X_pow_dvd_glue {R : Type*} [CommRing R] [CharP R 2] {v : ℕ} (hv : Odd v)
    (m : ℕ) (G u D W Q : PowerSeries R) (hG : constantCoeff G = 1)
    (hu : constantCoeff u = 1) (hQ : constantCoeff Q = 1)
    (hid : D ^ 2 = (u ^ 3) ^ v * W)
    (hD : (X : PowerSeries R) ^ m ∣ G ^ v - D)
    (hW : (X : PowerSeries R) ^ m ∣ W - Q ^ v) :
    (X : PowerSeries R) ^ m ∣ G ^ 2 - u ^ 3 * Q := by
  refine bulkModTwo_X_pow_dvd_sub_of_odd_pow hv m _ _ ?_ ?_ ?_
  · rw [map_pow, hG, one_pow]
  · rw [map_mul, map_pow, hu, hQ, one_pow, one_mul]
  · have key : (G ^ 2) ^ v - (u ^ 3 * Q) ^ v =
        (G ^ v - D) * (G ^ v + D) + (u ^ 3) ^ v * (W - Q ^ v) := by
      linear_combination hid
    rw [key]
    exact dvd_add (Dvd.dvd.mul_right hD _) (Dvd.dvd.mul_left hW _)

/-- **The identity modulo `z ^ m` from one odd torus.** Let `E, Φ ∈ ℤ[[t]]` have constant
term `1`, let `L ≥ 3` be odd, and assume that the coefficients of index `< m` of the
even-subgraph enumerator of the torus `(ℤ/L)³` are those of `E(z²) ^ (L³)`, and that the
coefficients of index `< m` of `det (1 - t A_L)` are those of `Φ(t) ^ (L³)`. Then
`Ē(z²)² ≡ (1 + z²)³ Φ̄(z / (1 + z²))` modulo `z ^ m` in `𝔽₂[[z]]`. -/
theorem bulkModTwo_X_pow_dvd_of_torus (E Φ : PowerSeries ℤ)
    (hE1 : constantCoeff E = 1) (hΦ1 : constantCoeff Φ = 1) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (hodd : Odd L) (m : ℕ)
    (hHt : ∀ k < m, (evenDetEnum ℤ (infraEdges L)).coeff k =
      coeff k ((E.subst (X ^ 2 : PowerSeries ℤ)) ^ (L ^ 3)))
    (hDet : ∀ k < m,
      ((1 : Matrix (InfraSite L) (InfraSite L) (Polynomial ℤ)) -
          (Polynomial.X : Polynomial ℤ) • evenDetAdj (Polynomial ℤ) (infraEdges L)).det.coeff k =
        coeff k (Φ ^ (L ^ 3))) :
    (X : PowerSeries (ZMod 2)) ^ m ∣
      ((PowerSeries.map (Int.castRingHom (ZMod 2)) E).subst
          (X ^ 2 : PowerSeries (ZMod 2))) ^ 2 -
        (1 + X ^ 2) ^ 3 * (PowerSeries.map (Int.castRingHom (ZMod 2)) Φ).subst
          (X * (1 + X ^ 2 : PowerSeries (ZMod 2))⁻¹) := by
  have hw0 : constantCoeff (X * (1 + X ^ 2 : PowerSeries (ZMod 2))⁻¹) = 0 :=
    bulkModTwo_constantCoeff_ratio
  have hsw : HasSubst (X * (1 + X ^ 2 : PowerSeries (ZMod 2))⁻¹) :=
    HasSubst.of_constantCoeff_zero' hw0
  have hD : (X : PowerSeries (ZMod 2)) ^ m ∣
      ((PowerSeries.map (Int.castRingHom (ZMod 2)) E).subst
          (X ^ 2 : PowerSeries (ZMod 2))) ^ (L ^ 3) -
        ((evenDetEnum (ZMod 2) (infraEdges L) : Polynomial (ZMod 2)) :
          PowerSeries (ZMod 2)) := by
    rw [bulkModTwo_X_pow_dvd_sub_iff]
    intro k hk
    rw [← bulkModTwo_map_subst_X_sq, ← map_pow, PowerSeries.coeff_map, ← hHt k hk,
      ← evenDetEnum_map (Int.castRingHom (ZMod 2)), Polynomial.coeff_coe, Polynomial.coeff_map]
  have hP : (X : PowerSeries (ZMod 2)) ^ m ∣
      ((((1 : Matrix (InfraSite L) (InfraSite L) (Polynomial (ZMod 2))) -
          (Polynomial.X : Polynomial (ZMod 2)) •
            evenDetAdj (Polynomial (ZMod 2)) (infraEdges L)).det : Polynomial (ZMod 2)) :
              PowerSeries (ZMod 2)) -
        (PowerSeries.map (Int.castRingHom (ZMod 2)) Φ) ^ (L ^ 3) := by
    rw [bulkModTwo_X_pow_dvd_sub_iff]
    intro k hk
    rw [← map_pow, PowerSeries.coeff_map, ← hDet k hk,
      ← bulkModTwo_det_map (Int.castRingHom (ZMod 2)), Polynomial.coeff_coe,
      Polynomial.coeff_map]
  have hPw := bulkModTwo_X_pow_dvd_subst m _ _ _ hw0 hP
  rw [subst_pow hsw] at hPw
  refine bulkModTwo_X_pow_dvd_glue (hodd.pow (n := 3)) m _ _ _ _ _ ?_ ?_ ?_
    (bulkModTwo_torus_series_identity (K := ZMod 2) L hL) hD hPw
  · rw [bulkModTwo_constantCoeff_subst _ _ (by simp), bulkModTwo_constantCoeff_map, hE1,
      map_one]
  · simp
  · rw [bulkModTwo_constantCoeff_subst _ _ hw0, bulkModTwo_constantCoeff_map, hΦ1, map_one]

/-! ### The bulk identity modulo two and its corollaries -/

/-- **The bulk identity modulo two, from the two torus inputs.** Let `E, Φ ∈ ℤ[[t]]` have
constant term `1` and let `N : ℕ → ℕ` be a threshold function. Assume that for every `L ≥ 3`
and every `k` with `N k ≤ L`

* the coefficient of `z ^ k` in the even-subgraph enumerator of the torus `(ℤ/L)³` is the
  coefficient of `z ^ k` in `E(z²) ^ (L³)`;
* the coefficient of `t ^ k` in `det (1 - t A_L)`, `A_L` the adjacency matrix of the torus, is
  the coefficient of `t ^ k` in `Φ(t) ^ (L³)`.

Then the reductions modulo two satisfy `Ē(z²)² = (1 + z²)³ Φ̄(z / (1 + z²))` in `𝔽₂[[z]]`. -/
theorem bulkModTwo_of_torus (E Φ : PowerSeries ℤ) (N : ℕ → ℕ)
    (hE1 : PowerSeries.constantCoeff E = 1) (hΦ1 : PowerSeries.constantCoeff Φ = 1)
    (hHt : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ k : ℕ, N k ≤ L →
      (evenDetEnum ℤ (infraEdges L)).coeff k =
        PowerSeries.coeff k ((E.subst (PowerSeries.X ^ 2 : PowerSeries ℤ)) ^ (L ^ 3)))
    (hDet : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ k : ℕ, N k ≤ L →
      ((1 : Matrix (InfraSite L) (InfraSite L) (Polynomial ℤ)) -
          (Polynomial.X : Polynomial ℤ) • evenDetAdj (Polynomial ℤ) (infraEdges L)).det.coeff k =
        PowerSeries.coeff k (Φ ^ (L ^ 3))) :
    ((PowerSeries.map (Int.castRingHom (ZMod 2)) E).subst
        (PowerSeries.X ^ 2 : PowerSeries (ZMod 2))) ^ 2 =
      (1 + PowerSeries.X ^ 2) ^ 3 *
        (PowerSeries.map (Int.castRingHom (ZMod 2)) Φ).subst
          (PowerSeries.X * (1 + PowerSeries.X ^ 2 : PowerSeries (ZMod 2))⁻¹) := by
  refine bulkModTwo_eq_of_forall_X_pow_dvd _ _ fun m ↦ ?_
  have hN : ∀ k < m, N k ≤ 2 * (Finset.range m).sup N + 3 := fun k hk ↦
    (Finset.le_sup (f := N) (Finset.mem_range.mpr hk)).trans (by omega)
  have : NeZero (2 * (Finset.range m).sup N + 3) := ⟨by omega⟩
  exact bulkModTwo_X_pow_dvd_of_torus E Φ hE1 hΦ1 (2 * (Finset.range m).sup N + 3) (by omega)
    ⟨(Finset.range m).sup N + 1, by ring⟩ m
    (fun k hk ↦ hHt _ (by omega) k (hN k hk)) (fun k hk ↦ hDet _ (by omega) k (hN k hk))

/-- **Frobenius form of the bulk identity modulo two.** Under the hypotheses of
`bulkModTwo_of_torus`, `Ē(z⁴) = (1 + z²)³ Φ̄(z / (1 + z²))` in `𝔽₂[[z]]`: over the field with
two elements `f(z)² = f(z²)`, so that `Ē(z²)² = Ē(z⁴)`. -/
theorem bulkModTwo_frobenius_of_torus (E Φ : PowerSeries ℤ) (N : ℕ → ℕ)
    (hE1 : PowerSeries.constantCoeff E = 1) (hΦ1 : PowerSeries.constantCoeff Φ = 1)
    (hHt : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ k : ℕ, N k ≤ L →
      (evenDetEnum ℤ (infraEdges L)).coeff k =
        PowerSeries.coeff k ((E.subst (PowerSeries.X ^ 2 : PowerSeries ℤ)) ^ (L ^ 3)))
    (hDet : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ k : ℕ, N k ≤ L →
      ((1 : Matrix (InfraSite L) (InfraSite L) (Polynomial ℤ)) -
          (Polynomial.X : Polynomial ℤ) • evenDetAdj (Polynomial ℤ) (infraEdges L)).det.coeff k =
        PowerSeries.coeff k (Φ ^ (L ^ 3))) :
    (PowerSeries.map (Int.castRingHom (ZMod 2)) E).subst
        (PowerSeries.X ^ 4 : PowerSeries (ZMod 2)) =
      (1 + PowerSeries.X ^ 2) ^ 3 *
        (PowerSeries.map (Int.castRingHom (ZMod 2)) Φ).subst
          (PowerSeries.X * (1 + PowerSeries.X ^ 2 : PowerSeries (ZMod 2))⁻¹) := by
  rw [bulkModTwo_subst_X_pow_four]
  exact bulkModTwo_of_torus E Φ N hE1 hΦ1 hHt hDet

/-- **Square-root form of the bulk identity modulo two.** Under the hypotheses of
`bulkModTwo_of_torus`, assume moreover that `Φ(t) = Φ₁(t²)` for an integral series `Φ₁`: the
coefficient of `t ^ (2 n)` in `Φ` is the coefficient of `t ^ n` in `Φ₁`, and the coefficients
of odd index of `Φ` vanish. Then `Ē(z²) = (1 + z)³ Φ̄₁(z / (1 + z²))` in `𝔽₂[[z]]`. -/
theorem bulkModTwo_sqrt_of_torus (E Φ Φ₁ : PowerSeries ℤ) (N : ℕ → ℕ)
    (hE1 : PowerSeries.constantCoeff E = 1) (hΦ1 : PowerSeries.constantCoeff Φ = 1)
    (hHt : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ k : ℕ, N k ≤ L →
      (evenDetEnum ℤ (infraEdges L)).coeff k =
        PowerSeries.coeff k ((E.subst (PowerSeries.X ^ 2 : PowerSeries ℤ)) ^ (L ^ 3)))
    (hDet : ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ k : ℕ, N k ≤ L →
      ((1 : Matrix (InfraSite L) (InfraSite L) (Polynomial ℤ)) -
          (Polynomial.X : Polynomial ℤ) • evenDetAdj (Polynomial ℤ) (infraEdges L)).det.coeff k =
        PowerSeries.coeff k (Φ ^ (L ^ 3)))
    (hΦeven : ∀ n : ℕ, PowerSeries.coeff (2 * n) Φ = PowerSeries.coeff n Φ₁)
    (hΦodd : ∀ n : ℕ, PowerSeries.coeff (2 * n + 1) Φ = 0) :
    (PowerSeries.map (Int.castRingHom (ZMod 2)) E).subst
        (PowerSeries.X ^ 2 : PowerSeries (ZMod 2)) =
      (1 + PowerSeries.X) ^ 3 *
        (PowerSeries.map (Int.castRingHom (ZMod 2)) Φ₁).subst
          (PowerSeries.X * (1 + PowerSeries.X ^ 2 : PowerSeries (ZMod 2))⁻¹) := by
  have hsw : HasSubst (X * (1 + X ^ 2 : PowerSeries (ZMod 2))⁻¹) :=
    HasSubst.of_constantCoeff_zero' bulkModTwo_constantCoeff_ratio
  have hΦ : PowerSeries.map (Int.castRingHom (ZMod 2)) Φ =
      (PowerSeries.map (Int.castRingHom (ZMod 2)) Φ₁) ^ 2 := by
    refine bulkModTwo_eq_sq_of_coeff _ _ (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [PowerSeries.coeff_map, PowerSeries.coeff_map, hΦeven]
    · rw [PowerSeries.coeff_map, hΦodd, map_zero]
  apply bulkModTwo_sq_injective
  rw [bulkModTwo_of_torus E Φ N hE1 hΦ1 hHt hDet, hΦ, subst_pow hsw, mul_pow, ← pow_mul,
    mul_comm 3 2, pow_mul, bulkModTwo_one_add_X_sq]

end Ising3D
