import Ising.PaperII.MagneticField.Transforms.Yv
import Ising.PaperII.Moments.Heights.Graph
import Ising.PaperII.Moments.Tori.FoldProduct
import Ising.PaperII.MagneticField.Transforms.PhiNorm

/-!
# Stage ExAI (second part): the two finite spin expansions of the torus and the finite bridge

`cubic_ising_onsager.tex`, tex l.807-812: "Comparing the two finite spin expansions gives
`G_L(y, ξ) := Q_L^mag(y, ζ)/(1 + ζ)^N = P_L(v, 1 - 4ξ)/(1 + v)^{3N}`, `y = ((1 - v)/(1 + v))²`"
(`field:finite-bridge`), `N = L³`, `ξ = ζ/(1 + ζ)²`.

The comparison is purely algebraic. With `w = e^{-2K}` (so that `y = w²` and
`v = (1 - w)/(1 + w)`) and `z = ζ`:

* `exAI_ss_spin_sum`: in every commutative ring, for `L ≥ 3`,
  `2^{3N} Q_L^mag(w², z) = Σ_{A ⊆ E(T_L)} (1-w)^{|A|} (1+w)^{3N-|A|} (1-z)^{|∂A|} (1+z)^{N-|∂A|}`
  (the low-temperature expansion on the left, the high-temperature expansion on the right);
* `exAI_ss_W`: the same identity in the folded variable, for the polynomial `W_L` with
  `Q_L^mag = (1 + ζ)^N W_L(y, ξ)` (`exAH_W_spec`):
  `2^{3N} W_L(w², ξ) = Σ_A (1-w)^{|A|} (1+w)^{3N-|A|} (1 - 4ξ)^{|∂A|/2}` in `R[ξ]`;
* `exAI_ss_bridge`: `field:finite-bridge` as an identity of polynomials in `ξ` with coefficients
  in the power series in `v`: `W_L(y(v), ξ) (1 + v)^{3N} = P_L(v, 1 - 4ξ)`;
* `exAI_ss_bridge_real`: `field:finite-bridge` for real numbers `v ≠ -1` and `ξ`.

Auxiliary statements. `exAI_ss_gr` is the generic spin-sum identity `exAE_gr_spin_sum` for the
multigraph of the `3N` oriented bonds `(x, i)` of the torus, rewritten with the edges
`{x, x + e_i}` (`exAI_ss_deg`, `exAI_ss_odd`: degrees and odd sites agree for `L ≥ 3`);
`exAI_ss_Q_map` writes `Q_L^mag(w², ζ)` as a sum over the sets of sites. In the reciprocal basis
`ζ^j (1 + ζ)^{N - 2j}` of stage ExAH, `(1 - ζ)^{2h} (1 + ζ)^{N - 2h}` is the image of
`(1 - 4ξ)^h` (`exAI_ss_recSum_pow`), and the uniqueness of the expansion
(`exAH_recSum_injective`) gives `exAI_ss_W`. The bridge is first proved over `ℤ`
(`exAI_ss_bridge_int`, where the factor `2^{3N}` can be cancelled) and then transported to
every commutative ring.
-/

open Polynomial
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The spin-sum identity of the torus -/

/-- For `L ≥ 3` the degree of the site `x` in a set `A` of oriented bonds `(y, i)` of the torus
(a multigraph with the ends `y` and `y + e_i`) is the number of the edges `{y, y + e_i}`,
`(y, i) ∈ A`, that contain `x`. -/
theorem exAI_ss_deg (L : ℕ) [NeZero L] (hL : 3 ≤ L) (A : Finset (InfraSite L × Fin 3))
    (x : InfraSite L) :
    exAE_gr_deg A (fun b ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2) x =
      ((A.image fun p : InfraSite L × Fin 3 ↦ s(p.1, p.1 + infraUnit L p.2)).filter
        fun e ↦ x ∈ e).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ (infra_bond_injective L hL),
    exAE_gr_deg, ← Finset.card_union_of_disjoint]
  · congr 1
    ext b
    simp only [Finset.mem_union, Finset.mem_filter, Sym2.mem_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, Or.inl h2.symm⟩
      · exact ⟨h1, Or.inr h2.symm⟩
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h1, h2.symm⟩
      · exact Or.inr ⟨h1, h2.symm⟩
  · rw [Finset.disjoint_filter]
    intro b _ h1 h2
    rw [← h1] at h2
    exact infraUnit_ne_zero (by omega) b.2 (left_eq_add.mp h2.symm)

/-- For `L ≥ 3` the number of sites of odd degree in a set `A` of oriented bonds of the torus is
the cardinality of the odd boundary of the corresponding set of edges. -/
theorem exAI_ss_odd (L : ℕ) [NeZero L] (hL : 3 ≤ L) (A : Finset (InfraSite L × Fin 3)) :
    exAE_gr_odd Finset.univ A (fun b ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2) =
      (exAI_odd L (A.image fun p : InfraSite L × Fin 3 ↦
        s(p.1, p.1 + infraUnit L p.2))).card := by
  rw [exAE_gr_odd, exAI_odd]
  congr 1
  exact Finset.filter_congr fun x _ ↦ by rw [exAI_ss_deg L hL A x]

/-- **The spin-sum identity of the torus.** Let `L ≥ 3`, `N = L³`. In every commutative ring,
`2^{3N} Σ_S z^{|S|} w^{2(3|S| - e(S))} =
  Σ_{A ⊆ E(T_L)} (1-w)^{|A|} (1+w)^{3N-|A|} (1-z)^{|∂A|} (1+z)^{N-|∂A|}`: the identity
`exAE_gr_spin_sum` for the multigraph of the `3N` oriented bonds, the number of cut bonds of `S`
being `6|S| - 2e(S)` and the oriented bonds being in bijection with the edges. -/
theorem exAI_ss_gr {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (hL : 3 ≤ L) (w z : R) :
    (2 : R) ^ (3 * L ^ 3) * ∑ S : Finset (InfraSite L),
        z ^ S.card * w ^ (2 * (3 * S.card - (exAH_torusBonds L S).card)) =
      ∑ A ∈ (infraEdges L).powerset, (1 - w) ^ A.card * (1 + w) ^ (3 * L ^ 3 - A.card) *
        ((1 - z) ^ (exAI_odd L A).card * (1 + z) ^ (L ^ 3 - (exAI_odd L A).card)) := by
  have hE : (Finset.univ : Finset (InfraSite L × Fin 3)).card = 3 * L ^ 3 := by
    rw [Finset.card_univ, Fintype.card_prod, exAH_pt_card_site, Fintype.card_fin, mul_comm]
  have hV : (Finset.univ : Finset (InfraSite L)).card = L ^ 3 := by
    rw [Finset.card_univ, exAH_pt_card_site]
  have hinj := infra_bond_injective L hL
  have h := exAE_gr_spin_sum (Finset.univ : Finset (InfraSite L))
    (Finset.univ : Finset (InfraSite L × Fin 3)) (fun b ↦ b.1)
    (fun b ↦ b.1 + infraUnit L b.2) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _) w z
  have hcut : ∀ S : Finset (InfraSite L),
      exAE_gr_cut (Finset.univ : Finset (InfraSite L × Fin 3)) (fun b ↦ b.1)
        (fun b ↦ b.1 + infraUnit L b.2) S =
      2 * (3 * S.card - (exAH_torusBonds L S).card) := by
    intro S
    have h1 : exAE_gr_cut (Finset.univ : Finset (InfraSite L × Fin 3)) (fun b ↦ b.1)
        (fun b ↦ b.1 + infraUnit L b.2) S + 2 * (exAH_torusBonds L S).card = 6 * S.card :=
      exAH_cut_card L S
    have h2 := exAH_torusBonds_card_le L S
    omega
  rw [hE, hV, Finset.powerset_univ, Finset.powerset_univ, Finset.sum_congr rfl fun S _ ↦ by
    rw [hcut S]] at h
  rw [infraEdges, Finset.powerset_image,
    Finset.sum_image (fun A _ B _ hAB ↦ Finset.image_injective hinj hAB), Finset.powerset_univ, h]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.card_image_of_injective _ hinj, exAI_ss_odd L hL A]

/-- The polynomial `Q_L^mag(w², ζ)` in `ζ` over a commutative ring:
`Σ_S ζ^{|S|} w^{2(3|S| - e(S))}`. -/
theorem exAI_ss_Q_map {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (w : R) :
    (exAH_Q L).map (eval₂RingHom (Int.castRingHom R) (w ^ 2)) =
      ∑ S : Finset (InfraSite L),
        X ^ S.card * C w ^ (2 * (3 * S.card - (exAH_torusBonds L S).card)) := by
  rw [exAH_Q, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_monomial, coe_eval₂RingHom, eval₂_X_pow, ← pow_mul, ← C_mul_X_pow_eq_monomial,
    C_pow, mul_comm]

/-- **The two finite spin expansions of the torus.** Let `L ≥ 3`, `N = L³`. In every commutative
ring, for all `w`, `z`:
`2^{3N} Q_L^mag(w², z) = Σ_{A ⊆ E(T_L)} (1-w)^{|A|} (1+w)^{3N-|A|} (1-z)^{|∂A|} (1+z)^{N-|∂A|}`,
where `Q_L^mag(y, z) = Σ_S z^{|S|} y^{3|S| - e(S)}` (`exAH_Q L`), the sum on the right runs over
the sets of edges of the torus and `∂A` is the odd boundary (`exAI_odd L A`). -/
theorem exAI_ss_spin_sum {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (hL : 3 ≤ L) (w z : R) :
    (2 : R) ^ (3 * L ^ 3) *
        ((exAH_Q L).map (eval₂RingHom (Int.castRingHom R) (w ^ 2))).eval z =
      ∑ A ∈ (infraEdges L).powerset, (1 - w) ^ A.card * (1 + w) ^ (3 * L ^ 3 - A.card) *
        ((1 - z) ^ (exAI_odd L A).card * (1 + z) ^ (L ^ 3 - (exAI_odd L A).card)) := by
  rw [exAI_ss_Q_map, eval_finsetSum, ← exAI_ss_gr L hL w z]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [eval_mul, eval_pow, eval_X, eval_pow, eval_C]

/-! ### The folded variable -/

/-- The reciprocal sum is additive over finite sums. -/
theorem exAI_ss_recSum_sum {R : Type*} [CommRing R] {ι : Type*} (N : ℕ) (s : Finset ι)
    (f : ι → R[X]) : exAH_recSum N (∑ i ∈ s, f i) = ∑ i ∈ s, exAH_recSum N (f i) := by
  simp only [exAH_recSum, finsetSum_coeff, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- The polynomial `1 - 4ξ` has degree at most one. -/
theorem exAI_ss_natDegree_le {R : Type*} [CommRing R] :
    (1 - C 4 * X : R[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

/-- The power `(1 - 4ξ)^h` in the reciprocal basis of degree `N ≥ 2h`: at `ξ = ζ/(1 + ζ)²`,
`(1 + ζ)^N (1 - 4ξ)^h = (1 - ζ)^{2h} (1 + ζ)^{N - 2h}`. -/
theorem exAI_ss_recSum_pow {R : Type*} [CommRing R] (h : ℕ) : ∀ N : ℕ, 2 * h ≤ N →
    exAH_recSum N ((1 - C 4 * X : R[X]) ^ h) = (1 - X) ^ (2 * h) * (1 + X) ^ (N - 2 * h) := by
  induction h with
  | zero =>
    intro N _
    simp [exAH_recSum, coeff_one]
  | succ h ih =>
    intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
    have hdeg : ((1 - C 4 * X : R[X]) ^ h).natDegree ≤ M / 2 :=
      (natDegree_pow_le_of_le h exAI_ss_natDegree_le).trans (by omega)
    have h3 : (1 - C 4 * X : R[X]) ^ (h + 1) =
        (1 - C 4 * X) ^ h - C 4 * (X * (1 - C 4 * X) ^ h) := by ring
    have h4 : M + 2 - 2 * (h + 1) = M - 2 * h := by omega
    rw [h3, exAH_fd_recSum_sub, exAH_fd_recSum_C_mul, exAH_fd_recSum_X_mul,
      exAH_fd_recSum_add_two _ _ hdeg, ih M (by omega), h4, C_ofNat]
    ring

/-- **The finite bridge in polynomial form.** Let `L ≥ 3`, `N = L³`, and let `W_L(y, ξ)` be the
polynomial with `Q_L^mag(y, ζ) = (1 + ζ)^N W_L(y, ζ/(1 + ζ)²)` (`exAH_W L`). In `R[ξ]`, for every
`w` in a commutative ring `R`:
`2^{3N} W_L(w², ξ) = Σ_{A ⊆ E(T_L)} (1-w)^{|A|} (1+w)^{3N-|A|} (1 - 4ξ)^{|∂A|/2}`. With
`v = (1 - w)/(1 + w)` the right side is `2^{3N} P_L(v, 1 - 4ξ)/(1 + v)^{3N}`. -/
theorem exAI_ss_W {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (hL : 3 ≤ L) (w : R) :
    C ((2 : R) ^ (3 * L ^ 3)) * (exAH_W L).map (eval₂RingHom (Int.castRingHom R) (w ^ 2)) =
      ∑ A ∈ (infraEdges L).powerset,
        C ((1 - w) ^ A.card * (1 + w) ^ (3 * L ^ 3 - A.card)) *
          (1 - C 4 * X) ^ ((exAI_odd L A).card / 2) := by
  have hQ : (exAH_Q L).map (eval₂RingHom (Int.castRingHom R) (w ^ 2)) =
      exAH_recSum (L ^ 3) ((exAH_W L).map (eval₂RingHom (Int.castRingHom R) (w ^ 2))) := by
    rw [congrArg (Polynomial.map (eval₂RingHom (Int.castRingHom R) (w ^ 2))) (exAH_W_spec L).2.2,
      exAH_recSum, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
      map_X, map_C, coeff_map]
  have hodd : ∀ A ∈ (infraEdges L).powerset,
      2 * ((exAI_odd L A).card / 2) = (exAI_odd L A).card ∧ (exAI_odd L A).card ≤ L ^ 3 := by
    intro A hA
    obtain ⟨k, hk⟩ := exAI_nm_even_card_odd (by omega : 2 ≤ L) (Finset.mem_powerset.1 hA)
    have h1 := Finset.card_le_univ (exAI_odd L A)
    rw [exAH_pt_card_site] at h1
    omega
  refine exAH_recSum_injective (L ^ 3) _ _ ?_ ?_ ?_
  · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (exAH_W_spec L).1)
  · refine natDegree_sum_le_of_forall_le _ _ fun A hA ↦ ?_
    refine (natDegree_C_mul_le _ _).trans
      ((natDegree_pow_le_of_le _ exAI_ss_natDegree_le).trans ?_)
    have h1 := hodd A hA
    omega
  · have h := exAI_ss_gr L hL (C w) (X : R[X])
    rw [exAH_fd_recSum_C_mul, ← hQ, exAI_ss_recSum_sum, exAI_ss_Q_map, C_pow, C_ofNat, h]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have h1 := hodd A hA
    rw [exAH_fd_recSum_C_mul, exAI_ss_recSum_pow _ _ (by omega), h1.1, C_mul, C_pow, C_pow,
      C_sub, C_add, C_1]

/-! ### The finite bridge -/

/-- Clearing denominators in one term of the high-temperature expansion: if `p c = 2x` and
`q c = 2` (for instance `p = 1 - w`, `q = 1 + w`, `c = 1 + v`, `x = v` with
`w = (1 - v)/(1 + v)`), then `p^a q^{M-a} c^M = 2^M x^a` for `a ≤ M`. -/
theorem exAI_ss_pow_mul {R : Type*} [CommRing R] (p q c x : R) (hp : p * c = 2 * x)
    (hq : q * c = 2) {a M : ℕ} (ha : a ≤ M) :
    p ^ a * q ^ (M - a) * c ^ M = 2 ^ M * x ^ a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_sub_cancel_left, pow_add, pow_add]
  calc p ^ a * q ^ m * (c ^ a * c ^ m) = (p * c) ^ a * (q * c) ^ m := by ring
    _ = 2 ^ a * 2 ^ m * x ^ a := by rw [hp, hq]; ring

/-- A set of edges of the torus `T_L`, `L ≥ 3`, has at most `3 L³` elements. -/
theorem exAI_ss_card_le (L : ℕ) [NeZero L] (hL : 3 ≤ L) {A : Finset (Sym2 (InfraSite L))}
    (hA : A ∈ (infraEdges L).powerset) : A.card ≤ 3 * L ^ 3 := by
  rw [← bulkModTwo_card_edges L hL]
  exact Finset.card_le_card (Finset.mem_powerset.1 hA)

/-- The polynomial `P_L(v, 1 - 4ξ)` as a polynomial in `ξ` with coefficients in the power series
in `v`: `Σ_{A ⊆ E(T_L)} v^{|A|} (1 - 4ξ)^{|∂A|/2}`. -/
theorem exAI_ss_aeval_P (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    MvPolynomial.aeval ![C (PowerSeries.X : R⟦X⟧), 1 - C 4 * X] (exAI_P L) =
      ∑ A ∈ (infraEdges L).powerset,
        C ((PowerSeries.X : R⟦X⟧) ^ A.card) * (1 - C 4 * X) ^ ((exAI_odd L A).card / 2) := by
  rw [exAI_P, map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X, C_pow]
  rfl

/-- Equation `field:finite-bridge` over the integers: in `ℤ⟦v⟧[ξ]`,
`W_L(y(v), ξ) (1 + v)^{3N} = Σ_{A ⊆ E(T_L)} v^{|A|} (1 - 4ξ)^{|∂A|/2}`, `N = L³`, `L ≥ 3`. -/
theorem exAI_ss_bridge_int (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (exAH_W L).map (exAI_yv ℤ) * C ((1 + PowerSeries.X : ℤ⟦X⟧) ^ (3 * L ^ 3)) =
      ∑ A ∈ (infraEdges L).powerset,
        C ((PowerSeries.X : ℤ⟦X⟧) ^ A.card) * (1 - C 4 * X) ^ ((exAI_odd L A).card / 2) := by
  have hinv : (1 + PowerSeries.X : ℤ⟦X⟧) * PowerSeries.invOfUnit (1 + PowerSeries.X) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp)
  have h2 : (2 : ℤ⟦X⟧) ≠ 0 := fun h ↦ by
    have h3 := congrArg (PowerSeries.constantCoeff (R := ℤ)) h
    rw [map_ofNat, map_zero] at h3
    exact two_ne_zero h3
  have hC : C ((2 : ℤ⟦X⟧) ^ (3 * L ^ 3)) ≠ 0 := C_ne_zero.2 (pow_ne_zero _ h2)
  have h := exAI_ss_W L hL
    ((1 - PowerSeries.X) * PowerSeries.invOfUnit (1 + PowerSeries.X : ℤ⟦X⟧) 1)
  refine mul_left_cancel₀ hC ?_
  rw [← mul_assoc, exAI_yv, exAI_yser_eq_sq, h, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [mul_right_comm, ← C_mul, ← mul_assoc, ← C_mul,
    exAI_ss_pow_mul _ _ (1 + PowerSeries.X : ℤ⟦X⟧) PowerSeries.X
      (by linear_combination (-(1 - PowerSeries.X : ℤ⟦X⟧)) * hinv)
      (by linear_combination (1 - PowerSeries.X : ℤ⟦X⟧) * hinv) (exAI_ss_card_le L hL hA)]

/-- **Equation `field:finite-bridge` (tex l.809-812) as series in `v`.** Let `L ≥ 3`, `N = L³`.
As polynomials in `ξ` with coefficients in the power series in `v` over any commutative ring:
`W_L(y(v), ξ) · (1 + v)^{3N} = P_L(v, 1 - 4ξ)`, where `y(v) = ((1 - v)/(1 + v))²`
(`exAI_yv R` is the substitution `y ↦ y(v)`). -/
theorem exAI_ss_bridge (R : Type*) [CommRing R] (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (exAH_W L).map (exAI_yv R) * C ((1 + PowerSeries.X : R⟦X⟧) ^ (3 * L ^ 3)) =
      MvPolynomial.aeval ![C (PowerSeries.X : R⟦X⟧), 1 - C 4 * X] (exAI_P L) := by
  have hcomp : (PowerSeries.map (Int.castRingHom R)).comp (exAI_yv ℤ) = exAI_yv R :=
    RingHom.ext fun p ↦ exAI_yv_map R p
  have h := congrArg (Polynomial.map (PowerSeries.map (Int.castRingHom R)))
    (exAI_ss_bridge_int L hL)
  have h4 : PowerSeries.map (Int.castRingHom R) (4 : ℤ⟦X⟧) = 4 := map_ofNat _ 4
  have hX : ∀ n : ℕ, PowerSeries.map (Int.castRingHom R) (PowerSeries.X ^ n) =
      PowerSeries.X ^ n := fun n ↦ by rw [map_pow, PowerSeries.map_X]
  have h1 : PowerSeries.map (Int.castRingHom R) ((1 + PowerSeries.X) ^ (3 * L ^ 3)) =
      (1 + PowerSeries.X) ^ (3 * L ^ 3) := by rw [map_pow, map_add, map_one, PowerSeries.map_X]
  rw [Polynomial.map_mul, Polynomial.map_map, hcomp, Polynomial.map_C, h1,
    Polynomial.map_sum] at h
  rw [exAI_ss_aeval_P, h]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, hX, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, h4, Polynomial.map_X]

/-- **Equation `field:finite-bridge` (tex l.809-812) for real numbers.** Let `L ≥ 3`, `N = L³`.
For all real `v ≠ -1` and `ξ`, with `y = ((1 - v)/(1 + v))²`:
`W_L(y, ξ) = P_L(v, 1 - 4ξ)/(1 + v)^{3N}`. -/
theorem exAI_ss_bridge_real (L : ℕ) [NeZero L] (hL : 3 ≤ L) (v ξ : ℝ) (hv : 1 + v ≠ 0) :
    ((exAH_W L).map (eval₂RingHom (Int.castRingHom ℝ) (((1 - v) / (1 + v)) ^ 2))).eval ξ =
      MvPolynomial.aeval ![v, 1 - 4 * ξ] (exAI_P L) / (1 + v) ^ (3 * L ^ 3) := by
  have h := congrArg (eval ξ) (exAI_ss_W L hL ((1 - v) / (1 + v)))
  rw [eval_mul, eval_C, eval_finsetSum] at h
  have h2 : (2 : ℝ) ^ (3 * L ^ 3) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hp : (1 - (1 - v) / (1 + v)) * (1 + v) = 2 * v := by
    field_simp
    ring
  have hq : (1 + (1 - v) / (1 + v)) * (1 + v) = 2 := by
    field_simp
    ring
  rw [eq_div_iff (pow_ne_zero _ hv)]
  refine mul_left_cancel₀ h2 ?_
  rw [← mul_assoc, h, exAI_P, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have h3 := exAI_ss_pow_mul _ _ _ _ hp hq (exAI_ss_card_le L hL hA)
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, map_mul, map_pow,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (1 - 4 * ξ) ^ ((exAI_odd L A).card / 2) * h3

end

end Ising3D
