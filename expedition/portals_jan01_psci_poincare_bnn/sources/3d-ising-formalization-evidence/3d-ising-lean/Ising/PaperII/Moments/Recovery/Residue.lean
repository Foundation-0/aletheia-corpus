import Ising.PaperII.Moments.Recovery.Definitions
import Ising.PaperII.Moments.Heights.Height

/-!
# Stage ExAF: the residue scheme modulo `2^{9n}` (arithmetic part)

Source: Theorem ons:height, last sentence (tex 570-573, entry J36 (e)), and the end of its
proof (tex 3934, J104) in
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`: "to construct the
residues without prior knowledge of the integer polynomial, compute (ons:local-moment) and
(ons:moment-poly) in `(ℤ/2^{9n}ℤ)[y]/(y^{2n+1})`, truncating the `t` series at degree `n` in the
former. The half central binomial coefficient is formed as an integer before reduction. Multiply
by the truncated `(1-y)^{-n}`, which exists over this residue ring because the constant term of
`1-y` is one. This gives every `b_{n,k}` directly."

Definitions (over an arbitrary commutative ring `R`, used for `R = ℤ` and `R = ℤ/2^{9n}`):

* `exAF_rootExp S = 3|S| - e(S)`, with `e(S)` the number of lattice bonds with both ends in `S`
  (the full lattice degree is retained);
* `exAF_rootQ R V`, `exAF_rootQo R V o`: the root polynomials
  `Q_V = Σ_{S ⊆ V} t^{|S|} y^{3|S|-e(S)}` and `Q_{V,o}` (the same sum over `S ∋ o`) of
  (ons:root-polynomial), tex 542-545, as power series in `t` over `R[y]`;
* `exAF_rootRatio R V o = Q_{V,o}/Q_V`, by series inversion of `Q_V` (constant term one);
* `exAF_RootedFormula`: the statement of (ons:local-moment), tex 547-549, for the polynomials
  `q_m = exAE_q m`: `q_m = -[t^m] Q_{V,0}/Q_V` for every finite `V` containing the lattice ball of
  radius `m - 1` about the origin. In this file it only occurs as a hypothesis; it is the rooted
  formula `exAH_rooted` of stage ExAH and is discharged in `ExAFScheme.lean`
  (`exAF_rooted_formula`), where the root polynomials are identified with those of stage ExAH;
* the scheme: `exAF_schemeQ n V m` (`-[t^m] Q_{V,0}/Q_V` over `ℤ/2^{9n}`), `exAF_schemeC n V`
  ((ons:moment-poly) over `ℤ/2^{9n}`, the half central binomial coefficient formed as an
  integer), `exAF_invTrunc n` (the truncated `(1-y)^{-n} = Σ_{j ≤ 2n} binom(n+j-1, j) y^j`) and
  `exAF_schemeB n V k = [y^k] (C_n · (1-y)^{-n})`.

Results: the root polynomials commute with base change (`exAF_rootRatio_map`); only the
coefficients of `t^0, …, t^n` of `Q_V` and `Q_{V,o}` enter `[t^m]` of the quotient for `m ≤ n`
(`exAF_rootRatio_coeff_trunc`); `exAF_invTrunc n` is the inverse of `(1-y)^n` modulo `y^{2n+1}`
(`exAF_invTrunc_spec`); and, under the rooted formula, the scheme computes the reductions of
`q_m`, `C_n` and the residues `b_{n,k}`, `k ≤ 2n` (`exAF_schemeQ_eq`, `exAF_schemeC_eq`,
`exAF_schemeB_eq`).

Nothing is evaluated at numerals.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The exponent `3|S| - e(S)` of (ons:root-polynomial): `e(S)` is the number of lattice bonds
with both ends in `S`, so that `2 (3|S| - e(S))` is the number of bonds of `ℤ³` with exactly one
end in `S` ("the exponent retains the full lattice degree"). -/
def exAF_rootExp (S : Finset Site) : ℕ := 3 * S.card - (bonds S).card

/-- The root polynomial `Q_V(y, t) = Σ_{S ⊆ V} t^{|S|} y^{3|S| - e(S)}` of (ons:root-polynomial),
as a power series in `t` over `R[y]`. -/
def exAF_rootQ (R : Type*) [CommRing R] (V : Finset Site) : PowerSeries (Polynomial R) :=
  ∑ S ∈ V.powerset, PowerSeries.C (Polynomial.X ^ exAF_rootExp S) * PowerSeries.X ^ S.card

/-- The rooted polynomial `Q_{V,o}(y, t) = Σ_{S ⊆ V, o ∈ S} t^{|S|} y^{3|S| - e(S)}` of
(ons:root-polynomial), as a power series in `t` over `R[y]`. -/
def exAF_rootQo (R : Type*) [CommRing R] (V : Finset Site) (o : Site) :
    PowerSeries (Polynomial R) :=
  ∑ S ∈ V.powerset.filter (fun S ↦ o ∈ S),
    PowerSeries.C (Polynomial.X ^ exAF_rootExp S) * PowerSeries.X ^ S.card

/-- The rooted quotient `Q_{V,o}/Q_V ∈ R[y]⟦t⟧` of (ons:local-moment), "computed by series
inversion of a polynomial with constant term one". -/
def exAF_rootRatio (R : Type*) [CommRing R] (V : Finset Site) (o : Site) :
    PowerSeries (Polynomial R) :=
  exAF_rootQo R V o * PowerSeries.invOfUnit (exAF_rootQ R V) 1

/-- **The rooted formula (ons:local-moment), tex 547-549, as a proposition:** for every `m ≥ 1`
and every finite `V ⊂ ℤ³` containing the lattice ball of radius `m - 1` about the origin (the
sites `x` with `|x_1| + |x_2| + |x_3| < m`), `q_m = -[t^m] Q_{V,0}/Q_V` in `ℤ[y]`. In this file
it is a hypothesis; it is proved as `exAF_rooted_formula` in `ExAFScheme.lean`, from the rooted
formula of stage ExAH. -/
def exAF_RootedFormula : Prop :=
  ∀ (m : ℕ) (V : Finset Site), 1 ≤ m → (∀ x : Site, ∑ i, (x i).natAbs < m → x ∈ V) →
    exAE_q m = -PowerSeries.coeff m (exAF_rootRatio ℤ V 0)

/-- The residue scheme, first step: `-[t^m] Q_{V,0}/Q_V` computed over `ℤ/2^{9n}`. -/
def exAF_schemeQ (n : ℕ) (V : Finset Site) (m : ℕ) : Polynomial (ZMod (2 ^ (9 * n))) :=
  -PowerSeries.coeff m (exAF_rootRatio (ZMod (2 ^ (9 * n))) V 0)

/-- The residue scheme, second step: (ons:moment-poly) over `ℤ/2^{9n}`,
`½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) (-[t^m] Q_{V,0}/Q_V)`; "the half central binomial
coefficient is formed as an integer before reduction". -/
def exAF_schemeC (n : ℕ) (V : Finset Site) : Polynomial (ZMod (2 ^ (9 * n))) :=
  Polynomial.C (((n.centralBinom / 2 : ℕ) : ℤ) : ZMod (2 ^ (9 * n))) +
    ∑ m ∈ Finset.Icc 1 n,
      Polynomial.C ((Nat.choose (2 * n) (n + m) : ℕ) : ZMod (2 ^ (9 * n))) * exAF_schemeQ n V m

/-- The truncated `(1-y)^{-n} = Σ_{j=0}^{2n} binom(n+j-1, j) y^j` over `ℤ/2^{9n}`. -/
def exAF_invTrunc (n : ℕ) : Polynomial (ZMod (2 ^ (9 * n))) :=
  ∑ j ∈ Finset.range (2 * n + 1),
    Polynomial.C ((Nat.choose (n + j - 1) j : ℕ) : ZMod (2 ^ (9 * n))) * Polynomial.X ^ j

/-- The residue scheme, last step: the coefficient of `y^k` in the product of the scheme's `C_n`
with the truncated `(1-y)^{-n}`, used for `0 ≤ k ≤ 2n`. -/
def exAF_schemeB (n : ℕ) (V : Finset Site) (k : ℕ) : ZMod (2 ^ (9 * n)) :=
  (exAF_schemeC n V * exAF_invTrunc n).coeff k

/-- `Q_V` has constant term one (the empty set of down spins). -/
theorem exAF_rootQ_constantCoeff (R : Type*) [CommRing R] (V : Finset Site) :
    PowerSeries.constantCoeff (exAF_rootQ R V) = 1 := by
  rw [exAF_rootQ, map_sum, Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset V)]
  · simp [exAF_rootExp]
  · intro S _ hS
    have h : S.card ≠ 0 := fun h ↦ hS (Finset.card_eq_zero.1 h)
    simp [h]

/-- `Q_V · Q_V⁻¹ = 1` for the series inverse of `Q_V`. -/
theorem exAF_rs_rootQ_mul_inv (R : Type*) [CommRing R] (V : Finset Site) :
    exAF_rootQ R V * PowerSeries.invOfUnit (exAF_rootQ R V) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by rw [exAF_rootQ_constantCoeff, Units.val_one])

/-- The root polynomial `Q_V` commutes with base change `R → S` of the coefficient ring. -/
theorem exAF_rs_rootQ_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (V : Finset Site) :
    (exAF_rootQ R V).map (Polynomial.mapRingHom f) = exAF_rootQ S V := by
  simp only [exAF_rootQ, map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    Polynomial.coe_mapRingHom, Polynomial.map_X]

/-- The rooted polynomial `Q_{V,o}` commutes with base change `R → S` of the coefficient ring. -/
theorem exAF_rs_rootQo_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (V : Finset Site) (o : Site) :
    (exAF_rootQo R V o).map (Polynomial.mapRingHom f) = exAF_rootQo S V o := by
  simp only [exAF_rootQo, map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    Polynomial.coe_mapRingHom, Polynomial.map_X]

/-- The rooted quotient commutes with base change `R → S` of the coefficient ring. -/
theorem exAF_rootRatio_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (V : Finset Site) (o : Site) :
    (exAF_rootRatio R V o).map (Polynomial.mapRingHom f) = exAF_rootRatio S V o := by
  have hR : exAF_rootQ R V * PowerSeries.invOfUnit (exAF_rootQ R V) 1 = 1 :=
    exAF_rs_rootQ_mul_inv R V
  have hS : exAF_rootQ S V * PowerSeries.invOfUnit (exAF_rootQ S V) 1 = 1 :=
    exAF_rs_rootQ_mul_inv S V
  have hU : exAF_rootQ S V *
      (PowerSeries.invOfUnit (exAF_rootQ R V) 1).map (Polynomial.mapRingHom f) = 1 := by
    rw [← exAF_rs_rootQ_map f V, ← map_mul, hR, map_one]
  have hinv : (PowerSeries.invOfUnit (exAF_rootQ R V) 1).map (Polynomial.mapRingHom f) =
      PowerSeries.invOfUnit (exAF_rootQ S V) 1 := by
    linear_combination (PowerSeries.invOfUnit (exAF_rootQ S V) 1) * hU -
      ((PowerSeries.invOfUnit (exAF_rootQ R V) 1).map (Polynomial.mapRingHom f)) * hS
  rw [exAF_rootRatio, map_mul, exAF_rs_rootQo_map f V o, hinv, exAF_rootRatio]

/-- A power series and its truncation at degree `n` (terms of degree `≤ n`) differ by a
multiple of `X^{n+1}`. -/
theorem exAF_rs_sub_trunc_dvd {A : Type*} [CommRing A] (F : PowerSeries A) (n : ℕ) :
    (PowerSeries.X : PowerSeries A) ^ (n + 1) ∣
      F - ((PowerSeries.trunc (n + 1) F : Polynomial A) : PowerSeries A) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hm, sub_self]

/-- Quotients of power series depend only on truncations: if `P ≡ P₂` and `B ≡ B₂` modulo
`X^{n+1}` and `B`, `B₂` have constant term one, then `P/B ≡ P₂/B₂` modulo `X^{n+1}`. -/
theorem exAF_rs_ratio_dvd {A : Type*} [CommRing A] (P P2 B B2 : PowerSeries A) (n : ℕ)
    (hP : (PowerSeries.X : PowerSeries A) ^ (n + 1) ∣ P - P2)
    (hB : (PowerSeries.X : PowerSeries A) ^ (n + 1) ∣ B - B2)
    (h1 : PowerSeries.constantCoeff B = 1) (h2 : PowerSeries.constantCoeff B2 = 1) :
    (PowerSeries.X : PowerSeries A) ^ (n + 1) ∣
      P * PowerSeries.invOfUnit B 1 - P2 * PowerSeries.invOfUnit B2 1 := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨d, hd⟩ := hB
  have e1 : B * PowerSeries.invOfUnit B 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by rw [h1, Units.val_one])
  have e2 : B2 * PowerSeries.invOfUnit B2 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by rw [h2, Units.val_one])
  refine ⟨c * PowerSeries.invOfUnit B 1 -
    P2 * PowerSeries.invOfUnit B 1 * PowerSeries.invOfUnit B2 1 * d, ?_⟩
  linear_combination PowerSeries.invOfUnit B 1 * hc -
    P2 * PowerSeries.invOfUnit B 1 * PowerSeries.invOfUnit B2 1 * hd +
    P2 * PowerSeries.invOfUnit B2 1 * e1 - P2 * PowerSeries.invOfUnit B 1 * e2

/-- "Truncating the `t` series at degree `n`": for `m ≤ n` the coefficient of `t^m` of
`Q_{V,o}/Q_V` is the coefficient of `t^m` of the quotient of the truncations of `Q_{V,o}` and
`Q_V` at degree `n` (terms `t^0, …, t^n`). -/
theorem exAF_rootRatio_coeff_trunc (R : Type*) [CommRing R] (V : Finset Site) (o : Site)
    (n m : ℕ) (hm : m ≤ n) :
    PowerSeries.coeff m (exAF_rootRatio R V o) =
      PowerSeries.coeff m (((PowerSeries.trunc (n + 1) (exAF_rootQo R V o) :
          Polynomial (Polynomial R)) : PowerSeries (Polynomial R)) *
        PowerSeries.invOfUnit ((PowerSeries.trunc (n + 1) (exAF_rootQ R V) :
          Polynomial (Polynomial R)) : PowerSeries (Polynomial R)) 1) := by
  have hdvd := exAF_rs_ratio_dvd (exAF_rootQo R V o)
    ((PowerSeries.trunc (n + 1) (exAF_rootQo R V o) : Polynomial (Polynomial R)) :
      PowerSeries (Polynomial R)) (exAF_rootQ R V)
    ((PowerSeries.trunc (n + 1) (exAF_rootQ R V) : Polynomial (Polynomial R)) :
      PowerSeries (Polynomial R)) n (exAF_rs_sub_trunc_dvd _ n) (exAF_rs_sub_trunc_dvd _ n)
    (exAF_rootQ_constantCoeff R V) (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_coe_trunc_of_lt (Nat.succ_pos n),
        PowerSeries.coeff_zero_eq_constantCoeff_apply, exAF_rootQ_constantCoeff])
  have h0 := PowerSeries.X_pow_dvd_iff.1 hdvd m (Nat.lt_succ_of_le hm)
  rw [map_sub, sub_eq_zero] at h0
  rw [exAF_rootRatio, h0]

/-- Under the rooted formula, the first step of the scheme computes `q_m` modulo `2^{9n}`. -/
theorem exAF_schemeQ_eq (h : exAF_RootedFormula) (n m : ℕ) (hm : 1 ≤ m) (V : Finset Site)
    (hV : ∀ x : Site, ∑ i, (x i).natAbs < m → x ∈ V) :
    exAF_schemeQ n V m = (exAE_q m).map (Int.castRingHom (ZMod (2 ^ (9 * n)))) := by
  rw [exAF_schemeQ, ← exAF_rootRatio_map (Int.castRingHom (ZMod (2 ^ (9 * n)))) V 0,
    PowerSeries.coeff_map, Polynomial.coe_mapRingHom, h m V hm hV, Polynomial.map_neg]

/-- Under the rooted formula, the second step of the scheme computes `C_n` modulo `2^{9n}`, for
every finite `V` containing the ball of radius `n - 1` about the origin ("one ball of radius
`n - 1` suffices for all `1 ≤ m ≤ n`"). -/
theorem exAF_schemeC_eq (h : exAF_RootedFormula) (n : ℕ) (V : Finset Site)
    (hV : ∀ x : Site, ∑ i, (x i).natAbs < n → x ∈ V) :
    exAF_schemeC n V = (exAE_C n).map (Int.castRingHom (ZMod (2 ^ (9 * n)))) := by
  rw [exAF_schemeC, exAE_C, Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.1 hm
  rw [Polynomial.map_mul, Polynomial.map_C, eq_intCast, Int.cast_natCast,
    exAF_schemeQ_eq h n m hm1 V fun x hx ↦ hV x (hx.trans_le hmn)]

/-- The binomial series: `(1 - X)^n · Σ_j binom(n+j-1, j) X^j = 1` over any commutative
ring (for `n = 0` the series is `1`, since `binom(j-1, j) = 0` for `j ≥ 1` in natural-number
arithmetic). -/
theorem exAF_rs_one_sub_pow_mul_mk (R : Type*) [CommRing R] (n : ℕ) :
    (1 - PowerSeries.X : PowerSeries R) ^ n *
      (PowerSeries.mk fun j ↦ ((Nat.choose (n + j - 1) j : ℕ) : R)) = 1 := by
  cases n with
  | zero =>
    rw [pow_zero, one_mul]
    ext j
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases j with
    | zero => simp
    | succ j => simp
  | succ d =>
    have hfun : (fun j ↦ ((Nat.choose (d + 1 + j - 1) j : ℕ) : R)) =
        fun j ↦ ((Nat.choose (d + j) d : ℕ) : R) := by
      funext j
      rw [show d + 1 + j - 1 = d + j by omega, Nat.choose_symm_add]
    rw [hfun, mul_comm]
    exact PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one R d

/-- Division by `(1-y)^n` through power series: if `P = (1-y)^n B`, then
`[y^k] B = Σ_{j=0}^{k} binom(n+j-1, j) [y^{k-j}] P` ("expanding `(1-y)^{-n}` at zero",
tex 3927). -/
theorem exAF_coeff_div_one_sub_pow {R : Type*} [CommRing R] (n : ℕ) (P B : Polynomial R)
    (h : P = (1 - Polynomial.X) ^ n * B) (k : ℕ) :
    B.coeff k =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : R) * P.coeff (k - j) := by
  have hB : (B : PowerSeries R) =
      (PowerSeries.mk fun j ↦ ((Nat.choose (n + j - 1) j : ℕ) : R)) * (P : PowerSeries R) := by
    rw [h, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, ← mul_assoc, mul_comm (PowerSeries.mk _), exAF_rs_one_sub_pow_mul_mk,
      one_mul]
  rw [← Polynomial.coeff_coe, hB, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe]

/-- The coefficients of the truncated `(1-y)^{-n}`: `[y^j] = binom(n+j-1, j)` for `j ≤ 2n`. -/
theorem exAF_rs_invTrunc_coeff (n j : ℕ) (hj : j ≤ 2 * n) :
    (exAF_invTrunc n).coeff j = ((Nat.choose (n + j - 1) j : ℕ) : ZMod (2 ^ (9 * n))) := by
  rw [exAF_invTrunc, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_of_le hj, ↓reduceIte]

/-- Multiplication by the truncated `(1-y)^{-n}`, coefficientwise below the truncation order:
`[y^k] (A · invTrunc) = Σ_{j=0}^{k} binom(n+j-1, j) [y^{k-j}] A` for `k ≤ 2n`. -/
theorem exAF_rs_mul_invTrunc_coeff (n : ℕ) (A : Polynomial (ZMod (2 ^ (9 * n)))) (k : ℕ)
    (hk : k ≤ 2 * n) :
    (A * exAF_invTrunc n).coeff k = ∑ j ∈ Finset.range (k + 1),
      ((Nat.choose (n + j - 1) j : ℕ) : ZMod (2 ^ (9 * n))) * A.coeff (k - j) := by
  rw [mul_comm A, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [exAF_rs_invTrunc_coeff n j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hk)]

/-- `exAF_invTrunc n` is the inverse of `(1-y)^n` modulo `y^{2n+1}`. -/
theorem exAF_invTrunc_spec (n k : ℕ) (hk : k ≤ 2 * n) :
    ((1 - Polynomial.X) ^ n * exAF_invTrunc n).coeff k = if k = 0 then 1 else 0 := by
  rw [exAF_rs_mul_invTrunc_coeff n _ k hk,
    ← exAF_coeff_div_one_sub_pow n _ 1 (mul_one _).symm k, Polynomial.coeff_one]

/-- Under the rooted formula, the scheme computes every residue `b_{n,k}`, `0 ≤ k ≤ 2n`, for
`n ≥ 1` and every finite `V` containing the ball of radius `n - 1` about the origin
("this gives every `b_{n,k}` directly", tex 3934). -/
theorem exAF_schemeB_eq (h : exAF_RootedFormula) (n : ℕ) (hn : 1 ≤ n) (V : Finset Site)
    (hV : ∀ x : Site, ∑ i, (x i).natAbs < n → x ∈ V) (k : ℕ) (hk : k ≤ 2 * n) :
    exAF_schemeB n V k = exAF_b n k := by
  have hdiv : exAF_schemeC n V = (1 - Polynomial.X) ^ n *
      (exAE_B n).map (Int.castRingHom (ZMod (2 ^ (9 * n)))) := by
    rw [exAF_schemeC_eq h n V hV]
    conv_lhs => rw [(exAE_height_divisibility n hn).1]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X]
  rw [exAF_schemeB, exAF_rs_mul_invTrunc_coeff n _ k hk,
    ← exAF_coeff_div_one_sub_pow n _ _ hdiv k, Polynomial.coeff_map, eq_intCast, exAF_b]

end

end Ising3D
