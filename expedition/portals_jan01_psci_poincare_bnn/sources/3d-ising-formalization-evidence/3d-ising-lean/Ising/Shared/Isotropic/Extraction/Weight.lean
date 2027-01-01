import Ising.Shared.Isotropic.Extraction.Definitions
import Ising.Shared.Theta.CharacteristicTwo.Taylor

/-!
# The universal inverse substitution of `lem:extract` and its weight bound

For a sequence `b` in a commutative ring `K` (`CombIsoAux2Defs.lean`): `R = 1 + v R̃`,
`Q = 1 + v⁷ (1 + v) R̃⁸`, `T = v Q`, and `C_n = combI2_Cg b n` defined by the triangular recursion.

* `combI2_coeff_subst_T`: `[vⁿ] F(T) = Σ_{k ≤ n} F_k [v^{n-k}] Q^k`;
* `combI2_Cg_spec`, `combI2_Cg_unique`: `C(T) R = 1`, and `C` is the only such series;
* `combI2_Cg_map`: the recursion commutes with ring homomorphisms, so `C_n(b) = P_n(b)` for the
  universal polynomials `P_n = combI2_P n` (`combI2_Cg_eq_aeval`);
* `combI2_T_eq`: in characteristic two `T = (1 + v) R⁸ - 1`;
* truncated membership in a subring (`combI2_In`) and its closure properties, used for the
  triangular structure and for integrality;
* the weight filtration of `F₂[B_1, B_2, …]` (`combI2_Wt c p`: `7 wt(p) ≤ c`, `B_j` of weight `j`)
  and affine slopes of series (`combI2_Aff`): `R` has slope `1`, `Q` has slope `8/7`, inverses and
  products keep the slope, hence `7 wt(P_n) ≤ 8n` (`combI2_P_Wt`, `combI2_P_weight`);
* `combI2_P_supported`, `combI2_P_triangular`: `P_n ∈ F₂[B_1, …, B_n]` and
  `P_n - B_n ∈ F₂[B_1, …, B_{n-1}]`.
-/

open PowerSeries

namespace Ising3D

/-! ## Truncated membership in a subring -/

section Trunc

variable {K : Type*} [CommRing K]

/-- The coefficients of index `< N` of `F` lie in the subring `S`. -/
def combI2_In (S : Subring K) (N : ℕ) (F : PowerSeries K) : Prop := ∀ i < N, coeff i F ∈ S

variable {S : Subring K}

/-- Truncated membership is inherited by smaller truncation orders. -/
theorem combI2_In_mono {N N' : ℕ} {F : PowerSeries K} (h : N' ≤ N) (hF : combI2_In S N F) :
    combI2_In S N' F :=
  fun i hi ↦ hF i (by omega)

/-- Constants of `S` have their coefficients in `S`. -/
theorem combI2_In_C (N : ℕ) {a : K} (ha : a ∈ S) : combI2_In S N (C a) := by
  intro i _
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact zero_mem _

/-- The series `1`. -/
theorem combI2_In_one (N : ℕ) : combI2_In S N (1 : PowerSeries K) := by
  rw [← map_one C]
  exact combI2_In_C N (one_mem _)

/-- The series `X`. -/
theorem combI2_In_X (N : ℕ) : combI2_In S N (X : PowerSeries K) := by
  intro i _
  rw [coeff_X]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- Sums. -/
theorem combI2_In_add {N : ℕ} {F G : PowerSeries K} (hF : combI2_In S N F)
    (hG : combI2_In S N G) : combI2_In S N (F + G) :=
  fun i hi ↦ by rw [map_add]; exact add_mem (hF i hi) (hG i hi)

/-- Differences. -/
theorem combI2_In_sub {N : ℕ} {F G : PowerSeries K} (hF : combI2_In S N F)
    (hG : combI2_In S N G) : combI2_In S N (F - G) :=
  fun i hi ↦ by rw [map_sub]; exact sub_mem (hF i hi) (hG i hi)

/-- Products. -/
theorem combI2_In_mul {N : ℕ} {F G : PowerSeries K} (hF : combI2_In S N F)
    (hG : combI2_In S N G) : combI2_In S N (F * G) := by
  intro i hi
  rw [coeff_mul]
  refine sum_mem fun p hp ↦ ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact mul_mem (hF _ (by omega)) (hG _ (by omega))

/-- Powers. -/
theorem combI2_In_pow {N : ℕ} {F : PowerSeries K} (hF : combI2_In S N F) (k : ℕ) :
    combI2_In S N (F ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact combI2_In_one N
  | succ k ih => rw [pow_succ]; exact combI2_In_mul ih hF

/-- Multiplication by `X^k` shifts the truncation order by `k`. -/
theorem combI2_In_X_pow_mul {N : ℕ} {F : PowerSeries K} (k : ℕ) (hF : combI2_In S N F) :
    combI2_In S (N + k) (X ^ k * F) := by
  intro i hi
  rw [coeff_X_pow_mul']
  split_ifs with h
  · exact hF _ (by omega)
  · exact zero_mem _

/-- Inverses: if `F G = 1` with `F(0) = 1`, the coefficients of `G` below `N` lie in `S`
whenever those of `F` do. -/
theorem combI2_In_of_mul_eq_one {N : ℕ} {F G : PowerSeries K} (h1 : constantCoeff F = 1)
    (hF : combI2_In S N F) (hFG : F * G = 1) : combI2_In S N G := by
  have h0 : coeff 0 G = 1 := by
    have h := congrArg constantCoeff hFG
    rw [map_mul, h1, one_mul, map_one] at h
    rw [coeff_zero_eq_constantCoeff_apply, h]
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | k
    · rw [h0]
      exact one_mem _
    · have h := congrArg (coeff (k + 1)) hFG
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_one] at h
      simp only [Nat.succ_ne_zero, ↓reduceIte] at h
      rw [coeff_zero_eq_constantCoeff_apply, h1, one_mul] at h
      have hk : coeff (k + 1) G =
          -(∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff (p.1 + 1) F * coeff p.2 G) := by
        rw [eq_neg_iff_add_eq_zero]
        exact h
      rw [hk]
      refine neg_mem (sum_mem fun p hp ↦ ?_)
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      exact mul_mem (hF _ (by omega)) (ih _ (by omega) (by omega))

end Trunc

/-! ## The inverse substitution for a sequence `b` -/

section Generic

variable {K : Type*} [CommRing K] (b : ℕ → K)

/-- The recursion of `combI2_Cg` with the sum over `range n`. -/
theorem combI2_Cg_eq (n : ℕ) :
    combI2_Cg b n = coeff n (invOfUnit (combI2_R b) 1) -
      ∑ k ∈ Finset.range n, combI2_Cg b k * coeff (n - k) (combI2_Q b ^ k) := by
  rw [combI2_Cg, Fin.sum_univ_eq_sum_range (fun k ↦ combI2_Cg b k * coeff (n - k)
    (combI2_Q b ^ k)) n]

/-- `R(0) = 1`. -/
theorem combI2_R_constantCoeff : constantCoeff (combI2_R b) = 1 := by
  simp [combI2_R]

/-- `Q(0) = 1`. -/
theorem combI2_Q_constantCoeff : constantCoeff (combI2_Q b) = 1 := by
  simp [combI2_Q]

/-- `T(0) = 0`. -/
theorem combI2_T_constantCoeff : constantCoeff (combI2_T b) = 0 := by
  simp [combI2_T]

/-- `C_0 = 1`. -/
theorem combI2_Cg_zero : combI2_Cg b 0 = 1 := by
  rw [combI2_Cg_eq, Finset.sum_range_zero, sub_zero, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_invOfUnit, inv_one, Units.val_one]

/-- **Coefficients of `F(T)`**: `[vⁿ] F(T) = Σ_{k ≤ n} F_k [v^{n-k}] Q^k`. -/
theorem combI2_coeff_subst_T (F : PowerSeries K) (n : ℕ) :
    coeff n (F.subst (combI2_T b)) =
      ∑ k ∈ Finset.range (n + 1), coeff k F * coeff (n - k) (combI2_Q b ^ k) := by
  rw [modTwo_coeff_subst _ _ (combI2_T_constantCoeff b)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [combI2_T, mul_pow, coeff_X_pow_mul']
  simp only [hk', ↓reduceIte]

/-- `[vⁿ] F(T) = F_n + Σ_{k < n} F_k [v^{n-k}] Q^k`. -/
theorem combI2_coeff_subst_T_aux (F : PowerSeries K) (n : ℕ) :
    coeff n (F.subst (combI2_T b)) =
      coeff n F + ∑ k ∈ Finset.range n, coeff k F * coeff (n - k) (combI2_Q b ^ k) := by
  rw [combI2_coeff_subst_T, Finset.sum_range_succ, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_pow, combI2_Q_constantCoeff, one_pow, mul_one,
    add_comm]

/-- **Existence**: `C(T) = R⁻¹`. -/
theorem combI2_Cg_subst :
    (PowerSeries.mk (combI2_Cg b)).subst (combI2_T b) = invOfUnit (combI2_R b) 1 := by
  ext n
  rw [combI2_coeff_subst_T_aux, coeff_mk, combI2_Cg_eq]
  simp only [coeff_mk]
  ring

/-- **`C(T(v)) R(v) = 1`.** -/
theorem combI2_Cg_spec :
    (PowerSeries.mk (combI2_Cg b)).subst (combI2_T b) * combI2_R b = 1 := by
  rw [combI2_Cg_subst, invOfUnit_mul _ _ (by rw [combI2_R_constantCoeff, Units.val_one])]

/-- **Uniqueness**: a series `F` with `F(T(v)) R(v) = 1` has the coefficients `C_n`. -/
theorem combI2_Cg_unique {F : PowerSeries K} (h : F.subst (combI2_T b) * combI2_R b = 1)
    (n : ℕ) : coeff n F = combI2_Cg b n := by
  have hF : F.subst (combI2_T b) = invOfUnit (combI2_R b) 1 := by
    have h2 := mul_invOfUnit (combI2_R b) 1 (by rw [combI2_R_constantCoeff, Units.val_one])
    calc F.subst (combI2_T b)
        = F.subst (combI2_T b) * (combI2_R b * invOfUnit (combI2_R b) 1) := by
          rw [h2, mul_one]
      _ = invOfUnit (combI2_R b) 1 := by rw [← mul_assoc, h, one_mul]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := congrArg (coeff n) hF
    rw [combI2_coeff_subst_T_aux] at h1
    rw [combI2_Cg_eq, ← h1]
    have e : ∑ k ∈ Finset.range n, coeff k F * coeff (n - k) (combI2_Q b ^ k) =
        ∑ k ∈ Finset.range n, combI2_Cg b k * coeff (n - k) (combI2_Q b ^ k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
    rw [e]
    ring

variable {K' : Type*} [CommRing K'] (f : K →+* K')

/-- `R̃` commutes with ring homomorphisms. -/
theorem combI2_map_Rt : PowerSeries.map f (combI2_Rt b) = combI2_Rt (f ∘ b) := by
  ext m
  rw [coeff_map, combI2_Rt, combI2_Rt, coeff_mk, coeff_mk, Function.comp_apply]

/-- `R` commutes with ring homomorphisms. -/
theorem combI2_map_R : PowerSeries.map f (combI2_R b) = combI2_R (f ∘ b) := by
  rw [combI2_R, combI2_R, map_add, map_one, map_mul, map_X, combI2_map_Rt]

/-- `Q` commutes with ring homomorphisms. -/
theorem combI2_map_Q : PowerSeries.map f (combI2_Q b) = combI2_Q (f ∘ b) := by
  rw [combI2_Q, combI2_Q, map_add, map_one, map_mul, map_mul, map_pow, map_pow, map_add,
    map_one, map_X, combI2_map_Rt]

/-- Inverses of series with constant coefficient `1` commute with ring homomorphisms. -/
theorem combI2_map_invOfUnit {φ : PowerSeries K} (h : constantCoeff φ = 1) :
    PowerSeries.map f (invOfUnit φ 1) = invOfUnit (PowerSeries.map f φ) 1 := by
  have h1 : constantCoeff (PowerSeries.map f φ) = ((1 : K'ˣ) : K') := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h,
      map_one, Units.val_one]
  have h2 : PowerSeries.map f φ * PowerSeries.map f (invOfUnit φ 1) = 1 := by
    rw [← map_mul, mul_invOfUnit φ 1 (by rw [h, Units.val_one]), map_one]
  calc PowerSeries.map f (invOfUnit φ 1)
      = invOfUnit (PowerSeries.map f φ) 1 * PowerSeries.map f φ *
          PowerSeries.map f (invOfUnit φ 1) := by rw [invOfUnit_mul _ _ h1, one_mul]
    _ = invOfUnit (PowerSeries.map f φ) 1 := by rw [mul_assoc, h2, mul_one]

/-- **Naturality**: `f(C_n(b)) = C_n(f ∘ b)`. -/
theorem combI2_Cg_map (n : ℕ) : f (combI2_Cg b n) = combI2_Cg (f ∘ b) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [combI2_Cg_eq, combI2_Cg_eq, map_sub, map_sum, ← coeff_map,
      combI2_map_invOfUnit f (combI2_R_constantCoeff b), combI2_map_R]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [map_mul, ih k (Finset.mem_range.mp hk), ← coeff_map, map_pow, combI2_map_Q]

/-- **Characteristic two**: `T = (1 + v) R⁸ - 1`. -/
theorem combI2_T_eq (h2 : (2 : K) = 0) : combI2_T b = (1 + X) * combI2_R b ^ 8 - 1 := by
  have h2' : (2 : PowerSeries K) = 0 := by
    rw [show (2 : PowerSeries K) = C (2 : K) from (map_ofNat C 2).symm, h2, map_zero]
  set a := X * combI2_Rt b with ha
  have e : combI2_T b = X + X * a ^ 7 * (1 + X) * combI2_Rt b := by
    rw [combI2_T, combI2_Q, ha]
    ring
  rw [e, combI2_R, ← ha]
  linear_combination (-(1 + X) * (4 * a + 14 * a ^ 2 + 28 * a ^ 3 + 35 * a ^ 4 + 28 * a ^ 5 +
    14 * a ^ 6 + 4 * a ^ 7)) * h2'

end Generic

/-! ## Universal polynomials -/

local notation "𝕄" => MvPolynomial ℕ (ZMod 2)

/-- The universal coefficients evaluate to the coefficients for any sequence:
`C_n(b) = P_n(b)`. -/
theorem combI2_Cg_eq_aeval {K : Type*} [CommRing K] [Algebra (ZMod 2) K] (b : ℕ → K)
    (n : ℕ) : combI2_Cg b n = MvPolynomial.aeval b (combI2_P n) := by
  have h := combI2_Cg_map (fun j ↦ (MvPolynomial.X j : 𝕄))
    (MvPolynomial.aeval b : 𝕄 →ₐ[ZMod 2] K).toRingHom n
  have e : ((MvPolynomial.aeval b : 𝕄 →ₐ[ZMod 2] K).toRingHom ∘ fun j ↦ MvPolynomial.X j) = b := by
    funext j
    simp
  rw [e] at h
  rw [← h, combI2_P]
  rfl

/-- `P_0 = 1`. -/
theorem combI2_P_zero : combI2_P 0 = 1 := combI2_Cg_zero _

/-! ## The weight filtration -/

/-- `7 wt(p) ≤ c` for the weight `wt(B_j) = j`: every monomial of `p` has weight `≤ c/7`. -/
def combI2_Wt (c : ℕ) (p : 𝕄) : Prop :=
  ∀ s ∈ p.support, 7 * Finsupp.weight (fun i : ℕ ↦ i) s ≤ c

/-- Weakening. -/
theorem combI2_Wt_mono {c c' : ℕ} {p : 𝕄} (h : c ≤ c') (hp : combI2_Wt c p) : combI2_Wt c' p :=
  fun s hs ↦ (hp s hs).trans h

/-- `0`. -/
theorem combI2_Wt_zero (c : ℕ) : combI2_Wt c 0 := by
  intro s hs
  simp at hs

/-- `1` has weight `0`. -/
theorem combI2_Wt_one (c : ℕ) : combI2_Wt c 1 := by
  intro s hs
  rw [MvPolynomial.support_one, Finset.mem_singleton] at hs
  rw [hs, map_zero]
  omega

/-- `B_j` has weight `j`. -/
theorem combI2_Wt_X (j : ℕ) : combI2_Wt (7 * j) (MvPolynomial.X j) := by
  intro s hs
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hs
  rw [hs, Finsupp.weight_single, smul_eq_mul, one_mul]

/-- Sums. -/
theorem combI2_Wt_add {c : ℕ} {p q : 𝕄} (hp : combI2_Wt c p) (hq : combI2_Wt c q) :
    combI2_Wt c (p + q) := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · exact hp s h
  · exact hq s h

/-- Negatives. -/
theorem combI2_Wt_neg {c : ℕ} {p : 𝕄} (hp : combI2_Wt c p) : combI2_Wt c (-p) := by
  intro s hs
  rw [MvPolynomial.support_neg] at hs
  exact hp s hs

/-- Differences. -/
theorem combI2_Wt_sub {c : ℕ} {p q : 𝕄} (hp : combI2_Wt c p) (hq : combI2_Wt c q) :
    combI2_Wt c (p - q) := by
  rw [sub_eq_add_neg]
  exact combI2_Wt_add hp (combI2_Wt_neg hq)

/-- Scalar multiples. -/
theorem combI2_Wt_smul {c : ℕ} {p : 𝕄} (a : ZMod 2) (hp : combI2_Wt c p) :
    combI2_Wt c (a • p) :=
  fun s hs ↦ hp s (MvPolynomial.support_smul hs)

/-- Finite sums. -/
theorem combI2_Wt_sum {ι : Type*} (s : Finset ι) {c : ℕ} {f : ι → 𝕄}
    (hf : ∀ i ∈ s, combI2_Wt c (f i)) : combI2_Wt c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact combI2_Wt_zero c
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact combI2_Wt_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

open Pointwise in
/-- Products: weights add. -/
theorem combI2_Wt_mul {c c' : ℕ} {p q : 𝕄} (hp : combI2_Wt c p) (hq : combI2_Wt c' q) :
    combI2_Wt (c + c') (p * q) := by
  classical
  intro s hs
  obtain ⟨s1, h1, s2, h2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hs)
  rw [map_add, mul_add]
  exact add_le_add (hp s1 h1) (hq s2 h2)

/-- The weighted total degree from the weight filtration. -/
theorem combI2_wdeg_le {c : ℕ} {p : 𝕄} (hp : combI2_Wt c p) :
    7 * p.weightedTotalDegree (fun i : ℕ ↦ i) ≤ c := by
  rcases p.support.eq_empty_or_nonempty with h | h
  · rw [MvPolynomial.weightedTotalDegree, h, Finset.sup_empty]
    simp
  · obtain ⟨s, hs, e⟩ := Finset.exists_mem_eq_sup _ h (fun s ↦ Finsupp.weight (fun i : ℕ ↦ i) s)
    rw [MvPolynomial.weightedTotalDegree, e]
    exact hp s hs

/-! ## Affine slopes of series -/

/-- The series `F` has coefficients of weight `wt(F_n) ≤ (a n + b)/7`. -/
def combI2_Aff (a b : ℕ) (F : PowerSeries 𝕄) : Prop :=
  ∀ n, combI2_Wt (a * n + b) (coeff n F)

/-- Weakening. -/
theorem combI2_Aff_mono {a a' b b' : ℕ} {F : PowerSeries 𝕄} (ha : a ≤ a') (hb : b ≤ b')
    (hF : combI2_Aff a b F) : combI2_Aff a' b' F :=
  fun n ↦ combI2_Wt_mono (add_le_add (Nat.mul_le_mul_right n ha) hb) (hF n)

/-- `1`. -/
theorem combI2_Aff_one (a b : ℕ) : combI2_Aff a b 1 := by
  intro n
  rw [coeff_one]
  split_ifs
  · exact combI2_Wt_one _
  · exact combI2_Wt_zero _

/-- Sums. -/
theorem combI2_Aff_add {a b : ℕ} {F G : PowerSeries 𝕄} (hF : combI2_Aff a b F)
    (hG : combI2_Aff a b G) : combI2_Aff a b (F + G) :=
  fun n ↦ by rw [map_add]; exact combI2_Wt_add (hF n) (hG n)

/-- Differences. -/
theorem combI2_Aff_sub {a b : ℕ} {F G : PowerSeries 𝕄} (hF : combI2_Aff a b F)
    (hG : combI2_Aff a b G) : combI2_Aff a b (F - G) :=
  fun n ↦ by rw [map_sub]; exact combI2_Wt_sub (hF n) (hG n)

/-- Products: the offsets add. -/
theorem combI2_Aff_mul {a b b' : ℕ} {F G : PowerSeries 𝕄} (hF : combI2_Aff a b F)
    (hG : combI2_Aff a b' G) : combI2_Aff a (b + b') (F * G) := by
  intro n
  rw [coeff_mul]
  refine combI2_Wt_sum _ fun p hp ↦ ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have e : a * n + (b + b') = (a * p.1 + b) + (a * p.2 + b') := by rw [← h]; ring
  rw [e]
  exact combI2_Wt_mul (hF p.1) (hG p.2)

/-- Powers. -/
theorem combI2_Aff_pow {a b : ℕ} {F : PowerSeries 𝕄} (hF : combI2_Aff a b F) (k : ℕ) :
    combI2_Aff a (k * b) (F ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact combI2_Aff_one a _
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact combI2_Aff_mul ih hF

/-- Inverses keep a linear slope. -/
theorem combI2_Aff_of_mul_eq_one {a : ℕ} {F G : PowerSeries 𝕄} (h1 : constantCoeff F = 1)
    (hF : combI2_Aff a 0 F) (hFG : F * G = 1) : combI2_Aff a 0 G := by
  have h0 : coeff 0 G = 1 := by
    have h := congrArg constantCoeff hFG
    rw [map_mul, h1, one_mul, map_one] at h
    rw [coeff_zero_eq_constantCoeff_apply, h]
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | k
    · rw [h0]
      exact combI2_Wt_one _
    · have h := congrArg (coeff (k + 1)) hFG
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, coeff_one] at h
      simp only [Nat.succ_ne_zero, ↓reduceIte] at h
      rw [coeff_zero_eq_constantCoeff_apply, h1, one_mul] at h
      have hk : coeff (k + 1) G =
          -(∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, coeff (p.1 + 1) F * coeff p.2 G) := by
        rw [eq_neg_iff_add_eq_zero]
        exact h
      rw [hk]
      refine combI2_Wt_neg (combI2_Wt_sum _ fun p hp ↦ ?_)
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have e : a * (k + 1) + 0 = (a * (p.1 + 1) + 0) + (a * p.2 + 0) := by rw [← hp']; ring
      rw [e]
      exact combI2_Wt_mul (hF _) (ih _ (by omega))

/-! ## The weight bound -/

/-- The universal tail `R̃ = Σ_m B_{m+1} v^m` has `7 wt(R̃_m) = 7m + 7`. -/
theorem combI2_Aff_Rt : combI2_Aff 7 7 (combI2_Rt fun j ↦ (MvPolynomial.X j : 𝕄)) := by
  intro n
  rw [combI2_Rt, coeff_mk]
  exact combI2_Wt_mono (by ring_nf; omega) (combI2_Wt_X (n + 1))

/-- `R = 1 + Σ_j B_j v^j` has slope `1`, in particular slope `8/7`. -/
theorem combI2_Aff_R : combI2_Aff 8 0 (combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) := by
  intro n
  rw [combI2_R, map_add, coeff_one]
  rcases n with _ | m
  · rw [coeff_zero_X_mul]
    simp only [↓reduceIte, add_zero]
    exact combI2_Wt_one _
  · rw [coeff_succ_X_mul]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    exact combI2_Wt_mono (by omega) (combI2_Aff_Rt m)

/-- `Q = 1 + v⁷ (1 + v) R̃⁸` has slope `8/7`: its coefficient of index `m ≥ 7` has weight
`≤ m + 1 ≤ 8m/7`. -/
theorem combI2_Aff_Q : combI2_Aff 8 0 (combI2_Q fun j ↦ (MvPolynomial.X j : 𝕄)) := by
  have hG : combI2_Aff 7 56 ((1 + X) * (combI2_Rt fun j ↦ (MvPolynomial.X j : 𝕄)) ^ 8) := by
    have h1 : combI2_Aff 7 0 (1 + X : PowerSeries 𝕄) := by
      intro n
      rw [map_add, coeff_one, coeff_X]
      refine combI2_Wt_add ?_ ?_ <;> split_ifs
      all_goals first | exact combI2_Wt_one _ | exact combI2_Wt_zero _
    have h := combI2_Aff_mul h1 (combI2_Aff_pow combI2_Aff_Rt 8)
    simpa using h
  rw [combI2_Q]
  refine combI2_Aff_add (combI2_Aff_one 8 0) ?_
  intro m
  rw [mul_assoc, coeff_X_pow_mul']
  split_ifs with h
  · exact combI2_Wt_mono (by omega) (hG (m - 7))
  · exact combI2_Wt_zero _

/-- **Weight bound**: `7 wt(P_n) ≤ 8n`. -/
theorem combI2_P_Wt (n : ℕ) : combI2_Wt (8 * n) (combI2_P n) := by
  have hR := combI2_Aff_R
  have hI : combI2_Aff 8 0 (invOfUnit (combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) 1) :=
    combI2_Aff_of_mul_eq_one (combI2_R_constantCoeff _) hR
      (mul_invOfUnit _ 1 (by rw [combI2_R_constantCoeff, Units.val_one]))
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [combI2_P, combI2_Cg_eq]
    refine combI2_Wt_sub (by simpa using hI n) (combI2_Wt_sum _ fun k hk ↦ ?_)
    have hk' := Finset.mem_range.mp hk
    have e : 8 * n = 8 * k + (8 * (n - k) + 0) := by omega
    rw [e]
    exact combI2_Wt_mul (ih k hk') (by simpa using combI2_Aff_pow combI2_Aff_Q k (n - k))

/-- **`7 wt(P_n) ≤ 8n`** for the weighted total degree with `wt(B_i) = i`. -/
theorem combI2_P_weight (n : ℕ) :
    7 * (combI2_P n).weightedTotalDegree (fun i : ℕ ↦ i) ≤ 8 * n :=
  combI2_wdeg_le (combI2_P_Wt n)

/-! ## Variables: the triangular structure -/

/-- The subring of polynomials in `B_1, …, B_{N-1}`. -/
noncomputable abbrev combI2_Sup (N : ℕ) : Subring 𝕄 :=
  (MvPolynomial.supported (ZMod 2) (Set.Ico 1 N)).toSubring

/-- The supported subrings increase. -/
theorem combI2_Sup_mono {N N' : ℕ} (h : N ≤ N') {p : 𝕄} (hp : p ∈ combI2_Sup N) :
    p ∈ combI2_Sup N' :=
  MvPolynomial.supported_mono (Set.Ico_subset_Ico_right h) hp

/-- `B_j ∈ F₂[B_1, …, B_{N-1}]` for `1 ≤ j < N`. -/
theorem combI2_X_mem_Sup {j N : ℕ} (h1 : 1 ≤ j) (h2 : j < N) :
    (MvPolynomial.X j : 𝕄) ∈ combI2_Sup N :=
  MvPolynomial.X_mem_supported.mpr ⟨h1, h2⟩

/-- `R̃` modulo `v^{N-1}` lies in `F₂[B_1, …, B_{N-1}]`. -/
theorem combI2_In_Rt (N : ℕ) :
    combI2_In (combI2_Sup N) (N - 1) (combI2_Rt fun j ↦ (MvPolynomial.X j : 𝕄)) := by
  intro i hi
  rw [combI2_Rt, coeff_mk]
  exact combI2_X_mem_Sup (by omega) (by omega)

/-- `R` modulo `v^N` lies in `F₂[B_1, …, B_{N-1}]`. -/
theorem combI2_In_R (N : ℕ) :
    combI2_In (combI2_Sup N) N (combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) := by
  rw [combI2_R]
  refine combI2_In_add (combI2_In_one N) ?_
  rcases N with _ | N
  · intro i hi; omega
  · have h := combI2_In_X_pow_mul 1 (combI2_In_Rt (N + 1))
    rw [pow_one] at h
    simpa using h

/-- `Q` modulo `v^N` lies in `F₂[B_1, …, B_{N-1}]`. -/
theorem combI2_In_Q (N : ℕ) :
    combI2_In (combI2_Sup N) N (combI2_Q fun j ↦ (MvPolynomial.X j : 𝕄)) := by
  rw [combI2_Q, mul_assoc]
  refine combI2_In_add (combI2_In_one N) (combI2_In_mono (by omega)
    (combI2_In_X_pow_mul 7 (combI2_In_mul (combI2_In_add (combI2_In_one _) (combI2_In_X _))
      (combI2_In_pow (combI2_In_Rt N) 8))))

/-- `R⁻¹` modulo `v^N` lies in `F₂[B_1, …, B_{N-1}]`. -/
theorem combI2_In_Rinv (N : ℕ) :
    combI2_In (combI2_Sup N) N (invOfUnit (combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) 1) :=
  combI2_In_of_mul_eq_one (combI2_R_constantCoeff _) (combI2_In_R N)
    (mul_invOfUnit _ 1 (by rw [combI2_R_constantCoeff, Units.val_one]))

/-- `[vⁿ] R⁻¹ + B_n ∈ F₂[B_1, …, B_{n-1}]` for `n ≥ 1`. -/
theorem combI2_Rinv_tri {n : ℕ} (hn : 1 ≤ n) :
    coeff n (invOfUnit (combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) 1) + MvPolynomial.X n ∈
      combI2_Sup n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hIn := combI2_In_Rinv (m + 1)
  have hRI := mul_invOfUnit (combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) 1
    (by rw [combI2_R_constantCoeff, Units.val_one])
  generalize invOfUnit (combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) 1 = I at hRI hIn ⊢
  rw [combI2_R] at hRI
  set Rt := combI2_Rt fun j ↦ (MvPolynomial.X j : 𝕄) with hRt
  have hI : I = 1 - X * (Rt * I) := by linear_combination hRI
  have hRtI : Rt * I = Rt - X * (Rt * (Rt * I)) := by
    linear_combination Rt * hRI
  have e1 : coeff (m + 1) I = -coeff m (Rt * I) := by
    have h := congrArg (coeff (m + 1)) hI
    rw [map_sub, coeff_one, coeff_succ_X_mul] at h
    simpa using h
  have e2 : coeff m (Rt * I) = MvPolynomial.X (m + 1) - coeff m (X * (Rt * (Rt * I))) := by
    have h := congrArg (coeff m) hRtI
    rw [map_sub] at h
    rw [h, hRt, combI2_Rt, coeff_mk]
  have hmem : coeff m (X * (Rt * (Rt * I))) ∈ combI2_Sup (m + 1) := by
    have h := combI2_In_X_pow_mul 1 (combI2_In_mul (combI2_In_Rt (m + 1))
      (combI2_In_mul (combI2_In_Rt (m + 1)) (combI2_In_mono (by omega) hIn)))
    rw [pow_one] at h
    exact h m (by omega)
  rw [e1, e2]
  have e3 : -(MvPolynomial.X (m + 1) - coeff m (X * (Rt * (Rt * I)))) + MvPolynomial.X (m + 1) =
      coeff m (X * (Rt * (Rt * I))) := by ring
  rw [e3]
  exact hmem

/-- `(2 : F₂[B]) = 0`. -/
theorem combI2_two_eq_zero : (2 : 𝕄) = 0 := by
  rw [show (2 : 𝕄) = MvPolynomial.C (2 : ZMod 2) from (map_ofNat MvPolynomial.C 2).symm]
  rw [show (2 : ZMod 2) = 0 from rfl, map_zero]

/-- **Variables of `P_n`**: `P_n ∈ F₂[B_1, …, B_n]`, and `P_n - B_n ∈ F₂[B_1, …, B_{n-1}]` for
`n ≥ 1`. -/
theorem combI2_P_supp (n : ℕ) :
    combI2_P n ∈ combI2_Sup (n + 1) ∧ (1 ≤ n → combI2_P n - MvPolynomial.X n ∈ combI2_Sup n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have htri : 1 ≤ n → combI2_P n - MvPolynomial.X n ∈ combI2_Sup n := by
      intro hn
      have hsum : ∑ k ∈ Finset.range n, combI2_P k *
          coeff (n - k) (combI2_Q (fun j ↦ (MvPolynomial.X j : 𝕄)) ^ k) ∈ combI2_Sup n := by
        refine sum_mem fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        refine mul_mem (combI2_Sup_mono (by omega) (ih k hk').1) ?_
        rcases k with _ | k
        · rw [pow_zero, coeff_one]
          simp only [Nat.sub_zero, show n ≠ 0 by omega, ↓reduceIte]
          exact zero_mem _
        · exact combI2_In_pow (combI2_In_Q n) _ _ (by omega)
      have e : combI2_P n - MvPolynomial.X n =
          (coeff n (invOfUnit (combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) 1) +
            MvPolynomial.X n) - 2 * MvPolynomial.X n - ∑ k ∈ Finset.range n, combI2_P k *
              coeff (n - k) (combI2_Q (fun j ↦ (MvPolynomial.X j : 𝕄)) ^ k) := by
        rw [combI2_P, combI2_Cg_eq]
        simp only [combI2_P]
        ring
      rw [e, combI2_two_eq_zero, zero_mul, sub_zero]
      exact sub_mem (combI2_Rinv_tri hn) hsum
    refine ⟨?_, htri⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [combI2_P_zero]
      exact one_mem _
    · have h := add_mem (combI2_Sup_mono (Nat.le_succ n) (htri hn))
        (combI2_X_mem_Sup (N := n + 1) hn (Nat.lt_succ_self n))
      rwa [sub_add_cancel] at h

/-- `P_n ∈ F₂[B_1, …, B_n]`. -/
theorem combI2_P_supported (n : ℕ) :
    combI2_P n ∈ MvPolynomial.supported (ZMod 2) (Set.Ico 1 (n + 1)) :=
  (combI2_P_supp n).1

/-- **Triangularity**: `P_n - B_n ∈ F₂[B_1, …, B_{n-1}]` for `n ≥ 1`. -/
theorem combI2_P_triangular {n : ℕ} (hn : 1 ≤ n) :
    combI2_P n - MvPolynomial.X n ∈ MvPolynomial.supported (ZMod 2) (Set.Ico 1 n) :=
  (combI2_P_supp n).2 hn

end Ising3D
