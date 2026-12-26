/- Reading edition
Develops the l-adic logarithm series for matrices close to the identity, proving
convergence, compatibility with powers, membership in generated algebras, and the limit
formula l⁻ᵏ(g^{lᵏ} − 1) → log g.
-/

import Mathlib
import P.PureShimura.L.LieTheoreticInputStatements

set_option autoImplicit false

namespace PureShimura2.BinaryPolynomial2
open Filter Topology

theorem norm_inv_natCast_le (l : ℕ) [Fact l.Prime] (n : ℕ) (hn : 0 < n) :
    ‖((n : ℚ_[l]))⁻¹‖ ≤ n := by
  have hn' : (n : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [norm_inv]
  rw [Padic.norm_eq_zpow_neg_valuation hn', Padic.valuation_natCast, zpow_neg, inv_inv,
    zpow_natCast]
  exact_mod_cast Nat.le_of_dvd hn pow_padicValNat_dvd

theorem entry_norm_pow_le {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℚ_[l]) {r : ℝ} (hr : 0 ≤ r) (hX : ∀ i j, ‖X i j‖ ≤ r) :
    ∀ n : ℕ, ∀ i j, ‖(X ^ (n + 1)) i j‖ ≤ r ^ (n + 1) := by
  intro n
  induction n with
  | zero => simpa using hX
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr _) fun k _ => ?_
    rw [norm_mul, pow_succ]
    exact mul_le_mul (ih i k) (hX k j) (norm_nonneg _) (pow_nonneg hr _)

theorem exists_log_of_near_one {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι ℚ_[l]) (hg : ∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) : ∃ A, IsMatrixLogarithm g A := by
  refine ⟨_, hg, Summable.hasSum ?_⟩
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with hrDef2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hrDef2]; apply inv_lt_one_of_one_lt₀; nlinarith
  have hTermMem3 : ∀ k : ℕ, ∀ i j, ‖(((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1)) i j‖ ≤
      ((k : ℝ) + 1) * r ^ (k + 1) := by
    intro k i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have hc : ‖((-1) ^ k / (k + 1) : ℚ_[l])‖ ≤ (k : ℝ) + 1 := by
      rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have := norm_inv_natCast_le l (k + 1) (Nat.succ_pos k)
      push_cast at this
      exact this
    exact mul_le_mul hc (entry_norm_pow_le _ hr0 hg k i j) (norm_nonneg _) (by positivity)
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * r ^ (k + 1)) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun k => ?_
    simp [Function.comp]
  refine Pi.summable.mpr fun i => Pi.summable.mpr fun j => ?_
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (fun k => hTermMem3 k i j) hlim

theorem binomial_sign_close_to_one (l : ℕ) [Fact l.Prime] (k : ℕ) :
    ∀ i : ℕ, i < l ^ k → ‖((-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l])) - 1‖ ≤ (i : ℝ) * ((l : ℝ) ^ k)⁻¹ := by
  have hOneLeL7 : 1 ≤ l := (Fact.out : l.Prime).one_lt.le
  have hN : ‖((l : ℚ_[l]) ^ k)‖ = ((l : ℝ) ^ k)⁻¹ := by
    rw [Padic.norm_p_pow, zpow_neg, zpow_natCast]
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hi' : i < l ^ k := by omega
    have hb := ih hi'
    set b : ℚ_[l] := (-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) with hbDef
    set ε : ℚ_[l] := ((l : ℚ_[l]) ^ k) * ((i + 1 : ℕ) : ℚ_[l])⁻¹ with hEpsDef
    have hi1 : ((i + 1 : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    have hrec : ((-1) ^ (i + 1) * ((l ^ k - 1).choose (i + 1) : ℚ_[l])) = b * (1 - ε) := by
      have hc := Nat.choose_succ_right_eq (l ^ k - 1) i
      have hsub : ((l ^ k - 1 - i : ℕ) : ℚ_[l]) = (l : ℚ_[l]) ^ k - ((i + 1 : ℕ) : ℚ_[l]) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
        push_cast; ring
      have hc' : ((l ^ k - 1).choose (i + 1) : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l]) =
          ((l ^ k - 1).choose i : ℚ_[l]) * ((l : ℚ_[l]) ^ k - ((i + 1 : ℕ) : ℚ_[l])) := by
        rw [← hsub]; exact_mod_cast hc
      have hChooseSucc : ((l ^ k - 1).choose (i + 1) : ℚ_[l]) =
          ((l ^ k - 1).choose i : ℚ_[l]) * ((l : ℚ_[l]) ^ k - ((i + 1 : ℕ) : ℚ_[l])) *
            ((i + 1 : ℕ) : ℚ_[l])⁻¹ := by
        rw [← hc', mul_assoc, mul_inv_cancel₀ hi1, mul_one]
      rw [hChooseSucc, hbDef, hEpsDef]
      field_simp
      ring
    have hNormEpsBound : ‖ε‖ ≤ ((i : ℝ) + 1) * ((l : ℝ) ^ k)⁻¹ := by
      rw [hEpsDef, norm_mul, hN, mul_comm]
      have := norm_inv_natCast_le l (i + 1) (Nat.succ_pos i)
      exact mul_le_mul_of_nonneg_right (this.trans_eq (by push_cast; ring)) (by positivity)
    have hNormEpsLeOne : ‖ε‖ ≤ 1 := by
      refine hNormEpsBound.trans ?_
      have hlk : ((i : ℝ) + 1) ≤ (l : ℝ) ^ k := by exact_mod_cast hi.le
      have hpos : (0 : ℝ) < (l : ℝ) ^ k := by positivity
      rw [← div_eq_mul_inv, div_le_one hpos]; exact hlk
    have hNormSubEpsLeOne : ‖1 - ε‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      simp [hNormEpsLeOne]
    rw [hrec]
    have hsplit : b * (1 - ε) - 1 = (b - 1) * (1 - ε) + (-ε) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖b - 1‖ * ‖1 - ε‖ ≤ ‖b - 1‖ * 1 := mul_le_mul_of_nonneg_left hNormSubEpsLeOne (norm_nonneg _)
        _ ≤ (i : ℝ) * ((l : ℝ) ^ k)⁻¹ := by rw [mul_one]; exact hb
        _ ≤ ((i + 1 : ℕ) : ℝ) * ((l : ℝ) ^ k)⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); push_cast; linarith
    · rw [norm_neg]; push_cast; exact hNormEpsBound

theorem pow_sub_one_div_expansion {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℚ_[l]) (N : ℕ) (hN : 0 < N) :
    ((N : ℚ_[l]))⁻¹ • ((X + 1) ^ N - 1) =
      ∑ i ∈ Finset.range N, (((N - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹) • X ^ (i + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [(Commute.one_right X).add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, one_mul, mul_one, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right, Nat.add_sub_cancel, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul]
  congr 1
  have h := Nat.add_one_mul_choose_eq n i
  have hn1 : ((n + 1 : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hi1 : ((i + 1 : ℕ) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have h' : ((n + 1 : ℕ) : ℚ_[l]) * (n.choose i : ℚ_[l]) =
      ((n + 1).choose (i + 1) : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l]) := by exact_mod_cast h
  field_simp
  linear_combination h'.symm

theorem sq_mul_quarter_pow_le_one (i : ℕ) : ((i : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (i + 1) ≤ 1 := by
  have h2i : ((i : ℝ) + 1) ≤ 2 ^ (i + 1) := by
    have := Nat.lt_two_pow_self (n := i + 1)
    exact_mod_cast this.le
  calc ((i : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (i + 1) ≤ (2 ^ (i + 1)) ^ 2 * (1 / 4 : ℝ) ^ (i + 1) := by
        gcongr
    _ = 1 := by rw [sq, ← mul_pow, ← mul_pow]; norm_num

theorem succ_mul_quarter_pow_le_half_pow (i : ℕ) : ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) ≤ (1 / 2 : ℝ) ^ (i + 1) := by
  have h2i : ((i : ℝ) + 1) ≤ 2 ^ (i + 1) := by
    have := Nat.lt_two_pow_self (n := i + 1)
    exact_mod_cast this.le
  calc ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) ≤ 2 ^ (i + 1) * (1 / 4 : ℝ) ^ (i + 1) := by gcongr
    _ = (1 / 2 : ℝ) ^ (i + 1) := by rw [← mul_pow]; norm_num

theorem tendsto_of_isMatrixLogarithm {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g A : Matrix ι ι ℚ_[l]) (h : IsMatrixLogarithm g A) :
    Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) atTop (nhds A) := by
  obtain ⟨hg, hA⟩ := h
  set X := g - 1 with hX
  have hgEq : g = X + 1 := by rw [hX, sub_add_cancel]
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  have hOneLeL7 : 1 < l := (Fact.out : l.Prime).one_lt
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with hrDef2
  have hr0 : 0 ≤ r := by positivity
  have hrLe7 : r ≤ 1 / 4 := by
    rw [hrDef2, one_div]; apply inv_anti₀ (by norm_num); nlinarith
  set c : ℕ → ℚ_[l] := fun i => (-1) ^ i / (i + 1) with hc
  set t : ℕ → ℕ → Matrix ι ι ℚ_[l] := fun k i =>
    (((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹) • X ^ (i + 1) with ht
  have hT : ∀ k, ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1) = ∑ i ∈ Finset.range (l ^ k), t k i := by
    intro k
    rw [hgEq]
    have := pow_sub_one_div_expansion X (l ^ k) (pow_pos (Fact.out : l.Prime).pos k)
    rw [Nat.cast_pow] at this
    exact this
  have hHasSum : ∀ k, HasSum (t k) (∑ i ∈ Finset.range (l ^ k), t k i) := by
    intro k
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    rw [Finset.mem_range, not_lt] at hi
    have hpos : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
    have h0 : (l ^ k - 1).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [ht, h0]
  have hdiff : ∀ k, HasSum (fun i => (c i • X ^ (i + 1)) - t k i)
      (A - ∑ i ∈ Finset.range (l ^ k), t k i) := fun k => hA.sub (hHasSum k)
  have hbound : ∀ k i a b, ‖((c i • X ^ (i + 1)) - t k i) a b‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
    intro k i a b
    have hPowEntryBound : ‖(X ^ (i + 1)) a b‖ ≤ (1 / 4 : ℝ) ^ (i + 1) :=
      (entry_norm_pow_le X hr0 hg i a b).trans (pow_le_pow_left₀ hr0 hrLe7 _)
    have hinv : ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ ≤ (i : ℝ) + 1 :=
      (norm_inv_natCast_le l (i + 1) (Nat.succ_pos i)).trans_eq (by push_cast; ring)
    have hsq : ((-1 : ℚ_[l]) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; norm_num
    have hNormLe31 : ‖c i - ((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹‖ =
        ‖(-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1‖ * ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ := by
      rw [← norm_mul]
      have h1 : c i - ((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹ =
          -(-1) ^ i * (((-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1) *
            ((i + 1 : ℕ) : ℚ_[l])⁻¹) := by
        simp only [hc]
        push_cast
        rw [div_eq_mul_inv]
        linear_combination (((l ^ k - 1).choose i : ℚ_[l]) * ((i : ℚ_[l]) + 1)⁻¹) * hsq
      rw [h1, norm_mul, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have he : ((c i • X ^ (i + 1)) - t k i) a b =
        (c i - ((l ^ k - 1).choose i : ℚ_[l]) * ((i + 1 : ℕ) : ℚ_[l])⁻¹) * (X ^ (i + 1)) a b := by
      simp only [ht, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [he, norm_mul, hNormLe31]
    by_cases hik : i < l ^ k
    · have hb := binomial_sign_close_to_one l k i hik
      have hlk : ((l : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hl k)
      have hb' : ‖(-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1‖ ≤ ((i : ℝ) + 1) * ((2 : ℝ) ^ k)⁻¹ :=
        hb.trans (mul_le_mul (by linarith) hlk (by positivity) (by positivity))
      calc ‖(-1) ^ i * ((l ^ k - 1).choose i : ℚ_[l]) - 1‖ * ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ *
            ‖(X ^ (i + 1)) a b‖
          ≤ ((i : ℝ) + 1) * ((2 : ℝ) ^ k)⁻¹ * ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) :=
            mul_le_mul (mul_le_mul hb' hinv (norm_nonneg _) (by positivity)) hPowEntryBound (norm_nonneg _)
              (by positivity)
        _ = (((i : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ (i + 1)) * ((2 : ℝ) ^ k)⁻¹ := by ring
        _ ≤ 1 * ((2 : ℝ) ^ k)⁻¹ := by gcongr; exact sq_mul_quarter_pow_le_one i
        _ = ((2 : ℝ) ^ k)⁻¹ := one_mul _
    · have hki : k ≤ i + 1 := by
        have := Nat.lt_pow_self (n := k) hOneLeL7
        omega
      have hpos : 0 < l ^ k := pow_pos (Fact.out : l.Prime).pos k
      have h0 : (l ^ k - 1).choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, Nat.cast_zero, mul_zero, zero_sub, norm_neg, norm_one, one_mul]
      calc ‖((i + 1 : ℕ) : ℚ_[l])⁻¹‖ * ‖(X ^ (i + 1)) a b‖
          ≤ ((i : ℝ) + 1) * (1 / 4 : ℝ) ^ (i + 1) :=
            mul_le_mul hinv hPowEntryBound (norm_nonneg _) (by positivity)
        _ ≤ (1 / 2 : ℝ) ^ (i + 1) := succ_mul_quarter_pow_le_half_pow i
        _ = ((2 : ℝ) ^ (i + 1))⁻¹ := by rw [one_div, inv_pow]
        _ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hki)
  have hSumErrorBound : ∀ k a b, ‖(A - ∑ i ∈ Finset.range (l ^ k), t k i) a b‖ ≤ ((2 : ℝ) ^ k)⁻¹ := by
    intro k a b
    have hs : HasSum (fun i => ((c i • X ^ (i + 1)) - t k i) a b)
        ((A - ∑ i ∈ Finset.range (l ^ k), t k i) a b) :=
      Pi.hasSum.mp (Pi.hasSum.mp (hdiff k) a) b
    refine le_of_tendsto' ((continuous_norm.tendsto _).comp hs.tendsto_sum_nat) fun n => ?_
    simp only [Function.comp]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun i _ => hbound k i a b
  rw [show (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (g ^ l ^ k - 1)) =
      fun k => ∑ i ∈ Finset.range (l ^ k), t k i from funext hT]
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  have := hSumErrorBound k a b
  rw [Matrix.sub_apply, norm_sub_rev] at this
  exact this

theorem entry_norm_mul_le {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℚ_[l]) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hP : ∀ i j, ‖P i j‖ ≤ s)
    (hQ : ∀ i j, ‖Q i j‖ ≤ t) : ∀ i j, ‖(P * Q) i j‖ ≤ s * t := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hs ht) fun k _ => ?_
  rw [norm_mul]; exact mul_le_mul (hP i k) (hQ k j) (norm_nonneg _) hs

theorem pow_near_one_stays_near {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : Matrix ι ι ℚ_[l]) (hg : ∀ i k, ‖(g - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹) :
    ∀ m : ℕ, ∀ i k, ‖(g ^ m - 1) i k‖ ≤ ((l : ℝ) ^ 2)⁻¹ := by
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with hrDef2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by rw [hrDef2]; apply inv_le_one_of_one_le₀; nlinarith
  intro m
  induction m with
  | zero => intro i k; simp [hr0]
  | succ m ih =>
    intro i k
    have he : g ^ (m + 1) - 1 = (g ^ m - 1) + (g ^ m - 1) * (g - 1) + (g - 1) := by
      rw [pow_succ]; noncomm_ring
    rw [he, Matrix.add_apply, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih i k) ?_)) (hg i k))
    exact (entry_norm_mul_le _ _ hr0 hr0 ih hg i k).trans (by nlinarith)

theorem log_pow_eq_nsmul {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g A : Matrix ι ι ℚ_[l]) (h : IsMatrixLogarithm g A) (m : ℕ) : IsMatrixLogarithm (g ^ m) (m • A) := by
  obtain ⟨B, hB⟩ := exists_log_of_near_one (g ^ m) (pow_near_one_stays_near g h.1 m)
  have h1 := tendsto_of_isMatrixLogarithm _ _ hB
  set L : ℕ → ℚ_[l] := fun k => (l : ℚ_[l]) ^ k with hL
  set Y : ℕ → Matrix ι ι ℚ_[l] := fun k => (L k)⁻¹ • (g ^ l ^ k - 1) with hY
  have hYTendstoA : Tendsto Y atTop (nhds A) := tendsto_of_isMatrixLogarithm g A h
  have hLNe : ∀ k, L k ≠ 0 := fun k =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
  have hPowEqOneAdd : ∀ k, g ^ l ^ k = 1 + L k • Y k := by
    intro k; simp only [hY]; rw [smul_smul, mul_inv_cancel₀ (hLNe k), one_smul, add_sub_cancel]
  have hExpand20 : ∀ k, (L k)⁻¹ • ((g ^ m) ^ l ^ k - 1) =
      ∑ i ∈ Finset.range m, ((m.choose (i + 1) : ℚ_[l]) * L k ^ i) • Y k ^ (i + 1) := by
    intro k
    rw [show (g ^ m) ^ l ^ k = (g ^ l ^ k) ^ m by rw [← pow_mul, ← pow_mul, mul_comm], hPowEqOneAdd k,
      add_comm, (Commute.one_right (L k • Y k)).add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      add_sub_cancel_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_pow, smul_smul, smul_smul]
    congr 1
    field_simp [hLNe k]
    ring
  have hLTendstoZero : Tendsto L atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun k => ‖L k‖) = fun k => ((l : ℝ) ^ k)⁻¹ := by
      funext k; simp only [hL]; rw [Padic.norm_p_pow, zpow_neg, zpow_natCast]
    rw [this]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (Fact.out : l.Prime).one_lt))
  have h2 : Tendsto (fun k => ∑ i ∈ Finset.range m, ((m.choose (i + 1) : ℚ_[l]) * L k ^ i) •
      Y k ^ (i + 1)) atTop (nhds (∑ i ∈ Finset.range m, if i = 0 then (m : ℚ_[l]) • A else 0)) := by
    apply tendsto_finsetSum
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [if_true, pow_zero, mul_one, zero_add, pow_one, Nat.choose_one_right]
      exact hYTendstoA.const_smul _
    · rw [if_neg hi.ne']
      have hs : Tendsto (fun k => (m.choose (i + 1) : ℚ_[l]) * L k ^ i) atTop (nhds 0) := by
        have := (hLTendstoZero.pow i).const_mul (m.choose (i + 1) : ℚ_[l])
        rwa [zero_pow hi.ne', mul_zero] at this
      have := hs.smul (hYTendstoA.pow (i + 1))
      rwa [zero_smul] at this
  have hSumZeroIndex : (∑ i ∈ Finset.range m, if i = 0 then (m : ℚ_[l]) • A else 0) = m • A := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Finset.sum_ite_eq' (Finset.range m) 0, if_pos (Finset.mem_range.mpr hm),
        Nat.cast_smul_eq_nsmul]
  rw [hSumZeroIndex] at h2
  have hBinomialSumTendsto : Tendsto (fun k => ∑ i ∈ Finset.range m, ((m.choose (i + 1) : ℚ_[l]) * L k ^ i) •
      Y k ^ (i + 1)) atTop (nhds B) := by
    refine h1.congr fun k => ?_
    exact hExpand20 k
  have hBA : B = m • A := tendsto_nhds_unique hBinomialSumTendsto h2
  exact ⟨pow_near_one_stays_near g h.1 m, hBA ▸ hB.2⟩

theorem log_mem_adjoin {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g A : Matrix ι ι ℚ_[l]) (h : IsMatrixLogarithm g A) : A ∈ Algebra.adjoin ℚ_[l] {g} := by
  set S := Algebra.adjoin ℚ_[l] ({g} : Set (Matrix ι ι ℚ_[l])) with hS
  have hClosed4 : IsClosed (Subalgebra.toSubmodule S : Set (Matrix ι ι ℚ_[l])) :=
    Submodule.closed_of_finiteDimensional _
  have hTermMem3 : ∀ k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • (g - 1) ^ (k + 1) ∈ S := fun k =>
    S.smul_mem (S.pow_mem (S.sub_mem (Algebra.self_mem_adjoin_singleton _ _) S.one_mem) _) _
  exact hClosed4.mem_of_tendsto h.2.tendsto_sum_nat
    (Eventually.of_forall fun n => S.sum_mem fun k _ => hTermMem3 k)

def MemAdjoinOfLog : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]
  (g A : Matrix ι ι ℚ_[l]), IsMatrixLogarithm g A → g ∈ Algebra.adjoin ℚ_[l] {A}

def LogSpanDiscriminantBound : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]
  (j : ℚ_[l] →+* ℂ) (G : Submonoid (Matrix ι ι ℚ_[l])) (m : ℕ), (∀ g ∈ G, spectrumCard (g.map j) ≤ m) →
    ∀ A ∈ Submodule.span ℂ {B | ∃ g ∈ G, ∃ A, IsMatrixLogarithm g A ∧ B = A.map j}, spectrumCard A ≤ m

theorem padic_log_package_of_adjoin (hadj : MemAdjoinOfLog) (hNonzero : LogSpanDiscriminantBound) : LogarithmExistence := by
  intro l _ ι _ _ j
  refine ⟨fun g hg => exists_log_of_near_one g hg, fun g A h => ⟨?_, fun m => log_pow_eq_nsmul g A h m, tendsto_of_isMatrixLogarithm g A h⟩,
    hNonzero l ι j⟩
  exact le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hadj l ι g A h)))
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (log_mem_adjoin g A h)))

theorem succ_mul_quarter_pow_le_half (k : ℕ) (hk : 1 ≤ k) : ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k ≤ 1 / 2 := by
  have hSuccLeTwoPow : ((k : ℝ) + 1) ≤ 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    exact_mod_cast this
  calc ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k ≤ 2 ^ k * (1 / 4 : ℝ) ^ k := by gcongr
    _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ = 1 / 2 := pow_one _

theorem log_series_hasSum {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι ℚ_[l]) (hDataZ : ∀ i j, ‖Z i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) :
    HasSum (fun k : ℕ => ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1))
      (∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1)) := by
  obtain ⟨B, -, hB⟩ := exists_log_of_near_one (1 + Z) (by simpa using hDataZ)
  simp only [add_sub_cancel_left] at hB
  exact hB.summable.hasSum

theorem entry_norm_pow_sub_pow_le {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z W : Matrix ι ι ℚ_[l]) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hDataZ : ∀ i j, ‖Z i j‖ ≤ r)
    (hW : ∀ i j, ‖W i j‖ ≤ r) (hZW : ∀ i j, ‖(Z - W) i j‖ ≤ δ) :
    ∀ n : ℕ, ∀ i j, ‖(Z ^ (n + 1) - W ^ (n + 1)) i j‖ ≤ r ^ n * δ := by
  intro n
  induction n with
  | zero => simpa using hZW
  | succ n ih =>
    intro i j
    have he : Z ^ (n + 1 + 1) - W ^ (n + 1 + 1) =
        Z * (Z ^ (n + 1) - W ^ (n + 1)) + (Z - W) * W ^ (n + 1) := by
      rw [pow_succ' Z (n + 1), pow_succ' W (n + 1)]; noncomm_ring
    rw [he, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (entry_norm_mul_le _ _ hr (by positivity) hDataZ ih i j).trans_eq ?_
      ring
    · refine (entry_norm_mul_le _ _ hδ (pow_nonneg hr _) hZW (entry_norm_pow_le W hr hW n) i j).trans_eq ?_
      ring

theorem log_sub_linear_error_le {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z W : Matrix ι ι ℚ_[l]) {δ : ℝ} (hδ : 0 ≤ δ) (hDataZ : ∀ i j, ‖Z i j‖ ≤ ((l : ℝ) ^ 2)⁻¹)
    (hW : ∀ i j, ‖W i j‖ ≤ ((l : ℝ) ^ 2)⁻¹) (hZW : ∀ i j, ‖(Z - W) i j‖ ≤ δ) :
    ∀ i j, ‖((∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1)) -
      (∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • W ^ (k + 1)) - (Z - W)) i j‖ ≤ δ / 2 := by
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with hrDef2
  have hr0 : 0 ≤ r := by positivity
  have hrLe7 : r ≤ 1 / 4 := by
    rw [hrDef2, one_div]; apply inv_anti₀ (by norm_num); nlinarith
  set c : ℕ → ℚ_[l] := fun k => (-1) ^ k / (k + 1) with hc
  have hs := ((log_series_hasSum Z hDataZ).sub (log_series_hasSum W hW)).sub
    (hasSum_ite_eq (0 : ℕ) (Z - W))
  intro a b
  have hs' := Pi.hasSum.mp (Pi.hasSum.mp hs a) b
  refine le_of_tendsto' ((continuous_norm.tendsto _).comp hs'.tendsto_sum_nat) fun n => ?_
  simp only [Function.comp]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp; positivity
  · rw [if_neg hk.ne', sub_zero, ← smul_sub, Matrix.smul_apply, smul_eq_mul, norm_mul]
    have hNormLe31 : ‖c k‖ ≤ (k : ℝ) + 1 := by
      simp only [hc]
      rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have := norm_inv_natCast_le l (k + 1) (Nat.succ_pos k)
      exact (le_of_eq (by push_cast; ring)).trans (this.trans_eq (by push_cast; ring))
    have hd := entry_norm_pow_sub_pow_le Z W hr0 hδ hDataZ hW hZW k a b
    calc ‖c k‖ * ‖(Z ^ (k + 1) - W ^ (k + 1)) a b‖ ≤ ((k : ℝ) + 1) * (r ^ k * δ) :=
          mul_le_mul hNormLe31 hd (norm_nonneg _) (by positivity)
      _ ≤ ((k : ℝ) + 1) * ((1 / 4 : ℝ) ^ k * δ) := by gcongr
      _ = (((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k) * δ := by ring
      _ ≤ (1 / 2) * δ := by gcongr; exact succ_mul_quarter_pow_le_half k hk
      _ = δ / 2 := by ring

theorem mem_adjoin_log_holds : MemAdjoinOfLog := by
  intro l _ ι _ _ g A h
  have hl : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  set r : ℝ := ((l : ℝ) ^ 2)⁻¹ with hrDef2
  have hr0 : 0 ≤ r := by positivity
  set X := g - 1 with hXDef13
  have hX : ∀ i j, ‖X i j‖ ≤ r := h.1
  set T : Matrix ι ι ℚ_[l] → Matrix ι ι ℚ_[l] :=
    fun Z => ∑' k : ℕ, ((-1) ^ k / (k + 1) : ℚ_[l]) • Z ^ (k + 1) with hT
  have hTXEqA : T X = A := (log_series_hasSum X hX).unique h.2
  set S := Algebra.adjoin ℚ_[l] ({A} : Set (Matrix ι ι ℚ_[l])) with hS
  have hClosed4 : IsClosed (Subalgebra.toSubmodule S : Set (Matrix ι ι ℚ_[l])) :=
    Submodule.closed_of_finiteDimensional _
  have hAMem : A ∈ S := Algebra.self_mem_adjoin_singleton _ _
  have hTS : ∀ Z, (∀ i j, ‖Z i j‖ ≤ r) → Z ∈ S → T Z ∈ S := by
    intro Z hDataZ hZS
    exact hClosed4.mem_of_tendsto (log_series_hasSum Z hDataZ).tendsto_sum_nat
      (Eventually.of_forall fun n => S.sum_mem fun k _ => S.smul_mem (S.pow_mem hZS _) _)
  set F : Matrix ι ι ℚ_[l] → Matrix ι ι ℚ_[l] := fun Z => A + Z - T Z with hF
  have hFixed : F X = X := by simp only [hF, hTXEqA]; abel
  have key : ∀ n : ℕ, F^[n] 0 ∈ S ∧ ∀ i j, ‖(F^[n] 0 - X) i j‖ ≤ r * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨S.zero_mem, fun i j => ?_⟩
      simpa using hX i j
    | succ n ih =>
      obtain ⟨hmem, hb⟩ := ih
      set Z := F^[n] 0 with hZDef
      have hDataZ : ∀ i j, ‖Z i j‖ ≤ r := by
        intro i j
        have : Z i j = (Z - X) i j + X i j := by simp
        rw [this]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hb i j).trans ?_) (hX i j))
        calc r * (1 / 2) ^ n ≤ r * 1 := by
              gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
          _ = r := mul_one r
      rw [Function.iterate_succ_apply']
      refine ⟨S.sub_mem (S.add_mem hAMem hmem) (hTS Z hDataZ hmem), fun i j => ?_⟩
      have hc := log_sub_linear_error_le Z X (by positivity) hDataZ hX hb i j
      have he : (F Z - X) = -((T Z - T X) - (Z - X)) := by
        simp only [hF]; rw [hTXEqA]; abel
      rw [he, Matrix.neg_apply, norm_neg]
      refine hc.trans_eq ?_
      ring
  have htend : Tendsto (fun n => F^[n] 0) atTop (nhds X) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => r * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul r
      rwa [mul_zero] at this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    have := (key n).2 a b
    rwa [Matrix.sub_apply] at this
  have hXMem : X ∈ S := hClosed4.mem_of_tendsto htend (Eventually.of_forall fun n => (key n).1)
  have : g = X + 1 := by rw [hXDef13, sub_add_cancel]
  rw [this]
  exact S.add_mem hXMem S.one_mem

theorem padic_log_package_of_discriminant (hNonzero : LogSpanDiscriminantBound) : LogarithmExistence := padic_log_package_of_adjoin mem_adjoin_log_holds hNonzero

theorem tendsto_prod_pow_eq_sum_logs {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l])) (hL : ∀ p ∈ L, IsMatrixLogarithm p.1 p.2) :
    Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • ((L.map fun p => p.1 ^ l ^ k).prod - 1))
      atTop (nhds (L.map Prod.snd).sum) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp : IsMatrixLogarithm p.1 p.2 := hL p (List.mem_cons_self)
    have ih' := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    set c : ℕ → ℚ_[l] := fun k => (l : ℚ_[l]) ^ k with hc
    have hc0 : ∀ k, c k ≠ 0 := fun k =>
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
    set Y : ℕ → Matrix ι ι ℚ_[l] := fun k => (c k)⁻¹ • (p.1 ^ l ^ k - 1) with hY
    set Q : ℕ → Matrix ι ι ℚ_[l] := fun k => (c k)⁻¹ • ((L.map fun p => p.1 ^ l ^ k).prod - 1)
      with hQ
    have hYTendsto : Tendsto Y atTop (nhds p.2) := tendsto_of_isMatrixLogarithm p.1 p.2 hp
    have hct : Tendsto c atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun k => ‖c k‖) = fun k => ((l : ℝ) ^ k)⁻¹ := by
        funext k; simp only [hc]; rw [Padic.norm_p_pow, zpow_neg, zpow_natCast]
      rw [this]
      exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
        (by exact_mod_cast (Fact.out : l.Prime).one_lt))
    have hExpand20 : ∀ k, (c k)⁻¹ • (((p :: L).map fun p => p.1 ^ l ^ k).prod - 1) =
        Y k + Q k + c k • (Y k * Q k) := by
      intro k
      have h1 : p.1 ^ l ^ k = 1 + c k • Y k := by
        simp only [hY]; rw [smul_smul, mul_inv_cancel₀ (hc0 k), one_smul, add_sub_cancel]
      have h2 : (L.map fun p => p.1 ^ l ^ k).prod = 1 + c k • Q k := by
        simp only [hQ]; rw [smul_smul, mul_inv_cancel₀ (hc0 k), one_smul, add_sub_cancel]
      rw [List.map_cons, List.prod_cons, h1, h2]
      have e : ∀ (a : ℚ_[l]) (U V : Matrix ι ι ℚ_[l]),
          (1 + a • U) * (1 + a • V) - 1 = a • (U + V + a • (U * V)) := by
        intro a U V
        simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, smul_add, smul_smul]
        abel
      rw [e (c k) (Y k) (Q k), smul_smul, inv_mul_cancel₀ (hc0 k), one_smul]
    have hlim : Tendsto (fun k => Y k + Q k + c k • (Y k * Q k)) atTop
        (nhds (p.2 + (L.map Prod.snd).sum + (0 : ℚ_[l]) • (p.2 * (L.map Prod.snd).sum))) :=
      (hYTendsto.add ih').add (hct.smul (hYTendsto.mul ih'))
    rw [zero_smul, add_zero] at hlim
    rw [List.map_cons, List.sum_cons]
    refine hlim.congr fun k => ?_
    rw [hExpand20 k]

end PureShimura2.BinaryPolynomial2
