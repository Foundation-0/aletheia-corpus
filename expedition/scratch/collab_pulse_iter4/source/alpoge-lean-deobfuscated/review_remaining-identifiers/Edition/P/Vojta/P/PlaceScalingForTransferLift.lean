/- Reading edition
Defines per-place rational scaling factors, 1/M² at the infinite place and prime powers at
primes up to n, bounds their total log norm, and lifts transfer witnesses through them.
-/

module
public import P.Vojta.C.CutWeightAndSizedElementBasics

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.FirstIntegralVolumeAssembly
open Matrix ArithmeticCore.V.AbcCriteria
open Fintype (card)

def placeScale (n M : ℕ) (w : Option Nat.Primes) : ℚ :=
  w.elim (1 / (M : ℚ) ^ 2) fun q => if (q : ℕ) ≤ n then ((q : ℕ) : ℚ) ^ (Nat.log q (M ^ 2) + 2) else 1

theorem placeScale_ne_zero (n M : ℕ) (hM : 1 ≤ M) (w : Option Nat.Primes) : placeScale n M w ≠ 0 := by
  rcases w with _ | q
  · have : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    simp [placeScale, this]
  · have : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
    simp only [placeScale, Option.elim]
    split_ifs <;> simp [this]

private def primesUpTo (n : ℕ) : Finset Nat.Primes := (Finset.range (n + 1)).subtype Nat.Prime

private theorem mem_primesUpTo {n : ℕ} {q : Nat.Primes} : q ∈ primesUpTo n ↔ (q : ℕ) ≤ n := by
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

private def relevantPlaces (n : ℕ) : Finset (Option Nat.Primes) :=
  insert none ((primesUpTo n).map Function.Embedding.some)

private theorem mem_relevantPlaces_of_ne_one {n M : ℕ} {w : Option Nat.Primes} (h : placeScale n M w ≠ 1) :
    w ∈ relevantPlaces n := by
  rcases w with _ | q
  · simp [relevantPlaces]
  · have hq : (q : ℕ) ≤ n := by
      by_contra hq
      exact h (by simp [placeScale, hq])
    simp [relevantPlaces, mem_primesUpTo, hq]

theorem placeScale_support_finite (n M : ℕ) : (Function.support fun w => placeScale n M w - 1).Finite := by
  refine (relevantPlaces n).finite_toSet.subset fun w hw => mem_relevantPlaces_of_ne_one (M := M) ?_
  intro h
  exact hw (by simp [h])

private theorem place_norm_one (w : Option Nat.Primes) : placeNorm w 1 = 1 := by
  rcases w with _ | q <;> simp [placeNorm]

private theorem padic_norm_prime_pow_eq_inv_pow (q : ℕ) [Fact q.Prime] (k : ℕ) : padicNorm q ((q : ℚ) ^ k) = ((q : ℚ) ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]

private theorem card_primesUpTo_le (n : ℕ) : (primesUpTo n).card ≤ n + 1 :=
  calc (primesUpTo n).card = ((Finset.range (n + 1)).filter Nat.Prime).card := Finset.card_subtype _ _
    _ ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
    _ = n + 1 := Finset.card_range _

private theorem log_placeNorm_placeScale_prime_ge {n M : ℕ} (hM : 1 ≤ M) {q : Nat.Primes} (hq : (q : ℕ) ≤ n) :
    -(2 * Real.log M + 2 * Real.log (n + 1)) ≤ Real.log (placeNorm (some q) (placeScale n M (some q))) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  set m := Nat.log q (M ^ 2)
  have hOneLt6 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  have hValEq14 : Real.log (placeNorm (some q) (placeScale n M (some q))) = -((m + 2 : ℕ) * Real.log (q : ℕ)) := by
    simp only [placeNorm, placeScale, Option.elim, hq, ↓reduceIte, padic_norm_prime_pow_eq_inv_pow]
    push_cast
    rw [Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hPowLeSq : ((q : ℕ) : ℝ) ^ m ≤ (M : ℝ) ^ 2 := by
    exact_mod_cast Nat.pow_log_le_self (q : ℕ) (pow_ne_zero 2 (by omega : M ≠ 0))
  have hm : (m : ℝ) * Real.log (q : ℕ) ≤ 2 * Real.log M := by
    have := Real.log_le_log (by positivity) hPowLeSq
    rwa [Real.log_pow, Real.log_pow] at this
  have hlq : Real.log (q : ℕ) ≤ Real.log (n + 1) :=
    Real.log_le_log (by linarith) (by exact_mod_cast (show (q : ℕ) ≤ n + 1 by omega))
  rw [hValEq14]
  push_cast
  linarith

theorem sum_log_placeNorm_placeScale_ge (n M : ℕ) (hM : 1 ≤ M) :
    -((n + 2) * (2 * Real.log M + 2 * Real.log (n + 1))) ≤ ∑ᶠ w, Real.log (placeNorm w (placeScale n M w)) := by
  set T := 2 * Real.log M + 2 * Real.log (n + 1)
  have hLogMNonneg : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hln : 0 ≤ Real.log (n + 1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hsub : (Function.support fun w => Real.log (placeNorm w (placeScale n M w))) ⊆ ↑(relevantPlaces n) := by
    intro w hw
    refine mem_relevantPlaces_of_ne_one (M := M) fun h => hw ?_
    simp [h, place_norm_one]
  rw [finsum_eq_sum_of_support_subset _ hsub, relevantPlaces, Finset.sum_insert (by simp), Finset.sum_map]
  have hnone : Real.log (placeNorm none (placeScale n M none)) = -(2 * Real.log M) := by
    simp only [placeNorm, placeScale, Option.elim]
    push_cast
    rw [abs_of_nonneg (by positivity), one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hsum : ((primesUpTo n).card : ℝ) * (-T) ≤
      ∑ q ∈ primesUpTo n, Real.log (placeNorm (Function.Embedding.some q) (placeScale n M (Function.Embedding.some q))) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun q hq => log_placeNorm_placeScale_prime_ge hM (mem_primesUpTo.1 hq)
  have hcard : ((primesUpTo n).card : ℝ) * T ≤ (n + 1) * T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_primesUpTo_le n) (by positivity)
  rw [hnone]
  nlinarith

private theorem place_norm_mul4 (w : Option Nat.Primes) (s t : ℚ) : placeNorm w (s * t) = placeNorm w s * placeNorm w t := by
  rcases w with _ | q
  · simp [placeNorm, abs_mul]
  · simp [placeNorm, padicNorm.mul]

section Prime
variable (q : Nat.Primes) [Fact (q : ℕ).Prime]

private theorem placeNorm_prime_self : placeNorm (some q) (q : ℕ) = (((q : ℕ) : ℝ))⁻¹ := by
  simp [placeNorm, padicNorm.padicNorm_p_of_prime]

omit [Fact (q : ℕ).Prime] in
private theorem placeNorm_le_one_of_padicVal_nonneg {t : ℚ} (h : 0 ≤ padicValRat q t) : placeNorm (some q) t ≤ 1 := by
  by_cases ht : t = 0
  · simp [placeNorm, ht]
  simp only [placeNorm, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht]
  have hq : (1 : ℚ) ≤ (q : ℕ) := by exact_mod_cast q.2.one_lt.le
  exact_mod_cast zpow_le_one_of_nonpos₀ hq (neg_nonpos.2 h)

private theorem placeNorm_eq_pow_padicVal {t : ℚ} (ht : t ≠ 0) : placeNorm (some q) t = placeNorm (some q) (q : ℕ) ^ padicValRat q t := by
  rw [placeNorm_prime_self]
  simp only [placeNorm, Option.elim]
  rw [padicNorm.eq_zpow_of_nonzero ht, _root_.inv_zpow']
  push_cast
  rfl

private theorem padicVal_nonneg_of_placeNorm_mul_lt_one {t : ℚ} (h : placeNorm (some q) ((q : ℕ) * t) < 1) : 0 ≤ padicValRat q t := by
  by_cases ht : t = 0
  · simp [ht]
  have hQNeZero13 : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  rw [placeNorm_eq_pow_padicVal q (mul_ne_zero hQNeZero13 ht), placeNorm_prime_self, padicValRat.mul hQNeZero13 ht, padicValRat.self q.2.one_lt] at h
  have hOneLt6 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [_root_.inv_zpow'] at h
  have := (zpow_lt_one_iff_right₀ hOneLt6).1 h
  omega

omit [Fact (q : ℕ).Prime] in
private theorem one_le_placeNorm_mul_nat {j : ℕ} (hj : j ≠ 0) : 1 ≤ placeNorm (some q) j * (j : ℝ) := by
  have hQNeZero13 : (0 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.pos
  have hle : ((q : ℕ) : ℚ) ^ padicValNat q j ≤ j := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj) pow_padicValNat_dvd
  have key : (1 : ℚ) ≤ padicNorm q j * j := by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hj), ← padicValRat_of_nat, _root_.zpow_neg, zpow_natCast,
      inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    exact hle
  simp only [placeNorm, Option.elim]
  exact_mod_cast key

end Prime

theorem transfer_witness_lift_scaled (hP : stages2.ProductFormulaProperties) (hB : RationalLogTangentMatrixBounds) {𝒢 : Germ ℚ} {n M : ℕ} (hM : 1 ≤ M)
    {ι μ κ β : Type} [Fintype ι] [Fintype μ] [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K) (f : μ → 𝒢.K)
    (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (hξ : ∀ l, 𝒢.z.val (ξ l) ≠ 0)
    (hf : ∀ l, 𝒢.z.val (f l) ≠ 0) (h : 𝒢.canTransfer n M ξ f v u) (w : Option Nat.Primes) (y : β → ℚ)
    (hy : WittCoeffFiltrationBound2 w 1 (𝒢.z.val ∘ f) (y ᵥ* 𝒢.derivationEvalMatrix u f)) :
    ∃ y' : κ → ℚ, WittCoeffFiltrationBound2 w 1 (𝒢.z.val ∘ ξ) (y' ᵥ* 𝒢.derivationEvalMatrix v ξ + (placeScale n M w • y) ᵥ* 𝒢.derivationEvalMatrix u ξ) := by
  classical
  have hcast : ∀ C : β → ℚ, (Rat.cast ∘ C : β → ℚ) = C := fun C => funext fun _ => Rat.cast_id _
  obtain ⟨-, hBf⟩ := hB μ (𝒢.z.val ∘ f) hf
  obtain ⟨-, hBound⟩ := hB ι (𝒢.z.val ∘ ξ) hξ
  have hMPos : (0 : ℝ) < M := by exact_mod_cast hM
  rcases w with _ | q
  ·
    have hw := h (stages2.stageFactor none) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hj : ∀ j : ℕ, j ≠ 0 → 1 ≤ placeNorm none j * (j : ℝ) ^ 1 := by
      intro j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
      simp only [placeNorm, Option.elim, Rat.cast_natCast, pow_one]
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    obtain ⟨C', hC'⟩ := hw.1 1 hj (fun l => hy l)
    · refine ⟨((M : ℚ) ^ 2)⁻¹ • C', (hBound none 1 _).2 fun l => ?_⟩
      have hs : placeScale n M none = ((M : ℚ) ^ 2)⁻¹ := by simp [placeScale]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, place_norm_mul4]
      have hValEq14 : placeNorm none ((M : ℚ) ^ 2)⁻¹ = ((M : ℝ) ^ 2)⁻¹ := by simp [placeNorm]
      rw [hValEq14, inv_mul_le_iff₀ (by positivity), mul_one]
      simpa using hC' l
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hQNeZero13 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
  by_cases hQLe21 : (q : ℕ) ≤ n
  ·
    set m := Nat.log q (M ^ 2)
    have hw := h (stages2.stageFactor (some q)) (((q : ℕ) : ℚ) • y)
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have ha : ∀ l, placeNorm (some q) (((((q : ℕ) : ℚ) • y) ᵥ* 𝒢.derivationEvalMatrix u f) l / 𝒢.z.val (f l)) ≤ 1 := by
      intro l
      have hl := ((hBf (some q) 1 _).1 hy l).2
      simp only [Option.elim] at hl
      rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, place_norm_mul4, placeNorm_prime_self, inv_mul_le_iff₀ hQNeZero13,
        mul_one]
      exact hl
    obtain ⟨C', hC'⟩ := hw.1 1 (fun j hj => by simpa using one_le_placeNorm_mul_nat q hj) ha
    · refine ⟨(((q : ℕ) : ℚ) ^ (m + 1)) • C', (hBound (some q) 1 _).2 fun l => ?_⟩
      have hs : placeScale n M (some q) • y = (((q : ℕ) : ℚ) ^ (m + 1)) • (((q : ℕ) : ℚ) • y) := by
        rw [smul_smul, ← pow_succ]
        simp [placeScale, hQLe21, m]
      rw [hs, smul_vecMul, smul_vecMul, ← smul_add, Pi.smul_apply, smul_eq_mul, mul_div_assoc, place_norm_mul4]
      have hValEq14 : placeNorm (some q) (((q : ℕ) : ℚ) ^ (m + 1)) = ((((q : ℕ) : ℝ)) ^ (m + 1))⁻¹ := by
        simp [placeNorm, padic_norm_prime_pow_eq_inv_pow]
      have hlt : (M : ℝ) ^ 2 < ((q : ℕ) : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self q.2.one_lt (M ^ 2)
      rw [hValEq14, inv_mul_le_iff₀ (by positivity), mul_one]
      exact (hC' l).trans hlt.le
  ·
    have hqn' : n < (q : ℕ) := by omega
    have hs : placeScale n M (some q) = 1 := by simp [placeScale, hQLe21]
    rw [hs, one_smul]
    obtain ⟨c, hc0, hc⟩ := hy
    have hw := h (stages2.stageFactor (some q)) y
    simp only [hcast, Rat.cast_id, hP.1] at hw
    have hlt : placeNorm (some q) (q : ℕ) < 1 := by
      rw [placeNorm_prime_self]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt)
    obtain ⟨C', hC'⟩ := (hw.2 q q.2 hqn' (hP.2.1 q) hlt).2 c (placeNorm_le_one_of_padicVal_nonneg q hc0)
      fun l => ⟨padicValRat q (𝒢.z.val (f l)), placeNorm_eq_pow_padicVal q (hf l), placeNorm_le_one_of_padicVal_nonneg q (hc l)⟩
    exact ⟨C', c, hc0, fun l => padicVal_nonneg_of_placeNorm_mul_lt_one q ((hC' l).2 _ (placeNorm_eq_pow_padicVal q (hξ l)))⟩

end ArithmeticCore.V.AtlasAssembly.FirstIntegralVolumeAssembly
