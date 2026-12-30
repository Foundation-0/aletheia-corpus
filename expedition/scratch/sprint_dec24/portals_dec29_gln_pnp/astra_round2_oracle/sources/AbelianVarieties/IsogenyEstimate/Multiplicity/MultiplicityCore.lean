import Mathlib
import AbelianVarieties.IsogenyEstimate.Multiplicity.GenericPointStatements
import AbelianVarieties.IsogenyEstimate.Multiplicity.MatrixSeries
import AbelianVarieties.IsogenyEstimate.Multiplicity.MatrixEntries
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.DerivationSeries

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M.GenericPointDerivations

open MvPolynomial IsogenyEstimate IsogenyEstimate.M IsogenyEstimate.M.MatrixSeries

noncomputable section

section Val
variable {K : Type} [Field K] (nu : AddValuation K (WithTop ℤ))

def HasValueAtLeast (k : ℤ) (x : K) : Prop := ((k : ℤ) : WithTop ℤ) ≤ nu x

theorem ge_zero (k : ℤ) : HasValueAtLeast nu k 0 := by simp [HasValueAtLeast]

theorem ge_add {k : ℤ} {x y : K} (hx : HasValueAtLeast nu k x) (hy : HasValueAtLeast nu k y) : HasValueAtLeast nu k (x + y) :=
  nu.map_le_add hx hy

theorem ge_neg {k : ℤ} {x : K} (hx : HasValueAtLeast nu k x) : HasValueAtLeast nu k (-x) := by
  unfold HasValueAtLeast; rwa [nu.map_neg]

theorem ge_sub {k : ℤ} {x y : K} (hx : HasValueAtLeast nu k x) (hy : HasValueAtLeast nu k y) : HasValueAtLeast nu k (x - y) := by
  rw [sub_eq_add_neg]; exact ge_add nu hx (ge_neg nu hy)

theorem ge_mul {a b : ℤ} {x y : K} (hx : HasValueAtLeast nu a x) (hy : HasValueAtLeast nu b y) : HasValueAtLeast nu (a + b) (x * y) := by
  unfold HasValueAtLeast at *; rw [nu.map_mul, WithTop.coe_add]; exact add_le_add hx hy

theorem ge_mono {a b : ℤ} {x : K} (hab : a ≤ b) (hx : HasValueAtLeast nu b x) : HasValueAtLeast nu a x :=
  le_trans (by exact_mod_cast hab) hx

theorem ge_sum {ι : Type} (s : Finset ι) (f : ι → K) (k : ℤ) (h : ∀ i ∈ s, HasValueAtLeast nu k (f i)) :
    HasValueAtLeast nu k (∑ i ∈ s, f i) :=
  AddValuation.map_le_sum nu h

theorem ge_pow {a : ℤ} {x : K} (hx : HasValueAtLeast nu a x) (n : ℕ) : HasValueAtLeast nu (n * a) (x ^ n) := by
  induction n with
  | zero => simp [HasValueAtLeast]
  | succ n ih =>
    rw [pow_succ]
    have := ge_mul nu ih hx
    convert this using 2; push_cast; ring

theorem ge_one : HasValueAtLeast nu 0 (1 : K) := by simp [HasValueAtLeast]

theorem ge_of_eq {k : ℤ} {x y : K} (h : x = y) (hy : HasValueAtLeast nu k y) : HasValueAtLeast nu k x := h ▸ hy

end Val

section Ev
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem ge_rat (c : ℚ) : HasValueAtLeast nu 0 (algebraMap ℚ K c) := by
  by_cases hc : c = 0
  · simp [hc, HasValueAtLeast]
  · unfold HasValueAtLeast; rw [hQ c hc]; simp

theorem ge_aeval {y : Fin 5 → K} (hy : ∀ i, HasValueAtLeast nu 0 (y i)) (p : FiveVariablePolynomialRing ℚ) : HasValueAtLeast nu 0 (aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact ge_rat nu hQ a
  | add p q hp hq => rw [map_add]; exact ge_add nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using ge_mul nu hp (hy n)

omit hQ in
def ev (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (FiveVariablePolynomialRing ℚ)) : K :=
  ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * t ^ j

theorem ge_ev {y : Fin 5 → K} (hy : ∀ i, HasValueAtLeast nu 0 (y i)) {t : K} (ht : HasValueAtLeast nu 0 t) (μ : ℕ)
    (u : PowerSeries (FiveVariablePolynomialRing ℚ)) : HasValueAtLeast nu 0 (ev y t μ u) := by
  refine ge_sum nu _ _ 0 fun j _ => ?_
  simpa using ge_mul nu (ge_aeval nu hQ hy _) (by simpa using ge_pow nu ht j)

omit hQ in
theorem ev_add (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (FiveVariablePolynomialRing ℚ)) :
    ev y t μ (u + v) = ev y t μ u + ev y t μ v := by
  simp [ev, add_mul, Finset.sum_add_distrib]

omit hQ in
theorem ev_sub (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (FiveVariablePolynomialRing ℚ)) :
    ev y t μ (u - v) = ev y t μ u - ev y t μ v := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

omit hQ in
theorem ev_C (y : Fin 5 → K) (t : K) (μ : ℕ) (b : FiveVariablePolynomialRing ℚ) :
    ev y t μ (PowerSeries.C b) = aeval y b := by
  unfold ev
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [PowerSeries.coeff_C, hj]
  · simp

omit hQ in
theorem ev_mul_C (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (FiveVariablePolynomialRing ℚ)) (b : FiveVariablePolynomialRing ℚ) :
    ev y t μ (u * PowerSeries.C b) = ev y t μ u * aeval y b := by
  simp only [ev, PowerSeries.coeff_mul_C, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

omit hQ in
theorem ev_eq_eval₂ (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (FiveVariablePolynomialRing ℚ)) :
    ev y t μ u = (PowerSeries.trunc (μ + 1) u).eval₂ (aeval y).toRingHom t := by
  rw [Polynomial.eval₂_eq_sum_range' _ (PowerSeries.natDegree_trunc_lt u μ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hj)]
  rfl

theorem ge_eval₂ {y : Fin 5 → K} (hy : ∀ i, HasValueAtLeast nu 0 (y i)) {t : K} (ht : HasValueAtLeast nu 0 t)
    (r : Polynomial (FiveVariablePolynomialRing ℚ)) : HasValueAtLeast nu 0 (r.eval₂ (aeval y).toRingHom t) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine ge_sum nu _ _ 0 fun j _ => ?_
  simpa using ge_mul nu (ge_aeval nu hQ hy (r.coeff j)) (by simpa using ge_pow nu ht j)

theorem ev_mul {y : Fin 5 → K} (hy : ∀ i, HasValueAtLeast nu 0 (y i)) {t : K} (ht : HasValueAtLeast nu 1 t) (μ : ℕ)
    (u v : PowerSeries (FiveVariablePolynomialRing ℚ)) :
    HasValueAtLeast nu (μ + 1) (ev y t μ (u * v) - ev y t μ u * ev y t μ v) := by
  have ht0 : HasValueAtLeast nu 0 t := ge_mono nu (by norm_num) ht
  set p := PowerSeries.trunc (μ + 1) u * PowerSeries.trunc (μ + 1) v
  have h1 : ev y t μ (u * v) = (PowerSeries.trunc (μ + 1) (p : PowerSeries (FiveVariablePolynomialRing ℚ))).eval₂
      (aeval y).toRingHom t := by
    rw [ev_eq_eval₂, ← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul]
  have h2 : ev y t μ u * ev y t μ v = p.eval₂ (aeval y).toRingHom t := by
    rw [ev_eq_eval₂, ev_eq_eval₂, Polynomial.eval₂_mul]
  have hdvd : (Polynomial.X ^ (μ + 1) : Polynomial (FiveVariablePolynomialRing ℚ)) ∣
      PowerSeries.trunc (μ + 1) (p : PowerSeries (FiveVariablePolynomialRing ℚ)) - p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  rw [h1, h2, ← Polynomial.eval₂_sub, hr, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have := ge_mul nu (ge_pow nu ht (μ + 1)) (ge_eval₂ nu hQ hy ht0 r)
  refine ge_mono nu (le_of_eq ?_) this
  push_cast; ring

end Ev

section Ser

theorem exists_ringHom_eq_eser : ∃ Φ : FiveVariablePolynomialRing ℚ →+* PowerSeries (FiveVariablePolynomialRing ℚ), ∀ b, Φ b = ExpDerivationSeries b := by
  obtain ⟨⟨Φ, hΦ⟩, _⟩ := IsogenyEstimate.G.G3i_holds (FiveVariablePolynomialRing ℚ) (FiveVariablePolynomialRing ℚ) ((D ℚ).restrictScalars ℤ) (RingHom.id _)
  exact ⟨Φ, fun b => (hΦ b).trans rfl⟩

theorem expDerivationSeries_add (b c : FiveVariablePolynomialRing ℚ) : ExpDerivationSeries (b + c) = ExpDerivationSeries b + ExpDerivationSeries c := by
  obtain ⟨Φ, hΦ⟩ := exists_ringHom_eq_eser; rw [← hΦ, ← hΦ, ← hΦ, map_add]

theorem eser_map_mul (b c : FiveVariablePolynomialRing ℚ) : ExpDerivationSeries (b * c) = ExpDerivationSeries b * ExpDerivationSeries c := by
  obtain ⟨Φ, hΦ⟩ := exists_ringHom_eq_eser; rw [← hΦ, ← hΦ, ← hΦ, map_mul]

theorem eser_map_C (a : ℚ) : ExpDerivationSeries (C a) = PowerSeries.C (C a) := by
  ext j
  cases j with
  | zero => simp [ExpDerivationSeries]
  | succ j =>
    have h0 : D ℚ (C a : FiveVariablePolynomialRing ℚ) = 0 := by
      rw [show (C a : FiveVariablePolynomialRing ℚ) = algebraMap ℚ (FiveVariablePolynomialRing ℚ) a from rfl, Derivation.map_algebraMap]
    simp only [ExpDerivationSeries, PowerSeries.coeff_mk, Function.iterate_succ_apply, h0,
      Function.iterate_fixed (map_zero (D ℚ)), smul_zero, PowerSeries.coeff_C]
    simp

theorem iterate_derivation_relation_eq_mul (j : ℕ) : ∃ c : FiveVariablePolynomialRing ℚ, (D ℚ)^[j] (r0 ℚ) = c * r0 ℚ := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (-2 * VariableA ℚ * (2 * VariableL ℚ - 1)) + D ℚ c, ?_⟩
    rw [Function.iterate_succ_apply', hc, Derivation.leibniz, M1e_holds ℚ, smul_eq_mul, smul_eq_mul]
    ring

end Ser

section Cong
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem ge_ev_eser_sub_aeval_of_X {y q : Fin 5 → K} (hy : ∀ i, HasValueAtLeast nu 0 (y i)) (hq : ∀ i, HasValueAtLeast nu 0 (q i)) {t : K}
    (ht : HasValueAtLeast nu 1 t) (μ : ℕ) (hg : ∀ i, HasValueAtLeast nu (μ + 1) (ev y t μ (ExpDerivationSeries (X i)) - q i)) (b : FiveVariablePolynomialRing ℚ) :
    HasValueAtLeast nu (μ + 1) (ev y t μ (ExpDerivationSeries b) - aeval q b) := by
  have ht0 : HasValueAtLeast nu 0 t := ge_mono nu (by norm_num) ht
  induction b using MvPolynomial.induction_on with
  | C a => rw [eser_map_C, ev_C, aeval_C, aeval_C, sub_self]; exact ge_zero nu _
  | add p r hp hr =>
    rw [expDerivationSeries_add, ev_add, map_add, add_sub_add_comm]; exact ge_add nu hp hr
  | mul_X p n hp =>
    rw [eser_map_mul, map_mul, aeval_X]
    have e : ev y t μ (ExpDerivationSeries p * ExpDerivationSeries (X n)) - aeval q p * q n =
        (ev y t μ (ExpDerivationSeries p * ExpDerivationSeries (X n)) - ev y t μ (ExpDerivationSeries p) * ev y t μ (ExpDerivationSeries (X n))) +
        ev y t μ (ExpDerivationSeries p) * (ev y t μ (ExpDerivationSeries (X n)) - q n) + q n * (ev y t μ (ExpDerivationSeries p) - aeval q p) := by
      ring
    rw [e]
    refine ge_add nu (ge_add nu (ev_mul nu hQ hy ht μ _ _) ?_) ?_
    · simpa using ge_mul nu (ge_ev nu hQ hy ht0 μ (ExpDerivationSeries p)) (hg n)
    · simpa using ge_mul nu (hq n) hp

omit hQ in
theorem ev_eser_X_zero (y : Fin 5 → K) (t : K) (μ : ℕ) (hμ : 1 ≤ μ) :
    ev y t μ (ExpDerivationSeries (X 0)) = y 0 + t := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 1 := ⟨μ - 1, by omega⟩
  have hD : D ℚ (X 0 : FiveVariablePolynomialRing ℚ) = 1 := D_l ℚ
  have h2 : ∀ j, (D ℚ)^[j + 2] (X 0 : FiveVariablePolynomialRing ℚ) = 0 := by
    intro j
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD, (D ℚ).map_one_eq_zero,
      Function.iterate_fixed (map_zero (D ℚ))]
  unfold ev
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [ExpDerivationSeries, PowerSeries.coeff_mk, h2, smul_zero, map_zero, zero_mul, Finset.sum_const_zero]
  simp [hD]; ring

theorem ge_ev_eser_sub_aeval_of_last_three {y q : Fin 5 → K} (hy : ∀ i, HasValueAtLeast nu 0 (y i)) (hq : ∀ i, HasValueAtLeast nu 0 (q i)) {t : K}
    (ht : HasValueAtLeast nu 1 t) (μ : ℕ) (hμ : 1 ≤ μ) (hq0 : q 0 = y 0 + t)
    (hry : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), HasValueAtLeast nu (μ + 1) (ev y t μ (ExpDerivationSeries (X i)) - q i))
    (b : FiveVariablePolynomialRing ℚ) : HasValueAtLeast nu (μ + 1) (ev y t μ (ExpDerivationSeries b) - aeval q b) := by
  have ht0 : HasValueAtLeast nu 0 t := ge_mono nu (by norm_num) ht
  set e1 := ev y t μ (ExpDerivationSeries (X 1)) with he1
  have hr0 : ∀ z : Fin 5 → K, aeval z (r0 ℚ) = 2 * z 0 * (z 0 - 1) * z 1 - 1 := by
    intro z; simp [r0, VariableL, VariableA]
  have hev0 : ev y t μ (ExpDerivationSeries (r0 ℚ)) = 0 := by
    unfold ev
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨c, hc⟩ := iterate_derivation_relation_eq_mul j
    simp [ExpDerivationSeries, PowerSeries.coeff_mk, hc, map_smul, map_mul, hr0, hry]
  have step : ∀ q' : Fin 5 → K, (∀ i, HasValueAtLeast nu 0 (q' i)) → q' 0 = q 0 →
      (∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), q' i = q i) →
      HasValueAtLeast nu (μ + 1) (e1 - q' 1) → ∀ b : FiveVariablePolynomialRing ℚ, HasValueAtLeast nu (μ + 1) (ev y t μ (ExpDerivationSeries b) - aeval q' b) := by
    intro q' hq' h0 h234 h1
    refine ge_ev_eser_sub_aeval_of_X nu hQ hy hq' ht μ fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [ev_eser_X_zero y t μ hμ, h0, hq0, sub_self]; exact ge_zero nu _
    · exact h1
    · show HasValueAtLeast nu _ (ev y t μ (ExpDerivationSeries (X 2)) - q' 2)
      have := hg 2 (by simp); rwa [h234 2 (by simp)]
    · show HasValueAtLeast nu _ (ev y t μ (ExpDerivationSeries (X 3)) - q' 3)
      have := hg 3 (by simp); rwa [h234 3 (by simp)]
    · show HasValueAtLeast nu _ (ev y t μ (ExpDerivationSeries (X 4)) - q' 4)
      have := hg 4 (by simp); rwa [h234 4 (by simp)]
  have hstep1 := step (Function.update q 1 e1)
    (fun i => by
      by_cases h : i = 1
      · subst h; simpa using ge_ev nu hQ hy ht0 μ (ExpDerivationSeries (X 1))
      · simpa [h] using hq i)
    (by simp) (fun i hi => by fin_cases hi <;> simp) (by simp; exact ge_zero nu _) (r0 ℚ)
  rw [hev0, zero_sub, hr0] at hstep1
  simp only [Function.update_self, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    Function.update_of_ne] at hstep1
  have h1 : HasValueAtLeast nu (μ + 1) (e1 - q 1) := by
    have := ge_neg nu (ge_mul nu (hq 1) hstep1)
    rw [zero_add] at this
    refine ge_of_eq nu ?_ this
    linear_combination (-e1) * hrq
  exact step q hq rfl (fun _ _ => rfl) h1 b

end Cong

section Der
variable {K : Type} [Field K] [CharZero K]

theorem aeval_D_X (y : Fin 5 → K) (i : Fin 5) :
    aeval y (D ℤ (X i)) = aeval y (D ℚ (X i)) := by
  fin_cases i <;> simp [D_X']

theorem aeval_V_X (y : Fin 5 → K) (m : Fin 3) (i : Fin 5) :
    aeval y (V ℤ m (X i)) = aeval y (V ℚ m (X i)) := by
  fin_cases m <;> fin_cases i <;> simp [V, e_X', h_X', ff_X_eq_vec]

theorem der_gen (d : Derivation ℚ K K) (y : Fin 5 → K) (hry : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : IsDerivationDefectVector d y n) (i : Fin 5) :
    d (y i) = d (y 0) * aeval y (D ℚ (X i)) + ∑ m : Fin 3, n m * aeval y (V ℚ m (X i)) := by
  have h2 : d (2 : K) = 0 := by have := d.map_natCast 2; simpa using this
  fin_cases i
  · simp [D_X', V, e_X', h_X', ff_X_eq_vec, Fin.sum_univ_three]
  · have h := congrArg d hry
    simp only [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub, h2, smul_eq_mul] at h
    simp [D_X', V, e_X', h_X', ff_X_eq_vec, Fin.sum_univ_three]
    linear_combination y 1 * h - d (y 1) * hry
  · have := hn 0
    simp only [indexPQR, aeval_D_X, aeval_V_X] at this
    simpa using this
  · have := hn 1
    simp only [indexPQR, aeval_D_X, aeval_V_X] at this
    simpa using this
  · have := hn 2
    simp only [indexPQR, aeval_D_X, aeval_V_X] at this
    simpa using this

theorem der_aeval (d : Derivation ℚ K K) (y : Fin 5 → K) (hry : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : IsDerivationDefectVector d y n) (b : FiveVariablePolynomialRing ℚ) :
    d (aeval y b) = d (y 0) * aeval y (D ℚ b) + ∑ m : Fin 3, n m * aeval y (V ℚ m b) := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have hc : (C a : FiveVariablePolynomialRing ℚ) = algebraMap ℚ (FiveVariablePolynomialRing ℚ) a := rfl
    rw [aeval_C, Derivation.map_algebraMap, hc]
    simp [Derivation.map_algebraMap]
  | add p r hp hr =>
    simp only [map_add, hp, hr, mul_add, Finset.sum_add_distrib]; ring
  | mul_X p i hp =>
    have hg := der_gen d y hry n hn i
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp, hg,
      Fin.sum_univ_three] at *
    ring

theorem der_ev (d : Derivation ℚ K K) (y : Fin 5 → K) (hry : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : IsDerivationDefectVector d y n) (t : K) (μ : ℕ) (u : PowerSeries (FiveVariablePolynomialRing ℚ)) :
    d (ev y t μ u) = d (y 0) * ev y t μ (coefficientwiseDerivation (D ℚ) u) +
      ∑ m : Fin 3, n m * ev y t μ (coefficientwiseDerivation (V ℚ m) u) +
      d t * (ev y t μ (PowerSeries.derivative (R := FiveVariablePolynomialRing ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ) := by
  have hA : ∀ j, d (aeval y (PowerSeries.coeff j u) * t ^ j) =
      (d (y 0) * aeval y (PowerSeries.coeff j (coefficientwiseDerivation (D ℚ) u)) +
        ∑ m : Fin 3, n m * aeval y (PowerSeries.coeff j (coefficientwiseDerivation (V ℚ m) u))) * t ^ j +
      d t * (aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1))) := by
    intro j
    rw [Derivation.leibniz, Derivation.leibniz_pow, der_aeval d y hry n hn]
    simp only [coefficientwiseDerivation, PowerSeries.coeff_mk, smul_eq_mul, nsmul_eq_mul]
    ring
  have hB : ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1)) =
      ev y t μ (PowerSeries.derivative (R := FiveVariablePolynomialRing ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ := by
    unfold ev
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one, Nat.cast_zero,
      zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hs : ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * (((x : K) + 1) * t ^ x) =
        ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * ((x : K) + 1) * t ^ x :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]; ring
  unfold ev
  rw [map_sum, Finset.sum_congr rfl fun j _ => hA j, Finset.sum_add_distrib, ← Finset.mul_sum, hB]
  simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  rfl

end Der

section Core
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

omit hQ in
theorem ev_sum (y : Fin 5 → K) (t : K) (μ : ℕ) (f : Fin 3 → PowerSeries (FiveVariablePolynomialRing ℚ)) :
    ev y t μ (∑ m, f m) = ∑ m, ev y t μ (f m) := by
  simp only [Fin.sum_univ_three, ev_add]

omit hQ in
def TruncatedSeriesMatrix (y : Fin 5 → K) (t : K) (μ : ℕ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun m k => ev y t μ (Psi m k)

theorem ge_natCast (n : ℕ) : HasValueAtLeast nu 0 (n : K) := by
  have := ge_rat nu hQ n; simpa using this

theorem valuation_truncatedSeriesMatrix_nonneg {y : Fin 5 → K} (hy : ∀ i, HasValueAtLeast nu 0 (y i)) {t : K} (ht : HasValueAtLeast nu 0 t) (μ : ℕ)
    (m k : Fin 3) : HasValueAtLeast nu 0 (TruncatedSeriesMatrix y t μ m k) := ge_ev nu hQ hy ht μ _

theorem cong_n {y q : Fin 5 → K} (hy : ∀ i, HasValueAtLeast nu 0 (y i)) (hq : ∀ i, HasValueAtLeast nu 0 (q i))
    (ht : HasValueAtLeast nu 1 (q 0 - y 0)) (hry : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      HasValueAtLeast nu (μ + 1) (ev y (q 0 - y 0) μ (ExpDerivationSeries (X i)) - q i))
    (d : Derivation ℚ K K) (e N : ℤ) (he : 0 ≤ e) (hN : 0 ≤ N)
    (hd : ∀ (k : ℤ) (f : K), HasValueAtLeast nu k f → HasValueAtLeast nu (k - e) (d f))
    (n n' : Fin 3 → K) (hn : IsDerivationDefectVector d y n) (hn' : IsDerivationDefectVector d q n') (hnb : ∀ k, HasValueAtLeast nu (-N) (n k))
    (r : Fin 3) :
    HasValueAtLeast nu (μ - e - N) (∑ m, ((TruncatedSeriesMatrix y (q 0 - y 0) μ).mulVec n m - n' m) *
      aeval q (V ℚ m (X (indexPQR r)))) := by
  set t := q 0 - y 0 with htdef
  have ht0 : HasValueAtLeast nu 0 t := ge_mono nu (by norm_num) ht
  have hq0 : q 0 = y 0 + t := by rw [htdef]; ring
  set b : FiveVariablePolynomialRing ℚ := X (indexPQR r)
  have hcong := ge_ev_eser_sub_aeval_of_last_three nu hQ hy hq ht μ hμ hq0 hry hrq hg
  have X1 := hd _ _ (hcong b)
  have hdq : ∀ f, HasValueAtLeast nu 0 f → HasValueAtLeast nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have X2 := ge_mul nu (hdq _ (hq 0)) (hcong (D ℚ b))
  have X3 : ∀ k, HasValueAtLeast nu (-N + (μ + 1)) (n k * (ev y t μ (∑ m, Psi m k * ExpDerivationSeries (V ℚ m b)) -
      ∑ m, TruncatedSeriesMatrix y t μ m k * aeval q (V ℚ m b))) := by
    intro k
    refine ge_mul nu (hnb k) ?_
    rw [ev_sum, ← Finset.sum_sub_distrib]
    refine ge_sum nu _ _ _ fun m _ => ?_
    have e : ev y t μ (Psi m k * ExpDerivationSeries (V ℚ m b)) - TruncatedSeriesMatrix y t μ m k * aeval q (V ℚ m b) =
        (ev y t μ (Psi m k * ExpDerivationSeries (V ℚ m b)) - ev y t μ (Psi m k) * ev y t μ (ExpDerivationSeries (V ℚ m b))) +
        TruncatedSeriesMatrix y t μ m k * (ev y t μ (ExpDerivationSeries (V ℚ m b)) - aeval q (V ℚ m b)) := by
      simp only [TruncatedSeriesMatrix, Matrix.of_apply]; ring
    rw [e]
    exact ge_add nu (ev_mul nu hQ hy ht μ _ _) (by simpa using ge_mul nu (valuation_truncatedSeriesMatrix_nonneg nu hQ hy ht0 μ m k) (hcong _))
  have hμc : HasValueAtLeast nu 0 ((μ : K) + 1) := by
    have := ge_natCast nu hQ (μ + 1); push_cast at this; exact this
  have X4 : HasValueAtLeast nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (ExpDerivationSeries b)) * t ^ μ)) :=
    ge_mul nu (hdq _ ht0) (ge_mul nu (ge_mul nu hμc (ge_aeval nu hQ hy _)) (ge_pow nu ht μ))
  have hE1 := der_ev d y hry n hn t μ (ExpDerivationSeries b)
  have hE2 := der_aeval d q hrq n' hn' b
  obtain ⟨h5a, h5b⟩ := M5d_holds b
  rw [h5a, h5b] at hE1
  have h1h : ∀ k, coefficientwiseDerivation (V ℚ k) (ExpDerivationSeries b) = ∑ m, Psi m k * ExpDerivationSeries (V ℚ m b) := fun k => M1h_holds k b
  simp only [h1h] at hE1
  have hdt : d t = d (q 0) - d (y 0) := by rw [htdef, map_sub]
  have key : (∑ m, ((TruncatedSeriesMatrix y t μ).mulVec n m - n' m) * aeval q (V ℚ m b)) =
      d (ev y t μ (ExpDerivationSeries b) - aeval q b) - d (q 0) * (ev y t μ (ExpDerivationSeries (D ℚ b)) - aeval q (D ℚ b)) -
        ∑ k, n k * (ev y t μ (∑ m, Psi m k * ExpDerivationSeries (V ℚ m b)) - ∑ m, TruncatedSeriesMatrix y t μ m k * aeval q (V ℚ m b)) +
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (ExpDerivationSeries b)) * t ^ μ) := by
    rw [map_sub, hE1, hE2]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdt]
    ring
  rw [key]
  refine ge_add nu (ge_sub nu (ge_sub nu (ge_mono nu (by omega) X1) (ge_mono nu (by omega) X2))
    (ge_sum nu _ _ _ fun k _ => ge_mono nu (by omega) (X3 k))) (ge_mono nu (by push_cast; omega) X4)

theorem BY_eval {y : Fin 5 → K} (hry : 2 * y 0 * (y 0 - 1) * y 1 = 1) (i j : Fin 3) :
    aeval y (BracketMatrixGeneric ℚ i j) = BracketMatrixAtPoint (y 0) i j := by
  have h0 : 2 * y 0 * (y 0 - 1) ≠ 0 := by intro h; rw [h, zero_mul] at hry; exact zero_ne_one hry
  have ha : IsogenyEstimate.a (y 0) = y 1 := by
    rw [IsogenyEstimate.a, eq_comm, eq_div_iff h0]; linear_combination hry
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination hry / 2
  fin_cases i <;> fin_cases j <;> simp [BracketMatrixGeneric, BracketMatrixAtPoint, BracketMatrix, VariableA, cY, VariableL, ha, hc]

omit hQ in
theorem coefficientwiseDerivation_V_Psi (j : Fin 3) (m k : Fin 3) : coefficientwiseDerivation (V ℚ j) (Psi m k) = 0 := by
  ext i
  simp [coefficientwiseDerivation, Psi, Derivation.map_smul, V_connectionMatrixSeq]

theorem cong_P {y q : Fin 5 → K} (hy : ∀ i, HasValueAtLeast nu 0 (y i)) (hq : ∀ i, HasValueAtLeast nu 0 (q i))
    (ht : HasValueAtLeast nu 1 (q 0 - y 0)) (hry : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      HasValueAtLeast nu (μ + 1) (ev y (q 0 - y 0) μ (ExpDerivationSeries (X i)) - q i))
    (d : Derivation ℚ K K) (e : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), HasValueAtLeast nu k f → HasValueAtLeast nu (k - e) (d f))
    (n : Fin 3 → K) (hn : IsDerivationDefectVector d y n) (m k : Fin 3) :
    HasValueAtLeast nu (μ - e) (d (TruncatedSeriesMatrix y (q 0 - y 0) μ m k) -
      (d (q 0) • (BracketMatrixAtPoint (q 0) * TruncatedSeriesMatrix y (q 0 - y 0) μ) - d (y 0) • (TruncatedSeriesMatrix y (q 0 - y 0) μ * BracketMatrixAtPoint (y 0))) m k) := by
  set t := q 0 - y 0 with htdef
  have ht0 : HasValueAtLeast nu 0 t := ge_mono nu (by norm_num) ht
  have hq0 : q 0 = y 0 + t := by rw [htdef]; ring
  have hcong := ge_ev_eser_sub_aeval_of_last_three nu hQ hy hq ht μ hμ hq0 hry hrq hg
  have hdq : ∀ f, HasValueAtLeast nu 0 f → HasValueAtLeast nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have hE := der_ev d y hry n hn t μ (Psi m k)
  have h1f := congrFun (congrFun M1f_holds m) k
  have h1g := congrFun (congrFun M1g_holds m) k
  simp only [Matrix.map_apply, Matrix.add_apply] at h1f h1g
  have hDpsi : coefficientwiseDerivation (D ℚ) (Psi m k) = PowerSeries.derivative (R := FiveVariablePolynomialRing ℚ) (Psi m k) -
      (Psi * (BracketMatrixGeneric ℚ).map PowerSeries.C) m k := by rw [h1f]; ring
  simp only [coefficientwiseDerivation_V_Psi] at hE
  have hev0 : ev y t μ 0 = 0 := by simp [ev]
  rw [hDpsi, h1g] at hE
  simp only [hev0, mul_zero, Finset.sum_const_zero, add_zero] at hE
  have hA : ev y t μ ((Psi * (BracketMatrixGeneric ℚ).map PowerSeries.C) m k) = (TruncatedSeriesMatrix y t μ * BracketMatrixAtPoint (y 0)) m k := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ev_add, Matrix.map_apply, ev_mul_C, TruncatedSeriesMatrix,
      Matrix.of_apply, BY_eval nu hQ hry]
  have hB : HasValueAtLeast nu (μ + 1) (ev y t μ (((BracketMatrixGeneric ℚ).map ExpDerivationSeries * Psi) m k) - (BracketMatrixAtPoint (q 0) * TruncatedSeriesMatrix y t μ) m k) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, ev_add, Matrix.map_apply]
    have hr : ∀ r : Fin 3, HasValueAtLeast nu (μ + 1) (ev y t μ (ExpDerivationSeries (BracketMatrixGeneric ℚ m r) * Psi r k) -
        BracketMatrixAtPoint (q 0) m r * TruncatedSeriesMatrix y t μ r k) := by
      intro r
      have e : ev y t μ (ExpDerivationSeries (BracketMatrixGeneric ℚ m r) * Psi r k) - BracketMatrixAtPoint (q 0) m r * TruncatedSeriesMatrix y t μ r k =
          (ev y t μ (ExpDerivationSeries (BracketMatrixGeneric ℚ m r) * Psi r k) - ev y t μ (ExpDerivationSeries (BracketMatrixGeneric ℚ m r)) * ev y t μ (Psi r k)) +
          TruncatedSeriesMatrix y t μ r k * (ev y t μ (ExpDerivationSeries (BracketMatrixGeneric ℚ m r)) - aeval q (BracketMatrixGeneric ℚ m r)) := by
        rw [BY_eval nu hQ hrq]; simp only [TruncatedSeriesMatrix, Matrix.of_apply]; ring
      rw [e]
      exact ge_add nu (ev_mul nu hQ hy ht μ _ _)
        (by simpa using ge_mul nu (valuation_truncatedSeriesMatrix_nonneg nu hQ hy ht0 μ r k) (hcong _))
    have e2 : ev y t μ (ExpDerivationSeries (BracketMatrixGeneric ℚ m 0) * Psi 0 k) + ev y t μ (ExpDerivationSeries (BracketMatrixGeneric ℚ m 1) * Psi 1 k) +
        ev y t μ (ExpDerivationSeries (BracketMatrixGeneric ℚ m 2) * Psi 2 k) -
        (BracketMatrixAtPoint (q 0) m 0 * TruncatedSeriesMatrix y t μ 0 k + BracketMatrixAtPoint (q 0) m 1 * TruncatedSeriesMatrix y t μ 1 k + BracketMatrixAtPoint (q 0) m 2 * TruncatedSeriesMatrix y t μ 2 k) =
        (ev y t μ (ExpDerivationSeries (BracketMatrixGeneric ℚ m 0) * Psi 0 k) - BracketMatrixAtPoint (q 0) m 0 * TruncatedSeriesMatrix y t μ 0 k) +
        (ev y t μ (ExpDerivationSeries (BracketMatrixGeneric ℚ m 1) * Psi 1 k) - BracketMatrixAtPoint (q 0) m 1 * TruncatedSeriesMatrix y t μ 1 k) +
        (ev y t μ (ExpDerivationSeries (BracketMatrixGeneric ℚ m 2) * Psi 2 k) - BracketMatrixAtPoint (q 0) m 2 * TruncatedSeriesMatrix y t μ 2 k) := by ring
    rw [e2]
    exact ge_add nu (ge_add nu (hr 0) (hr 1)) (hr 2)
  have hμc : HasValueAtLeast nu 0 ((μ : K) + 1) := by
    have := ge_natCast nu hQ (μ + 1); push_cast at this; exact this
  have X4 : HasValueAtLeast nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (Psi m k)) * t ^ μ)) :=
    ge_mul nu (hdq _ ht0) (ge_mul nu (ge_mul nu hμc (ge_aeval nu hQ hy _)) (ge_pow nu ht μ))
  have X2 := ge_mul nu (hdq _ (hq 0)) hB
  have hdt : d t = d (q 0) - d (y 0) := by rw [htdef, map_sub]
  have key : d (TruncatedSeriesMatrix y t μ m k) - (d (q 0) • (BracketMatrixAtPoint (q 0) * TruncatedSeriesMatrix y t μ) - d (y 0) • (TruncatedSeriesMatrix y t μ * BracketMatrixAtPoint (y 0))) m k =
      d (q 0) * (ev y t μ (((BracketMatrixGeneric ℚ).map ExpDerivationSeries * Psi) m k) - (BracketMatrixAtPoint (q 0) * TruncatedSeriesMatrix y t μ) m k) -
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (Psi m k)) * t ^ μ) := by
    have hP : TruncatedSeriesMatrix y t μ m k = ev y t μ (Psi m k) := rfl
    rw [hP, hE, ev_sub, hA, ← h1g, hdt]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [key]
  exact ge_sub nu (ge_mono nu (by omega) X2) (ge_mono nu (by push_cast; omega) X4)

omit hQ in
theorem truncatedSeriesMatrix_zero_two_eq {y : Fin 5 → K} (t : K) (μ : ℕ) (hμ : 2 ≤ μ) :
    ∃ s, TruncatedSeriesMatrix y t μ 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) ∧
      s = ∑ j ∈ Finset.range (μ - 2), aeval y (PowerSeries.coeff (j + 3) (Psi 0 2)) * t ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 2 := ⟨μ - 2, by omega⟩
  obtain ⟨h0, h1, h2⟩ := M1i_holds
  refine ⟨∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (Psi 0 2)) * t ^ j, ?_, by simp⟩
  simp only [TruncatedSeriesMatrix, Matrix.of_apply, ev]
  rw [show m + 2 + 1 = m + 3 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', h0, h1, h2]
  have hs : ∑ i ∈ Finset.range m, aeval y (PowerSeries.coeff (i + 1 + 1 + 1) (Psi 0 2)) * t ^ (i + 1 + 1 + 1) =
      t ^ 2 * (t * ∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (Psi 0 2)) * t ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  simp [VariableA]
  ring

end Core

section Endgame
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem ge_div {k L : ℤ} {a x : K} (h : HasValueAtLeast nu k (a * x)) (ha : nu a ≤ (L : WithTop ℤ)) :
    HasValueAtLeast nu (k - L) x := by
  unfold HasValueAtLeast at *
  rw [nu.map_mul] at h
  cases hx : nu x with
  | top => exact le_top
  | coe b =>
    cases hA : nu a with
    | top => rw [hA] at ha; exact absurd ha (by simp)
    | coe c =>
      rw [hx, hA] at h; rw [hA] at ha
      have h1 : k ≤ c + b := by exact_mod_cast h
      have h2 : c ≤ L := by exact_mod_cast ha
      exact_mod_cast (show k - L ≤ b by omega)

omit [CharZero K] in
def NonnegValuationSubring : Subring K where
  carrier := {x | HasValueAtLeast nu 0 x}
  mul_mem' := fun {a b} ha hb => by simpa using ge_mul nu ha hb
  one_mem' := ge_one nu
  add_mem' := fun ha hb => ge_add nu ha hb
  zero_mem' := ge_zero nu 0
  neg_mem' := fun ha => ge_neg nu ha

omit [CharZero K] in
theorem valuation_det_adjugate_nonneg (M : Matrix (Fin 3) (Fin 3) K) (hM : ∀ i j, HasValueAtLeast nu 0 (M i j)) :
    HasValueAtLeast nu 0 M.det ∧ ∀ i j, HasValueAtLeast nu 0 (M.adjugate i j) := by
  let M' : Matrix (Fin 3) (Fin 3) (NonnegValuationSubring nu) := fun i j => ⟨M i j, hM i j⟩
  have hM' : (NonnegValuationSubring nu).subtype.mapMatrix M' = M := by ext i j; rfl
  refine ⟨?_, fun i j => ?_⟩
  · rw [← hM', ← RingHom.map_det]; exact (M'.det).2
  · rw [← hM', ← RingHom.map_adjugate]; exact (M'.adjugate i j).2

omit [CharZero K] in
theorem ge_det_adj (π : K) (hπ : nu π = 1) (A : ℕ) (M : Matrix (Fin 3) (Fin 3) K)
    (hM : ∀ i j, HasValueAtLeast nu (-A) (M i j)) :
    HasValueAtLeast nu (-(3 * A)) M.det ∧ ∀ i j, HasValueAtLeast nu (-(2 * A)) (M.adjugate i j) := by
  have hp : ∀ k : ℕ, nu (π ^ k) = (k : ℤ) := by
    intro k; rw [nu.map_pow, hπ]; simp
  have hM' : ∀ i j, HasValueAtLeast nu 0 ((π ^ A • M) i j) := by
    intro i j
    have := ge_mul nu (show HasValueAtLeast nu A (π ^ A) by unfold HasValueAtLeast; rw [hp]) (hM i j)
    simpa [Matrix.smul_apply, smul_eq_mul] using this
  obtain ⟨h1, h2⟩ := valuation_det_adjugate_nonneg nu _ hM'
  rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul] at h1
  refine ⟨?_, fun i j => ?_⟩
  · have := ge_div nu h1 (le_of_eq (hp _)); simpa [mul_comm] using this
  · have h := h2 i j
    rw [Matrix.adjugate_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, ← pow_mul] at h
    have := ge_div nu h (le_of_eq (hp _)); simpa [mul_comm] using this

include hQ in
theorem valuation_bracketMatrixAtPoint_nonneg {y : Fin 5 → K} (hry : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hy1 : HasValueAtLeast nu 0 (y 1))
    (i j : Fin 3) : HasValueAtLeast nu 0 (BracketMatrixAtPoint (y 0) i j) := by
  rw [← BY_eval nu hQ hry]
  have h2 : HasValueAtLeast nu 0 (2 : K) := by simpa using ge_natCast nu hQ 2
  have hh : HasValueAtLeast nu 0 (1 / 2 : K) := by simpa using ge_rat nu hQ (1 / 2)
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination hry / 2
  have hh' : HasValueAtLeast nu 0 (2⁻¹ : K) := by simpa using hh
  fin_cases i <;> fin_cases j <;> simp [BracketMatrixGeneric, BracketMatrix, VariableA, cY, VariableL, hc] <;> (first | exact ge_zero nu 0 | exact hy1 | exact ge_neg nu hh' | exact ge_neg nu (ge_one nu) | simpa using ge_mul nu h2 hy1)

include hQ in
theorem nabla_step_valuation_bound {kap : Type} [Field kap] [Algebra kap K] (dd : Derivation kap K K)
    {y q : Fin 5 → K} (hry : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hy1 : HasValueAtLeast nu 0 (y 1)) (hq1 : HasValueAtLeast nu 0 (q 1)) (hy0 : HasValueAtLeast nu 0 (y 0)) (hq0 : HasValueAtLeast nu 0 (q 0))
    (P : Matrix (Fin 3) (Fin 3) K) (hP0 : ∀ i j, HasValueAtLeast nu 0 (P i j)) (e A Kk μ' : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), HasValueAtLeast nu k f → HasValueAtLeast nu (k - e) (dd f))
    (hP : ∀ m k, HasValueAtLeast nu μ' (dd (P m k) - (dd (q 0) • (BracketMatrixAtPoint (q 0) * P) - dd (y 0) • (P * BracketMatrixAtPoint (y 0))) m k))
    (m m' : Fin 3 → K) (hm : ∀ i, HasValueAtLeast nu (-A) (m i)) (hmm : ∀ i, HasValueAtLeast nu Kk (m' i - (P.mulVec m) i))
    (hK : Kk ≤ μ' - A) :
    (∀ i, HasValueAtLeast nu (Kk - e) (nab dd (q 0) m' i - (P.mulVec (nab dd (y 0) m)) i)) ∧
      (∀ i, HasValueAtLeast nu (-(A + e)) (nab dd (y 0) m i)) := by
  have hdq : ∀ f, HasValueAtLeast nu 0 f → HasValueAtLeast nu (-e) (dd f) := fun f hf => by simpa using hd 0 f hf
  have hB := valuation_bracketMatrixAtPoint_nonneg nu hQ hry hy1
  have hB' := valuation_bracketMatrixAtPoint_nonneg nu hQ hrq hq1
  constructor
  · intro i
    have key : nab dd (q 0) m' i - (P.mulVec (nab dd (y 0) m)) i =
        dd (m' i - (P.mulVec m) i) - dd (q 0) * ∑ r, BracketMatrixAtPoint (q 0) i r * (m' r - (P.mulVec m) r) +
        ∑ r, (dd (P i r) - (dd (q 0) • (BracketMatrixAtPoint (q 0) * P) - dd (y 0) • (P * BracketMatrixAtPoint (y 0))) i r) * m r := by
      simp only [nab, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub, Derivation.leibniz]
      ring
    rw [key]
    refine ge_add nu (ge_sub nu (hd _ _ (hmm i)) ?_) (ge_sum nu _ _ _ fun r _ => ?_)
    · have := ge_mul nu (hdq _ hq0) (ge_sum nu Finset.univ _ (0 + Kk) fun r _ => ge_mul nu (hB' i r) (hmm r))
      exact ge_mono nu (by omega) this
    · exact ge_mono nu (by omega) (ge_mul nu (hP i r) (hm r))
  · intro i
    simp only [nab]
    refine ge_sub nu (ge_mono nu (by omega) (hd (-A) _ (hm i))) ?_
    have := ge_mul nu (hdq _ hy0) (ge_sum nu Finset.univ _ (0 + -A) fun r _ => ge_mul nu (hB i r) (hm r))
    exact ge_mono nu (show -(A + e) ≤ -e + (0 + -A) by omega)
      (ge_of_eq nu (by simp [Matrix.mulVec, dotProduct]) this)

end Endgame

section Final
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem ge_bound {k : ℤ} {T : ℕ} {t w : K} (h : HasValueAtLeast nu k (t ^ 2 * w)) (ht : nu t ≤ (T : WithTop ℤ))
    (hw : ¬ HasValueAtLeast nu 1 w) : k ≤ 2 * T := by
  unfold HasValueAtLeast at *
  rw [nu.map_mul, nu.map_pow] at h
  cases hwv : nu w with
  | top => exact absurd (hwv ▸ le_top) hw
  | coe c =>
    cases htv : nu t with
    | top => rw [htv] at ht; exact absurd ht (by simp)
    | coe τ =>
      rw [hwv, htv] at h; rw [htv] at ht; rw [hwv] at hw
      have h1 : k ≤ 2 * τ + c := by
        rw [← WithTop.coe_nsmul, ← WithTop.coe_add] at h
        have h' : k ≤ 2 • τ + c := by exact_mod_cast h
        simpa using h'
      have h2 : τ ≤ T := by exact_mod_cast ht
      have h3 : c < 1 := by
        by_contra hc; push_neg at hc; exact hw (by exact_mod_cast hc)
      omega

include hQ in
theorem multiplicity_core_final_step {kap : Type} [Field kap] [Algebra kap K] (dd : Derivation kap K K) (π : K)
    (hπ : nu π = 1) {y q : Fin 5 → K} (hy : ∀ i, HasValueAtLeast nu 0 (y i)) (hq : ∀ i, HasValueAtLeast nu 0 (q i))
    (ht : HasValueAtLeast nu 1 (q 0 - y 0)) (hry : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 2 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      HasValueAtLeast nu (μ + 1) (ev y (q 0 - y 0) μ (ExpDerivationSeries (X i)) - q i))
    (d dl : Derivation ℚ K K) (hdl : ⇑dl = ⇑dd) (e N L T Tdet Tdef : ℕ)
    (hd : ∀ (k : ℤ) (f : K), HasValueAtLeast nu k f → HasValueAtLeast nu (k - e) (d f))
    (hdlb : ∀ (k : ℤ) (f : K), HasValueAtLeast nu k f → HasValueAtLeast nu (k - e) (dl f))
    (n n' nl : Fin 3 → K) (hn : IsDerivationDefectVector d y n) (hn' : IsDerivationDefectVector d q n') (hnl : IsDerivationDefectVector dl y nl)
    (hnb : ∀ k, HasValueAtLeast nu (-N) (n k)) (hL : nu (aeval q (D2 ℚ)) ≤ (L : WithTop ℤ))
    (hT : nu (q 0 - y 0) ≤ (T : WithTop ℤ))
    (hdet0 : (nablaWronskian dd (y 0) n).det ≠ 0) (hdetT : nu (nablaWronskian dd (y 0) n).det ≤ (Tdet : WithTop ℤ))
    (hdef : ∀ r, ((nablaWronskian dd (y 0) n).det • nab dd (q 0) (nab dd (q 0) (nab dd (q 0) n')) -
        (nablaWronskian dd (q 0) n').mulVec ((nablaWronskian dd (y 0) n).adjugate.mulVec
          (nab dd (y 0) (nab dd (y 0) (nab dd (y 0) n))))) r ≠ 0 →
        nu (((nablaWronskian dd (y 0) n).det • nab dd (q 0) (nab dd (q 0) (nab dd (q 0) n')) -
        (nablaWronskian dd (q 0) n').mulVec ((nablaWronskian dd (y 0) n).adjugate.mulVec
          (nab dd (y 0) (nab dd (y 0) (nab dd (y 0) n))))) r) ≤ (Tdef : WithTop ℤ))
    (hM2 : ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map dd = dd (q 0) • (BracketMatrixAtPoint (q 0) * Ψ) - dd (y 0) • (Ψ * BracketMatrixAtPoint (y 0)) → Ψ 0 2 = 0)
    (norms_le_uniformBound : 2 * T + Tdet + Tdef + 20 * e + 10 * N + L < μ) : False := by
  set t := q 0 - y 0 with htdef
  have ht0 : HasValueAtLeast nu 0 t := ge_mono nu (by norm_num) ht
  set P := TruncatedSeriesMatrix y t μ with hPdef
  have hP0 : ∀ i j, HasValueAtLeast nu 0 (P i j) := valuation_truncatedSeriesMatrix_nonneg nu hQ hy ht0 μ
  set W : Matrix (Fin 3) (Fin 3) K := Matrix.of fun m r => aeval q (V ℚ m (X (indexPQR r))) with hWdef
  have hW0 : ∀ i j, HasValueAtLeast nu 0 (W i j) := fun i j => ge_aeval nu hQ hq _
  have hInducedRep_det : W.det = 24 * aeval q (D2 ℚ) := by
    have hWm : W = (aeval q).toRingHom.mapMatrix (VectorFieldMatrix ℚ) := by ext i j; rfl
    rw [hWm, ← RingHom.map_det, M1d_holds ℚ]; simp
  have hWL : nu W.det ≤ (L : WithTop ℤ) := by
    rw [hInducedRep_det, nu.map_mul]
    have h24 : nu (24 : K) = 0 := by
      have := hQ 24 (by norm_num); simpa using this
    rw [h24, zero_add]; exact hL
  have h1 := cong_n nu hQ hy hq ht hry hrq μ (by omega) hg d e N (by omega) (by omega) hd n n' hn hn' hnb
  have hK0 : ∀ i, HasValueAtLeast nu ((μ : ℤ) - e - N - L) (n' i - (P.mulVec n) i) := by
    intro i
    set v : Fin 3 → K := fun m => (P.mulVec n) m - n' m
    have hv : (W.det • v) i = ∑ r, (∑ m, v m * W m r) * W.adjugate r i := by
      have := congrFun (show (Matrix.vecMul (Matrix.vecMul v W) W.adjugate) = W.det • v by
        rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]) i
      rw [← this]; simp [Matrix.vecMul, dotProduct]
    have hs : HasValueAtLeast nu ((μ : ℤ) - e - N) ((W.det • v) i) := by
      rw [hv]
      exact ge_sum nu _ _ _ fun r _ =>
        ge_mono nu (by omega) (ge_mul nu (h1 r) ((valuation_det_adjugate_nonneg nu W hW0).2 r i))
    rw [Pi.smul_apply, smul_eq_mul] at hs
    have := ge_neg nu (ge_div nu hs hWL)
    simp only [v, neg_sub] at this
    exact this
  have hP : ∀ m k, HasValueAtLeast nu ((μ : ℤ) - e)
      (dd (P m k) - (dd (q 0) • (BracketMatrixAtPoint (q 0) * P) - dd (y 0) • (P * BracketMatrixAtPoint (y 0))) m k) := by
    intro m k
    have := cong_P nu hQ hy hq ht hry hrq μ (by omega) hg dl e (by omega) hdlb nl hnl m k
    rw [hdl] at this; exact this
  have hddb : ∀ (k : ℤ) (f : K), HasValueAtLeast nu k f → HasValueAtLeast nu (k - e) (dd f) := by rw [← hdl]; exact hdlb
  have hy1 := hy 1; have hq1 := hq 1; have hy0 := hy 0; have hq0 := hq 0
  obtain ⟨c1, b1⟩ := nabla_step_valuation_bound nu hQ dd hry hrq hy1 hq1 hy0 hq0 P hP0 e N _ _ (by omega) hddb hP n n'
    hnb hK0 (by omega)
  obtain ⟨c2, b2⟩ := nabla_step_valuation_bound nu hQ dd hry hrq hy1 hq1 hy0 hq0 P hP0 e (N + e) _ _ (by omega) hddb hP
    _ _ b1 c1 (by omega)
  obtain ⟨c3, b3⟩ := nabla_step_valuation_bound nu hQ dd hry hrq hy1 hq1 hy0 hq0 P hP0 e (N + e + e) _ _ (by omega)
    hddb hP _ _ b2 c2 (by omega)
  set Nm := nablaWronskian dd (y 0) n
  set Nm' := nablaWronskian dd (q 0) n'
  set v := nab dd (y 0) (nab dd (y 0) (nab dd (y 0) n))
  set v' := nab dd (q 0) (nab dd (q 0) (nab dd (q 0) n'))
  set E := Nm' - P * Nm with hE
  have hPN : ∀ i j, (P * Nm) i j = (P.mulVec (![n, nab dd (y 0) n, nab dd (y 0) (nab dd (y 0) n)] j)) i := by
    intro i j; simp [Nm, nablaWronskian, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  set A2 : ℕ := N + 2 * e
  have hNmA : ∀ i j, HasValueAtLeast nu (-(A2 : ℕ)) (Nm i j) := by
    intro i j
    fin_cases j
    · simpa [Nm, nablaWronskian] using ge_mono nu (by push_cast; omega) (hnb i)
    · simpa [Nm, nablaWronskian] using ge_mono nu (by push_cast; omega) (b1 i)
    · simpa [Nm, nablaWronskian] using ge_mono nu (by push_cast; omega) (b2 i)
  have hEK : ∀ i j, HasValueAtLeast nu ((μ : ℤ) - e - N - L - 2 * e) (E i j) := by
    intro i j
    simp only [hE, Matrix.sub_apply, hPN]
    fin_cases j
    · simpa [Nm', nablaWronskian] using ge_mono nu (by omega) (hK0 i)
    · simpa [Nm', nablaWronskian] using ge_mono nu (by omega) (c1 i)
    · simpa [Nm', nablaWronskian] using ge_mono nu (by omega) (c2 i)
  obtain ⟨hdetA, hadjA⟩ := ge_det_adj nu π hπ A2 Nm hNmA
  have hdefeq : Nm.det • v' - Nm'.mulVec (Nm.adjugate.mulVec v) =
      Nm.det • (v' - P.mulVec v) - E.mulVec (Nm.adjugate.mulVec v) := by
    have hN' : Nm' = E + P * Nm := by rw [hE]; abel
    rw [hN', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v Nm, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, smul_sub]
    abel
  have hdef0 : Nm.det • v' = Nm'.mulVec (Nm.adjugate.mulVec v) := by
    rw [← sub_eq_zero]
    funext r
    by_contra hne
    have hGe : HasValueAtLeast nu ((μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e)
        ((Nm.det • v' - Nm'.mulVec (Nm.adjugate.mulVec v)) r) := by
      rw [hdefeq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine ge_sub nu ?_ ?_
      · exact ge_mono nu (by push_cast; omega) (ge_mul nu hdetA (c3 r))
      · simp only [Matrix.mulVec, dotProduct]
        refine ge_sum nu _ _ _ fun j _ => ?_
        refine ge_mono nu (by push_cast; omega) (ge_mul nu (hEK r j) (ge_sum nu _ _ (-(2 * A2 : ℤ) +
          -((N + e + e + e : ℕ) : ℤ)) fun s _ => ge_mul nu (hadjA j s) (b3 s)))
    have hle := hdef r hne
    have := le_trans hGe hle
    have : (μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e ≤ Tdef := by
      exact_mod_cast this
    push_cast [A2] at this
    omega
  have hg5 := M5g_holds kap K dd (y 0) (q 0) n n' hdet0 hdef0
  have hz := hM2 _ hg5
  have hU : IsUnit Nm.det := isUnit_iff_ne_zero.mpr hdet0
  have hPs : Nm' * Nm⁻¹ = E * Nm⁻¹ + P := by
    rw [hE, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]; abel
  rw [hPs, Matrix.add_apply] at hz
  have hEinv : Nm.det * (E * Nm⁻¹) 0 2 = (E * Nm.adjugate) 0 2 := by
    rw [Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      Ring.inverse_eq_inv', mul_inv_cancel₀ hdet0, one_mul]
  have hdP : HasValueAtLeast nu ((μ : ℤ) - e - N - L - 2 * e + -(2 * A2 : ℤ)) (Nm.det * P 0 2) := by
    have e1 : Nm.det * P 0 2 = -(E * Nm.adjugate) 0 2 := by
      rw [← hEinv]; linear_combination Nm.det * hz
    rw [e1]
    refine ge_neg nu ?_
    simp only [Matrix.mul_apply]
    exact ge_sum nu _ _ _ fun r _ => by
      exact_mod_cast ge_mul nu (hEK 0 r) (hadjA r 2)
  have hP02 := ge_div nu hdP hdetT
  obtain ⟨s, hs, hsdef⟩ := truncatedSeriesMatrix_zero_two_eq (y := y) t μ hμ
  have hs0 : HasValueAtLeast nu 0 s := by
    rw [hsdef]; exact ge_sum nu _ _ _ fun j _ => by
      simpa using ge_mul nu (ge_aeval nu hQ hy _) (by simpa using ge_pow nu ht0 j)
  have hw : ¬ HasValueAtLeast nu 1 (y 1 ^ 2 + t * s) := by
    intro h
    have h2 : HasValueAtLeast nu 1 (y 1 ^ 2) := by
      have := ge_sub nu h (show HasValueAtLeast nu 1 (t * s) by simpa using ge_mul nu ht hs0)
      simpa using this
    have hc : HasValueAtLeast nu 0 (2 * y 0 * (y 0 - 1)) := by
      have h2' : HasValueAtLeast nu 0 (2 : K) := by simpa using ge_natCast nu hQ 2
      simpa using ge_mul nu (ge_mul nu h2' hy0) (ge_sub nu hy0 (ge_one nu))
    have := ge_mul nu h2 (ge_pow nu hc 2)
    have h1 : y 1 ^ 2 * (2 * y 0 * (y 0 - 1)) ^ 2 = 1 := by linear_combination (1 + 2 * y 0 * (y 0 - 1) * y 1) * hry
    rw [h1] at this
    unfold HasValueAtLeast at this; rw [nu.map_one] at this
    have h10 : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := this
    exact absurd (WithTop.coe_le_coe.mp h10) (by norm_num)
  have hs' : P 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) := hs
  rw [hs'] at hP02
  have := ge_bound nu hP02 hT hw
  push_cast [A2] at this
  omega

end Final

end

end IsogenyEstimate.M.GenericPointDerivations
