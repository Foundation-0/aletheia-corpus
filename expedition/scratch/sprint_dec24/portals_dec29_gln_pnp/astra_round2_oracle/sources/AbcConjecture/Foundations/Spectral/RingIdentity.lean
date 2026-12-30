module

public import AbcConjecture.Foundations.Statement.RingIdentity
public import AbcConjecture.Foundations.DiagonalArgument.RatedStatements
public import AbcConjecture.Foundations.Spectral.PreorderDuality
public import AbcConjecture.Foundations.Spectral.RingIdentity.BinaryNormalForm
import AbcConjecture.Foundations.Spectral.RingIdentity.Words
import AbcConjecture.Foundations.Spectral.RingIdentity.UnitTensorImageWire

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

open Spectral.RingId in
theorem ring_approx {O : ThresholdClass} (h : ¬ NonTree O) {η : ℝ} (hη : 0 < η) : ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ RingIdentity n J θ (Real.exp (-C * n)) := by
  have hη' : 0 < η / 3 := by positivity
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ Real.log 2 ≤ η / 3 * L :=
    ⟨⌈Real.log 2 / (η / 3)⌉₊ + 1, by omega, (div_le_iff₀' hη').1 ((Nat.le_ceil _).trans (by simp))⟩
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  refine ((ThresholdClass.From.scale (tLe_cross (Q := Fin (2 ^ L)) h _ hη') (K := 2 * L) (by linarith)).and
    (O.from_large (4 ^ L / (η / 3)))).mono ?_
  rintro C hC n ⟨⟨hCn, H⟩, hn⟩ θ
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < L ∧ n = L * l + r := ⟨n / L, n % L, Nat.mod_lt _ hL1, (Nat.div_add_mod n L).symm⟩
  set n := L * l + r with hnl
  have hn' : (n : ℝ) = L * l + r := by simp [hnl]
  have hr' : (r : ℝ) ≤ L := by exact_mod_cast hr.le
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hLC : (L : ℝ) ≤ L * C := le_mul_of_one_le_right L.cast_nonneg hC
  have hl : (l : ℝ) ≤ L * l := le_mul_of_one_le_left l.cast_nonneg hL'
  have hn2 : (n : ℝ) ≤ 2 * L * l := by linarith
  obtain ⟨J, hJ, hA⟩ := H l hn2 θ
  have e : Fin (2 ^ n) ≃ (Fin l → Fin (2 ^ L)) × Fin (2 ^ r) :=
    Fintype.equivOfCardEq (by simp [hnl, pow_add, pow_mul])
  obtain ⟨J', hJ', hI⟩ := ((ringApprox_of_approx (Fintype.card_fin _) hA).pad e).ringIdentity (Nat.le_add_right _ r)
  refine ⟨J', hJ'.trans ?_, hI.mono (Real.exp_le_exp.2 (by nlinarith))⟩
  have h1 : (J : ℝ) ≤ Real.exp (η / 3 * n) := hJ.trans (by gcongr Real.exp (_ * ?_); linarith)
  have h2 : (2 : ℝ) ^ l ≤ Real.exp (η / 3 * n) := by
    rw [← Real.exp_log two_pos, ← Real.exp_nat_mul, Real.exp_le_exp]
    calc l * Real.log 2 ≤ l * (η / 3 * L) := by gcongr
      _ = η / 3 * (L * l) := by ring
      _ ≤ η / 3 * n := by gcongr; linarith
  have h3 : (Fintype.card (Fin (2 ^ r)) : ℝ) ^ 2 ≤ Real.exp (η / 3 * n) := by
    rw [div_le_iff₀' hη'] at hn
    refine le_trans ?_ (hn.trans (ModOne.le_exp _))
    calc _ = (4 : ℝ) ^ r := by rw [Fintype.card_fin, Nat.cast_pow, ← pow_mul, pow_mul']; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr.le
  calc _ ≤ Real.exp (η / 3 * n) * Real.exp (η / 3 * n) * Real.exp (η / 3 * n) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem NoRingIdentity.nonTree (h : NoRingIdentity) : NonTree ThresholdClass.any := by
  obtain ⟨δ, C, hδ, H⟩ := h
  by_contra hc
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨n₀, -, h1⟩ := ring_approx hc (mul_pos hδ l2)
  obtain ⟨N, hN, hN'⟩ := (H.and_eventually (eventually_ge_atTop ⌈n₀ (2 * C + 1)⌉₊)).exists
  obtain ⟨J, hJ, hI⟩ := h1 (2 * C + 1) (by linarith [Nat.cast_nonneg (α := ℝ) C]) N (Nat.ceil_le.1 hN')
    (1 / 2 ^ (C * N))
  refine hN J (hJ.trans_eq ?_) (hI.mono ?_)
  · rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
  · rw [one_div, ← Real.exp_log (x := 2 ^ (2 * C * N)) (by positivity), ← Real.exp_neg, Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (Nat.cast_nonneg (α := ℝ) N), Nat.cast_nonneg (α := ℝ) N]

namespace Spectral
open Diagonal

abbrev cubicOnset : ThresholdClass := ThresholdClass.polynomialThresholds 3 (by norm_num)

open RingId in
private theorem normalForm_of_ringIdentity {n J J' lo hi acc z : ℕ} (hhi : 0 < hi) (hJ : J ≤ J') (hJ' : J' ≤ 2 ^ n)
    (hlo : acc + 3 * n + 1 ≤ lo) (hz : 3 * n + 2 ≤ z) (h : RingIdentity n J (1 / 2 ^ hi) (1 / 2 ^ (hi + acc + 1))) :
    NormalForm (crossing n) (fun t => ∃ p ≤ n, IsSignTensorNetworkContractionWire (Leg := fun _ => Fin (2 ^ n)) side ![p, p, n - p, n - p] t)
      J' lo hi acc z := by
  obtain ⟨t, Z, h⟩ := h
  refine normalForm_of_approx ⟨0, n.zero_le, fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun x => by simp⟩ hhi
    (fun j => contract (t j).table) (fun j => ⟨_, (t j).hp, isSignTensorNetworkContractionWire_contract _⟩) (fun j => (t j).h) Z
    (fun x => ⟨?_, ?_⟩) hlo hz hJ fun x => by simpa only [value_eq] using h x
  · refine le_trans ?_ (one_le_pow₀ one_le_two)
    unfold crossing
    split_ifs <;> simp
  · have hj : ∀ j, |contract (t j).table x| ≤ (2 ^ n) ^ 2 := fun j => by
      simpa only [Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' (t j).hp, Nat.cast_pow, Nat.cast_ofNat]
        using abs_contract_le (t j).table x
    have hJn : (J : ℤ) ≤ 2 ^ n := by exact_mod_cast hJ.trans hJ'
    calc _ ≤ (J : ℤ) * (2 ^ n) ^ 2 := by simpa using sum_le_card_nsmul univ _ _ fun j _ => hj j
      _ ≤ 2 ^ n * (2 ^ n) ^ 2 := by gcongr
      _ = _ := by ring

theorem ratedCrossingExpansion_of_tree (h : ¬ NonTree cubicOnset) : RatedCrossingExpansion := by
  intro ρ hρ
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  obtain ⟨f, ⟨a, ha⟩, H⟩ := ring_approx h (η := Real.log 2 / (2 * ρ)) (by positivity)
  refine ⟨8 * ⌈a⌉₊ + ρ, 5, fun C C' n hC hC' hn => ?_⟩
  have hρn : ρ ≤ n := le_trans (Nat.le_add_left _ _) ((Nat.le_mul_of_pos_right _ (by positivity)).trans hn)
  have hC1 : (1 : ℝ) ≤ (C + C' + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 _
  have honset : f (C + C' + 1 : ℕ) ≤ n := by
    have h1 : ⌈a⌉₊ * (C + C' + 1) ^ 3 ≤ n :=
      calc _ ≤ ⌈a⌉₊ * (2 * (C + C')) ^ 3 := by gcongr; omega
        _ = 8 * ⌈a⌉₊ * (C + C') ^ 3 := by ring
        _ ≤ (8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 := by gcongr; omega
        _ ≤ n := hn
    calc _ ≤ a * ((C + C' + 1 : ℕ) : ℝ) ^ 3 := ha _ hC1
      _ ≤ ⌈a⌉₊ * ((C + C' + 1 : ℕ) : ℝ) ^ 3 := by gcongr; exact Nat.le_ceil a
      _ ≤ n := by exact_mod_cast h1
  obtain ⟨J, hJ, hI⟩ := H _ hC1 n honset (1 / 2 ^ (C' * n))
  have hJ' : J ≤ 2 ^ (n / ρ) := by
    have h1 : n ≤ 2 * ρ * (n / ρ) := by
      have := Nat.lt_mul_div_succ n hρ
      have := Nat.mul_le_mul_left ρ (Nat.div_pos hρn hρ)
      nlinarith
    have h2 : (n : ℝ) ≤ 2 * ρ * (n / ρ : ℕ) := by exact_mod_cast h1
    have h3 : Real.exp (Real.log 2 / (2 * ρ) * n) ≤ 2 ^ (n / ρ) := by
      rw [← Real.exp_log (x := 2 ^ (n / ρ)) (by positivity), Real.log_pow, Real.exp_le_exp, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hJ.trans h3
  refine normalForm_of_ringIdentity (Nat.mul_pos hC' (by omega)) hJ' (Nat.pow_le_pow_right two_pos (n.div_le_self ρ))
    (by rw [add_mul]; omega) (by omega) (hI.mono ?_)
  have h1 : ((C' * n + C * n + 1 : ℕ) : ℝ) ≤ (C + C' + 1 : ℕ) * n := by
    exact_mod_cast (show C' * n + C * n + 1 ≤ (C + C' + 1) * n by rw [add_mul, add_mul]; omega)
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  rw [one_div, ← Real.exp_log (x := 2 ^ (C' * n + C * n + 1)) (by positivity), ← Real.exp_neg, Real.log_pow,
    Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h2).trans h1

end Spectral

end AbcFoundations
