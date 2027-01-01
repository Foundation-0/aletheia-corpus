import Mathlib

/-!
# Eight classes on y² = x³ − 17x

Lean 4.27.0 and Mathlib v4.27.0. Run lake env lean E17.lean.
Look for namespace Examples17 below for the examples and axiom checks.

Extracted from the following files of gemGas at 0e302c73fb1b64875958322af7a1dbe2dcf051b5,
under ShtukaMultiplicity. Unrelated imports and commentary are omitted.

* EllipticBuiumJetsRankTwoPushforward_candidate.lean, lines 63–64
* BuiumLogCharacterRankTwoBSDTest_candidate.lean, lines 415–422 and 587–672
* GoodReductionFormalGroupRankTwoBSD_candidate.lean, lines 58–459
* TwoIsogenySelmerExactRankTwoBSD_candidate.lean, lines 52–2006

The final examples specialize the descent to the points in the article.
The arithmetic assertions here concern rational points modulo doubles.
-/

namespace F1.ThetaLinkModel
noncomputable section
open Matrix

def intBuiumDeriv (p : ℕ) (n : ℤ) : ℤ :=
  (n - n ^ p) / (p : ℤ)

def balancedBuiumTwoJetDet (p : ℕ) {r : ℕ} (μ_A μ_B : Fin r → ℤ) (u : Fin r → ℤ) : ℤ :=
  let d1 : Fin r → ℤ := fun i => intBuiumDeriv p (u i)
  let d2 : Fin r → ℤ := fun i => intBuiumDeriv p (d1 i)
  let vA1 : ℤ := ∑ i : Fin r, μ_A i * d1 i
  let vA2 : ℤ := ∑ i : Fin r, μ_A i * d2 i
  let vB1 : ℤ := ∑ i : Fin r, μ_B i * d1 i
  let vB2 : ℤ := ∑ i : Fin r, μ_B i * d2 i
  vA1 * vB2 - vA2 * vB1

def lemniscaticTwistCurve {R : Type*} [CommRing R] (d : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -d
  a₆ := 0

def lemniscaticTwistAffinePoints (d : ℤ) (p : ℕ) : Type :=
  { q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 - (d : ZMod p) * q.1 }

instance (d : ℤ) (p : ℕ) [NeZero p] : Fintype (lemniscaticTwistAffinePoints d p) := by
  unfold lemniscaticTwistAffinePoints
  infer_instance

theorem benchmark_lemniscaticTwist17_groupLaw_and_buium_twoJet :
    ((∀ {R : Type} [CommRing R] (d : R), (lemniscaticTwistCurve d).Δ = 64 * d ^ 3) ∧
      (∀ {p : ℕ}, Nat.Prime p → p ≠ 2 → p ≠ 17 →
        (lemniscaticTwistCurve (17 : ZMod p)).Δ ≠ 0)) ∧
    (∃ (Q₁ Q₂ Q₁₂ : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point),
      Q₁ + Q₂ = Q₁₂ ∧ ((68 : ℤ) ^ 2 = (17 : ℤ) ^ 3 - 17 * 17)) ∧
    (Fintype.card (lemniscaticTwistAffinePoints 17 3) + 1 = 4 ∧
      Fintype.card (lemniscaticTwistAffinePoints 17 5) + 1 = 10 ∧
      Nat.gcd 4 10 = 2) ∧
    (balancedBuiumTwoJetDet 2 ![1, -1, 1, -1] ![1, 1, -1, -1] ![-1, -4, 9, 17] = -319410 ∧
      balancedBuiumTwoJetDet 3 ![1, -1, 1, -1] ![1, 1, -1, -1] ![-1, -4, 9, 17] = 738380165120) := by
  have hΔ : ∀ {R : Type} [CommRing R] (d : R), (lemniscaticTwistCurve d).Δ = 64 * d ^ 3 := by
    intro R _ d
    simp [lemniscaticTwistCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  refine ⟨⟨hΔ, ?_⟩, ?_, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · intro p hp hp2 hp17 h0
    rw [hΔ (17 : ZMod p)] at h0
    have hcast : ((314432 : ℕ) : ZMod p) = 0 := by
      norm_num at h0 ⊢
      exact h0
    have hdvd : p ∣ 2 ^ 6 * 17 ^ 3 := by
      have h314 : p ∣ 314432 := (ZMod.natCast_eq_zero_iff 314432 p).mp hcast
      simpa only [show (314432 : ℕ) = 2 ^ 6 * 17 ^ 3 by norm_num] using h314
    rcases hp.prime.dvd_mul.mp hdvd with hd2 | hd17
    · have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hd2
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp_dvd2 |>.resolve_left hp.ne_one)
    · have hp_dvd17 : p ∣ 17 := hp.dvd_of_dvd_pow hd17
      have hp17_prime : Nat.Prime 17 := by decide
      exact hp17 ((Nat.dvd_prime hp17_prime).mp hp_dvd17 |>.resolve_left hp.ne_one)
  · let W17 := (lemniscaticTwistCurve (17 : ℚ)).toAffine
    have hnsQ1 : W17.Nonsingular (-1) 4 := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      simp [W17, lemniscaticTwistCurve, WeierstrassCurve.Affine.Equation,
        WeierstrassCurve.Affine.evalEval_polynomial]
      norm_num
    have hnsQ2 : W17.Nonsingular (-4) (-2) := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      simp [W17, lemniscaticTwistCurve, WeierstrassCurve.Affine.Equation,
        WeierstrassCurve.Affine.evalEval_polynomial]
      norm_num
    have hnsQ12 : W17.Nonsingular 9 (-24) := by
      rw [WeierstrassCurve.Affine.nonsingular_iff]
      simp [W17, lemniscaticTwistCurve, WeierstrassCurve.Affine.Equation,
        WeierstrassCurve.Affine.evalEval_polynomial]
      norm_num
    refine ⟨WeierstrassCurve.Affine.Point.some hnsQ1,
      WeierstrassCurve.Affine.Point.some hnsQ2,
      WeierstrassCurve.Affine.Point.some hnsQ12, ?_, by norm_num⟩
    have hx_ne : (-1 : ℚ) ≠ -4 := by norm_num
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx_ne,
      WeierstrassCurve.Affine.Point.some.injEq]
    simp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY]
    norm_num

end
end F1.ThetaLinkModel

namespace F1.ThetaLinkModel
noncomputable section

open Matrix Polynomial

def ratModNat (M : ℕ) (q : ℚ) : ZMod M :=
  (q.num : ZMod M) * ((q.den : ZMod M))⁻¹

lemma ratModNat_intCast (M : ℕ) [NeZero M] (n : ℤ) :
    ratModNat M (n : ℚ) = (n : ZMod M) := by
  have h1 : ((1 : ℕ) : ZMod M) * ((1 : ℕ) : ZMod M)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 1 (Nat.coprime_one_left M)
  unfold ratModNat
  rw [Rat.num_intCast, Rat.den_intCast]
  calc (n : ZMod M) * ((1 : ℕ) : ZMod M)⁻¹
      = (n : ZMod M) * (((1 : ℕ) : ZMod M) * ((1 : ℕ) : ZMod M)⁻¹) := by simp
    _ = (n : ZMod M) := by rw [h1, mul_one]

lemma ratModNat_divInt_nat {M : ℕ} [NeZero M] (a : ℤ) {b : ℕ} (hb0 : b ≠ 0) (hcop : Nat.Coprime b M) :
    Nat.Coprime ((a : ℚ) / (b : ℚ)).den M ∧
    ratModNat M ((a : ℚ) / (b : ℚ)) = (a : ZMod M) * ((b : ZMod M))⁻¹ := by
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := q.num_div_den
    exact (div_eq_div_iff hqd_ne hbq).mp hq_eq
  have hcross : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    exact_mod_cast hcross_q
  have hdvd_den : q.den ∣ b := by
    have hdvd_int : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by linarith⟩
    have hdvd_nat : q.den ∣ q.num.natAbs * b := by
      have h1 : q.den ∣ (q.num * (b : ℤ)).natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hdvd_int)
      simpa [Int.natAbs_mul] using h1
    exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  have hq_cop : Nat.Coprime q.den M := hcop.coprime_dvd_left hdvd_den
  refine ⟨hq_cop, ?_⟩
  have hbu : (b : ZMod M) * (b : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one b hcop
  have hqu : (q.den : ZMod M) * (q.den : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one q.den hq_cop
  have hcast : (q.num : ZMod M) * (b : ZMod M) = (a : ZMod M) * (q.den : ZMod M) := by
    have hc := congr_arg (Int.cast : ℤ → ZMod M) hcross
    simpa only [Int.cast_mul, Int.cast_natCast] using hc
  unfold ratModNat
  change (q.num : ZMod M) * (q.den : ZMod M)⁻¹ = (a : ZMod M) * (b : ZMod M)⁻¹
  calc (q.num : ZMod M) * (q.den : ZMod M)⁻¹
      = (q.num : ZMod M) * ((b : ZMod M) * (b : ZMod M)⁻¹) * (q.den : ZMod M)⁻¹ := by
          rw [hbu, mul_one]
    _ = ((q.num : ZMod M) * (b : ZMod M)) * (b : ZMod M)⁻¹ * (q.den : ZMod M)⁻¹ := by ring
    _ = ((a : ZMod M) * (q.den : ZMod M)) * (b : ZMod M)⁻¹ * (q.den : ZMod M)⁻¹ := by
          rw [hcast]
    _ = (a : ZMod M) * (b : ZMod M)⁻¹ * ((q.den : ZMod M) * (q.den : ZMod M)⁻¹) := by ring
    _ = (a : ZMod M) * (b : ZMod M)⁻¹ := by rw [hqu, mul_one]

lemma ratModNat_neg {M : ℕ} (q : ℚ) :
    Nat.Coprime (-q).den M ↔ Nat.Coprime q.den M := by
  rw [Rat.neg_den]

lemma ratModNat_map_neg {M : ℕ} (q : ℚ) :
    ratModNat M (-q) = -ratModNat M q := by
  unfold ratModNat
  rw [Rat.neg_num, Rat.neg_den, Int.cast_neg, neg_mul]

lemma ratModNat_add {M : ℕ} [NeZero M] {q₁ q₂ : ℚ}
    (h₁ : Nat.Coprime q₁.den M) (h₂ : Nat.Coprime q₂.den M) :
    Nat.Coprime (q₁ + q₂).den M ∧
    ratModNat M (q₁ + q₂) = ratModNat M q₁ + ratModNat M q₂ := by
  have hsum_eq : q₁ + q₂ =
      (((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ) : ℤ)) : ℚ) /
        (((q₁.den * q₂.den : ℕ)) : ℚ) := by
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.pos.ne'
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.pos.ne'
    have hq1_eq : q₁ = (q₁.num : ℚ) / (q₁.den : ℚ) := q₁.num_div_den.symm
    have hq2_eq : q₂ = (q₂.num : ℚ) / (q₂.den : ℚ) := q₂.num_div_den.symm
    conv_lhs => rw [hq1_eq, hq2_eq]
    rw [div_add_div _ _ hd1 hd2]
    push_cast
    ring
  have hb0 : q₁.den * q₂.den ≠ 0 := Nat.mul_ne_zero q₁.pos.ne' q₂.pos.ne'
  have hbcop : Nat.Coprime (q₁.den * q₂.den) M := h₁.mul_left h₂
  rcases ratModNat_divInt_nat (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) hb0 hbcop with
    ⟨hcop_sum, hval_sum⟩
  rw [← hsum_eq] at hcop_sum hval_sum
  refine ⟨hcop_sum, ?_⟩
  rw [hval_sum]
  have hu1 : (q₁.den : ZMod M) * (q₁.den : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ h₁
  have hu2 : (q₂.den : ZMod M) * (q₂.den : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ h₂
  have hinv_mul : (((q₁.den * q₂.den : ℕ) : ZMod M))⁻¹ =
      (q₁.den : ZMod M)⁻¹ * (q₂.den : ZMod M)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    push_cast
    calc ((q₁.den : ZMod M) * (q₂.den : ZMod M)) * ((q₁.den : ZMod M)⁻¹ * (q₂.den : ZMod M)⁻¹)
        = ((q₁.den : ZMod M) * (q₁.den : ZMod M)⁻¹) *
            ((q₂.den : ZMod M) * (q₂.den : ZMod M)⁻¹) := by ring
      _ = 1 := by rw [hu1, hu2, mul_one]
  rw [hinv_mul]
  push_cast
  unfold ratModNat
  calc ((q₁.num : ZMod M) * (q₂.den : ZMod M) + (q₂.num : ZMod M) * (q₁.den : ZMod M)) *
        ((q₁.den : ZMod M)⁻¹ * (q₂.den : ZMod M)⁻¹)
      = (q₁.num : ZMod M) * (q₁.den : ZMod M)⁻¹ * ((q₂.den : ZMod M) * (q₂.den : ZMod M)⁻¹) +
        (q₂.num : ZMod M) * (q₂.den : ZMod M)⁻¹ * ((q₁.den : ZMod M) * (q₁.den : ZMod M)⁻¹) := by
          ring
    _ = (q₁.num : ZMod M) * (q₁.den : ZMod M)⁻¹ + (q₂.num : ZMod M) * (q₂.den : ZMod M)⁻¹ := by
          rw [hu1, hu2, mul_one, mul_one]

lemma ratModNat_sub {M : ℕ} [NeZero M] {q₁ q₂ : ℚ}
    (h₁ : Nat.Coprime q₁.den M) (h₂ : Nat.Coprime q₂.den M) :
    Nat.Coprime (q₁ - q₂).den M ∧
    ratModNat M (q₁ - q₂) = ratModNat M q₁ - ratModNat M q₂ := by
  rw [sub_eq_add_neg]
  have h₂' : Nat.Coprime (-q₂).den M := (ratModNat_neg q₂).mpr h₂
  rcases ratModNat_add h₁ h₂' with ⟨hc, hv⟩
  refine ⟨hc, ?_⟩
  rw [hv, ratModNat_map_neg, sub_eq_add_neg]

lemma ratModNat_mul {M : ℕ} [NeZero M] {q₁ q₂ : ℚ}
    (h₁ : Nat.Coprime q₁.den M) (h₂ : Nat.Coprime q₂.den M) :
    Nat.Coprime (q₁ * q₂).den M ∧
    ratModNat M (q₁ * q₂) = ratModNat M q₁ * ratModNat M q₂ := by
  have hmul_eq : q₁ * q₂ =
      (((q₁.num * q₂.num : ℤ)) : ℚ) / (((q₁.den * q₂.den : ℕ)) : ℚ) := by
    have hq1_eq : q₁ = (q₁.num : ℚ) / (q₁.den : ℚ) := q₁.num_div_den.symm
    have hq2_eq : q₂ = (q₂.num : ℚ) / (q₂.den : ℚ) := q₂.num_div_den.symm
    conv_lhs => rw [hq1_eq, hq2_eq]
    rw [div_mul_div_comm]
    push_cast
    ring
  have hb0 : q₁.den * q₂.den ≠ 0 := Nat.mul_ne_zero q₁.pos.ne' q₂.pos.ne'
  have hbcop : Nat.Coprime (q₁.den * q₂.den) M := h₁.mul_left h₂
  rcases ratModNat_divInt_nat (q₁.num * q₂.num) hb0 hbcop with ⟨hcop_mul, hval_mul⟩
  rw [← hmul_eq] at hcop_mul hval_mul
  refine ⟨hcop_mul, ?_⟩
  rw [hval_mul]
  have hu1 : (q₁.den : ZMod M) * (q₁.den : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ h₁
  have hu2 : (q₂.den : ZMod M) * (q₂.den : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one _ h₂
  have hinv_mul : (((q₁.den * q₂.den : ℕ) : ZMod M))⁻¹ =
      (q₁.den : ZMod M)⁻¹ * (q₂.den : ZMod M)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    push_cast
    calc ((q₁.den : ZMod M) * (q₂.den : ZMod M)) * ((q₁.den : ZMod M)⁻¹ * (q₂.den : ZMod M)⁻¹)
        = ((q₁.den : ZMod M) * (q₁.den : ZMod M)⁻¹) *
            ((q₂.den : ZMod M) * (q₂.den : ZMod M)⁻¹) := by ring
      _ = 1 := by rw [hu1, hu2, mul_one]
  rw [hinv_mul]
  push_cast
  unfold ratModNat
  ring

lemma ratModNat_pow {M : ℕ} [NeZero M] {q : ℚ} (hq : Nat.Coprime q.den M) (n : ℕ) :
    Nat.Coprime (q ^ n).den M ∧ ratModNat M (q ^ n) = (ratModNat M q) ^ n := by
  induction n with
  | zero =>
      simp only [pow_zero]
      have h1 : ((1 : ℚ)).den = 1 := rfl
      rw [h1]
      exact ⟨Nat.coprime_one_left M, by simpa using ratModNat_intCast M 1⟩
  | succ n ih =>
      rw [pow_succ, pow_succ]
      rcases ratModNat_mul ih.1 hq with ⟨hc, hv⟩
      exact ⟨hc, by rw [hv, ih.2]⟩

lemma coprime_prime_iff_not_dvd {p d : ℕ} (hp : Nat.Prime p) :
    Nat.Coprime d p ↔ ¬ (p ∣ d) := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]

lemma coprime_prime_pow_iff_not_dvd {p d k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    Nat.Coprime d (p ^ k) ↔ ¬ (p ∣ d) := by
  constructor
  · intro hcop hdvd
    have hd1 : p ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hdvd (dvd_pow_self p (by omega))
    exact hp.not_dvd_one hd1
  · intro hnd
    exact ((coprime_prime_iff_not_dvd hp).mpr hnd).pow_right k

lemma nat_eq_prime_pow_mul_not_dvd {p n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0) :
    ∃ d : ℕ, n = p ^ (padicValNat p n) * d ∧ d ≠ 0 ∧ ¬ (p ∣ d) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hdvd : p ^ (padicValNat p n) ∣ n := pow_padicValNat_dvd
  rcases hdvd with ⟨d, hd⟩
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hd
    exact hn hd
  refine ⟨d, hd, hd0, ?_⟩
  intro hpd
  rcases hpd with ⟨c, hc⟩
  have hdvd_succ : p ^ (padicValNat p n + 1) ∣ n := by
    refine ⟨c, ?_⟩
    calc n = p ^ padicValNat p n * d := hd
      _ = p ^ (padicValNat p n + 1) * c := by rw [hc, pow_succ]; ring
  have hle : padicValNat p n + 1 ≤ padicValNat p n :=
    (padicValNat_dvd_iff_le hn).mp hdvd_succ
  omega

lemma prime_not_dvd_rat_num_of_dvd_den {p : ℕ} (hp : Nat.Prime p) {q : ℚ} (hd : p ∣ q.den) :
    ¬ ((p : ℤ) ∣ q.num) := by
  intro hnum
  have hnat : p ∣ q.num.natAbs := Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hnum)
  have hp1 : p ∣ 1 := by
    rw [← q.reduced.gcd_eq_one]
    exact Nat.dvd_gcd hnat hd
  exact hp.not_dvd_one hp1

theorem weierstrass_rat_denom_padicVal_balance (W : WeierstrassCurve ℤ) {p : ℕ} (hp : Nat.Prime p)
    {x y : ℚ} (heq : (W.map (Int.castRingHom ℚ)).toAffine.Equation x y) :
    3 * padicValNat p x.den = 2 * padicValNat p y.den ∧
    padicValNat p x.den = 2 * (padicValNat p y.den - padicValNat p x.den) ∧
    padicValNat p y.den = 3 * (padicValNat p y.den - padicValNat p x.den) ∧
    (p ∣ x.den ↔ p ∣ y.den) := by
  have heq_rat : y ^ 2 + (W.a₁ : ℚ) * x * y + (W.a₃ : ℚ) * y =
      x ^ 3 + (W.a₂ : ℚ) * x ^ 2 + (W.a₄ : ℚ) * x + (W.a₆ : ℚ) := by
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simpa [WeierstrassCurve.map] using heq
  let u := padicValNat p x.den
  let v := padicValNat p y.den
  rcases nat_eq_prime_pow_mul_not_dvd hp x.pos.ne' with ⟨dx, hdx_eq, hdx0, hdx_nd⟩
  rcases nat_eq_prime_pow_mul_not_dvd hp y.pos.ne' with ⟨dy, hdy_eq, hdy0, hdy_nd⟩
  have hdx_q : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hdy_q : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'

  have hint_eq :
      y.num ^ 2 * (x.den : ℤ) ^ 3 +
        W.a₁ * x.num * y.num * (x.den : ℤ) ^ 2 * (y.den : ℤ) +
        W.a₃ * y.num * (x.den : ℤ) ^ 3 * (y.den : ℤ) =
      x.num ^ 3 * (y.den : ℤ) ^ 2 +
        W.a₂ * x.num ^ 2 * (x.den : ℤ) * (y.den : ℤ) ^ 2 +
        W.a₄ * x.num * (x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 2 +
        W.a₆ * (x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 2 := by
    have hq_clear :
        (y ^ 2 + (W.a₁ : ℚ) * x * y + (W.a₃ : ℚ) * y) * ((x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2) =
        (x ^ 3 + (W.a₂ : ℚ) * x ^ 2 + (W.a₄ : ℚ) * x + (W.a₆ : ℚ)) *
          ((x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2) := by
      rw [heq_rat]
    have hx_num : x * (x.den : ℚ) = (x.num : ℚ) := by
      calc x * (x.den : ℚ) = ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) := by
            rw [x.num_div_den]
        _ = (x.num : ℚ) := div_mul_cancel₀ _ hdx_q
    have hy_num : y * (y.den : ℚ) = (y.num : ℚ) := by
      calc y * (y.den : ℚ) = ((y.num : ℚ) / (y.den : ℚ)) * (y.den : ℚ) := by
            rw [y.num_div_den]
        _ = (y.num : ℚ) := div_mul_cancel₀ _ hdy_q
    have hq_poly :
        (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 3 +
          (W.a₁ : ℚ) * (x.num : ℚ) * (y.num : ℚ) * (x.den : ℚ) ^ 2 * (y.den : ℚ) +
          (W.a₃ : ℚ) * (y.num : ℚ) * (x.den : ℚ) ^ 3 * (y.den : ℚ) =
        (x.num : ℚ) ^ 3 * (y.den : ℚ) ^ 2 +
          (W.a₂ : ℚ) * (x.num : ℚ) ^ 2 * (x.den : ℚ) * (y.den : ℚ) ^ 2 +
          (W.a₄ : ℚ) * (x.num : ℚ) * (x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2 +
          (W.a₆ : ℚ) * (x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2 := by
      calc (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 3 +
            (W.a₁ : ℚ) * (x.num : ℚ) * (y.num : ℚ) * (x.den : ℚ) ^ 2 * (y.den : ℚ) +
            (W.a₃ : ℚ) * (y.num : ℚ) * (x.den : ℚ) ^ 3 * (y.den : ℚ)
          = (y * (y.den : ℚ)) ^ 2 * (x.den : ℚ) ^ 3 +
            (W.a₁ : ℚ) * (x * (x.den : ℚ)) * (y * (y.den : ℚ)) * (x.den : ℚ) ^ 2 * (y.den : ℚ) +
            (W.a₃ : ℚ) * (y * (y.den : ℚ)) * (x.den : ℚ) ^ 3 * (y.den : ℚ) := by
              rw [hx_num, hy_num]
        _ = (y ^ 2 + (W.a₁ : ℚ) * x * y + (W.a₃ : ℚ) * y) * ((x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2) := by
              ring
        _ = (x ^ 3 + (W.a₂ : ℚ) * x ^ 2 + (W.a₄ : ℚ) * x + (W.a₆ : ℚ)) *
              ((x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2) := hq_clear
        _ = (x * (x.den : ℚ)) ^ 3 * (y.den : ℚ) ^ 2 +
            (W.a₂ : ℚ) * (x * (x.den : ℚ)) ^ 2 * (x.den : ℚ) * (y.den : ℚ) ^ 2 +
            (W.a₄ : ℚ) * (x * (x.den : ℚ)) * (x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2 +
            (W.a₆ : ℚ) * (x.den : ℚ) ^ 3 * (y.den : ℚ) ^ 2 := by ring
        _ = _ := by rw [hx_num]
    exact_mod_cast hq_poly
  have h3u_eq_2v : 3 * u = 2 * v := by
    by_contra hne
    have hpow_dvd : ∀ (a b k : ℕ), k ≤ a * u + b * v →
        ((p : ℤ) ^ k) ∣ ((x.den : ℤ) ^ a * (y.den : ℤ) ^ b) := by
      intro a b k hk
      have h1 : p ^ (a * u + b * v) ∣ x.den ^ a * y.den ^ b := by
        rw [hdx_eq, hdy_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm u a, mul_comm v b]
        refine ⟨dx ^ a * dy ^ b, ?_⟩
        rw [pow_add]
        ring
      have h2 : p ^ k ∣ x.den ^ a * y.den ^ b := dvd_trans (Nat.pow_dvd_pow p hk) h1
      have h3 : ((p ^ k : ℕ) : ℤ) ∣ (((x.den ^ a * y.den ^ b : ℕ)) : ℤ) := Int.ofNat_dvd.mpr h2
      simpa [Nat.cast_pow, Nat.cast_mul] using h3
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Case `3 * u < 2 * v`: then `v ≥ 1`, so `p ∣ y.den` and `p ∤ y.num`, while `p^(3*u + 1)` divides `y.num^2 * x.den^3`
      have hv_pos : 1 ≤ v := by omega
      have hp_dvd_yden : p ∣ y.den := by
        rw [hdy_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) dy
      have hp_nd_ynum : ¬ ((p : ℤ) ∣ y.num) := prime_not_dvd_rat_num_of_dvd_den hp hp_dvd_yden
      have hd1 : ((p : ℤ) ^ (3 * u + 1)) ∣ (x.num ^ 3 * ((x.den : ℤ) ^ 0 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 0 2 (3 * u + 1) (by omega)) _
      have hd2 : ((p : ℤ) ^ (3 * u + 1)) ∣ (W.a₂ * x.num ^ 2 * ((x.den : ℤ) ^ 1 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 1 2 (3 * u + 1) (by omega)) _
      have hd3 : ((p : ℤ) ^ (3 * u + 1)) ∣ (W.a₄ * x.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 2 2 (3 * u + 1) (by omega)) _
      have hd4 : ((p : ℤ) ^ (3 * u + 1)) ∣ (W.a₆ * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 3 2 (3 * u + 1) (by omega)) _
      have hd5 : ((p : ℤ) ^ (3 * u + 1)) ∣ (W.a₁ * x.num * y.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 1)) :=
        dvd_mul_of_dvd_right (hpow_dvd 2 1 (3 * u + 1) (by omega)) _
      have hd6 : ((p : ℤ) ^ (3 * u + 1)) ∣ (W.a₃ * y.num * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 1)) :=
        dvd_mul_of_dvd_right (hpow_dvd 3 1 (3 * u + 1) (by omega)) _
      have hd_lead : ((p : ℤ) ^ (3 * u + 1)) ∣ (y.num ^ 2 * (x.den : ℤ) ^ 3) := by
        have hrew : y.num ^ 2 * (x.den : ℤ) ^ 3 =
            (x.num ^ 3 * ((x.den : ℤ) ^ 0 * (y.den : ℤ) ^ 2) +
              W.a₂ * x.num ^ 2 * ((x.den : ℤ) ^ 1 * (y.den : ℤ) ^ 2)) +
            (W.a₄ * x.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 2) +
              W.a₆ * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 2)) -
            (W.a₁ * x.num * y.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 1) +
              W.a₃ * y.num * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 1)) := by
          linear_combination hint_eq
        rw [hrew]
        exact dvd_sub (dvd_add (dvd_add hd1 hd2) (dvd_add hd3 hd4)) (dvd_add hd5 hd6)
      rcases hd_lead with ⟨k, hk⟩
      have hcancel : y.num ^ 2 * (dx : ℤ) ^ 3 = (p : ℤ) * k := by
        have hpu_ne : ((p : ℤ) ^ (3 * u)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
        apply mul_left_cancel₀ hpu_ne
        have hsub : (x.den : ℤ) ^ 3 = (p : ℤ) ^ (3 * u) * (dx : ℤ) ^ 3 := by
          rw [hdx_eq]
          push_cast
          rw [mul_pow, ← pow_mul, mul_comm u 3]
        calc (p : ℤ) ^ (3 * u) * (y.num ^ 2 * (dx : ℤ) ^ 3)
            = y.num ^ 2 * ((p : ℤ) ^ (3 * u) * (dx : ℤ) ^ 3) := by ring
          _ = y.num ^ 2 * (x.den : ℤ) ^ 3 := by rw [← hsub]
          _ = (p : ℤ) ^ (3 * u + 1) * k := hk
          _ = (p : ℤ) ^ (3 * u) * ((p : ℤ) * k) := by rw [pow_succ]; ring
      have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_dvd_prod : (p : ℤ) ∣ y.num ^ 2 * (dx : ℤ) ^ 3 := ⟨k, hcancel⟩
      rcases hp_prime_int.dvd_mul.mp hp_dvd_prod with hy2 | hdx3
      · exact hp_nd_ynum (hp_prime_int.dvd_of_dvd_pow hy2)
      · exact hdx_nd (Int.ofNat_dvd.mp (hp_prime_int.dvd_of_dvd_pow hdx3))
    · -- Case `2 * v < 3 * u`: then `u ≥ 1`, so `p ∣ x.den` and `p ∤ x.num`, while `p^(2*v + 1)` divides `x.num^3 * y.den^2`
      have hu_pos : 1 ≤ u := by omega
      have hp_dvd_xden : p ∣ x.den := by
        rw [hdx_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) dx
      have hp_nd_xnum : ¬ ((p : ℤ) ∣ x.num) := prime_not_dvd_rat_num_of_dvd_den hp hp_dvd_xden
      have hd1 : ((p : ℤ) ^ (2 * v + 1)) ∣ (y.num ^ 2 * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 0)) :=
        dvd_mul_of_dvd_right (hpow_dvd 3 0 (2 * v + 1) (by omega)) _
      have hd2 : ((p : ℤ) ^ (2 * v + 1)) ∣ (W.a₁ * x.num * y.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 1)) :=
        dvd_mul_of_dvd_right (hpow_dvd 2 1 (2 * v + 1) (by omega)) _
      have hd3 : ((p : ℤ) ^ (2 * v + 1)) ∣ (W.a₃ * y.num * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 1)) :=
        dvd_mul_of_dvd_right (hpow_dvd 3 1 (2 * v + 1) (by omega)) _
      have hd4 : ((p : ℤ) ^ (2 * v + 1)) ∣ (W.a₂ * x.num ^ 2 * ((x.den : ℤ) ^ 1 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 1 2 (2 * v + 1) (by omega)) _
      have hd5 : ((p : ℤ) ^ (2 * v + 1)) ∣ (W.a₄ * x.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 2 2 (2 * v + 1) (by omega)) _
      have hd6 : ((p : ℤ) ^ (2 * v + 1)) ∣ (W.a₆ * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 2)) :=
        dvd_mul_of_dvd_right (hpow_dvd 3 2 (2 * v + 1) (by omega)) _
      have hd_lead : ((p : ℤ) ^ (2 * v + 1)) ∣ (x.num ^ 3 * (y.den : ℤ) ^ 2) := by
        have hrew : x.num ^ 3 * (y.den : ℤ) ^ 2 =
            (y.num ^ 2 * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 0) +
              W.a₁ * x.num * y.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 1) +
              W.a₃ * y.num * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 1)) -
            (W.a₂ * x.num ^ 2 * ((x.den : ℤ) ^ 1 * (y.den : ℤ) ^ 2) +
              W.a₄ * x.num * ((x.den : ℤ) ^ 2 * (y.den : ℤ) ^ 2) +
              W.a₆ * ((x.den : ℤ) ^ 3 * (y.den : ℤ) ^ 2)) := by
          linear_combination -hint_eq
        rw [hrew]
        exact dvd_sub (dvd_add (dvd_add hd1 hd2) hd3) (dvd_add (dvd_add hd4 hd5) hd6)
      rcases hd_lead with ⟨k, hk⟩
      have hcancel : x.num ^ 3 * (dy : ℤ) ^ 2 = (p : ℤ) * k := by
        have hpv_ne : ((p : ℤ) ^ (2 * v)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
        apply mul_left_cancel₀ hpv_ne
        have hsub : (y.den : ℤ) ^ 2 = (p : ℤ) ^ (2 * v) * (dy : ℤ) ^ 2 := by
          rw [hdy_eq]
          push_cast
          rw [mul_pow, ← pow_mul, mul_comm v 2]
        calc (p : ℤ) ^ (2 * v) * (x.num ^ 3 * (dy : ℤ) ^ 2)
            = x.num ^ 3 * ((p : ℤ) ^ (2 * v) * (dy : ℤ) ^ 2) := by ring
          _ = x.num ^ 3 * (y.den : ℤ) ^ 2 := by rw [← hsub]
          _ = (p : ℤ) ^ (2 * v + 1) * k := hk
          _ = (p : ℤ) ^ (2 * v) * ((p : ℤ) * k) := by rw [pow_succ]; ring
      have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_dvd_prod : (p : ℤ) ∣ x.num ^ 3 * (dy : ℤ) ^ 2 := ⟨k, hcancel⟩
      rcases hp_prime_int.dvd_mul.mp hp_dvd_prod with hx3 | hdy2
      · exact hp_nd_xnum (hp_prime_int.dvd_of_dvd_pow hx3)
      · exact hdy_nd (Int.ofNat_dvd.mp (hp_prime_int.dvd_of_dvd_pow hdy2))
  have hu_eq : u = 2 * (v - u) := by omega
  have hv_eq : v = 3 * (v - u) := by omega
  refine ⟨h3u_eq_2v, hu_eq, hv_eq, ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hux : p ∣ x.den ↔ u ≠ 0 := by
    rw [← pow_one p, padicValNat_dvd_iff_le x.pos.ne']
    change 1 ≤ u ↔ u ≠ 0
    omega
  have hvy : p ∣ y.den ↔ v ≠ 0 := by
    rw [← pow_one p, padicValNat_dvd_iff_le y.pos.ne']
    change 1 ≤ v ↔ v ≠ 0
    omega
  rw [hux, hvy]
  omega

end
end F1.ThetaLinkModel

namespace F1.ThetaLinkModel

noncomputable section

open WeierstrassCurve

@[simp] private lemma affinePoint_zero_eq {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} :
    (WeierstrassCurve.Affine.Point.zero : W.Point) = 0 := rfl

lemma lemniscaticTwist_delta_ne_zero {d : ℚ} (hd : d ≠ 0) :
    (lemniscaticTwistCurve d).Δ ≠ 0 := by
  rw [benchmark_lemniscaticTwist17_groupLaw_and_buium_twoJet.1.1 d]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hd)

lemma lemniscaticTwist_nonsingular_iff {d : ℚ} (hd : d ≠ 0) (x y : ℚ) :
    (lemniscaticTwistCurve d).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - d * x := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (lemniscaticTwist_delta_ne_zero hd), WeierstrassCurve.Affine.equation_iff]
  dsimp [lemniscaticTwistCurve]
  constructor <;> intro h <;> linarith

def cmTwoTorsionPt {d : ℚ} (hd : d ≠ 0) : (lemniscaticTwistCurve d).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (x := 0) (y := 0)
    ((lemniscaticTwist_nonsingular_iff hd 0 0).mpr (by ring))

lemma cmTwoTorsionPt_add_self {d : ℚ} (hd : d ≠ 0) :
    cmTwoTorsionPt hd + cmTwoTorsionPt hd = 0 := by
  dsimp [cmTwoTorsionPt]
  have hy0 : (0 : ℚ) = (lemniscaticTwistCurve d).toAffine.negY 0 0 := by
    simp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]
  exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy0

lemma cmTwoTorsionPt_add_some {d x y : ℚ} (hd : d ≠ 0)
    (hP : (lemniscaticTwistCurve d).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ hP' : (lemniscaticTwistCurve d).toAffine.Nonsingular (-d / x) (d * y / x ^ 2),
      cmTwoTorsionPt hd + .some hP = .some hP' := by
  have heq : y ^ 2 = x ^ 3 - d * x := (lemniscaticTwist_nonsingular_iff hd x y).mp hP
  have hd_eq : d = x ^ 2 - y ^ 2 / x := by
    field_simp [hx]; linarith
  have heq' : (d * y / x ^ 2) ^ 2 = (-d / x) ^ 3 - d * (-d / x) := by
    rw [hd_eq]; field_simp [hx]; ring
  have hP' : (lemniscaticTwistCurve d).toAffine.Nonsingular (-d / x) (d * y / x ^ 2) :=
    (lemniscaticTwist_nonsingular_iff hd (-d / x) (d * y / x ^ 2)).mpr heq'
  refine ⟨hP', ?_⟩
  dsimp [cmTwoTorsionPt]
  have h0x : (0 : ℚ) ≠ x := hx.symm
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne h0x, WeierstrassCurve.Affine.Point.some.injEq]
  rw [WeierstrassCurve.Affine.slope_of_X_ne h0x]
  dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
  refine ⟨?_, ?_⟩
  · rw [hd_eq]; field_simp [hx]; ring
  · rw [hd_eq]; field_simp [hx]; ring

private lemma cmTwoIsogeny_target_eq {d x y : ℚ} (hx : x ≠ 0) (heq : y ^ 2 = x ^ 3 - d * x) :
    (y * (x ^ 2 + d) / x ^ 2) ^ 2 =
      (y ^ 2 / x ^ 2) ^ 3 - (-4 * d) * (y ^ 2 / x ^ 2) := by
  have hd_eq : d = x ^ 2 - y ^ 2 / x := by
    field_simp [hx]; linarith
  rw [hd_eq]; field_simp [hx]; ring

def cmTwoIsogenyFun (d : ℚ) (hd : d ≠ 0) :
    (lemniscaticTwistCurve d).toAffine.Point →
      (lemniscaticTwistCurve (-4 * d)).toAffine.Point
  | 0 => 0
  | .some (x := x) (y := y) hP =>
      if hx : x = 0 then 0
      else
        have hns : (lemniscaticTwistCurve (-4 * d)).toAffine.Nonsingular
            (y ^ 2 / x ^ 2) (y * (x ^ 2 + d) / x ^ 2) :=
          (lemniscaticTwist_nonsingular_iff (mul_ne_zero (by norm_num) hd) _ _).mpr
            (cmTwoIsogeny_target_eq hx ((lemniscaticTwist_nonsingular_iff hd x y).mp hP))
        .some hns

lemma cmTwoIsogenyFun_neg (d : ℚ) (hd : d ≠ 0)
    (P : (lemniscaticTwistCurve d).toAffine.Point) :
    cmTwoIsogenyFun d hd (-P) = -cmTwoIsogenyFun d hd P := by
  cases P with
  | zero =>
      rw [affinePoint_zero_eq, neg_zero]
      change (0 : (lemniscaticTwistCurve (-4 * d)).toAffine.Point) = -0
      rw [neg_zero]
  | @some x y hP =>
      rw [WeierstrassCurve.Affine.Point.neg_some]
      by_cases hx : x = 0
      · simp [cmTwoIsogenyFun, hx]
      · simp only [cmTwoIsogenyFun, dif_neg hx, WeierstrassCurve.Affine.Point.neg_some,
          WeierstrassCurve.Affine.Point.some.injEq]
        dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]
        refine ⟨by ring, by ring⟩

lemma cmTwoIsogenyFun_add_torsion (d : ℚ) (hd : d ≠ 0)
    (P : (lemniscaticTwistCurve d).toAffine.Point) :
    cmTwoIsogenyFun d hd (cmTwoTorsionPt hd + P) = cmTwoIsogenyFun d hd P := by
  cases P with
  | zero =>
      rw [affinePoint_zero_eq, add_zero]
      dsimp [cmTwoTorsionPt, cmTwoIsogenyFun]
  | @some x y hP =>
      by_cases hx : x = 0
      · have hy : y = 0 := by
          have heq := (lemniscaticTwist_nonsingular_iff hd x y).mp hP
          rw [hx] at heq; nlinarith
        have hP_eq : (WeierstrassCurve.Affine.Point.some hP :
            (lemniscaticTwistCurve d).toAffine.Point) = cmTwoTorsionPt hd := by
          dsimp [cmTwoTorsionPt]
          rw [WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨hx, hy⟩
        rw [hP_eq, cmTwoTorsionPt_add_self hd]
        change (0 : (lemniscaticTwistCurve (-4 * d)).toAffine.Point) = _
        dsimp [cmTwoTorsionPt, cmTwoIsogenyFun]
      · rcases cmTwoTorsionPt_add_some hd hP hx with ⟨hP', hadd⟩
        rw [hadd]
        have hx' : -d / x ≠ 0 := div_ne_zero (neg_ne_zero.mpr hd) hx
        simp only [cmTwoIsogenyFun, dif_neg hx, dif_neg hx',
          WeierstrassCurve.Affine.Point.some.injEq]
        refine ⟨?_, ?_⟩
        · field_simp [hx, hd]
        · field_simp [hx, hd]; ring

private lemma cmTwoIsogeny_collinear_vieta {d x₁ y₁ x₂ y₂ l b x₃ y₃ : ℚ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (heq₁ : y₁ ^ 2 = x₁ ^ 3 - d * x₁)
    (hline₁ : y₁ = l * x₁ + b) (hline₂ : y₂ = l * x₂ + b) (hline₃ : y₃ = l * x₃ + b)
    (hC2 : x₁ + x₂ + x₃ = l ^ 2)
    (hC1 : 2 * l * b + d = -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁))
    (hC0 : b ^ 2 = x₁ * x₂ * x₃) :
    let X₁ := y₁ ^ 2 / x₁ ^ 2
    let Y₁ := y₁ * (x₁ ^ 2 + d) / x₁ ^ 2
    let X₂ := y₂ ^ 2 / x₂ ^ 2
    let Y₂ := y₂ * (x₂ ^ 2 + d) / x₂ ^ 2
    let X₃ := y₃ ^ 2 / x₃ ^ 2
    let Y₃ := y₃ * (x₃ ^ 2 + d) / x₃ ^ 2
    let L := l + d / b
    let D := b - d * l ^ 2 / b
    b ≠ 0 ∧
    Y₁ = L * X₁ + D ∧ Y₂ = L * X₂ + D ∧ Y₃ = L * X₃ + D ∧
    X₁ + X₂ + X₃ = L ^ 2 ∧
    (X₁ = X₂ → 2 * Y₁ * L = 3 * X₁ ^ 2 + 4 * d) := by
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h0 : x₁ * x₂ * x₃ = 0 := by rw [← hC0, hb0]; ring
    rcases mul_eq_zero.mp h0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hx₁ h1
      · exact hx₂ h2
    · exact hx₃ h3
  have heq₂ : y₂ ^ 2 = x₂ ^ 3 - d * x₂ := by
    rw [hline₂]
    linear_combination -x₂ ^ 2 * hC2 + x₂ * hC1 + hC0
  have heq₃ : y₃ ^ 2 = x₃ ^ 3 - d * x₃ := by
    rw [hline₃]
    linear_combination -x₃ ^ 2 * hC2 + x₃ * hC1 + hC0
  have hline_gen : ∀ {x y : ℚ}, x ≠ 0 → y ^ 2 = x ^ 3 - d * x → y = l * x + b →
      y * (x ^ 2 + d) / x ^ 2 = (l + d / b) * (y ^ 2 / x ^ 2) + (b - d * l ^ 2 / b) := by
    intro x y hx heq hln
    have hd_eq : d = x ^ 2 - y ^ 2 / x := by field_simp [hx]; linarith
    have hy_ln : y = l * x + b := hln
    rw [hd_eq, hy_ln]
    field_simp [hx, hb_ne]
    ring
  have hs1 : x₁ + x₂ + x₃ = l ^ 2 := hC2
  have hs2 : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = -(2 * l * b + d) := by linarith [hC1]
  have hs3 : x₁ * x₂ * x₃ = b ^ 2 := hC0.symm
  have hX₁_eq : y₁ ^ 2 / x₁ ^ 2 = x₁ - d / x₁ := by
    rw [heq₁]; field_simp [hx₁]
  have hX₂_eq : y₂ ^ 2 / x₂ ^ 2 = x₂ - d / x₂ := by
    rw [heq₂]; field_simp [hx₂]
  have hX₃_eq : y₃ ^ 2 / x₃ ^ 2 = x₃ - d / x₃ := by
    rw [heq₃]; field_simp [hx₃]
  have hsumX : y₁ ^ 2 / x₁ ^ 2 + y₂ ^ 2 / x₂ ^ 2 + y₃ ^ 2 / x₃ ^ 2 = (l + d / b) ^ 2 := by
    calc y₁ ^ 2 / x₁ ^ 2 + y₂ ^ 2 / x₂ ^ 2 + y₃ ^ 2 / x₃ ^ 2
        = (x₁ - d / x₁) + (x₂ - d / x₂) + (x₃ - d / x₃) := by rw [hX₁_eq, hX₂_eq, hX₃_eq]
      _ = (x₁ + x₂ + x₃) - d * ((x₁ * x₂ + x₂ * x₃ + x₃ * x₁) / (x₁ * x₂ * x₃)) := by
            field_simp [hx₁, hx₂, hx₃]; ring
      _ = l ^ 2 - d * (-(2 * l * b + d) / b ^ 2) := by rw [hs1, hs2, hs3]
      _ = (l + d / b) ^ 2 := by field_simp [hb_ne]; ring
  refine ⟨hb_ne, hline_gen hx₁ heq₁ hline₁, hline_gen hx₂ heq₂ hline₂,
    hline_gen hx₃ heq₃ hline₃, hsumX, ?_⟩
  let X₁ := y₁ ^ 2 / x₁ ^ 2
  let Y₁ := y₁ * (x₁ ^ 2 + d) / x₁ ^ 2
  let X₂ := y₂ ^ 2 / x₂ ^ 2
  let X₃ := y₃ ^ 2 / x₃ ^ 2
  let L := l + d / b
  let D := b - d * l ^ 2 / b
  intro hX12
  change X₁ = X₂ at hX12
  have hL1 : Y₁ = L * X₁ + D := hline_gen hx₁ heq₁ hline₁
  have hsumL : X₁ + X₂ + X₃ = L ^ 2 := hsumX
  have hsym2 : X₁ * X₂ + X₂ * X₃ + X₃ * X₁ = -(2 * L * D - 4 * d) := by
    calc X₁ * X₂ + X₂ * X₃ + X₃ * X₁
        = (x₁ - d / x₁) * (x₂ - d / x₂) + (x₂ - d / x₂) * (x₃ - d / x₃) +
            (x₃ - d / x₃) * (x₁ - d / x₁) := by
            dsimp [X₁, X₂, X₃]; rw [hX₁_eq, hX₂_eq, hX₃_eq]
      _ = ((x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * (x₁ * x₂ * x₃) -
            d * ((x₁ + x₂ + x₃) * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) - 3 * (x₁ * x₂ * x₃)) +
            d ^ 2 * (x₁ + x₂ + x₃)) / (x₁ * x₂ * x₃) := by
            field_simp [hx₁, hx₂, hx₃]; ring
      _ = (-(2 * l * b + d) * b ^ 2 -
            d * (l ^ 2 * (-(2 * l * b + d)) - 3 * b ^ 2) +
            d ^ 2 * l ^ 2) / b ^ 2 := by rw [hs1, hs2, hs3]
      _ = -(2 * L * D - 4 * d) := by
            dsimp [L, D]; field_simp [hb_ne]; ring
  linear_combination hsym2 + 2 * L * hL1 - (X₁ - X₃) * hX12 - 2 * X₁ * hsumL

private lemma lemniscaticTwist_vieta_of_distinct {d x₁ y₁ x₂ y₂ l₀ b₀ x₃₀ : ℚ}
    (hx12 : x₁ ≠ x₂)
    (heq₁ : y₁ ^ 2 = x₁ ^ 3 - d * x₁)
    (heq₂ : y₂ ^ 2 = x₂ ^ 3 - d * x₂)
    (hline₁ : y₁ = l₀ * x₁ + b₀)
    (hline₂ : y₂ = l₀ * x₂ + b₀)
    (hC2 : x₁ + x₂ + x₃₀ = l₀ ^ 2) :
    2 * l₀ * b₀ + d = -(x₁ * x₂ + x₂ * x₃₀ + x₃₀ * x₁) ∧
    b₀ ^ 2 = x₁ * x₂ * x₃₀ := by
  have hy1_ln : y₁ ^ 2 = (l₀ * x₁ + b₀) ^ 2 := by rw [hline₁]
  have hy2_ln : y₂ ^ 2 = (l₀ * x₂ + b₀) ^ 2 := by rw [hline₂]
  have hsec : l₀ ^ 2 * (x₁ + x₂) + 2 * l₀ * b₀ = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - d := by
    have hdiff : (x₁ - x₂) * (l₀ ^ 2 * (x₁ + x₂) + 2 * l₀ * b₀ -
        (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - d)) = 0 := by
      linear_combination (heq₁ - hy1_ln) - (heq₂ - hy2_ln)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hx12))
  refine ⟨?_, ?_⟩
  · linear_combination hsec + (x₁ + x₂) * hC2
  · linear_combination (heq₁ - hy1_ln) - x₁ * hsec - x₁ * x₂ * hC2

private lemma lemniscaticTwist_collinear_vieta {d x₁ y₁ x₂ y₂ : ℚ} (hd : d ≠ 0)
    (h₁ : (lemniscaticTwistCurve d).toAffine.Nonsingular x₁ y₁)
    (h₂ : (lemniscaticTwistCurve d).toAffine.Nonsingular x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = (lemniscaticTwistCurve d).toAffine.negY x₂ y₂)) :
    let W := (lemniscaticTwistCurve d).toAffine
    let l := W.slope x₁ x₂ y₁ y₂
    let b := y₁ - l * x₁
    let x₃ := W.addX x₁ x₂ l
    let y₃ := W.negAddY x₁ x₂ y₁ l
    y₁ = l * x₁ + b ∧ y₂ = l * x₂ + b ∧ y₃ = l * x₃ + b ∧
    x₁ + x₂ + x₃ = l ^ 2 ∧
    2 * l * b + d = -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁) ∧
    b ^ 2 = x₁ * x₂ * x₃ := by
  let W := (lemniscaticTwistCurve d).toAffine
  let l := W.slope x₁ x₂ y₁ y₂
  let b := y₁ - l * x₁
  let x₃ := W.addX x₁ x₂ l
  let y₃ := W.negAddY x₁ x₂ y₁ l
  have heq₁ : y₁ ^ 2 = x₁ ^ 3 - d * x₁ := (lemniscaticTwist_nonsingular_iff hd x₁ y₁).mp h₁
  have heq₂ : y₂ ^ 2 = x₂ ^ 3 - d * x₂ := (lemniscaticTwist_nonsingular_iff hd x₂ y₂).mp h₂
  have hline₁ : y₁ = l * x₁ + b := by dsimp [b]; ring
  have hline₃ : y₃ = l * x₃ + b := by
    dsimp [y₃, x₃, b, W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX]
    ring
  have hC2 : x₁ + x₂ + x₃ = l ^ 2 := by
    dsimp [x₃, W, lemniscaticTwistCurve, WeierstrassCurve.Affine.addX]; ring
  by_cases hx12 : x₁ = x₂
  · have hy12_neg : y₁ ≠ W.negY x₂ y₂ := fun hy => hxy ⟨hx12, hy⟩
    have hy_eq : y₁ = y₂ := by
      have hdiff : (y₁ - y₂) * (y₁ + y₂) = 0 := by
        rw [hx12] at heq₁
        linear_combination heq₁ - heq₂
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · exfalso; apply hy12_neg
        dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; linarith
    have hline₂ : y₂ = l * x₂ + b := by rw [← hx12, ← hy_eq]; exact hline₁
    have hy1_ne0 : y₁ ≠ 0 := by
      intro hy0; apply hy12_neg
      dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]
      rw [← hy_eq]; linarith
    have hy1_self : y₁ ≠ W.negY x₁ y₁ := by
      dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]
      exact fun h => hy1_ne0 (by linarith)
    have hl_eq : l = (3 * x₁ ^ 2 - d) / (2 * y₁) := by
      have hsl : W.slope x₁ x₂ y₁ y₂ = W.slope x₁ x₁ y₁ y₁ := by
        congr 1; exact hx12.symm; exact hy_eq.symm
      dsimp [l]
      rw [hsl, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy1_self]
      dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]
      ring
    have h2y1 : 2 * y₁ * l = 3 * x₁ ^ 2 - d := by
      rw [hl_eq]; field_simp [hy1_ne0]
    have hb_def : b = y₁ - l * x₁ := rfl
    have hx3_def : x₃ = l ^ 2 - x₁ - x₂ := by
      dsimp [x₃, W, lemniscaticTwistCurve, WeierstrassCurve.Affine.addX]; ring
    refine ⟨hline₁, hline₂, hline₃, hC2, ?_, ?_⟩
    · calc 2 * l * b + d
          = 2 * y₁ * l - 2 * l ^ 2 * x₁ + d := by rw [hb_def]; ring
        _ = (3 * x₁ ^ 2 - d) - 2 * l ^ 2 * x₁ + d := by rw [h2y1]
        _ = -(x₁ * x₂ + x₂ * x₃ + x₃ * x₁) := by rw [hx3_def, ← hx12]; ring
    · calc b ^ 2
          = y₁ ^ 2 - (2 * y₁ * l) * x₁ + l ^ 2 * x₁ ^ 2 := by rw [hb_def]; ring
        _ = (x₁ ^ 3 - d * x₁) - (3 * x₁ ^ 2 - d) * x₁ + l ^ 2 * x₁ ^ 2 := by rw [heq₁, h2y1]
        _ = x₁ * x₂ * x₃ := by rw [hx3_def, ← hx12]; ring
  · have hline₂ : y₂ = l * x₂ + b := by
      dsimp [b, l]
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx12]
      field_simp [sub_ne_zero.mpr hx12]; ring
    rcases lemniscaticTwist_vieta_of_distinct hx12 heq₁ heq₂ hline₁ hline₂ hC2 with ⟨hC1, hC0⟩
    exact ⟨hline₁, hline₂, hline₃, hC2, hC1, hC0⟩

def cmTwoIsogenyHom (d : ℚ) (hd : d ≠ 0) :
    (lemniscaticTwistCurve d).toAffine.Point →+
      (lemniscaticTwistCurve (-4 * d)).toAffine.Point where
  toFun := cmTwoIsogenyFun d hd
  map_zero' := rfl
  map_add' := by
    intro P₁ P₂
    let W := (lemniscaticTwistCurve d).toAffine
    let W' := (lemniscaticTwistCurve (-4 * d)).toAffine
    cases P₁ with
    | zero =>
        rw [affinePoint_zero_eq, zero_add]
        change _ = (0 : W'.Point) + _
        rw [zero_add]
    | @some x₁ y₁ h₁ =>
        cases P₂ with
        | zero =>
            rw [affinePoint_zero_eq, add_zero]
            change _ = _ + (0 : W'.Point)
            rw [add_zero]
        | @some x₂ y₂ h₂ =>
            by_cases hx₁ : x₁ = 0
            · have hy₁ : y₁ = 0 := by
                have heq := (lemniscaticTwist_nonsingular_iff hd x₁ y₁).mp h₁
                rw [hx₁] at heq; nlinarith
              have hP₁_T : (WeierstrassCurve.Affine.Point.some h₁ : W.Point) =
                  cmTwoTorsionPt hd := by
                dsimp [cmTwoTorsionPt]
                rw [WeierstrassCurve.Affine.Point.some.injEq]
                exact ⟨hx₁, hy₁⟩
              have hφ1 : cmTwoIsogenyFun d hd (.some h₁) = 0 := by
                simp [cmTwoIsogenyFun, hx₁]
              rw [hφ1, zero_add, hP₁_T]
              exact cmTwoIsogenyFun_add_torsion d hd (.some h₂)
            · by_cases hx₂ : x₂ = 0
              · have hy₂ : y₂ = 0 := by
                  have heq := (lemniscaticTwist_nonsingular_iff hd x₂ y₂).mp h₂
                  rw [hx₂] at heq; nlinarith
                have hP₂_T : (WeierstrassCurve.Affine.Point.some h₂ : W.Point) =
                    cmTwoTorsionPt hd := by
                  dsimp [cmTwoTorsionPt]
                  rw [WeierstrassCurve.Affine.Point.some.injEq]
                  exact ⟨hx₂, hy₂⟩
                have hφ2 : cmTwoIsogenyFun d hd (.some h₂) = 0 := by
                  simp [cmTwoIsogenyFun, hx₂]
                rw [hφ2, add_zero, hP₂_T, add_comm]
                exact cmTwoIsogenyFun_add_torsion d hd (.some h₁)
              · by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
                · have hneg : (WeierstrassCurve.Affine.Point.some h₁ : W.Point) = -(.some h₂) := by
                    rw [WeierstrassCurve.Affine.Point.neg_some,
                      WeierstrassCurve.Affine.Point.some.injEq]
                    exact hxy
                  have hadd0 : (WeierstrassCurve.Affine.Point.some h₁ : W.Point) + .some h₂ = 0 :=
                    WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2
                  rw [hadd0, hneg, cmTwoIsogenyFun_neg, neg_add_cancel]
                  rfl
                · let l := W.slope x₁ x₂ y₁ y₂
                  let b := y₁ - l * x₁
                  let x₃ := W.addX x₁ x₂ l
                  let y₃ := W.negAddY x₁ x₂ y₁ l
                  by_cases hx₃ : x₃ = 0
                  · have h₃ : W.Nonsingular x₃ (W.addY x₁ x₂ y₁ l) :=
                      WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
                    have hy₃_add0 : W.addY x₁ x₂ y₁ l = 0 := by
                      have heq3 := (lemniscaticTwist_nonsingular_iff hd x₃ _).mp h₃
                      rw [hx₃] at heq3; nlinarith
                    have hsum_T : (WeierstrassCurve.Affine.Point.some h₁ : W.Point) + .some h₂ =
                        cmTwoTorsionPt hd := by
                      rw [WeierstrassCurve.Affine.Point.add_some hxy]
                      dsimp [cmTwoTorsionPt]
                      rw [WeierstrassCurve.Affine.Point.some.injEq]
                      exact ⟨hx₃, hy₃_add0⟩
                    have hP₁_eq : (WeierstrassCurve.Affine.Point.some h₁ : W.Point) =
                        cmTwoTorsionPt hd + -(.some h₂) := by
                      calc (WeierstrassCurve.Affine.Point.some h₁ : W.Point)
                          = ((WeierstrassCurve.Affine.Point.some h₁ : W.Point) + .some h₂) +
                              -(.some h₂) := by abel
                        _ = cmTwoTorsionPt hd + -(.some h₂) := by rw [hsum_T]
                    rw [hsum_T, hP₁_eq, cmTwoIsogenyFun_add_torsion, cmTwoIsogenyFun_neg]
                    dsimp [cmTwoTorsionPt, cmTwoIsogenyFun]
                    exact (neg_add_cancel _).symm
                  · have heq₁ : y₁ ^ 2 = x₁ ^ 3 - d * x₁ :=
                      (lemniscaticTwist_nonsingular_iff hd x₁ y₁).mp h₁
                    rcases lemniscaticTwist_collinear_vieta hd h₁ h₂ hxy with
                      ⟨hline₁, hline₂, hline₃, hC2, hC1, hC0⟩
                    rcases cmTwoIsogeny_collinear_vieta hx₁ hx₂ hx₃ heq₁
                      hline₁ hline₂ hline₃ hC2 hC1 hC0 with
                      ⟨_, hL₁, hL₂, hL₃, hsumX, htanL⟩
                    let X₁ := y₁ ^ 2 / x₁ ^ 2
                    let Y₁ := y₁ * (x₁ ^ 2 + d) / x₁ ^ 2
                    let X₂ := y₂ ^ 2 / x₂ ^ 2
                    let Y₂ := y₂ * (x₂ ^ 2 + d) / x₂ ^ 2
                    let X₃ := y₃ ^ 2 / x₃ ^ 2
                    let Y₃ := y₃ * (x₃ ^ 2 + d) / x₃ ^ 2
                    let L := l + d / b
                    let D := b - d * l ^ 2 / b
                    rw [WeierstrassCurve.Affine.Point.add_some hxy]
                    have hy₃_add : W.addY x₁ x₂ y₁ l = -y₃ := by
                      dsimp [y₃, W, lemniscaticTwistCurve, WeierstrassCurve.Affine.addY,
                        WeierstrassCurve.Affine.negY]
                      ring
                    have hX₃_add : (W.addY x₁ x₂ y₁ l) ^ 2 / x₃ ^ 2 = X₃ := by
                      rw [hy₃_add]; dsimp [X₃]; ring
                    have hY₃_add : (W.addY x₁ x₂ y₁ l) * (x₃ ^ 2 + d) / x₃ ^ 2 = -Y₃ := by
                      rw [hy₃_add]; dsimp [Y₃]; ring
                    have hx₃' : W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) ≠ 0 := hx₃
                    simp only [cmTwoIsogenyFun, dif_neg hx₁, dif_neg hx₂, dif_neg hx₃']
                    by_cases hXY_opp : X₁ = X₂ ∧ Y₁ = W'.negY X₂ Y₂
                    · exfalso
                      have hY12_eq : Y₁ = Y₂ := by
                        change Y₁ = L * X₁ + D at hL₁
                        change Y₂ = L * X₂ + D at hL₂
                        rw [hL₁, hL₂, hXY_opp.1]
                      have hY1_neg : Y₁ = -Y₂ := by
                        have hn := hXY_opp.2
                        dsimp [W', lemniscaticTwistCurve, WeierstrassCurve.Affine.negY] at hn
                        linarith
                      have hY1_0 : Y₁ = 0 := by linarith
                      have htan0 : 2 * Y₁ * L = 3 * X₁ ^ 2 + 4 * d := htanL hXY_opp.1
                      rw [hY1_0, mul_zero, zero_mul] at htan0
                      have hE1 : Y₁ ^ 2 = X₁ ^ 3 - (-4 * d) * X₁ := cmTwoIsogeny_target_eq hx₁ heq₁
                      rw [hY1_0] at hE1
                      have hX1_0 : X₁ * (8 * d) = 0 := by
                        linear_combination -3 * hE1 + X₁ * htan0
                      rcases mul_eq_zero.mp hX1_0 with hX0 | hd0
                      · rw [hX0] at htan0; apply hd; linarith
                      · apply hd; linarith
                    · rw [WeierstrassCurve.Affine.Point.add_some hXY_opp,
                        WeierstrassCurve.Affine.Point.some.injEq]
                      have hslope_L : W'.slope X₁ X₂ Y₁ Y₂ = L := by
                        by_cases hX12 : X₁ = X₂
                        · have hY_ne : Y₁ ≠ W'.negY X₂ Y₂ := fun hy => hXY_opp ⟨hX12, hy⟩
                          have hY12_eq : Y₁ = Y₂ := by
                            change Y₁ = L * X₁ + D at hL₁
                            change Y₂ = L * X₂ + D at hL₂
                            rw [hL₁, hL₂, hX12]
                          have hY1_ne0 : Y₁ ≠ 0 := by
                            intro h0; apply hY_ne
                            dsimp [W', lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]
                            linarith
                          have hY1_ne_self : Y₁ ≠ W'.negY X₁ Y₁ := by
                            dsimp [W', lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]
                            exact fun h => hY1_ne0 (by linarith)
                          have hslope1 : W'.slope X₁ X₂ Y₁ Y₂ = W'.slope X₁ X₁ Y₁ Y₁ := by
                            congr 1
                            · exact hX12.symm
                            · exact hY12_eq.symm
                          rw [hslope1, WeierstrassCurve.Affine.slope_of_Y_ne rfl hY1_ne_self]
                          dsimp [W', lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]
                          have htan := htanL hX12
                          field_simp [hY1_ne0]
                          linear_combination -htan
                        · rw [WeierstrassCurve.Affine.slope_of_X_ne hX12]
                          change Y₁ = L * X₁ + D at hL₁
                          change Y₂ = L * X₂ + D at hL₂
                          field_simp [sub_ne_zero.mpr hX12]
                          linear_combination hL₁ - hL₂
                      have hX₃_add' : (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂)) ^ 2 /
                          (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) ^ 2 = X₃ := hX₃_add
                      have hY₃_add' : (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ y₂)) *
                          ((W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) ^ 2 + d) /
                          (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) ^ 2 = -Y₃ := hY₃_add
                      rw [hslope_L, hX₃_add', hY₃_add']
                      dsimp [W', lemniscaticTwistCurve, WeierstrassCurve.Affine.addX,
                        WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                        WeierstrassCurve.Affine.negY]
                      change Y₁ = L * X₁ + D at hL₁
                      change Y₃ = L * X₃ + D at hL₃
                      change X₁ + X₂ + X₃ = L ^ 2 at hsumX
                      have hX3_eq : X₃ = L ^ 2 - X₁ - X₂ := by linarith [hsumX]
                      rw [hL₁, hL₃, hX3_eq]
                      exact ⟨by ring, by ring⟩

def cmQuadScaleHom (d : ℚ) (hd : d ≠ 0) :
    (lemniscaticTwistCurve (16 * d)).toAffine.Point →+
      (lemniscaticTwistCurve d).toAffine.Point where
  toFun
    | 0 => 0
    | .some (x := X') (y := Y') hP =>
        have hns : (lemniscaticTwistCurve d).toAffine.Nonsingular (X' / 4) (Y' / 8) := by
          have hd16 : 16 * d ≠ 0 := mul_ne_zero (by norm_num) hd
          have heq := (lemniscaticTwist_nonsingular_iff hd16 X' Y').mp hP
          rw [lemniscaticTwist_nonsingular_iff hd]
          linear_combination (1 / 64 : ℚ) * heq
        .some hns
  map_zero' := rfl
  map_add' := by
    intro P₁ P₂
    let W16 := (lemniscaticTwistCurve (16 * d)).toAffine
    let W := (lemniscaticTwistCurve d).toAffine
    cases P₁ with
    | zero =>
        rw [affinePoint_zero_eq, zero_add]
        exact (zero_add _).symm
    | @some x₁ y₁ h₁ =>
        cases P₂ with
        | zero =>
            rw [affinePoint_zero_eq, add_zero]
            exact (add_zero _).symm
        | @some x₂ y₂ h₂ =>
            by_cases hxy : x₁ = x₂ ∧ y₁ = W16.negY x₂ y₂
            · have hxy' : x₁ / 4 = x₂ / 4 ∧ y₁ / 8 = W.negY (x₂ / 4) (y₂ / 8) := by
                dsimp [W16, W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY] at hxy ⊢
                exact ⟨by linarith, by linarith⟩
              rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
                WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
            · have hxy' : ¬ (x₁ / 4 = x₂ / 4 ∧ y₁ / 8 = W.negY (x₂ / 4) (y₂ / 8)) := by
                intro h'
                apply hxy
                dsimp [W16, W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY] at h' ⊢
                exact ⟨by linarith, by linarith⟩
              rw [WeierstrassCurve.Affine.Point.add_some hxy,
                WeierstrassCurve.Affine.Point.add_some hxy',
                WeierstrassCurve.Affine.Point.some.injEq]
              have hslope : W.slope (x₁ / 4) (x₂ / 4) (y₁ / 8) (y₂ / 8) =
                  W16.slope x₁ x₂ y₁ y₂ / 2 := by
                by_cases hx12 : x₁ = x₂
                · have hy_ne : y₁ ≠ W16.negY x₂ y₂ := fun hy => hxy ⟨hx12, hy⟩
                  have hx12' : x₁ / 4 = x₂ / 4 := by rw [hx12]
                  have hy_ne' : y₁ / 8 ≠ W.negY (x₂ / 4) (y₂ / 8) := fun hy => hxy' ⟨hx12', hy⟩
                  rw [WeierstrassCurve.Affine.slope_of_Y_ne hx12 hy_ne,
                    WeierstrassCurve.Affine.slope_of_Y_ne hx12' hy_ne']
                  dsimp [W16, W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]
                  by_cases hy0 : y₁ = 0
                  · have heq1 := (lemniscaticTwist_nonsingular_iff
                      (mul_ne_zero (by norm_num) hd) x₁ y₁).mp h₁
                    have heq2 := (lemniscaticTwist_nonsingular_iff
                      (mul_ne_zero (by norm_num) hd) x₂ y₂).mp h₂
                    rw [hy0] at heq1
                    rw [← hx12, ← heq1] at heq2
                    have hy20 : y₂ = 0 := by nlinarith
                    exfalso; apply hy_ne
                    dsimp [W16, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]
                    linarith
                  · field_simp [hy0]; ring
                · have hx12' : x₁ / 4 ≠ x₂ / 4 := fun h => hx12 (by linarith)
                  rw [WeierstrassCurve.Affine.slope_of_X_ne hx12,
                    WeierstrassCurve.Affine.slope_of_X_ne hx12']
                  field_simp [sub_ne_zero.mpr hx12]
                  ring
              rw [hslope]
              dsimp [W16, W, lemniscaticTwistCurve, WeierstrassCurve.Affine.addX,
                WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                WeierstrassCurve.Affine.negY]
              exact ⟨by ring, by ring⟩

private def castLemniscaticTwistHom {d₁ d₂ : ℚ} (h : d₁ = d₂) :
    (lemniscaticTwistCurve d₁).toAffine.Point →+
      (lemniscaticTwistCurve d₂).toAffine.Point :=
  h ▸ AddMonoidHom.id _

def cmDualTwoIsogenyHom (d : ℚ) (hd : d ≠ 0) :
    (lemniscaticTwistCurve (-4 * d)).toAffine.Point →+
      (lemniscaticTwistCurve d).toAffine.Point :=
  (cmQuadScaleHom d hd).comp
    ((castLemniscaticTwistHom (by ring : -4 * (-4 * d) = 16 * d)).comp
      (cmTwoIsogenyHom (-4 * d) (mul_ne_zero (by norm_num) hd)))

lemma cmDualTwoIsogenyHom_apply_some {d X Y : ℚ} (hd : d ≠ 0)
    (hP : (lemniscaticTwistCurve (-4 * d)).toAffine.Nonsingular X Y) :
    cmDualTwoIsogenyHom d hd (.some hP) =
      if hX : X = 0 then 0
      else
        .some ((lemniscaticTwist_nonsingular_iff hd
            (Y ^ 2 / (4 * X ^ 2)) (Y * (X ^ 2 - 4 * d) / (8 * X ^ 2))).mpr (by
          have hd' : -4 * d ≠ 0 := mul_ne_zero (by norm_num) hd
          have heq := (lemniscaticTwist_nonsingular_iff hd' X Y).mp hP
          have h16 := cmTwoIsogeny_target_eq (d := -4 * d) hX heq
          have h1 : (Y * (X ^ 2 - 4 * d) / (8 * X ^ 2)) ^ 2 =
              (1 / 64 : ℚ) * (Y * (X ^ 2 + (-4 * d)) / X ^ 2) ^ 2 := by ring
          have h2 : (Y ^ 2 / (4 * X ^ 2)) ^ 3 - d * (Y ^ 2 / (4 * X ^ 2)) =
              (1 / 64 : ℚ) * ((Y ^ 2 / X ^ 2) ^ 3 - (-4 * (-4 * d)) * (Y ^ 2 / X ^ 2)) := by ring
          rw [h1, h2, h16])) := by
  have hring : -4 * (-4 * d) = 16 * d := by ring
  dsimp [cmDualTwoIsogenyHom]
  by_cases hX : X = 0
  · simp only [cmTwoIsogenyHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cmTwoIsogenyFun,
      dif_pos hX, map_zero]
  · simp only [cmTwoIsogenyHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cmTwoIsogenyFun,
      dif_neg hX]
    have hcast_some : ∀ {d₁ d₂ : ℚ} (he : d₁ = d₂) {u v : ℚ}
        (hu : (lemniscaticTwistCurve d₁).toAffine.Nonsingular u v)
        (hu' : (lemniscaticTwistCurve d₂).toAffine.Nonsingular u v),
        castLemniscaticTwistHom he (.some hu) = .some hu' := by
      intro d₁ d₂ he u v hu hu'
      subst he
      rfl
    have hd16 : 16 * d ≠ 0 := mul_ne_zero (by norm_num) hd
    have hns16 : (lemniscaticTwistCurve (16 * d)).toAffine.Nonsingular
        (Y ^ 2 / X ^ 2) (Y * (X ^ 2 + -4 * d) / X ^ 2) := by
      rw [lemniscaticTwist_nonsingular_iff hd16]
      have hd' : -4 * d ≠ 0 := mul_ne_zero (by norm_num) hd
      have heq := (lemniscaticTwist_nonsingular_iff hd' X Y).mp hP
      have h16 := cmTwoIsogeny_target_eq (d := -4 * d) hX heq
      linear_combination h16
    rw [hcast_some hring _ hns16]
    dsimp [cmQuadScaleHom]
    rw [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨by ring, by ring⟩

theorem cmTwoIsogeny_dual_comp_ker_and_image (d : ℚ) (hd : d ≠ 0) :
    (∀ P : (lemniscaticTwistCurve d).toAffine.Point,
      cmDualTwoIsogenyHom d hd (cmTwoIsogenyHom d hd P) = P + P) ∧
    (∀ Q : (lemniscaticTwistCurve (-4 * d)).toAffine.Point,
      cmTwoIsogenyHom d hd (cmDualTwoIsogenyHom d hd Q) = Q + Q) ∧
    (∀ P : (lemniscaticTwistCurve d).toAffine.Point,
      cmTwoIsogenyHom d hd P = 0 ↔ P = 0 ∨ P = cmTwoTorsionPt hd) ∧
    (∀ Q : (lemniscaticTwistCurve (-4 * d)).toAffine.Point,
      cmDualTwoIsogenyHom d hd Q = 0 ↔
        Q = 0 ∨ Q = cmTwoTorsionPt (mul_ne_zero (by norm_num) hd)) ∧
    (∀ {x y : ℚ} (hP : (lemniscaticTwistCurve d).toAffine.Nonsingular x y), x ≠ 0 →
      ((∃ Q, cmDualTwoIsogenyHom d hd Q = .some hP) ↔ ∃ t : ℚ, t ≠ 0 ∧ x = t ^ 2)) ∧
    (∀ {X Y : ℚ} (hQ : (lemniscaticTwistCurve (-4 * d)).toAffine.Nonsingular X Y), X ≠ 0 →
      ((∃ P, cmTwoIsogenyHom d hd P = .some hQ) ↔ ∃ T : ℚ, T ≠ 0 ∧ X = T ^ 2)) := by
  have hd' : -4 * d ≠ 0 := mul_ne_zero (by norm_num) hd

  have hcomp_general : ∀ {c : ℚ} (hc : c ≠ 0)
      (P : (lemniscaticTwistCurve c).toAffine.Point),
      cmDualTwoIsogenyHom c hc (cmTwoIsogenyHom c hc P) = P + P := by
    intro c hc P
    let W := (lemniscaticTwistCurve c).toAffine
    cases P with
    | zero =>
        rw [affinePoint_zero_eq, map_zero, map_zero, add_zero]
    | @some x y hP =>
        have heq := (lemniscaticTwist_nonsingular_iff hc x y).mp hP
        by_cases hx : x = 0
        · have hy : y = 0 := by rw [hx] at heq; nlinarith
          have hP_T : (WeierstrassCurve.Affine.Point.some hP : W.Point) = cmTwoTorsionPt hc := by
            dsimp [cmTwoTorsionPt]
            rw [WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨hx, hy⟩
          rw [hP_T, cmTwoTorsionPt_add_self hc]
          have hφ0 : cmTwoIsogenyHom c hc (cmTwoTorsionPt hc) = 0 := by
            change cmTwoIsogenyFun c hc (cmTwoTorsionPt hc) = 0
            dsimp [cmTwoTorsionPt, cmTwoIsogenyFun]
          rw [hφ0, map_zero]
        · by_cases hy : y = 0
          · have hy_neg : y = W.negY x y := by
              dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; linarith
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy_neg]
            have hφ : cmTwoIsogenyHom c hc (.some hP) = cmTwoIsogenyFun c hc (.some hP) := rfl
            rw [hφ]
            simp only [cmTwoIsogenyFun, dif_neg hx]
            rw [cmDualTwoIsogenyHom_apply_some hc]
            have hX0 : y ^ 2 / x ^ 2 = 0 := by rw [hy]; ring
            rw [dif_pos hX0]
          · have hy_ne_neg : y ≠ W.negY x y := by
              intro hb; apply hy
              dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY] at hb
              linarith
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg]
            have hφ : cmTwoIsogenyHom c hc (.some hP) = cmTwoIsogenyFun c hc (.some hP) := rfl
            rw [hφ]
            simp only [cmTwoIsogenyFun, dif_neg hx]
            rw [cmDualTwoIsogenyHom_apply_some hc]
            have hX_ne : y ^ 2 / x ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
            rw [dif_neg hX_ne, WeierstrassCurve.Affine.Point.some.injEq]
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
            dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.addX,
              WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.negY]
            have hc_eq : c = x ^ 2 - y ^ 2 / x := by field_simp [hx]; linarith
            refine ⟨?_, ?_⟩
            · rw [hc_eq]; field_simp [hx, hy]; ring
            · rw [hc_eq]; field_simp [hx, hy]; ring

  have hcomp_dual : ∀ Q : (lemniscaticTwistCurve (-4 * d)).toAffine.Point,
      cmTwoIsogenyHom d hd (cmDualTwoIsogenyHom d hd Q) = Q + Q := by
    intro Q
    let W' := (lemniscaticTwistCurve (-4 * d)).toAffine
    cases Q with
    | zero =>
        rw [affinePoint_zero_eq, map_zero, map_zero, add_zero]
    | @some X Y hQ =>
        have heq := (lemniscaticTwist_nonsingular_iff hd' X Y).mp hQ
        rw [cmDualTwoIsogenyHom_apply_some hd]
        by_cases hX : X = 0
        · have hY : Y = 0 := by rw [hX] at heq; nlinarith
          have hQ_T : (WeierstrassCurve.Affine.Point.some hQ : W'.Point) = cmTwoTorsionPt hd' := by
            dsimp [cmTwoTorsionPt]
            rw [WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨hX, hY⟩
          rw [dif_pos hX, map_zero, hQ_T, cmTwoTorsionPt_add_self hd']
        · rw [dif_neg hX]
          by_cases hY : Y = 0
          · have hY_neg : Y = W'.negY X Y := by
              dsimp [W', lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]; linarith
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hY_neg]
            dsimp only [cmTwoIsogenyHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            have hx0 : Y ^ 2 / (4 * X ^ 2) = 0 := by rw [hY]; ring
            simp only [cmTwoIsogenyFun, dif_pos hx0]
          · have hY_ne_neg : Y ≠ W'.negY X Y := by
              intro hb; apply hY
              dsimp [W', lemniscaticTwistCurve, WeierstrassCurve.Affine.negY] at hb
              linarith
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hY_ne_neg]
            dsimp only [cmTwoIsogenyHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            have hx_ne : Y ^ 2 / (4 * X ^ 2) ≠ 0 :=
              div_ne_zero (pow_ne_zero 2 hY) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))
            simp only [cmTwoIsogenyFun, dif_neg hx_ne, WeierstrassCurve.Affine.Point.some.injEq]
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hY_ne_neg]
            dsimp [W', lemniscaticTwistCurve, WeierstrassCurve.Affine.addX,
              WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.negY]
            have hd_eq : d = (Y ^ 2 / X - X ^ 2) / 4 := by field_simp [hX]; linarith
            refine ⟨?_, ?_⟩
            · rw [hd_eq]; field_simp [hX, hY]; ring
            · rw [hd_eq]; field_simp [hX, hY]; ring

  have hker_phi : ∀ P : (lemniscaticTwistCurve d).toAffine.Point,
      cmTwoIsogenyHom d hd P = 0 ↔ P = 0 ∨ P = cmTwoTorsionPt hd := by
    intro P
    cases P with
    | zero =>
        rw [affinePoint_zero_eq, map_zero]
        exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    | @some x y hP =>
        change cmTwoIsogenyFun d hd (.some hP) = 0 ↔ _
        by_cases hx : x = 0
        · have hy : y = 0 := by
            have heq := (lemniscaticTwist_nonsingular_iff hd x y).mp hP
            rw [hx] at heq; nlinarith
          simp only [cmTwoIsogenyFun, dif_pos hx, true_iff]
          right
          dsimp [cmTwoTorsionPt]
          rw [WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨hx, hy⟩
        · simp only [cmTwoIsogenyFun, dif_neg hx]
          constructor
          · intro h; cases h
          · rintro (h | h)
            · cases h
            · dsimp [cmTwoTorsionPt] at h
              rw [WeierstrassCurve.Affine.Point.some.injEq] at h
              exact absurd h.1 hx
  have hker_dual : ∀ Q : (lemniscaticTwistCurve (-4 * d)).toAffine.Point,
      cmDualTwoIsogenyHom d hd Q = 0 ↔ Q = 0 ∨ Q = cmTwoTorsionPt hd' := by
    intro Q
    cases Q with
    | zero =>
        rw [affinePoint_zero_eq, map_zero]
        exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
    | @some X Y hQ =>
        rw [cmDualTwoIsogenyHom_apply_some hd]
        by_cases hX : X = 0
        · have hY : Y = 0 := by
            have heq := (lemniscaticTwist_nonsingular_iff hd' X Y).mp hQ
            rw [hX] at heq; nlinarith
          rw [dif_pos hX]
          simp only [true_iff]
          right
          dsimp [cmTwoTorsionPt]
          rw [WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨hX, hY⟩
        · rw [dif_neg hX]
          constructor
          · intro h; cases h
          · rintro (h | h)
            · cases h
            · dsimp [cmTwoTorsionPt] at h
              rw [WeierstrassCurve.Affine.Point.some.injEq] at h
              exact absurd h.1 hX

  have him_dual : ∀ {x y : ℚ} (hP : (lemniscaticTwistCurve d).toAffine.Nonsingular x y), x ≠ 0 →
      ((∃ Q, cmDualTwoIsogenyHom d hd Q = .some hP) ↔ ∃ t : ℚ, t ≠ 0 ∧ x = t ^ 2) := by
    intro x y hP hx
    have heq := (lemniscaticTwist_nonsingular_iff hd x y).mp hP
    constructor
    · rintro ⟨Q, hQ_eq⟩
      cases Q with
      | zero => rw [affinePoint_zero_eq, map_zero] at hQ_eq; cases hQ_eq
      | @some X Y hQ =>
          rw [cmDualTwoIsogenyHom_apply_some hd] at hQ_eq
          by_cases hX : X = 0
          · rw [dif_pos hX] at hQ_eq; cases hQ_eq
          · rw [dif_neg hX, WeierstrassCurve.Affine.Point.some.injEq] at hQ_eq
            have hY_ne : Y ≠ 0 := by
              intro hY0; apply hx
              rw [← hQ_eq.1, hY0]; ring
            refine ⟨Y / (2 * X), div_ne_zero hY_ne (mul_ne_zero (by norm_num) hX), ?_⟩
            rw [← hQ_eq.1]; ring
    · rintro ⟨t, ht, hxt⟩
      let X := 2 * t ^ 2 + 2 * y / t
      let Y := 4 * t ^ 3 + 4 * y
      have hd_eq : d = t ^ 4 - y ^ 2 / t ^ 2 := by
        rw [hxt] at heq; field_simp [ht]; linarith
      have hX_ne : X ≠ 0 := by
        intro hX0
        have hy_eq : y = -t ^ 3 := by
          dsimp [X] at hX0
          have hm := congr_arg (fun z : ℚ => z * t) hX0
          dsimp only at hm
          field_simp [ht] at hm
          linarith
        have hdt0 : d * t ^ 2 = 0 := by
          rw [hy_eq, hxt] at heq; linear_combination heq
        exact hd ((mul_eq_zero.mp hdt0).resolve_right (pow_ne_zero 2 ht))
      have hQ_ns : (lemniscaticTwistCurve (-4 * d)).toAffine.Nonsingular X Y := by
        rw [lemniscaticTwist_nonsingular_iff hd', hd_eq]
        dsimp [X, Y]
        field_simp [ht]; ring
      refine ⟨.some hQ_ns, ?_⟩
      rw [cmDualTwoIsogenyHom_apply_some hd, dif_neg hX_ne,
        WeierstrassCurve.Affine.Point.some.injEq]
      have hY_TX : Y = 2 * t * X := by dsimp [X, Y]; field_simp [ht]; ring
      refine ⟨?_, ?_⟩
      · rw [hY_TX, hxt]
        field_simp [hX_ne]; ring
      · rw [hY_TX]
        have hX2_4d : X ^ 2 - 4 * d = (4 * y / t) * X := by
          rw [hd_eq]; dsimp [X]; field_simp [ht]; ring
        rw [hX2_4d]
        field_simp [hX_ne, ht]; ring

  have him_phi : ∀ {X Y : ℚ} (hQ : (lemniscaticTwistCurve (-4 * d)).toAffine.Nonsingular X Y),
      X ≠ 0 → ((∃ P, cmTwoIsogenyHom d hd P = .some hQ) ↔ ∃ T : ℚ, T ≠ 0 ∧ X = T ^ 2) := by
    intro X Y hQ hX
    have heq := (lemniscaticTwist_nonsingular_iff hd' X Y).mp hQ
    constructor
    · rintro ⟨P, hP_eq⟩
      cases P with
      | zero => rw [affinePoint_zero_eq, map_zero] at hP_eq; cases hP_eq
      | @some x y hP =>
          change cmTwoIsogenyFun d hd (.some hP) = .some hQ at hP_eq
          by_cases hx : x = 0
          · simp only [cmTwoIsogenyFun, dif_pos hx] at hP_eq; cases hP_eq
          · simp only [cmTwoIsogenyFun, dif_neg hx,
              WeierstrassCurve.Affine.Point.some.injEq] at hP_eq
            have hy_ne : y ≠ 0 := by
              intro hy0; apply hX
              rw [← hP_eq.1, hy0]; ring
            refine ⟨y / x, div_ne_zero hy_ne hx, ?_⟩
            rw [← hP_eq.1]; ring
    · rintro ⟨T, hT, hXT⟩
      let x := (T ^ 2 + Y / T) / 2
      let y := T * x
      have hd_eq : d = (Y ^ 2 / T ^ 2 - T ^ 4) / 4 := by
        rw [hXT] at heq; field_simp [hT]; linarith
      have hx_ne : x ≠ 0 := by
        intro hx0
        have hY_eq : Y = -T ^ 3 := by
          dsimp [x] at hx0
          have hm := congr_arg (fun z : ℚ => z * (2 * T)) hx0
          dsimp only at hm
          field_simp [hT] at hm
          linarith
        have hd0 : d = 0 := by rw [hd_eq, hY_eq]; field_simp [hT]; ring
        exact hd hd0
      have hP_ns : (lemniscaticTwistCurve d).toAffine.Nonsingular x y := by
        rw [lemniscaticTwist_nonsingular_iff hd, hd_eq]
        dsimp [x, y]
        field_simp [hT]; ring
      refine ⟨.some hP_ns, ?_⟩
      change cmTwoIsogenyFun d hd (.some hP_ns) = .some hQ
      simp only [cmTwoIsogenyFun, dif_neg hx_ne, WeierstrassCurve.Affine.Point.some.injEq]
      have hx2_d : x ^ 2 + d = (Y / T) * x := by
        rw [hd_eq]; dsimp [x]; field_simp [hT]; ring
      refine ⟨?_, ?_⟩
      · dsimp [y]; rw [hXT]; field_simp [hx_ne]
      · dsimp [y]; rw [hx2_d]; field_simp [hx_ne, hT]
  exact ⟨hcomp_general hd, hcomp_dual, hker_phi, hker_dual, him_dual, him_phi⟩

def ratNegBit (q : ℚ) : ZMod 2 :=
  if q < 0 then 1 else 0

def ratPrimeParity (p : ℕ) (q : ℚ) : ZMod 2 :=
  (padicValRat p q : ZMod 2)

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_prod_add_self (a : ZMod 2 × ZMod 2) : a + a = 0 := by
  ext <;> apply zmod2_add_self

lemma ratNegBit_mul {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    ratNegBit (q * r) = ratNegBit q + ratNegBit r := by
  unfold ratNegBit
  rcases lt_or_gt_of_ne hq with hq_neg | hq_pos <;>
    rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
  · have hpos : ¬ (q * r < 0) := not_lt.mpr (le_of_lt (mul_pos_of_neg_of_neg hq_neg hr_neg))
    simp [hq_neg, hr_neg, hpos]; decide
  · have hneg : q * r < 0 := mul_neg_of_neg_of_pos hq_neg hr_pos
    have hr_n : ¬ (r < 0) := not_lt.mpr (le_of_lt hr_pos)
    simp [hq_neg, hr_n, hneg]
  · have hneg : q * r < 0 := mul_neg_of_pos_of_neg hq_pos hr_neg
    have hq_n : ¬ (q < 0) := not_lt.mpr (le_of_lt hq_pos)
    simp [hq_n, hr_neg, hneg]
  · have hpos : ¬ (q * r < 0) := not_lt.mpr (le_of_lt (mul_pos hq_pos hr_pos))
    have hq_n : ¬ (q < 0) := not_lt.mpr (le_of_lt hq_pos)
    have hr_n : ¬ (r < 0) := not_lt.mpr (le_of_lt hr_pos)
    simp [hq_n, hr_n, hpos]

lemma ratNegBit_sq {q : ℚ} (hq : q ≠ 0) : ratNegBit (q ^ 2) = 0 := by
  rw [sq, ratNegBit_mul hq hq, zmod2_add_self]

lemma ratPrimeParity_mul (p : ℕ) [Fact p.Prime] {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    ratPrimeParity p (q * r) = ratPrimeParity p q + ratPrimeParity p r := by
  unfold ratPrimeParity
  rw [padicValRat.mul hq hr, Int.cast_add]

lemma ratPrimeParity_sq (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    ratPrimeParity p (q ^ 2) = 0 := by
  rw [sq, ratPrimeParity_mul p hq hq, zmod2_add_self]

lemma ratPrimeParity_neg (p : ℕ) (q : ℚ) :
    ratPrimeParity p (-q) = ratPrimeParity p q := by
  unfold ratPrimeParity
  rw [padicValRat.neg]

lemma ratPrimeParity_self (p : ℕ) [hp : Fact p.Prime] :
    ratPrimeParity p (p : ℚ) = 1 := by
  unfold ratPrimeParity
  have hv : padicValRat p (p : ℚ) = 1 := by
    rw [padicValRat.of_nat, padicValNat.self hp.out.one_lt]
    rfl
  rw [hv]; rfl

lemma ratPrimeParity_nat_not_dvd (p n : ℕ) [Fact p.Prime] (hnd : ¬ (p ∣ n)) :
    ratPrimeParity p (n : ℚ) = 0 := by
  unfold ratPrimeParity
  have hv : padicValRat p (n : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd]
    rfl
  rw [hv]; rfl

private lemma nat_isSquare_of_all_padicValNat_even :
    ∀ (n : ℕ), n ≠ 0 → (∀ p : ℕ, Nat.Prime p → Even (padicValNat p n)) →
      ∃ m : ℕ, n = m ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn0 heven
      rcases eq_or_ne n 1 with rfl | hn1
      · exact ⟨1, by ring⟩
      · let p := n.minFac
        have hp : Nat.Prime p := Nat.minFac_prime hn1
        haveI : Fact p.Prime := ⟨hp⟩
        have hpdvd : p ∣ n := Nat.minFac_dvd n
        have hpos_val : 1 ≤ padicValNat p n := by
          rw [← padicValNat_dvd_iff_le hn0, pow_one]
          exact hpdvd
        rcases heven p hp with ⟨k, hk⟩
        have h2_val : 2 ≤ padicValNat p n := by omega
        have hp2_dvd : p ^ 2 ∣ n := (padicValNat_dvd_iff_le hn0).mpr h2_val
        rcases hp2_dvd with ⟨n', hn'⟩
        have hn'0 : n' ≠ 0 := by intro h0; rw [h0, mul_zero] at hn'; exact hn0 hn'
        have hp2_gt1 : 1 < p ^ 2 := by
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        have hn'_lt : n' < n := by
          rw [hn']
          nlinarith [Nat.pos_of_ne_zero hn'0]
        have heven' : ∀ q : ℕ, Nat.Prime q → Even (padicValNat q n') := by
          intro q hq
          haveI : Fact q.Prime := ⟨hq⟩
          have hmul : padicValNat q n = padicValNat q (p ^ 2) + padicValNat q n' := by
            rw [hn']
            exact padicValNat.mul (pow_ne_zero 2 hp.ne_zero) hn'0
          have hpow : padicValNat q (p ^ 2) = 2 * padicValNat q p := padicValNat.pow 2 hp.ne_zero
          rcases heven q hq with ⟨r, hr⟩
          refine ⟨r - padicValNat q p, ?_⟩
          omega
        rcases ih n' hn'_lt hn'0 heven' with ⟨m', hm'⟩
        refine ⟨p * m', ?_⟩
        rw [hn', hm']; ring

lemma lemniscaticTwist_rat_abscissa_even_padicVal {d : ℤ}
    {x y : ℚ} (heq : y ^ 2 = x ^ 3 - (d : ℚ) * x) (hx : x ≠ 0) :
    (∀ p : ℕ, Nat.Prime p → Even (padicValNat p x.den)) ∧
    (∀ p : ℕ, Nat.Prime p → ¬ (p ∣ d.natAbs) → Even (padicValNat p x.num.natAbs)) := by
  have hW_eq : ((lemniscaticTwistCurve d).map (Int.castRingHom ℚ)).toAffine.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [lemniscaticTwistCurve, WeierstrassCurve.map]
    linarith
  have hden_even : ∀ p : ℕ, Nat.Prime p → Even (padicValNat p x.den) := by
    intro p hp
    rcases weierstrass_rat_denom_padicVal_balance (lemniscaticTwistCurve d) hp hW_eq with
      ⟨_, hu, _, _⟩
    set e := padicValNat p y.den - padicValNat p x.den
    exact ⟨e, by omega⟩
  refine ⟨hden_even, ?_⟩
  rcases nat_isSquare_of_all_padicValNat_even x.den x.pos.ne' hden_even with ⟨w, hw⟩
  intro p hp hp_nd_d
  haveI : Fact p.Prime := ⟨hp⟩
  have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw; exact x.pos.ne' (by simp [hw])
  have hx_eq : x = (x.num : ℚ) / ((w : ℚ) ^ 2) := by
    conv_lhs => rw [← x.num_div_den, hw]
    push_cast; rfl
  let yw : ℚ := y * (w : ℚ) ^ 3
  have hyw_sq : yw ^ 2 = ((x.num * (x.num ^ 2 - d * (w : ℤ) ^ 4) : ℤ) : ℚ) := by
    dsimp [yw]
    have hwq : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hw0
    calc (y * (w : ℚ) ^ 3) ^ 2
        = y ^ 2 * (w : ℚ) ^ 6 := by ring
      _ = (x ^ 3 - (d : ℚ) * x) * (w : ℚ) ^ 6 := by rw [heq]
      _ = (((x.num : ℚ) / (w : ℚ) ^ 2) ^ 3 - (d : ℚ) * ((x.num : ℚ) / (w : ℚ) ^ 2)) *
            (w : ℚ) ^ 6 := by conv_lhs => rw [hx_eq]
      _ = ((x.num * (x.num ^ 2 - d * (w : ℤ) ^ 4) : ℤ) : ℚ) := by
            push_cast; field_simp [hwq]
  have hyw_den1 : yw.den = 1 := by
    by_contra hne1
    let q := yw.den.minFac
    have hq_pr : Nat.Prime q := Nat.minFac_prime hne1
    have hq_dvd_den : q ∣ yw.den := Nat.minFac_dvd yw.den
    have hq_nd_num : ¬ ((q : ℤ) ∣ yw.num) := prime_not_dvd_rat_num_of_dvd_den hq_pr hq_dvd_den
    have hcross_q : (yw.num : ℚ) ^ 2 =
        ((x.num * (x.num ^ 2 - d * (w : ℤ) ^ 4) : ℤ) : ℚ) * (yw.den : ℚ) ^ 2 := by
      have hyw_div : yw = (yw.num : ℚ) / (yw.den : ℚ) := yw.num_div_den.symm
      have hdq : (yw.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr yw.pos.ne'
      have hs := hyw_sq
      conv_lhs at hs => rw [hyw_div]
      rw [div_pow] at hs
      exact (div_eq_iff (pow_ne_zero 2 hdq)).mp hs
    have hcross : yw.num ^ 2 =
        (x.num * (x.num ^ 2 - d * (w : ℤ) ^ 4)) * (yw.den : ℤ) ^ 2 := by
      exact_mod_cast hcross_q
    have hq_dvd_yden_int : (q : ℤ) ∣ (yw.den : ℤ) := Int.ofNat_dvd.mpr hq_dvd_den
    have hq_dvd_sq : (q : ℤ) ∣ yw.num ^ 2 := by
      rw [hcross]
      exact dvd_mul_of_dvd_right (dvd_trans hq_dvd_yden_int (dvd_pow_self _ (by decide))) _
    exact hq_nd_num ((Nat.prime_iff_prime_int.mp hq_pr).dvd_of_dvd_pow hq_dvd_sq)
  have hv_int : yw.num ^ 2 = x.num * (x.num ^ 2 - d * (w : ℤ) ^ 4) := by
    have hyw_eq_num : yw = (yw.num : ℚ) := by
      conv_lhs => rw [← yw.num_div_den, hyw_den1]
      simp
    rw [hyw_eq_num] at hyw_sq
    exact_mod_cast hyw_sq
  by_cases hp_dvd_u : p ∣ x.num.natAbs
  · have hp_nd_factor : ¬ (p ∣ (x.num ^ 2 - d * (w : ℤ) ^ 4).natAbs) := by
      intro hdvd_f
      have hp_f_int : (p : ℤ) ∣ (x.num ^ 2 - d * (w : ℤ) ^ 4) :=
        Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hdvd_f)
      have hp_u_int : (p : ℤ) ∣ x.num :=
        Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hp_dvd_u)
      have hp_u2 : (p : ℤ) ∣ x.num ^ 2 := dvd_trans hp_u_int (dvd_pow_self _ (by decide))
      have hp_dw4 : (p : ℤ) ∣ d * (w : ℤ) ^ 4 := by
        have hrew : d * (w : ℤ) ^ 4 = x.num ^ 2 - (x.num ^ 2 - d * (w : ℤ) ^ 4) := by ring
        rw [hrew]; exact dvd_sub hp_u2 hp_f_int
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hp_dw4 with hpd | hpw4
      · exact hp_nd_d (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hpd))
      · have hpw : p ∣ w :=
          Int.ofNat_dvd.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpw4)
        have hp_xden : p ∣ x.den := by
          rw [hw]; exact dvd_trans hpw (dvd_pow_self w (by decide))
        exact prime_not_dvd_rat_num_of_dvd_den hp hp_xden hp_u_int
    have hf_ne0 : (x.num ^ 2 - d * (w : ℤ) ^ 4).natAbs ≠ 0 := by
      intro h0
      apply hp_nd_factor
      rw [h0]; exact dvd_zero p
    have hu_ne0 : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
    have hvn_ne0 : yw.num.natAbs ≠ 0 := by
      have hprod_ne : x.num.natAbs * (x.num ^ 2 - d * (w : ℤ) ^ 4).natAbs ≠ 0 :=
        Nat.mul_ne_zero hu_ne0 hf_ne0
      have hnat_eq := congr_arg Int.natAbs hv_int
      rw [Int.natAbs_pow, Int.natAbs_mul] at hnat_eq
      intro h0; rw [h0] at hnat_eq; exact hprod_ne hnat_eq.symm
    have hnat_eq : yw.num.natAbs ^ 2 =
        x.num.natAbs * (x.num ^ 2 - d * (w : ℤ) ^ 4).natAbs := by
      have h := congr_arg Int.natAbs hv_int
      simpa only [Int.natAbs_pow, Int.natAbs_mul] using h
    have hval_f0 : padicValNat p (x.num ^ 2 - d * (w : ℤ) ^ 4).natAbs = 0 :=
      padicValNat.eq_zero_of_not_dvd hp_nd_factor
    have hval_eq : 2 * padicValNat p yw.num.natAbs = padicValNat p x.num.natAbs := by
      calc 2 * padicValNat p yw.num.natAbs
          = padicValNat p (yw.num.natAbs ^ 2) := (padicValNat.pow 2 hvn_ne0).symm
        _ = padicValNat p (x.num.natAbs * (x.num ^ 2 - d * (w : ℤ) ^ 4).natAbs) := by
              rw [hnat_eq]
        _ = padicValNat p x.num.natAbs +
              padicValNat p (x.num ^ 2 - d * (w : ℤ) ^ 4).natAbs :=
              padicValNat.mul hu_ne0 hf_ne0
        _ = padicValNat p x.num.natAbs := by rw [hval_f0, add_zero]
    exact ⟨padicValNat p yw.num.natAbs, by omega⟩
  · rw [padicValNat.eq_zero_of_not_dvd hp_dvd_u]
    exact Even.zero

def kummerConnectingFun (d : ℚ) (χ : ℚ → ZMod 2 × ZMod 2) :
    (lemniscaticTwistCurve d).toAffine.Point → ZMod 2 × ZMod 2
  | 0 => 0
  | .some (x := x) (y := _) _ => if x = 0 then χ (-d) else χ x

def kummerConnectingHom (d : ℚ) (hd : d ≠ 0)
    (χ : ℚ → ZMod 2 × ZMod 2)
    (hχ_mul : ∀ {q r : ℚ}, q ≠ 0 → r ≠ 0 → χ (q * r) = χ q + χ r)
    (hχ_sq : ∀ {q : ℚ}, q ≠ 0 → χ (q ^ 2) = 0) :
    (lemniscaticTwistCurve d).toAffine.Point →+ ZMod 2 × ZMod 2 where
  toFun := kummerConnectingFun d χ
  map_zero' := rfl
  map_add' := by
    have hχ_div : ∀ {q r : ℚ}, q ≠ 0 → r ≠ 0 → χ (q / r) = χ q + χ r := by
      intro q r hq hr
      have h : q = (q / r) * r := (div_mul_cancel₀ q hr).symm
      have hqr : q / r ≠ 0 := div_ne_zero hq hr
      have hm := congr_arg χ h
      rw [hχ_mul hqr hr] at hm
      calc χ (q / r)
          = χ (q / r) + (χ r + χ r) := by rw [zmod2_prod_add_self, add_zero]
        _ = (χ (q / r) + χ r) + χ r := by abel
        _ = χ q + χ r := by rw [← hm]
    have hT_val : kummerConnectingFun d χ (cmTwoTorsionPt hd) = χ (-d) := by
      dsimp [kummerConnectingFun, cmTwoTorsionPt]
    intro P₁ P₂
    let W := (lemniscaticTwistCurve d).toAffine
    cases P₁ with
    | zero =>
        rw [affinePoint_zero_eq, zero_add]
        exact (zero_add _).symm
    | @some x₁ y₁ h₁ =>
        cases P₂ with
        | zero =>
            rw [affinePoint_zero_eq, add_zero]
            exact (add_zero _).symm
        | @some x₂ y₂ h₂ =>
            have hmd : -d ≠ 0 := neg_ne_zero.mpr hd
            by_cases hx₁ : x₁ = 0
            · have hy₁ : y₁ = 0 := by
                have heq := (lemniscaticTwist_nonsingular_iff hd x₁ y₁).mp h₁
                rw [hx₁] at heq; nlinarith
              have hP₁_T : (WeierstrassCurve.Affine.Point.some h₁ : W.Point) =
                  cmTwoTorsionPt hd := by
                dsimp [cmTwoTorsionPt]
                rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₁, hy₁⟩
              by_cases hx₂ : x₂ = 0
              · have hy₂ : y₂ = 0 := by
                  have heq := (lemniscaticTwist_nonsingular_iff hd x₂ y₂).mp h₂
                  rw [hx₂] at heq; nlinarith
                have hP₂_T : (WeierstrassCurve.Affine.Point.some h₂ : W.Point) =
                    cmTwoTorsionPt hd := by
                  dsimp [cmTwoTorsionPt]
                  rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₂, hy₂⟩
                rw [hP₁_T, hP₂_T, cmTwoTorsionPt_add_self hd, hT_val]
                exact (zmod2_prod_add_self _).symm
              · rcases cmTwoTorsionPt_add_some hd h₂ hx₂ with ⟨hP', hadd⟩
                rw [hP₁_T, hadd, hT_val]
                dsimp [kummerConnectingFun]
                have hx' : -d / x₂ ≠ 0 := div_ne_zero hmd hx₂
                rw [if_neg hx₂, if_neg hx']
                exact hχ_div hmd hx₂
            · by_cases hx₂ : x₂ = 0
              · have hy₂ : y₂ = 0 := by
                  have heq := (lemniscaticTwist_nonsingular_iff hd x₂ y₂).mp h₂
                  rw [hx₂] at heq; nlinarith
                have hP₂_T : (WeierstrassCurve.Affine.Point.some h₂ : W.Point) =
                    cmTwoTorsionPt hd := by
                  dsimp [cmTwoTorsionPt]
                  rw [WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx₂, hy₂⟩
                rcases cmTwoTorsionPt_add_some hd h₁ hx₁ with ⟨hP', hadd⟩
                rw [hP₂_T, add_comm (.some h₁) (cmTwoTorsionPt hd), hadd, hT_val]
                dsimp [kummerConnectingFun]
                have hx' : -d / x₁ ≠ 0 := div_ne_zero hmd hx₁
                rw [if_neg hx₁, if_neg hx', hχ_div hmd hx₁, add_comm]
              · by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
                · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
                  dsimp [kummerConnectingFun]
                  rw [if_neg hx₁, if_neg hx₂, hxy.1]
                  exact (zmod2_prod_add_self _).symm
                · let l := W.slope x₁ x₂ y₁ y₂
                  let b := y₁ - l * x₁
                  let x₃ := W.addX x₁ x₂ l
                  by_cases hx₃ : x₃ = 0
                  · have h₃ : W.Nonsingular x₃ (W.addY x₁ x₂ y₁ l) :=
                      WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
                    have hy₃0 : W.addY x₁ x₂ y₁ l = 0 := by
                      have heq3 := (lemniscaticTwist_nonsingular_iff hd x₃ _).mp h₃
                      rw [hx₃] at heq3; nlinarith
                    have hsum_T : (WeierstrassCurve.Affine.Point.some h₁ : W.Point) + .some h₂ =
                        cmTwoTorsionPt hd := by
                      rw [WeierstrassCurve.Affine.Point.add_some hxy]
                      dsimp [cmTwoTorsionPt]
                      rw [WeierstrassCurve.Affine.Point.some.injEq]
                      exact ⟨hx₃, hy₃0⟩
                    have hP₁_eq : (WeierstrassCurve.Affine.Point.some h₁ : W.Point) =
                        cmTwoTorsionPt hd + -(.some h₂) := by
                      calc (WeierstrassCurve.Affine.Point.some h₁ : W.Point)
                          = ((WeierstrassCurve.Affine.Point.some h₁ : W.Point) + .some h₂) +
                              -(.some h₂) := by abel
                        _ = cmTwoTorsionPt hd + -(.some h₂) := by rw [hsum_T]
                    rw [WeierstrassCurve.Affine.Point.neg_some] at hP₁_eq
                    have h₂_neg : W.Nonsingular x₂ (W.negY x₂ y₂) := by
                      have heq2 := (lemniscaticTwist_nonsingular_iff hd x₂ y₂).mp h₂
                      rw [lemniscaticTwist_nonsingular_iff hd]
                      dsimp [W, lemniscaticTwistCurve, WeierstrassCurve.Affine.negY]
                      linear_combination heq2
                    rcases cmTwoTorsionPt_add_some hd h₂_neg hx₂ with ⟨hP', hadd⟩
                    rw [hadd, WeierstrassCurve.Affine.Point.some.injEq] at hP₁_eq
                    rw [hsum_T, hT_val]
                    dsimp [kummerConnectingFun]
                    rw [if_neg hx₁, if_neg hx₂, hP₁_eq.1, hχ_div hmd hx₂]
                    rw [add_assoc, zmod2_prod_add_self, add_zero]
                  · rcases lemniscaticTwist_collinear_vieta hd h₁ h₂ hxy with
                      ⟨_, _, _, _, _, hC0⟩
                    have hb_ne : b ≠ 0 := by
                      intro hb0
                      change b ^ 2 = x₁ * x₂ * x₃ at hC0
                      have h0 : x₁ * x₂ * x₃ = 0 := by rw [← hC0, hb0]; ring
                      exact hx₃ ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hx₁ hx₂))
                    rw [WeierstrassCurve.Affine.Point.add_some hxy]
                    dsimp only [kummerConnectingFun]
                    have hx₃' : W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) ≠ 0 := hx₃
                    rw [if_neg hx₁, if_neg hx₂, if_neg hx₃']
                    change χ x₃ = χ x₁ + χ x₂
                    change b ^ 2 = x₁ * x₂ * x₃ at hC0
                    have hsum0 : χ x₁ + χ x₂ + χ x₃ = 0 := by
                      rw [← hχ_mul hx₁ hx₂, ← hχ_mul (mul_ne_zero hx₁ hx₂) hx₃, ← hC0, hχ_sq hb_ne]
                    calc χ x₃
                        = (χ x₁ + χ x₁) + (χ x₂ + χ x₂) + χ x₃ := by
                            rw [zmod2_prod_add_self, zmod2_prod_add_self, zero_add, zero_add]
                      _ = (χ x₁ + χ x₂ + χ x₃) + (χ x₁ + χ x₂) := by abel
                      _ = χ x₁ + χ x₂ := by rw [hsum0, zero_add]

private instance factNatPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance factNatPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev dualParam17 : ℚ := -4 * 17

def phi17Hom :
    (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point →+
      (lemniscaticTwistCurve dualParam17).toAffine.Point :=
  cmTwoIsogenyHom 17 (by norm_num)

def dualPhi17Hom :
    (lemniscaticTwistCurve dualParam17).toAffine.Point →+
      (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point :=
  cmDualTwoIsogenyHom 17 (by norm_num)

def kummerAlpha17 :
    (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point →+ ZMod 2 × ZMod 2 :=
  kummerConnectingHom 17 (by norm_num)
    (fun q => (ratNegBit q, ratPrimeParity 17 q))
    (fun hq hr => Prod.ext (ratNegBit_mul hq hr) (ratPrimeParity_mul 17 hq hr))
    (fun hq => Prod.ext (ratNegBit_sq hq) (ratPrimeParity_sq 17 hq))

def kummerDualAlpha17 :
    (lemniscaticTwistCurve dualParam17).toAffine.Point →+ ZMod 2 × ZMod 2 :=
  kummerConnectingHom dualParam17 (by norm_num)
    (fun q => (ratPrimeParity 2 q, ratPrimeParity 17 q))
    (fun hq hr => Prod.ext (ratPrimeParity_mul 2 hq hr) (ratPrimeParity_mul 17 hq hr))
    (fun hq => Prod.ext (ratPrimeParity_sq 2 hq) (ratPrimeParity_sq 17 hq))

lemma kummerAlpha17_some {x y : ℚ}
    (hP : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Nonsingular x y) :
    kummerAlpha17 (.some hP) =
      if x = 0 then (ratNegBit (-17), ratPrimeParity 17 (-17))
      else (ratNegBit x, ratPrimeParity 17 x) := rfl

lemma kummerDualAlpha17_some {X Y : ℚ}
    (hQ : (lemniscaticTwistCurve dualParam17).toAffine.Nonsingular X Y) :
    kummerDualAlpha17 (.some hQ) =
      if X = 0 then (ratPrimeParity 2 (-dualParam17), ratPrimeParity 17 (-dualParam17))
      else (ratPrimeParity 2 X, ratPrimeParity 17 X) := rfl

lemma kummerAlpha17_torsion (hd17 : (17 : ℚ) ≠ 0) :
    kummerAlpha17 (cmTwoTorsionPt hd17) = (1, 1) := by
  dsimp [cmTwoTorsionPt]
  rw [kummerAlpha17_some, if_pos rfl, ratPrimeParity_neg,
    show (17 : ℚ) = ((17 : ℕ) : ℚ) by norm_num, ratPrimeParity_self 17]
  unfold ratNegBit; norm_num

lemma kummerDualAlpha17_torsion (hd68 : dualParam17 ≠ 0) :
    kummerDualAlpha17 (cmTwoTorsionPt hd68) = (0, 1) := by
  dsimp [cmTwoTorsionPt]
  rw [kummerDualAlpha17_some, if_pos rfl,
    show (-dualParam17 : ℚ) = (2 : ℚ) ^ 2 * ((17 : ℕ) : ℚ) by norm_num,
    ratPrimeParity_mul 2 (by norm_num) (by norm_num),
    ratPrimeParity_mul 17 (by norm_num) (by norm_num),
    ratPrimeParity_sq 2 (by norm_num),
    ratPrimeParity_sq 17 (by norm_num),
    ratPrimeParity_nat_not_dvd 2 17 (by decide),
    ratPrimeParity_self 17, add_zero, zero_add]

private lemma ratPrimeParity_zero_implies_even_num {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hq_den : Even (padicValNat p q.den))
    (hpar0 : ratPrimeParity p q = 0) :
    Even (padicValNat p q.num.natAbs) := by
  unfold ratPrimeParity padicValRat at hpar0
  have hval_int : padicValInt p q.num = (padicValNat p q.num.natAbs : ℤ) := rfl
  rw [hval_int] at hpar0
  have hdvd2 : (2 : ℤ) ∣ ((padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hpar0
  rcases hdvd2 with ⟨k, hk⟩
  rcases hq_den with ⟨m, hm⟩
  refine ⟨(k + (m : ℤ)).toNat, ?_⟩
  omega

private lemma rat_isSquare_of_pos_and_all_even {q : ℚ} (hq_pos : 0 < q)
    (hden : ∀ p : ℕ, Nat.Prime p → Even (padicValNat p q.den))
    (hnum : ∀ p : ℕ, Nat.Prime p → Even (padicValNat p q.num.natAbs)) :
    ∃ t : ℚ, t ≠ 0 ∧ q = t ^ 2 := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hn_ne0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum_pos.ne'
  rcases nat_isSquare_of_all_padicValNat_even q.num.natAbs hn_ne0 hnum with ⟨a, ha⟩
  rcases nat_isSquare_of_all_padicValNat_even q.den q.pos.ne' hden with ⟨b, hb⟩
  have ha0 : a ≠ 0 := by intro h0; rw [h0] at ha; exact hn_ne0 (by simp [ha])
  have hb0 : b ≠ 0 := by intro h0; rw [h0] at hb; exact q.pos.ne' (by simp [hb])
  have hnum_eq : q.num = (a : ℤ) ^ 2 := by
    have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
    rw [← h1, ha]; push_cast; rfl
  refine ⟨(a : ℚ) / (b : ℚ), div_ne_zero (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0), ?_⟩
  conv_lhs => rw [← q.num_div_den, hnum_eq, hb]
  push_cast; ring

theorem kummer17_exactness_and_selmer_surjectivity :
    (∀ P, dualPhi17Hom (phi17Hom P) = P + P) ∧
    (∀ Q, phi17Hom (dualPhi17Hom Q) = Q + Q) ∧
    (∀ P, kummerAlpha17 P = 0 ↔ ∃ Q, dualPhi17Hom Q = P) ∧
    Function.Surjective kummerAlpha17 ∧
    (∀ Q, kummerDualAlpha17 Q = 0 ↔ ∃ P, phi17Hom P = Q) ∧
    Function.Surjective kummerDualAlpha17 := by
  have hd17 : (17 : ℚ) ≠ 0 := by norm_num
  have hd68 : dualParam17 ≠ 0 := by norm_num
  rcases cmTwoIsogeny_dual_comp_ker_and_image 17 hd17 with
    ⟨hc1, hc2, hker1, hker2, him_dual, him_phi⟩

  have hpar17_pos17 : ratPrimeParity 17 (17 : ℚ) = 1 := by
    simpa using ratPrimeParity_self 17
  have hpar17_neg17 : ratPrimeParity 17 (-17 : ℚ) = 1 := by
    rw [ratPrimeParity_neg]; exact hpar17_pos17
  have hpar17_neg1 : ratPrimeParity 17 (-1 : ℚ) = 0 := by
    rw [ratPrimeParity_neg]
    simpa using ratPrimeParity_nat_not_dvd 17 1 (by decide)
  have hpar17_2 : ratPrimeParity 17 (2 : ℚ) = 0 := by
    simpa using ratPrimeParity_nat_not_dvd 17 2 (by decide)
  have hpar2_2 : ratPrimeParity 2 (2 : ℚ) = 1 := by
    simpa using ratPrimeParity_self 2
  have hpar2_17 : ratPrimeParity 2 (17 : ℚ) = 0 := by
    simpa using ratPrimeParity_nat_not_dvd 2 17 (by decide)
  have hpar2_68 : ratPrimeParity 2 (-dualParam17) = 0 := by
    rw [show (-dualParam17 : ℚ) = (2 : ℚ) ^ 2 * 17 by norm_num,
      ratPrimeParity_mul 2 (by norm_num) (by norm_num),
      ratPrimeParity_sq 2 (by norm_num), hpar2_17, add_zero]
  have hpar17_68 : ratPrimeParity 17 (-dualParam17) = 1 := by
    rw [show (-dualParam17 : ℚ) = (2 : ℚ) ^ 2 * 17 by norm_num,
      ratPrimeParity_mul 17 (by norm_num) (by norm_num),
      ratPrimeParity_sq 17 (by norm_num), hpar17_pos17, zero_add]

  have hexact_E : ∀ P, kummerAlpha17 P = 0 ↔ ∃ Q, dualPhi17Hom Q = P := by
    intro P
    constructor
    · intro h0
      cases P with
      | zero => exact ⟨0, map_zero _⟩
      | @some x y hP =>
          rw [kummerAlpha17_some] at h0
          by_cases hx : x = 0
          · rw [if_pos hx] at h0
            have h1 : ratNegBit (-17) = 0 := congr_arg Prod.fst h0
            unfold ratNegBit at h1
            norm_num at h1
          · rw [if_neg hx] at h0
            have hneg0 : ratNegBit x = 0 := congr_arg Prod.fst h0
            have h17_0 : ratPrimeParity 17 x = 0 := congr_arg Prod.snd h0
            have hx_pos : 0 < x := by
              unfold ratNegBit at hneg0
              by_cases hlt : x < 0
              · rw [if_pos hlt] at hneg0; cases hneg0
              · exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx)
            have heq := (lemniscaticTwist_nonsingular_iff hd17 x y).mp hP
            rcases lemniscaticTwist_rat_abscissa_even_padicVal (d := 17)
              (by simpa using heq) hx with ⟨hden_ev, hnum_unram⟩
            have hnum_ev : ∀ p : ℕ, Nat.Prime p → Even (padicValNat p x.num.natAbs) := by
              intro p hp
              by_cases hp17 : p = 17
              · subst hp17
                exact ratPrimeParity_zero_implies_even_num (hden_ev 17 hp) h17_0
              · have hnd : ¬ (p ∣ (17 : ℤ).natAbs) := by
                  change ¬ (p ∣ 17)
                  rw [Nat.dvd_prime (by decide : Nat.Prime 17)]
                  rintro (rfl | rfl)
                  · exact hp.ne_one rfl
                  · exact hp17 rfl
                exact hnum_unram p hp hnd
            rcases rat_isSquare_of_pos_and_all_even hx_pos hden_ev hnum_ev with ⟨t, ht, hxt⟩
            exact (him_dual hP hx).mpr ⟨t, ht, hxt⟩
    · rintro ⟨Q, rfl⟩
      dsimp [dualPhi17Hom]
      cases hp : cmDualTwoIsogenyHom 17 hd17 Q with
      | zero => rfl
      | @some x y hP =>
          by_cases hx : x = 0
          · exfalso
            cases Q with
            | zero => rw [affinePoint_zero_eq, map_zero] at hp; cases hp
            | @some X Y hQ0 =>
                rw [cmDualTwoIsogenyHom_apply_some hd17] at hp
                by_cases hX : X = 0
                · rw [dif_pos hX] at hp; cases hp
                · rw [dif_neg hX, WeierstrassCurve.Affine.Point.some.injEq] at hp
                  have hY0 : Y = 0 := by
                    have h1 := hp.1
                    rw [hx] at h1
                    have hm : Y ^ 2 = 0 := (div_eq_zero_iff.mp h1).resolve_right
                      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))
                    exact eq_zero_of_pow_eq_zero hm
                  have heq0 := (lemniscaticTwist_nonsingular_iff hd68 X Y).mp hQ0
                  rw [hY0] at heq0
                  have hpos : 0 < X ^ 2 + 68 := by positivity
                  have hfac : X * (X ^ 2 + 68) = 0 := by dsimp [dualParam17] at heq0; linarith
                  rcases mul_eq_zero.mp hfac with h1 | h2
                  · exact hX h1
                  · linarith
          · rcases (him_dual hP hx).mp ⟨Q, hp⟩ with ⟨t, ht, hxt⟩
            rw [kummerAlpha17_some, if_neg hx, hxt, ratNegBit_sq ht, ratPrimeParity_sq 17 ht]
            rfl

  have hsurj_E : Function.Surjective kummerAlpha17 := by
    have hnsQ1 : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Nonsingular (-1) 4 :=
      (lemniscaticTwist_nonsingular_iff hd17 (-1) 4).mpr (by norm_num)
    have hnsQT : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Nonsingular 17 68 :=
      (lemniscaticTwist_nonsingular_iff hd17 17 68).mpr (by norm_num)
    rintro ⟨b₁, b₂⟩
    fin_cases b₁ <;> fin_cases b₂
    · exact ⟨0, rfl⟩
    · refine ⟨.some hnsQT, ?_⟩
      rw [kummerAlpha17_some, if_neg (by norm_num), hpar17_pos17]
      unfold ratNegBit; norm_num
    · refine ⟨.some hnsQ1, ?_⟩
      rw [kummerAlpha17_some, if_neg (by norm_num), hpar17_neg1]
      unfold ratNegBit; norm_num
    · exact ⟨cmTwoTorsionPt hd17, kummerAlpha17_torsion hd17⟩

  have hexact_Ehat : ∀ Q, kummerDualAlpha17 Q = 0 ↔ ∃ P, phi17Hom P = Q := by
    intro Q
    constructor
    · intro h0
      cases Q with
      | zero => exact ⟨0, map_zero _⟩
      | @some X Y hQ =>
          rw [kummerDualAlpha17_some] at h0
          by_cases hX : X = 0
          · rw [if_pos hX] at h0
            have h2 : ratPrimeParity 17 (-dualParam17) = 0 := congr_arg Prod.snd h0
            rw [hpar17_68] at h2
            cases h2
          · rw [if_neg hX] at h0
            have h2_0 : ratPrimeParity 2 X = 0 := congr_arg Prod.fst h0
            have h17_0 : ratPrimeParity 17 X = 0 := congr_arg Prod.snd h0
            have heq := (lemniscaticTwist_nonsingular_iff hd68 X Y).mp hQ
            have hX_pos : 0 < X := by
              have hsq_nn : 0 ≤ Y ^ 2 := sq_nonneg Y
              have hfac : Y ^ 2 = X * (X ^ 2 + 68) := by dsimp [dualParam17] at heq; linarith
              have hsum_pos : 0 < X ^ 2 + 68 := by positivity
              by_contra hnot_pos
              have hX_neg : X < 0 := lt_of_le_of_ne (not_lt.mp hnot_pos) hX
              have hprod_neg : X * (X ^ 2 + 68) < 0 := mul_neg_of_neg_of_pos hX_neg hsum_pos
              linarith
            have heq_int : Y ^ 2 = X ^ 3 - ((-68 : ℤ) : ℚ) * X := by
              dsimp [dualParam17] at heq; push_cast; linarith
            rcases lemniscaticTwist_rat_abscissa_even_padicVal (d := -68) heq_int hX with
              ⟨hden_ev, hnum_unram⟩
            have hnum_ev : ∀ p : ℕ, Nat.Prime p → Even (padicValNat p X.num.natAbs) := by
              intro p hp
              by_cases hp2 : p = 2
              · subst hp2
                exact ratPrimeParity_zero_implies_even_num (hden_ev 2 hp) h2_0
              · by_cases hp17 : p = 17
                · subst hp17
                  exact ratPrimeParity_zero_implies_even_num (hden_ev 17 hp) h17_0
                · have hnd : ¬ (p ∣ (-68 : ℤ).natAbs) := by
                    change ¬ (p ∣ 68)
                    intro hdvd
                    have hfac68 : 68 = 2 ^ 2 * 17 := by decide
                    rw [hfac68] at hdvd
                    rcases hp.dvd_mul.mp hdvd with hd2 | hd17'
                    · exact hp2 ((Nat.dvd_prime (by decide)).mp (hp.dvd_of_dvd_pow hd2) |>.resolve_left hp.ne_one)
                    · exact hp17 ((Nat.dvd_prime (by decide)).mp hd17' |>.resolve_left hp.ne_one)
                  exact hnum_unram p hp hnd
            rcases rat_isSquare_of_pos_and_all_even hX_pos hden_ev hnum_ev with ⟨T, hT, hXT⟩
            exact (him_phi hQ hX).mpr ⟨T, hT, hXT⟩
    · rintro ⟨P, rfl⟩
      cases P with
      | zero => rw [affinePoint_zero_eq, map_zero, map_zero]
      | @some x y hP =>
          have hφ : phi17Hom (.some hP) = cmTwoIsogenyFun 17 hd17 (.some hP) := rfl
          rw [hφ]
          by_cases hx : x = 0
          · simp only [cmTwoIsogenyFun, dif_pos hx, map_zero]
          · have hy : y ≠ 0 := by
              intro hy0
              have heq := (lemniscaticTwist_nonsingular_iff hd17 x y).mp hP
              rw [hy0] at heq
              have hx2 : x ^ 2 = 17 := by
                have hfac : x * (x ^ 2 - 17) = 0 := by linarith
                linarith [(mul_eq_zero.mp hfac).resolve_left hx]
              have hv : padicValRat 17 (x ^ 2) = padicValRat 17 17 := by rw [hx2]
              have hr1 : ratPrimeParity 17 (x ^ 2) = ratPrimeParity 17 17 :=
                congr_arg (fun n : ℤ => (n : ZMod 2)) hv
              rw [ratPrimeParity_sq 17 hx, hpar17_pos17] at hr1
              cases hr1
            simp only [cmTwoIsogenyFun, dif_neg hx]
            have hX_ne : y ^ 2 / x ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
            rw [kummerDualAlpha17_some, if_neg hX_ne]
            have hsq : y ^ 2 / x ^ 2 = (y / x) ^ 2 := by ring
            rw [hsq, ratPrimeParity_sq 2 (div_ne_zero hy hx),
              ratPrimeParity_sq 17 (div_ne_zero hy hx)]
            rfl

  have hsurj_Ehat : Function.Surjective kummerDualAlpha17 := by
    have hnsR : (lemniscaticTwistCurve dualParam17).toAffine.Nonsingular 2 12 :=
      (lemniscaticTwist_nonsingular_iff hd68 2 12).mpr (by norm_num)
    have hnsRT : (lemniscaticTwistCurve dualParam17).toAffine.Nonsingular 34 (-204) :=
      (lemniscaticTwist_nonsingular_iff hd68 34 (-204)).mpr (by norm_num)
    rintro ⟨b₁, b₂⟩
    rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨cmTwoTorsionPt hd68, kummerDualAlpha17_torsion hd68⟩
    · refine ⟨.some hnsR, ?_⟩
      rw [kummerDualAlpha17_some, if_neg (by norm_num), hpar2_2, hpar17_2]
    · refine ⟨.some hnsRT, ?_⟩
      rw [kummerDualAlpha17_some, if_neg (by norm_num)]
      have h34_2 : ratPrimeParity 2 (34 : ℚ) = 1 := by
        rw [show (34 : ℚ) = 2 * 17 by norm_num,
          ratPrimeParity_mul 2 (by norm_num) (by norm_num), hpar2_2, hpar2_17, add_zero]
      have h34_17 : ratPrimeParity 17 (34 : ℚ) = 1 := by
        rw [show (34 : ℚ) = 2 * 17 by norm_num,
          ratPrimeParity_mul 17 (by norm_num) (by norm_num), hpar17_2, hpar17_pos17, zero_add]
      rw [h34_2, h34_17]
  exact ⟨hc1, hc2, hexact_E, hsurj_E, hexact_Ehat, hsurj_Ehat⟩

def alpha17CosetRep : ZMod 2 × ZMod 2 → (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point :=
  let hd17 : (17 : ℚ) ≠ 0 := by norm_num
  let Q₁ : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point :=
    .some ((lemniscaticTwist_nonsingular_iff hd17 (-1) 4).mpr (by norm_num))
  let T₀ : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point := cmTwoTorsionPt hd17
  fun c =>
    (if c.1 = 1 then Q₁ else 0) + (if c.2 = 1 then Q₁ + T₀ else 0)

private lemma alpha17CosetRep_zero : alpha17CosetRep 0 = 0 := by
  dsimp [alpha17CosetRep]
  exact add_zero 0

lemma kummerAlpha17_cosetRep (c : ZMod 2 × ZMod 2) :
    kummerAlpha17 (alpha17CosetRep c) = c := by
  have hd17 : (17 : ℚ) ≠ 0 := by norm_num
  have hQ1 : kummerAlpha17
      (.some ((lemniscaticTwist_nonsingular_iff hd17 (-1) 4).mpr (by norm_num))) = (1, 0) := by
    rw [kummerAlpha17_some, if_neg (by norm_num), ratPrimeParity_neg,
      show (1 : ℚ) = ((1 : ℕ) : ℚ) by norm_num, ratPrimeParity_nat_not_dvd 17 1 (by decide)]
    unfold ratNegBit; norm_num
  have hT0 : kummerAlpha17 (cmTwoTorsionPt hd17) = (1, 1) := kummerAlpha17_torsion hd17
  dsimp [alpha17CosetRep]
  rw [map_add]
  rcases c with ⟨b₁, b₂⟩
  by_cases hb1 : b₁ = 1 <;> by_cases hb2 : b₂ = 1
  · rw [hb1, hb2, if_pos rfl, if_pos rfl, map_add, hQ1, hT0]; decide
  · have hb2' : b₂ = 0 := by fin_cases b₂; rfl; exact absurd rfl hb2
    rw [hb1, hb2', if_pos rfl, if_neg (by decide), map_zero, add_zero, hQ1]
  · have hb1' : b₁ = 0 := by fin_cases b₁; rfl; exact absurd rfl hb1
    rw [hb1', hb2, if_neg (by decide), if_pos rfl, map_zero, zero_add, map_add, hQ1, hT0]; decide
  · have hb1' : b₁ = 0 := by fin_cases b₁; rfl; exact absurd rfl hb1
    have hb2' : b₂ = 0 := by fin_cases b₂; rfl; exact absurd rfl hb2
    rw [hb1', hb2', if_neg (by decide), if_neg (by decide), map_zero, add_zero]; rfl

private lemma zmod2_ite_add_sub_mem_two {G : Type*} [AddCommGroup G] (a b : ZMod 2) (P : G) :
    ∃ R : G,
      (if a = 1 then P else 0) + (if b = 1 then P else 0) -
        (if a + b = 1 then P else 0) = R + R := by
  by_cases ha : a = 1
  · by_cases hb : b = 1
    · have hab : a + b ≠ 1 := by rw [ha, hb]; decide
      rw [if_pos ha, if_pos hb, if_neg hab, sub_zero]
      exact ⟨P, rfl⟩
    · have hb0 : b = 0 := by fin_cases b; rfl; exact absurd rfl hb
      rw [hb0, add_zero, if_neg (by decide : (0 : ZMod 2) ≠ 1), add_zero, sub_self]
      exact ⟨0, (add_zero 0).symm⟩
  · have ha0 : a = 0 := by fin_cases a; rfl; exact absurd rfl ha
    rw [ha0, zero_add, if_neg (by decide : (0 : ZMod 2) ≠ 1), zero_add, sub_self]
    exact ⟨0, (add_zero 0).symm⟩

private lemma alpha17CosetRep_add_sub_mem_two (c₁ c₂ : ZMod 2 × ZMod 2) :
    ∃ R : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point,
      alpha17CosetRep c₁ + alpha17CosetRep c₂ - alpha17CosetRep (c₁ + c₂) = R + R := by
  have hd17 : (17 : ℚ) ≠ 0 := by norm_num
  let Q₁ : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point :=
    .some ((lemniscaticTwist_nonsingular_iff hd17 (-1) 4).mpr (by norm_num))
  let T₀ : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point := cmTwoTorsionPt hd17
  rcases zmod2_ite_add_sub_mem_two c₁.1 c₂.1 Q₁ with ⟨R₁, hR₁⟩
  rcases zmod2_ite_add_sub_mem_two c₁.2 c₂.2 (Q₁ + T₀) with ⟨R₂, hR₂⟩
  refine ⟨R₁ + R₂, ?_⟩
  dsimp [alpha17CosetRep]
  change (if c₁.1 = 1 then Q₁ else 0) + (if c₁.2 = 1 then Q₁ + T₀ else 0) +
    ((if c₂.1 = 1 then Q₁ else 0) + (if c₂.2 = 1 then Q₁ + T₀ else 0)) -
    ((if c₁.1 + c₂.1 = 1 then Q₁ else 0) + (if c₁.2 + c₂.2 = 1 then Q₁ + T₀ else 0)) =
    (R₁ + R₂) + (R₁ + R₂)
  calc (if c₁.1 = 1 then Q₁ else 0) + (if c₁.2 = 1 then Q₁ + T₀ else 0) +
        ((if c₂.1 = 1 then Q₁ else 0) + (if c₂.2 = 1 then Q₁ + T₀ else 0)) -
        ((if c₁.1 + c₂.1 = 1 then Q₁ else 0) + (if c₁.2 + c₂.2 = 1 then Q₁ + T₀ else 0))
      = ((if c₁.1 = 1 then Q₁ else 0) + (if c₂.1 = 1 then Q₁ else 0) -
          (if c₁.1 + c₂.1 = 1 then Q₁ else 0)) +
        ((if c₁.2 = 1 then Q₁ + T₀ else 0) + (if c₂.2 = 1 then Q₁ + T₀ else 0) -
          (if c₁.2 + c₂.2 = 1 then Q₁ + T₀ else 0)) := by abel
    _ = (R₁ + R₁) + (R₂ + R₂) := by rw [hR₁, hR₂]
    _ = (R₁ + R₂) + (R₁ + R₂) := by abel

private lemma dualAlpha17_fst_wellDefined_on_ker_dualPhi
    {Q₁ Q₂ : (lemniscaticTwistCurve dualParam17).toAffine.Point}
    (heq : dualPhi17Hom Q₁ = dualPhi17Hom Q₂) :
    (kummerDualAlpha17 Q₁).1 = (kummerDualAlpha17 Q₂).1 := by
  have hd17 : (17 : ℚ) ≠ 0 := by norm_num
  have hd68 : dualParam17 ≠ 0 := by norm_num
  have hdiff0 : dualPhi17Hom (Q₁ - Q₂) = 0 := by rw [map_sub, heq, sub_self]
  have hker_dual := (cmTwoIsogeny_dual_comp_ker_and_image 17 hd17).2.2.2.1
  have hsub_or := (hker_dual (Q₁ - Q₂)).mp hdiff0
  have hfst_diff0 : (kummerDualAlpha17 (Q₁ - Q₂)).1 = 0 := by
    rcases hsub_or with h0 | hT
    · rw [h0, map_zero]; rfl
    · rw [hT, kummerDualAlpha17_torsion hd68]
  rw [map_sub, Prod.fst_sub, sub_eq_zero] at hfst_diff0
  exact hfst_diff0

private lemma exists_dualPhi17_preimage_of_sub_cosetRep
    (P : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point) :
    ∃ Q : (lemniscaticTwistCurve dualParam17).toAffine.Point,
      dualPhi17Hom Q = P - alpha17CosetRep (kummerAlpha17 P) := by
  apply kummer17_exactness_and_selmer_surjectivity.2.2.1 _ |>.mp
  rw [map_sub, kummerAlpha17_cosetRep, sub_self]

def weakMordellWeilHom17 :
    (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point →+ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun P :=
    let c := kummerAlpha17 P
    let Q := Classical.choose (exists_dualPhi17_preimage_of_sub_cosetRep P)
    (c.1, c.2, (kummerDualAlpha17 Q).1)
  map_zero' := by
    have h0 : kummerAlpha17 0 = 0 := map_zero _
    have hrep0 : alpha17CosetRep 0 = 0 := alpha17CosetRep_zero
    let Q := Classical.choose (exists_dualPhi17_preimage_of_sub_cosetRep 0)
    have hQ : dualPhi17Hom Q = 0 - alpha17CosetRep (kummerAlpha17 0) :=
      Classical.choose_spec (exists_dualPhi17_preimage_of_sub_cosetRep 0)
    rw [h0, hrep0, sub_zero] at hQ
    have hQ0 : dualPhi17Hom Q = dualPhi17Hom 0 := by rw [hQ, map_zero]
    have hfst := dualAlpha17_fst_wellDefined_on_ker_dualPhi hQ0
    rw [map_zero] at hfst
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ hfst)
    · dsimp; exact congr_arg Prod.fst h0
    · dsimp; exact congr_arg Prod.snd h0
  map_add' := by
    intro P₁ P₂
    let c₁ := kummerAlpha17 P₁
    let c₂ := kummerAlpha17 P₂
    have hc12 : kummerAlpha17 (P₁ + P₂) = c₁ + c₂ := map_add kummerAlpha17 P₁ P₂
    let Q₁ := Classical.choose (exists_dualPhi17_preimage_of_sub_cosetRep P₁)
    have hQ₁ : dualPhi17Hom Q₁ = P₁ - alpha17CosetRep c₁ :=
      Classical.choose_spec (exists_dualPhi17_preimage_of_sub_cosetRep P₁)
    let Q₂ := Classical.choose (exists_dualPhi17_preimage_of_sub_cosetRep P₂)
    have hQ₂ : dualPhi17Hom Q₂ = P₂ - alpha17CosetRep c₂ :=
      Classical.choose_spec (exists_dualPhi17_preimage_of_sub_cosetRep P₂)
    let Q₁₂ := Classical.choose (exists_dualPhi17_preimage_of_sub_cosetRep (P₁ + P₂))
    have hQ₁₂ : dualPhi17Hom Q₁₂ = (P₁ + P₂) - alpha17CosetRep (kummerAlpha17 (P₁ + P₂)) :=
      Classical.choose_spec (exists_dualPhi17_preimage_of_sub_cosetRep (P₁ + P₂))
    rcases alpha17CosetRep_add_sub_mem_two c₁ c₂ with ⟨R, hR⟩
    have h2R : dualPhi17Hom (phi17Hom R) = R + R :=
      kummer17_exactness_and_selmer_surjectivity.1 R
    have hsum_dual : dualPhi17Hom Q₁₂ = dualPhi17Hom (Q₁ + Q₂ + phi17Hom R) := by
      rw [hQ₁₂, hc12, map_add, map_add, hQ₁, hQ₂, h2R, ← hR]
      abel
    have hfst := dualAlpha17_fst_wellDefined_on_ker_dualPhi hsum_dual
    have hphiR_0 : kummerDualAlpha17 (phi17Hom R) = 0 :=
      (kummer17_exactness_and_selmer_surjectivity.2.2.2.2.1 (phi17Hom R)).mpr ⟨R, rfl⟩
    rw [map_add, map_add, hphiR_0, add_zero, Prod.fst_add] at hfst
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ hfst)
    · dsimp; exact congr_arg Prod.fst hc12
    · dsimp; exact congr_arg Prod.snd hc12

def twoDoublesSubgroup17 : AddSubgroup (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point where
  carrier := { P | ∃ R : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point, R + R = P }
  add_mem' := by rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A + B, by abel⟩
  zero_mem' := ⟨0, add_zero 0⟩
  neg_mem' := by rintro _ ⟨A, rfl⟩; exact ⟨-A, by abel⟩

theorem weakMordellWeil17_equiv_and_exact_rank_two :
    (∀ P : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point,
      weakMordellWeilHom17 P = 0 ↔ P ∈ twoDoublesSubgroup17) ∧
    Function.Surjective weakMordellWeilHom17 ∧
    Nonempty (((lemniscaticTwistCurve (17 : ℚ)).toAffine.Point ⧸ twoDoublesSubgroup17) ≃+
      ZMod 2 × ZMod 2 × ZMod 2) ∧
    Nat.card ((lemniscaticTwistCurve (17 : ℚ)).toAffine.Point ⧸ twoDoublesSubgroup17) = 8 ∧
    (∀ {r : ℕ},
      Nonempty ((lemniscaticTwistCurve (17 : ℚ)).toAffine.Point ≃+ ZMod 2 × (Fin r → ℤ)) →
      r = 2) := by
  have hd17 : (17 : ℚ) ≠ 0 := by norm_num
  have hd68 : dualParam17 ≠ 0 := by norm_num
  rcases kummer17_exactness_and_selmer_surjectivity with
    ⟨h2_E, _, hexact_E, _, hexact_Ehat, _⟩

  have hker_iff : ∀ P, weakMordellWeilHom17 P = 0 ↔ P ∈ twoDoublesSubgroup17 := by
    intro P
    constructor
    · intro h0
      have hc1 : (kummerAlpha17 P).1 = 0 := congr_arg Prod.fst h0
      have hc2 : (kummerAlpha17 P).2 = 0 := congr_arg (fun t => t.2.1) h0
      have hc : kummerAlpha17 P = 0 := Prod.ext hc1 hc2
      have hrep0 : alpha17CosetRep 0 = 0 := alpha17CosetRep_zero
      let Q := Classical.choose (exists_dualPhi17_preimage_of_sub_cosetRep P)
      have hQ : dualPhi17Hom Q = P - alpha17CosetRep (kummerAlpha17 P) :=
        Classical.choose_spec (exists_dualPhi17_preimage_of_sub_cosetRep P)
      rw [hc, hrep0, sub_zero] at hQ
      have hQ_fst0 : (kummerDualAlpha17 Q).1 = 0 := congr_arg (fun t => t.2.2) h0
      let T0_dual := cmTwoTorsionPt hd68
      have hT_alpha : kummerDualAlpha17 T0_dual = (0, 1) := kummerDualAlpha17_torsion hd68
      have hT_ker : dualPhi17Hom T0_dual = 0 :=
        ((cmTwoIsogeny_dual_comp_ker_and_image 17 hd17).2.2.2.1 T0_dual).mpr (Or.inr rfl)
      rcases zmod2_eq_zero_or_one (kummerDualAlpha17 Q).2 with hs₂ | hs₂
      · have hQ_alpha0 : kummerDualAlpha17 Q = 0 := Prod.ext hQ_fst0 hs₂
        rcases (hexact_Ehat Q).mp hQ_alpha0 with ⟨R, hR⟩
        refine ⟨R, ?_⟩
        rw [← h2_E R, hR, hQ]
      · have hQT_alpha0 : kummerDualAlpha17 (Q + T0_dual) = 0 := by
          rw [map_add, hT_alpha]
          ext
          · dsimp; rw [hQ_fst0, add_zero]
          · dsimp; rw [hs₂]; decide
        rcases (hexact_Ehat (Q + T0_dual)).mp hQT_alpha0 with ⟨R, hR⟩
        refine ⟨R, ?_⟩
        rw [← h2_E R, hR, map_add, hT_ker, add_zero, hQ]
    · rintro ⟨R, rfl⟩
      rw [map_add]
      rcases weakMordellWeilHom17 R with ⟨b₁, b₂, b₃⟩
      exact Prod.ext (zmod2_add_self b₁) (Prod.ext (zmod2_add_self b₂) (zmod2_add_self b₃))

  have hnsQ12 : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Nonsingular 9 (-24) :=
    (lemniscaticTwist_nonsingular_iff hd17 9 (-24)).mpr (by norm_num)
  let Q₁₂ : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point := .some hnsQ12
  have hPsi_Q12 : weakMordellWeilHom17 Q₁₂ = (0, 0, 1) := by
    have hc0 : kummerAlpha17 Q₁₂ = (0, 0) := by
      rw [kummerAlpha17_some, if_neg (by norm_num),
        show (9 : ℚ) = (3 : ℚ) ^ 2 by norm_num,
        ratNegBit_sq (by norm_num), ratPrimeParity_sq 17 (by norm_num)]
    have hrep0 : alpha17CosetRep (0, 0) = 0 := alpha17CosetRep_zero
    have hnsRhat : (lemniscaticTwistCurve dualParam17).toAffine.Nonsingular 2 12 :=
      (lemniscaticTwist_nonsingular_iff hd68 2 12).mpr (by norm_num)
    have hdual_Rhat : dualPhi17Hom (.some hnsRhat) = Q₁₂ := by
      dsimp [dualPhi17Hom]
      rw [cmDualTwoIsogenyHom_apply_some hd17, dif_neg (by norm_num : (2 : ℚ) ≠ 0)]
      dsimp [Q₁₂]
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      norm_num
    let Q_ch := Classical.choose (exists_dualPhi17_preimage_of_sub_cosetRep Q₁₂)
    have hQ_ch : dualPhi17Hom Q_ch = Q₁₂ - alpha17CosetRep (kummerAlpha17 Q₁₂) :=
      Classical.choose_spec (exists_dualPhi17_preimage_of_sub_cosetRep Q₁₂)
    rw [hc0, hrep0, sub_zero, ← hdual_Rhat] at hQ_ch
    have hfst := dualAlpha17_fst_wellDefined_on_ker_dualPhi hQ_ch
    have hRhat_fst : (kummerDualAlpha17 (.some hnsRhat)).1 = 1 := by
      rw [kummerDualAlpha17_some, if_neg (by norm_num)]
      simpa using ratPrimeParity_self 2
    rw [hRhat_fst] at hfst
    dsimp [weakMordellWeilHom17]
    refine Prod.ext ?_ (Prod.ext ?_ hfst)
    · simpa using congr_arg Prod.fst hc0
    · simpa using congr_arg Prod.snd hc0
  have hsurj : Function.Surjective weakMordellWeilHom17 := by
    intro ⟨b₁, b₂, b₃⟩
    let P_base := alpha17CosetRep (b₁, b₂)
    have hbase_c : kummerAlpha17 P_base = (b₁, b₂) := kummerAlpha17_cosetRep (b₁, b₂)
    set t₃ := (weakMordellWeilHom17 P_base).2.2
    let P := P_base + (if b₃ = t₃ then 0 else Q₁₂)
    refine ⟨P, ?_⟩
    dsimp [P]
    rw [map_add]
    have hbase_Psi : weakMordellWeilHom17 P_base = (b₁, b₂, t₃) := by
      have h1 : (weakMordellWeilHom17 P_base).1 = b₁ := congr_arg Prod.fst hbase_c
      have h2 : (weakMordellWeilHom17 P_base).2.1 = b₂ := congr_arg Prod.snd hbase_c
      rcases hP : weakMordellWeilHom17 P_base with ⟨x₁, x₂, x₃⟩
      rw [hP] at h1 h2
      dsimp at h1 h2
      have h3 : x₃ = t₃ := by dsimp [t₃]; rw [hP]
      rw [h1, h2, h3]
    rw [hbase_Psi]
    by_cases hbt : b₃ = t₃
    · rw [if_pos hbt, map_zero, add_zero, hbt]
    · rw [if_neg hbt, hPsi_Q12]
      ext
      · dsimp; rw [add_zero]
      · dsimp; rw [add_zero]
      · dsimp
        rcases zmod2_eq_zero_or_one b₃ with hb3 | hb3 <;>
          rcases zmod2_eq_zero_or_one t₃ with ht3 | ht3
        · rw [hb3, ht3] at hbt; exact absurd rfl hbt
        · rw [hb3, ht3]; decide
        · rw [hb3, ht3]; decide
        · rw [hb3, ht3] at hbt; exact absurd rfl hbt

  have hle_ker : twoDoublesSubgroup17 ≤ weakMordellWeilHom17.ker := by
    intro P hP
    exact (hker_iff P).mpr hP
  let φ_quot : ((lemniscaticTwistCurve (17 : ℚ)).toAffine.Point ⧸ twoDoublesSubgroup17) →+
      ZMod 2 × ZMod 2 × ZMod 2 :=
    QuotientAddGroup.lift twoDoublesSubgroup17 weakMordellWeilHom17 hle_ker
  have hbij : Function.Bijective φ_quot := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨Px, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨Py, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hsub : weakMordellWeilHom17 (Px - Py) = 0 := by
        change φ_quot (QuotientAddGroup.mk Px) = φ_quot (QuotientAddGroup.mk Py) at hxy
        dsimp [φ_quot] at hxy
        rw [map_sub, hxy, sub_self]
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      exact (hker_iff (Px - Py)).mp hsub
    · intro z
      rcases hsurj z with ⟨P, rfl⟩
      exact ⟨QuotientAddGroup.mk P, rfl⟩
  let equiv_quot : ((lemniscaticTwistCurve (17 : ℚ)).toAffine.Point ⧸ twoDoublesSubgroup17) ≃+
      ZMod 2 × ZMod 2 × ZMod 2 :=
    AddEquiv.ofBijective φ_quot hbij
  have hcard8 : Nat.card ((lemniscaticTwistCurve (17 : ℚ)).toAffine.Point ⧸ twoDoublesSubgroup17) = 8 := by
    rw [Nat.card_congr equiv_quot.toEquiv, Nat.card_eq_fintype_card]
    decide
  refine ⟨hker_iff, hsurj, ⟨equiv_quot⟩, hcard8, ?_⟩
  rintro r ⟨e⟩
  let mod2Map : ZMod 2 × (Fin r → ℤ) →+ ZMod 2 × (Fin r → ZMod 2) :=
    { toFun := fun p => (p.1, fun i => (p.2 i : ZMod 2))
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp }
  let compHom : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point →+ ZMod 2 × (Fin r → ZMod 2) :=
    mod2Map.comp e.toAddMonoidHom
  have hcomp_ker : ∀ P, compHom P = 0 ↔ P ∈ twoDoublesSubgroup17 := by
    intro P
    constructor
    · intro h0
      have h1 : (e P).1 = 0 := congr_arg Prod.fst h0
      have h2 : ∀ i : Fin r, ((e P).2 i : ZMod 2) = 0 := fun i =>
        congr_fun (congr_arg Prod.snd h0) i
      have hdiv : ∀ i : Fin r, ∃ k : ℤ, (e P).2 i = 2 * k := by
        intro i
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (h2 i)
      let v : ZMod 2 × (Fin r → ℤ) := (0, fun i => Classical.choose (hdiv i))
      have hv2 : v + v = e P := by
        ext
        · dsimp [v]; rw [h1, add_zero]
        · rename_i i
          dsimp [v]
          have hk := Classical.choose_spec (hdiv i)
          linarith
      refine ⟨e.symm v, ?_⟩
      rw [← map_add, hv2, e.symm_apply_apply]
    · rintro ⟨R, rfl⟩
      rw [map_add]
      ext
      · apply zmod2_add_self
      · apply zmod2_add_self
  have hcomp_surj : Function.Surjective compHom := by
    rintro ⟨b, f⟩
    let v : ZMod 2 × (Fin r → ℤ) := (b, fun i => (f i).val)
    refine ⟨e.symm v, ?_⟩
    dsimp [compHom, mod2Map]
    rw [e.apply_symm_apply]
    ext
    · rfl
    · rename_i i
      dsimp [v]
      rcases zmod2_eq_zero_or_one (f i) with hfi | hfi <;> rw [hfi] <;> decide
  let quotToMod2 : ((lemniscaticTwistCurve (17 : ℚ)).toAffine.Point ⧸ twoDoublesSubgroup17) →+
      ZMod 2 × (Fin r → ZMod 2) :=
    QuotientAddGroup.lift twoDoublesSubgroup17 compHom (fun P hP => (hcomp_ker P).mpr hP)
  have hbij2 : Function.Bijective quotToMod2 := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨Px, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨Py, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hsub : compHom (Px - Py) = 0 := by
        change quotToMod2 (QuotientAddGroup.mk Px) = quotToMod2 (QuotientAddGroup.mk Py) at hxy
        dsimp [quotToMod2] at hxy
        rw [map_sub, hxy, sub_self]
      rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
      exact (hcomp_ker (Px - Py)).mp hsub
    · intro z
      rcases hcomp_surj z with ⟨P, rfl⟩
      exact ⟨QuotientAddGroup.mk P, rfl⟩
  have hcard_eq : 8 = 2 * 2 ^ r := by
    have hc := hcard8.symm
    rw [Nat.card_congr (Equiv.ofBijective quotToMod2 hbij2), Nat.card_eq_fintype_card,
      Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hc
    exact hc
  have hr_lt3 : ¬ (3 ≤ r) := by
    intro h3
    have h8 : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) h3
    omega
  interval_cases r <;> omega

namespace Examples17

abbrev E := (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point

theorem eight_classes :
    Nonempty ((E ⧸ twoDoublesSubgroup17) ≃+ ZMod 2 × ZMod 2 × ZMod 2) ∧
    Nat.card (E ⧸ twoDoublesSubgroup17) = 8 :=
  ⟨weakMordellWeil17_equiv_and_exact_rank_two.2.2.1,
   weakMordellWeil17_equiv_and_exact_rank_two.2.2.2.1⟩

theorem same_class (A B : E) :
    weakMordellWeilHom17 A = weakMordellWeilHom17 B ↔ ∃ R : E, R + R = A - B := by
  rw [← sub_eq_zero, ← map_sub, weakMordellWeil17_equiv_and_exact_rank_two.1]
  rfl

def pt (x y : ℚ) (h : y ^ 2 = x ^ 3 - 17 * x) : E :=
  .some ((lemniscaticTwist_nonsingular_iff (by norm_num : (17 : ℚ) ≠ 0) x y).mpr h)

def P := pt 17 68 (by norm_num)
def Q := pt (-1) 4 (by norm_num)
def T := cmTwoTorsionPt (by norm_num : (17 : ℚ) ≠ 0)
def S := pt 9 (-24) (by norm_num)
def U := pt (-4) (-2) (by norm_num)
def V := pt (17/4) (-17/8) (by norm_num)
def W := pt (-17/9) (-136/27) (by norm_num)

theorem chord : P + T = Q := by
  rcases cmTwoTorsionPt_add_some (by norm_num : (17 : ℚ) ≠ 0)
    ((lemniscaticTwist_nonsingular_iff (by norm_num : (17 : ℚ) ≠ 0) 17 68).mpr
      (by norm_num)) (by norm_num) with ⟨h, hh⟩
  rw [add_comm]
  exact hh.trans (by unfold Q pt; rw [WeierstrassCurve.Affine.Point.some.injEq]; norm_num)

theorem order_two : T + T = 0 := cmTwoTorsionPt_add_self _

theorem sign_same_class (A : E) : weakMordellWeilHom17 A = weakMordellWeilHom17 (-A) :=
  (same_class _ _).mpr ⟨A, by rw [sub_neg_eq_add]⟩

private theorem rep_bits (c : ZMod 2 × ZMod 2) :
    weakMordellWeilHom17 (alpha17CosetRep c) = (c.1,c.2,0) := by
  let A := alpha17CosetRep c
  have hc : kummerAlpha17 A = c := kummerAlpha17_cosetRep c
  let B := Classical.choose (exists_dualPhi17_preimage_of_sub_cosetRep A)
  have hb : dualPhi17Hom B = A - alpha17CosetRep (kummerAlpha17 A) :=
    Classical.choose_spec (exists_dualPhi17_preimage_of_sub_cosetRep A)
  have he : dualPhi17Hom B = dualPhi17Hom 0 := by
    rw [hb, hc, map_zero]
    exact sub_self A
  have hbit := dualAlpha17_fst_wellDefined_on_ker_dualPhi he
  rw [map_zero] at hbit
  have h1 : (kummerAlpha17 A).1 = c.1 := congr_arg Prod.fst hc
  have h2 : (kummerAlpha17 A).2 = c.2 := congr_arg Prod.snd hc
  exact Prod.ext h1 (Prod.ext h2 hbit)

private theorem third_bit : weakMordellWeilHom17 S = (0,0,1) := by
  have hd17 : (17 : ℚ) ≠ 0 := by norm_num
  have hd68 : dualParam17 ≠ 0 := by norm_num
  have hnsQ12 : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Nonsingular 9 (-24) :=
    (lemniscaticTwist_nonsingular_iff hd17 9 (-24)).mpr (by norm_num)
  let Q₁₂ : (lemniscaticTwistCurve (17 : ℚ)).toAffine.Point := .some hnsQ12
  have hPsi_Q12 : weakMordellWeilHom17 Q₁₂ = (0, 0, 1) := by
    have hc0 : kummerAlpha17 Q₁₂ = (0, 0) := by
      rw [kummerAlpha17_some, if_neg (by norm_num),
        show (9 : ℚ) = (3 : ℚ) ^ 2 by norm_num,
        ratNegBit_sq (by norm_num), ratPrimeParity_sq 17 (by norm_num)]
    have hrep0 : alpha17CosetRep (0, 0) = 0 := alpha17CosetRep_zero
    have hnsRhat : (lemniscaticTwistCurve dualParam17).toAffine.Nonsingular 2 12 :=
      (lemniscaticTwist_nonsingular_iff hd68 2 12).mpr (by norm_num)
    have hdual_Rhat : dualPhi17Hom (.some hnsRhat) = Q₁₂ := by
      dsimp [dualPhi17Hom]
      rw [cmDualTwoIsogenyHom_apply_some hd17, dif_neg (by norm_num : (2 : ℚ) ≠ 0)]
      dsimp [Q₁₂]
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      norm_num
    let Q_ch := Classical.choose (exists_dualPhi17_preimage_of_sub_cosetRep Q₁₂)
    have hQ_ch : dualPhi17Hom Q_ch = Q₁₂ - alpha17CosetRep (kummerAlpha17 Q₁₂) :=
      Classical.choose_spec (exists_dualPhi17_preimage_of_sub_cosetRep Q₁₂)
    rw [hc0, hrep0, sub_zero, ← hdual_Rhat] at hQ_ch
    have hfst := dualAlpha17_fst_wellDefined_on_ker_dualPhi hQ_ch
    have hRhat_fst : (kummerDualAlpha17 (.some hnsRhat)).1 = 1 := by
      rw [kummerDualAlpha17_some, if_neg (by norm_num)]
      simpa using ratPrimeParity_self 2
    rw [hRhat_fst] at hfst
    dsimp [weakMordellWeilHom17]
    refine Prod.ext ?_ (Prod.ext ?_ hfst)
    · simpa using congr_arg Prod.fst hc0
    · simpa using congr_arg Prod.snd hc0
  exact hPsi_Q12

theorem eight_examples :
    weakMordellWeilHom17 0 = (0,0,0) ∧
    weakMordellWeilHom17 S = (0,0,1) ∧
    weakMordellWeilHom17 P = (0,1,0) ∧
    weakMordellWeilHom17 V = (0,1,1) ∧
    weakMordellWeilHom17 Q = (1,0,0) ∧
    weakMordellWeilHom17 U = (1,0,1) ∧
    weakMordellWeilHom17 T = (1,1,0) ∧
    weakMordellWeilHom17 W = (1,1,1) := by
  have hQ : weakMordellWeilHom17 Q = (1,0,0) := by
    have h : alpha17CosetRep (1,0) = Q := by
      change (if (1 : ZMod 2) = 1 then Q else 0) +
        (if (0 : ZMod 2) = 1 then Q + T else 0) = Q
      simp
    rw [← h]; exact rep_bits (1,0)
  have hP : weakMordellWeilHom17 P = (0,1,0) := by
    have h : alpha17CosetRep (0,1) = P := by
      change (if (0 : ZMod 2) = 1 then Q else 0) +
        (if (1 : ZMod 2) = 1 then Q + T else 0) = P
      rw [if_neg zero_ne_one, if_pos rfl, zero_add, ← chord, add_assoc, order_two, add_zero]
    rw [← h]; exact rep_bits (0,1)
  have hT : weakMordellWeilHom17 T = (1,1,0) := by
    have h : T = Q - P := by rw [← chord]; abel
    rw [h, map_sub, hQ, hP]; decide
  have hU : Q + U = S := by
    unfold Q U S pt
    have h : (-1 : ℚ) ≠ -4 := by norm_num
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne h, WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_X_ne h]
    dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    norm_num
  have hu : weakMordellWeilHom17 U = (1,0,1) := by
    have h : U = S - Q := by rw [← hU]; abel
    rw [h, map_sub, third_bit, hQ]; decide
  have hV : T + U = V := by
    unfold T U V pt cmTwoTorsionPt
    have h : (0 : ℚ) ≠ -4 := by norm_num
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne h, WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_X_ne h]
    dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    norm_num
  have hW : T + S = W := by
    unfold T S W pt cmTwoTorsionPt
    have h : (0 : ℚ) ≠ 9 := by norm_num
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne h, WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_X_ne h]
    dsimp [lemniscaticTwistCurve, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    norm_num
  refine ⟨map_zero _, third_bit, hP, ?_, hQ, hu, hT, ?_⟩
  · rw [← hV, map_add, hT, hu]; decide
  · rw [← hW, map_add, hT, third_bit]; decide

#check eight_classes
#check same_class
#check chord
#check eight_examples
#print axioms eight_classes
#print axioms same_class
#print axioms chord
#print axioms order_two
#print axioms sign_same_class
#print axioms eight_examples

end Examples17
end
end F1.ThetaLinkModel
