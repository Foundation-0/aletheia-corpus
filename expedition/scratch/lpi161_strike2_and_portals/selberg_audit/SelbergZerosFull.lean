import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Int
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# SelbergZeros · Zeros off the critical line in the Selberg class

Standalone source for Lean 4.28.0 with Mathlib v4.28.0.
The negations are SelbergZeros.not_selbergGRH and SelbergZeros.Paper.not_GRH.
SelbergZeros.Review.expanded states the result using only Mathlib vocabulary.
See SelbergZeros.Paper.degree25_counterexample for the nonreal conjugate pair.
The proof of the stronger degree-25 family uses (1) or ordinary RH.
Run this file separately from the modular project, since the names coincide.
-/

/-! ## SelbergZeros/Statement.lean -/

/-! The target is a negation.  No Selberg function is postulated here. -/

noncomputable section
namespace SelbergZeros
open scoped ComplexConjugate
open Complex Set

def FiniteGrowth (G : ℂ → ℂ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ k : ℕ, ∀ s : ℂ, ‖G s‖ ≤ Real.exp (A * (1 + ‖s‖) ^ k)

def Ramanujan (a : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ C * (n : ℝ) ^ ε

theorem Ramanujan.summable {a : ℕ → ℂ} (ha : Ramanujan a)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable a s :=
  LSeriesSummable_of_le_const_mul_rpow (x := (1 + s.re)/2) (by linarith)
    (ha _ (by linarith))

/-- The absolutely convergent logarithm is recorded by exponentiation.
This avoids fixing the principal branch of log F. -/
def EulerLog (F : ℂ → ℂ) : Prop :=
  ∃ b : ℕ → ℂ,
    (∀ n, b n ≠ 0 → ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k) ∧
    (∃ θ C : ℝ, θ < 1 / 2 ∧ 0 < C ∧ ∀ n : ℕ, n ≠ 0 → ‖b n‖ ≤ C * (n : ℝ) ^ θ) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ F s = Complex.exp (LSeries b s)

/-- Q is exp(logQ).  A finite list of factors, including the empty list, is allowed. -/
structure GammaData where
  logQ : ℝ
  r : ℕ
  scale : Fin r → ℝ
  shift : Fin r → ℂ
  pos : ∀ i, 0 < scale i
  admissible : ∀ i, 0 ≤ (shift i).re
  ε : ℂ
  unit : ‖ε‖ = 1

def GammaData.degree (D : GammaData) : ℝ := 2 * ∑ i, D.scale i

def GammaData.factor (D : GammaData) (s : ℂ) : ℂ :=
  Complex.exp (D.logQ * s) * ∏ i, Complex.Gamma (D.scale i * s + D.shift i)

/-- Equality at ordinary points of both meromorphic expressions.
Nonzero gamma products exclude the poles where Lean assigns Gamma the value zero. -/
def GammaData.Equation (D : GammaData) (F : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, s ≠ 0 → s ≠ 1 → D.factor s ≠ 0 → D.factor (1 - conj s) ≠ 0 →
    D.factor s * F s = D.ε * conj (D.factor (1 - conj s) * F (1 - conj s))

/-- F is represented away from a possible pole at 1. Its value at 1 is immaterial. -/
def IsSelberg (F : ℂ → ℂ) : Prop :=
  (∃ a : ℕ → ℂ, a 1 = 1 ∧ Ramanujan a ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (F s)) ∧
  (∃ m : ℕ, ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ FiniteGrowth H ∧
    ∀ s : ℂ, s ≠ 1 → H s = (s - 1)^m * F s) ∧
  (∃ D : GammaData, D.Equation F) ∧ EulerLog F

def SelbergGRH : Prop :=
  ∀ F : ℂ → ℂ, IsSelberg F → ∀ s : ℂ, 0 < s.re → s.re < 1 → F s = 0 → s.re = 1 / 2

def lo : ℝ := 11 / 20
def hi : ℝ := 23 / 40

def RealCounterexample : Prop :=
  ∃ F : ℂ → ℂ, IsSelberg F ∧ Differentiable ℂ F ∧ ∃ x ∈ Ioo lo hi, F x = 0

theorem RealCounterexample.refutes (h : RealCounterexample) : ¬ SelbergGRH := by
  obtain ⟨F, hF, _, x, ⟨hl, hr⟩, hz⟩ := h
  unfold lo at hl
  unfold hi at hr
  intro grh
  have he := grh F hF (x : ℂ) (by rw [ofReal_re]; linarith)
    (by rw [ofReal_re]; linarith) hz
  rw [ofReal_re] at he
  linarith

theorem counterexample_of_signs {F : ℂ → ℂ} (hF : IsSelberg F)
    (hd : Differentiable ℂ F) (hr : ∀ x : ℝ, conj (F x) = F x)
    (hl : (F lo).re < 0) (hh : 0 < (F hi).re) : RealCounterexample := by
  have hc : Continuous (fun x : ℝ => (F x).re) :=
    Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo (a := lo) (b := hi)
    (by norm_num [lo, hi]) hc.continuousOn (show (0 : ℝ) ∈ Ioo (F lo).re (F hi).re from ⟨hl, hh⟩)
  refine ⟨F, hF, hd, x, hx, Complex.ext ?_ ?_⟩
  · exact he
  · exact Complex.conj_eq_iff_im.mp (hr x)

end SelbergZeros
end

/-! ## SelbergZeros/Local.lean -/

noncomputable section
namespace SelbergZeros

def P (t : ℝ) (X : ℂ) : ℂ := 1 - t * X - X ^ 24 * (X - t)

theorem P_expand (t : ℝ) (X : ℂ) :
    P t X = 1 - t * X + t * X ^ 24 - X ^ 25 := by unfold P; ring

theorem P_zero (X : ℂ) : P 0 X = 1 - X ^ 25 := by simp [P_expand]

theorem P_negative (X : ℂ) : P (-1) X = (1 + X) * (1 - X ^ 24) := by
  rw [P_expand, Complex.ofReal_neg, Complex.ofReal_one]
  ring

theorem P_reciprocal (t : ℝ) {X : ℂ} (h : X ≠ 0) : X ^ 25 * P t (1 / X) = -P t X := by
  simp only [P_expand]
  field_simp
  ring

theorem modulus_identity (t : ℝ) (X : ℂ) :
    ‖1 - t * X‖ ^ 2 - ‖X - (t : ℂ)‖ ^ 2 = (1 - t ^ 2) * (1 - ‖X‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem no_inner_root {t : ℝ} (ht : |t| ≤ 1) {X : ℂ} (hx : ‖X‖ < 1) : P t X ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  have hd : 1 - t * X ≠ 0 := by
    intro hz
    have hu : ‖(t : ℂ) * X‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg X) ht) hx
    rw [← sub_eq_zero.mp hz, norm_one] at hu
    exact (lt_irrefl _ hu)
  have he' : X - (t : ℂ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact hd he
  have hlt : ‖1 - t * X‖ < ‖X - (t : ℂ)‖ := by
    rw [he, norm_mul, norm_pow]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr he')
      (pow_lt_one₀ (norm_nonneg X) hx (by decide : (24 : ℕ) ≠ 0))
  have h1 : 0 ≤ 1 - t ^ 2 := by
    obtain ⟨hl, hr⟩ := abs_le.mp ht
    nlinarith
  have h2 : 0 ≤ 1 - ‖X‖ ^ 2 := by nlinarith [norm_nonneg X]
  have h3 := mul_nonneg h1 h2
  rw [← modulus_identity] at h3
  nlinarith [norm_nonneg (1 - (t : ℂ) * X)]

theorem root_on_circle {t : ℝ} (ht : |t| ≤ 1) {X : ℂ} (h : P t X = 0) : ‖X‖ = 1 := by
  rcases lt_trichotomy ‖X‖ 1 with hi | he | ho
  · exact (no_inner_root ht hi h).elim
  · exact he
  · have hx : X ≠ 0 := norm_pos_iff.mp (by linarith)
    have hsmall : ‖1 / X‖ < 1 := by
      rw [norm_div, norm_one]
      exact (div_lt_one (by linarith : 0 < ‖X‖)).mpr ho
    have hh := P_reciprocal t hx
    rw [h, neg_zero] at hh
    exact (no_inner_root ht hsmall ((mul_eq_zero.mp hh).resolve_left
      (pow_ne_zero _ hx))).elim

end SelbergZeros
end

/-! ## SelbergZeros/Bounds.lean -/

/-! Numerical parts of the SelbergZeros check, lifted to the whole real interval. -/
namespace SelbergZeros

theorem weight_margins :
    (13 : ℝ) < 69 / 5 ∧ (1 : ℝ) / 2^15 + 1 / (14 * 2^14) < 1 / 25000 ∧
    (1 : ℝ) / 40 + 1 / 10 = 1 / 8 := by norm_num

theorem euler_margins :
    let δ : ℝ := 1 / 2^13
    let η : ℝ := 1 / 25000
    let b : ℝ := 63 / 500
    (1 + δ) / 8 + η < b ∧ b < 1 ∧
    δ / 8 + η + b^2 / (1 - b) < 21 / 1000 ∧
    δ + (1 + δ) * ((1 - b)⁻¹ ^ 2 - 1) < 1 / 3 := by norm_num

theorem contraction_margins :
    (1 : ℝ) / 63 + 64 / 63 * (1 / 40 + 21 / 1000) < 1 / 10 ∧
    (64 : ℝ) / 189 < 1 ∧ (1 + 1 / 40 + 21 / 1000 : ℝ) / 2 < 1 := by norm_num

theorem block_margins :
    (17 : ℝ) / 30 + 1 / 10 < 4 / 5 ∧ (4 : ℝ) / 5 < 99 / 100 ∧
    (9 : ℝ) < 64 / 5 ∧ (64 : ℝ) / 5 < 16 ∧ (16 : ℝ) < 25 ∧ (25 : ℝ) < 32 ∧
    (9 : ℝ) - 16 * (3 / 5) = -(3 / 5) ∧
    9 - 16 * lo = 1 / 5 ∧ 9 - 16 * hi = -(1 / 5) ∧ lo < 9 / 16 ∧ 9 / 16 < hi := by
  norm_num [lo, hi]

theorem rectangle_margins {σ : ℝ} (hl : lo ≤ σ) (hr : σ ≤ hi) :
    10 < 25 * σ ∧ 25 * σ < 15 ∧ 1 < 25 * (1 - σ) ∧
    max (25 - 50 * σ) (10 - 25 * σ) ≤ -(5 / 2) ∧
    50 * (1 - 2 * σ) + max 0 (9 - 16 * (1 - σ)) ≤ -(16 / 5) ∧
    max (1 - 25 * σ) (9 - 16 * σ + (9 / 25) * (1 - 25 * σ)) ≤ -4 ∧
    9 - 16 * σ - 16 / 5 ≤ -3 := by
  unfold lo at hl
  unfold hi at hr
  have hm : 0 ≤ 9 - 16 * (1 - σ) := by linarith
  simp only [max_eq_right hm, max_le_iff]
  repeat' first | constructor | linarith

end SelbergZeros

/-! ## SelbergZeros/Primes.lean -/

noncomputable section
namespace SelbergZeros
open Filter

def InWindow (x : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ (4/5 : ℝ)

/-- The prime estimate (1) used in the construction. Perron.short_intervals derives
this exact statement inside the zero-free branch of the proof. -/
def ShortIntervalPrimes : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∃ S : Finset ℕ,
    (∀ p ∈ S, InWindow x p) ∧ c * x ^ (4/5 : ℝ) / Real.log x ≤ S.card

theorem ShortIntervalPrimes.many (h : ShortIntervalPrimes) :
    ∀ᶠ x : ℝ in atTop, ∃ S : Finset ℕ, (∀ p ∈ S, InWindow x p) ∧
      x ^ (7/10 : ℝ) ≤ S.card := by
  obtain ⟨c, hc, he⟩ := h
  have hp := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).bound hc
  filter_upwards [he, hp, eventually_gt_atTop (1 : ℝ)] with x he hp hx
  obtain ⟨S, hS, hcard⟩ := he
  refine ⟨S, hS, le_trans ?_ hcard⟩
  have hx' : 0 < x := by linarith
  have hl := Real.log_pos hx
  simp only [Real.norm_eq_abs, abs_of_pos hl, abs_of_pos (Real.rpow_pos_of_pos hx' _)] at hp
  rw [le_div_iff₀ hl]
  refine (mul_le_mul_of_nonneg_left hp (Real.rpow_pos_of_pos hx' (7/10)).le).trans ?_
  rw [mul_left_comm, ← Real.rpow_add hx']
  norm_num

def Block (N : ℕ) (S : Finset ℕ) : Prop :=
  S.card = N ^ 9 ∧ ∀ p ∈ S, InWindow ((N : ℝ)^16) p

theorem ShortIntervalPrimes.blocks (h : ShortIntervalPrimes) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, Block N S := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^16) atTop atTop :=
    (tendsto_pow_atTop (by decide : (16 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h.many, eventually_ge_atTop (1 : ℕ)] with N he hN
  obtain ⟨S, hS, hcard⟩ := he
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hu : (N : ℝ)^9 ≤ S.card := by
    refine le_trans ?_ hcard
    rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast _ 9]
    exact Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)
  have hc : N^9 ≤ S.card := by exact_mod_cast hu
  obtain ⟨T, hT, ht'⟩ := Finset.exists_subset_card_eq hc
  exact ⟨T, ht', fun p hp => hS p (hT hp)⟩

variable {N : ℕ} {S : Finset ℕ}

theorem Block.range (h : Block N S) (hN : 1 ≤ N) {p : ℕ} (hp : p ∈ S) :
    (N : ℝ)^16 < (p : ℝ) ∧ (p : ℝ) ≤ 2 * (N : ℝ)^16 := by
  obtain ⟨_, hl, hh⟩ := h.2 p hp
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (n := 16) hn)
    (by norm_num : (4/5 : ℝ) ≤ 1)
  rw [Real.rpow_one] at hm
  exact ⟨hl, by linarith⟩

theorem Block.separation (h : Block N S) (hN : 2 ≤ N) {p q : ℕ} (hp : p ∈ S)
    (hq : q ∈ S) : p < N^25 ∧ N^25 < p*q := by
  have hn : 1 ≤ N := by omega
  obtain ⟨hl, hu⟩ := h.range hn hp
  have hl' : N^16 < p := by exact_mod_cast hl
  have hq' : N^16 < q := by exact_mod_cast (h.range hn hq).1
  have hu' : p ≤ 2*N^16 := by exact_mod_cast hu
  constructor
  · have h2 : 2 < N^9 := lt_of_lt_of_le (by decide : 2 < (2:ℕ)^9)
      (Nat.pow_le_pow_left hN 9)
    exact hu'.trans_lt (by
      rw [show 25 = 9+16 from rfl, pow_add]
      exact Nat.mul_lt_mul_of_pos_right h2 (by positivity))
  · calc
      _ ≤ N^32 := Nat.pow_le_pow_right hn (by decide)
      _ = N^16 * N^16 := pow_add N 16 16
      _ < p*q := Nat.mul_lt_mul_of_lt_of_lt hl' hq'

theorem block_power (N : ℕ) (hN : 1 ≤ N) (s : ℝ) :
    (N : ℝ)^9 * ((N : ℝ)^16) ^ (-s) = (N : ℝ) ^ (9 - 16 * s) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_natCast_mul hn.le, ← Real.rpow_natCast _ 9, ← Real.rpow_add hn]
  congr 1
  push_cast
  ring

theorem Block.weight_bound (h : Block N S) (hN : 1 ≤ N) :
    ∑ p ∈ S, (p : ℝ) ^ (-(3/5 : ℝ)) ≤ (N : ℝ) ^ (-(3/5 : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ∑ _p ∈ S, ((N : ℝ)^16) ^ (-(3/5 : ℝ)) := Finset.sum_le_sum fun p hp =>
      Real.rpow_le_rpow_of_nonpos (by positivity) (h.range hN hp).1.le (by norm_num)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, h.1, Nat.cast_pow, block_power _ hN]
      norm_num

end SelbergZeros
end

/-! ## SelbergZeros/Correction.lean -/

/-!
Sections 2 and 3. Work with the radial norm scaled by N⁻³⁰.
X = all weighted sequences, Z = tail-prime subspace, E = radial space.
This abstract argument derives the two fixed points. Radial and SphereConclusion
provide the estimates for the constructed operators.
-/

noncomputable section
namespace SelbergZeros
open scoped NNReal
open Set

variable {X Z E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Correction (X Z E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  V : X →L[ℝ] E
  D : E →L[ℝ] Z
  K : E →L[ℝ] E
  i : Z →L[ℝ] X
  e : X
  v : X
  U : Z → X
  V_le : ∀ x, ‖V x‖ ≤ ‖x‖
  D_le : ∀ μ, ‖D μ‖ ≤ ‖μ‖
  K_le : ∀ μ, ‖K μ‖ ≤ (1/64 : ℝ) * ‖μ‖
  i_le : ∀ u, ‖i u‖ ≤ ‖u‖
  e_le : ‖e‖ ≤ 1
  De : D (V e) = 0
  v_le : ‖v‖ ≤ (1/40 : ℝ)
  U_le : ∀ u, ‖u‖ ≤ (1/10 : ℝ) → ‖U u‖ ≤ (21/1000 : ℝ)
  U_lip : ∀ u w, ‖u‖ ≤ (1/10 : ℝ) → ‖w‖ ≤ (1/10 : ℝ) →
    ‖U u - U w‖ ≤ (1/3 : ℝ) * ‖u-w‖

namespace Correction
variable (C : Correction X Z E)

def seed (u : Z) := C.e + (C.v + C.U u)
def coeff (u : Z) := C.seed u + C.i u
def push (μ : E) := C.V (C.i (C.D μ))

theorem input_bound (u : Z) (hu : ‖u‖ ≤ (1/10 : ℝ)) : ‖C.v + C.i u‖ ≤ (1/8 : ℝ) := by
  linarith [norm_add_le C.v (C.i u), C.v_le, C.i_le u]

theorem seed_bound (u : Z) (hu : ‖u‖ ≤ (1/10 : ℝ)) :
    ‖C.seed u‖ ≤ (1 + 1/40 + 21/1000 : ℝ) := by
  unfold seed
  linarith [norm_add_le C.e (C.v + C.U u), norm_add_le C.v (C.U u), C.e_le, C.v_le,
    C.U_le u hu]

variable [CompleteSpace E]

theorem solve_linear (x : X) : ∃ μ, μ + C.K μ = C.V x := by
  let f : E → E := fun μ => C.V x - C.K μ
  have hc : ContractingWith (⟨1/64, by norm_num⟩ : ℝ≥0) f := by
    refine ⟨by change (1/64 : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul fun μ ν => ?_⟩
    change dist (C.V x - C.K μ) (C.V x - C.K ν) ≤ (1/64 : ℝ) * dist μ ν
    rw [dist_sub_left, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact C.K_le _
  refine ⟨hc.fixedPoint f, ?_⟩
  exact eq_sub_iff_add_eq.mp hc.fixedPoint_isFixedPt.symm

def lift (x : X) : E := Classical.choose (C.solve_linear x)
theorem lift_eq (x : X) : C.lift x + C.K (C.lift x) = C.V x :=
  Classical.choose_spec (C.solve_linear x)

omit [CompleteSpace E] in
theorem inverse_estimate {μ : E} {x : X} (h : μ + C.K μ = C.V x) :
    ‖μ‖ ≤ (64/63 : ℝ) * ‖x‖ := by
  have ht := norm_sub_le (C.V x) (C.K μ)
  rw [← eq_sub_of_add_eq h] at ht
  linarith [C.K_le μ, C.V_le x]

def T (x : X) : Z := -C.D (C.lift x)

theorem T_bound (x : X) : ‖C.T x‖ ≤ (64/63 : ℝ) * ‖x‖ := by
  rw [T, norm_neg]
  exact (C.D_le _).trans (C.inverse_estimate (C.lift_eq x))

theorem T_lip (x y : X) : ‖C.T x - C.T y‖ ≤ (64/63 : ℝ) * ‖x-y‖ := by
  have h : (C.lift x - C.lift y) + C.K (C.lift x - C.lift y) = C.V (x-y) := by
    rw [map_sub, map_sub, ← C.lift_eq, ← C.lift_eq]
    abel
  rw [T, T, neg_sub_neg, norm_sub_rev, ← map_sub]
  exact (C.D_le _).trans (C.inverse_estimate h)

theorem T_unit : ‖C.T C.e‖ ≤ (1/63 : ℝ) := by
  have h := congrArg C.D (C.lift_eq C.e)
  rw [map_add, C.De] at h
  have H := C.inverse_estimate (C.lift_eq C.e)
  rw [T, norm_neg, eq_neg_of_add_eq_zero_left h, norm_neg]
  linarith [C.D_le (C.K (C.lift C.e)), C.K_le (C.lift C.e), C.e_le]

theorem T_ball (u : Z) (hu : ‖u‖ ≤ (1/10 : ℝ)) : ‖C.T (C.seed u)‖ ≤ (1/10 : ℝ) := by
  have h := C.T_lip (C.seed u) C.e
  rw [seed, add_sub_cancel_left] at h
  have h' := norm_add_le (C.T (C.seed u) - C.T C.e) (C.T C.e)
  rw [sub_add_cancel] at h'
  unfold seed at *
  linarith [C.T_unit, norm_add_le C.v (C.U u), C.v_le, C.U_le u hu]

theorem T_contracts (u w : Z) (hu : ‖u‖ ≤ (1/10 : ℝ)) (hw : ‖w‖ ≤ (1/10 : ℝ)) :
    ‖C.T (C.seed u) - C.T (C.seed w)‖ ≤ (64/189 : ℝ) * ‖u-w‖ := by
  have h := C.T_lip (C.seed u) (C.seed w)
  rw [seed, seed, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub] at h
  unfold seed
  linarith [C.U_lip u w hu hw]

theorem solve [CompleteSpace Z] :
    ∃ u : Z, ‖u‖ ≤ (1/10 : ℝ) ∧ C.T (C.seed u) = u := by
  let B : Set Z := {u | ‖u‖ ≤ (1/10 : ℝ)}
  have hcl : IsClosed B := isClosed_le continuous_norm continuous_const
  have h0 : (0 : Z) ∈ B := by show ‖(0 : Z)‖ ≤ (1/10 : ℝ); norm_num
  let M : Z → Z := fun u => C.T (C.seed u)
  have hm : MapsTo M B B := fun u hu => C.T_ball u hu
  have hcon : ContractingWith (⟨64/189, by norm_num⟩ : ℝ≥0) (hm.restrict M B B) := by
    refine ⟨by change (64/189 : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    change dist (C.T (C.seed u)) (C.T (C.seed w)) ≤ (64/189 : ℝ) * dist (u : Z) (w : Z)
    rw [dist_eq_norm, dist_eq_norm]
    exact C.T_contracts u w u.property w.property
  obtain ⟨u, hu, he, _⟩ := ContractingWith.exists_fixedPoint' hcl.isComplete hm hcon h0
    (edist_ne_top _ _)
  exact ⟨u, hu, he⟩

theorem symmetry_form (u : Z) (hu : C.T (C.seed u) = u) :
    C.V (C.coeff u) = (C.lift (C.seed u) - C.push (C.lift (C.seed u))) +
      C.K (C.lift (C.seed u)) := by
  rw [coeff, map_add, ← C.lift_eq]
  have hi : C.i u = -C.i (C.D (C.lift (C.seed u))) :=
    (congrArg C.i hu.symm).trans (map_neg C.i _)
  rw [hi, map_neg, push]
  abel

theorem split (u : Z) (hu : C.T (C.seed u) = u) :
    C.V (C.coeff u) = C.V (C.seed u) - C.push (C.V (C.seed u)) +
      C.push (C.K (C.lift (C.seed u))) := by
  rw [C.symmetry_form u hu, ← C.lift_eq]
  unfold push
  simp only [map_add]
  abel

theorem atom_bound (p : Z → ℝ)
    (hp : ∀ μ, |p (-C.D μ)| ≤ (63/128 : ℝ) * ‖μ‖)
    (u : Z) (hb : ‖u‖ ≤ (1/10 : ℝ)) (hu : C.T (C.seed u) = u) :
    |p u| < 1 := by
  have h := hp (C.lift (C.seed u))
  change |p (C.T (C.seed u))| ≤ _ at h
  rw [hu] at h
  linarith [C.inverse_estimate (C.lift_eq (C.seed u)), C.seed_bound u hb]

end Correction
end SelbergZeros
end

/-! ## SelbergZeros/Mellin.lean -/

/-! Section 4. The real variable q denotes log Q.  For n>0,
rate q n = π n^(2/25) / N^4 when q=(25/2) log(N^4/π). -/
noncomputable section
namespace SelbergZeros
open scoped ComplexConjugate
open MeasureTheory Set Asymptotics Filter

def weight : ℝ := 25 / 2
theorem weight_pos : 0 < weight := by norm_num [weight]

def gamma25 (q : ℝ) : GammaData where
  logQ := q
  r := 1
  scale := fun _ => weight
  shift := fun _ => 0
  pos := fun _ => weight_pos
  admissible := by simp
  ε := 1
  unit := norm_one

theorem degree25 (q : ℝ) : (gamma25 q).degree = 25 := by
  change 2 * ∑ _ : Fin 1, weight = 25
  norm_num [weight]

theorem factor25 (q : ℝ) (s : ℂ) :
    (gamma25 q).factor s = Complex.exp (q * s) * Complex.Gamma (weight * s) := by
  simp [GammaData.factor, gamma25]

def rate (q : ℝ) (n : ℕ) := Real.exp ((Real.log n - q) / weight)
theorem rate_pos (q : ℝ) (n : ℕ) : 0 < rate q n := Real.exp_pos _

def theta (q : ℝ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℕ, a n * (Real.exp (-rate q n * t) : ℂ)

def completed (q : ℝ) (a : ℕ → ℂ) (s : ℂ) := mellin (theta q a) (weight * s)

def function (q : ℝ) (a : ℕ → ℂ) (s : ℂ) :=
  Complex.exp (-(q * s)) * (Complex.Gamma (weight * s))⁻¹ * completed q a s

structure ThetaInput (q : ℝ) (a : ℕ → ℂ) : Prop where
  zero : a 0 = 0
  reals : ∀ n, conj (a n) = a n
  expansion : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun n => a n * (Real.exp (-rate q n * t) : ℂ))
    (theta q a t)
  integrable : LocallyIntegrableOn (theta q a) (Ioi 0)
  rapid : ∀ r : ℝ, theta q a =O[atTop] (fun t : ℝ => t ^ r)
  symmetry : ∀ t : ℝ, 0 < t → theta q a (1/t) = (↑(t ^ weight) : ℂ) * theta q a t

variable {q : ℝ} {a : ℕ → ℂ}

def ThetaInput.pair (H : ThetaInput q a) : StrongFEPair ℂ where
  f := theta q a
  g := theta q a
  k := weight
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := H.integrable
  hg_int := H.integrable
  hk := weight_pos
  hε := one_ne_zero
  h_feq := by intro x hx; simpa [smul_eq_mul] using H.symmetry x hx
  hf_top := by intro r; simpa only [sub_zero] using H.rapid r
  hg_top := by intro r; simpa only [sub_zero] using H.rapid r
  hf₀ := rfl
  hg₀ := rfl

theorem ThetaInput.entire_completed (H : ThetaInput q a) :
    Differentiable ℂ (completed q a) :=
  H.pair.differentiable_Λ.comp (differentiable_id.const_mul (weight : ℂ))

theorem ThetaInput.entire (H : ThetaInput q a) : Differentiable ℂ (function q a) := by
  exact ((Complex.differentiable_exp.comp
      (differentiable_id.const_mul (q : ℂ)).neg).mul
    (Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.const_mul (weight : ℂ)))).mul H.entire_completed

theorem ThetaInput.reflect (H : ThetaInput q a) (s : ℂ) :
    completed q a (1 - s) = completed q a s := by
  rw [completed, mul_sub, mul_one]
  simpa only [StrongFEPair.Λ_eq, StrongFEPair.symm_Λ_eq, ThetaInput.pair, one_smul]
    using H.pair.functional_equation (weight * s)

theorem ThetaInput.theta_real (H : ThetaInput q a) {t : ℝ} (ht : 0 < t) :
    conj (theta q a t) = theta q a t := by
  have he := H.expansion t ht
  apply HasSum.unique _ he
  apply Complex.hasSum_conj.mp
  simpa only [map_mul, Complex.conj_ofReal, H.reals] using he

theorem ThetaInput.conjugate (H : ThetaInput q a) (s : ℂ) :
    completed q a (conj s) = conj (completed q a s) := by
  unfold completed mellin
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ha : (t : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (le_of_lt (show 0 < t from ht))]
    exact Real.pi_pos.ne
  rw [smul_eq_mul, smul_eq_mul, map_mul, H.theta_real ht]
  have hw : (weight : ℂ) * conj s - 1 = conj ((weight : ℂ) * s - 1) := by simp
  rw [hw, Complex.cpow_conj _ _ ha, Complex.conj_ofReal]

theorem ThetaInput.real_axis (H : ThetaInput q a) (x : ℝ) :
    conj (function q a x) = function q a x := by
  unfold function
  simp only [map_mul, map_inv₀, ← Complex.exp_conj, ← Complex.Gamma_conj, ← H.conjugate,
    map_neg, Complex.conj_ofReal]

theorem recombine {s : ℂ} (h : (gamma25 q).factor s ≠ 0) :
    (gamma25 q).factor s * function q a s = completed q a s := by
  rw [factor25] at h ⊢
  have hg := right_ne_zero_of_mul h
  rw [function, Complex.exp_neg]
  rw [← mul_assoc, mul_mul_mul_comm, mul_inv_cancel₀ (Complex.exp_ne_zero _),
    mul_inv_cancel₀ hg, one_mul, one_mul]

theorem ThetaInput.equation (H : ThetaInput q a) : (gamma25 q).Equation (function q a) := by
  intro s _ _ hs hsr
  rw [recombine hs, recombine hsr, H.reflect, H.conjugate, starRingEnd_self_apply]
  exact (one_mul _).symm

end SelbergZeros
end

/-! ## SelbergZeros/Series.lean -/

noncomputable section
namespace SelbergZeros
open Complex

theorem rate_rpow (q x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    rate q n ^ (weight * x) = (n : ℝ) ^ x / Real.exp (q * x) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Real.rpow_def_of_pos (rate_pos _ _), rate, Real.log_exp,
    Real.rpow_def_of_pos hp, ← Real.exp_sub, ← mul_assoc, div_mul_cancel₀ _ weight_pos.ne']
  ring_nf

theorem rate_cpow (q : ℝ) (s : ℂ) {n : ℕ} (hn : n ≠ 0) :
    (rate q n : ℂ) ^ ((weight : ℂ) * s) = (n : ℂ) ^ s / exp (q * s) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hw : (weight : ℂ) ≠ 0 := ofReal_ne_zero.mpr weight_pos.ne'
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (rate_pos q n).ne'),
    ← ofReal_log (rate_pos q n).le, rate, Real.log_exp, ofReal_div,
    ofReal_sub, ofReal_log (Nat.cast_nonneg n), ofReal_natCast, cpow_def_of_ne_zero hn',
    ← exp_sub, ← mul_assoc, div_mul_cancel₀ _ hw, sub_mul]

variable {q : ℝ} {a : ℕ → ℂ}

theorem scale_sum (ha : a 0 = 0) {s : ℂ} (h : LSeriesSummable a s) :
    Summable fun n : ℕ => ‖a n‖ / (rate q n) ^ ((weight : ℂ) * s).re := by
  have h' : Summable (LSeries.term a s) := h
  refine (h'.norm.mul_left (Real.exp (q * s.re))).congr fun n => ?_
  rw [LSeries.norm_term_eq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  by_cases hn : n = 0
  · simp [hn, ha]
  · rw [if_neg hn, rate_rpow _ _ hn, div_div_eq_mul_div, ← mul_div_assoc, mul_comm]

theorem ThetaInput.dirichlet (H : ThetaInput q a) (ha : Ramanujan a)
    (s : ℂ) (hs : 1 < s.re) : LSeriesHasSum a s (function q a s) := by
  have hsum := ha.summable hs
  have hpos : 0 < ((weight : ℂ) * s).re := by
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos weight_pos (by linarith)
  have he := hasSum_mellin (a := a) (p := rate q) (fun n => Or.inr (rate_pos _ _))
    hpos H.expansion (scale_sum H.zero hsum)
  have hreg : (gamma25 q).factor s ≠ 0 := by
    rw [factor25]
    exact mul_ne_zero (exp_ne_zero _) (Gamma_ne_zero_of_re_pos hpos)
  refine LSeriesHasSum_iff.mpr ⟨hsum, mul_left_cancel₀ hreg ?_⟩
  rw [recombine hreg]
  have hbase : HasSum (LSeries.term a s) (LSeries a s) := hsum.LSeriesHasSum
  refine HasSum.unique (hbase.mul_left ((gamma25 q).factor s)) (he.congr_fun ?_)
  intro n
  by_cases hn : n = 0
  · simp [hn, H.zero]
  · rw [LSeries.term_of_ne_zero hn, factor25, rate_cpow _ _ hn, div_div_eq_mul_div]
    ring

/-- Sufficient arithmetic input, with bounded log coefficients, hence θ = 0. -/
structure Arithmetic (a : ℕ → ℂ) : Prop where
  normalized : a 1 = 1
  growth : Ramanujan a
  logarithm : ∃ b : ℕ → ℂ,
    (∀ n, b n ≠ 0 → ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k) ∧
    (∀ n, ‖b n‖ ≤ 25) ∧ ∀ s : ℂ, 1 < s.re → LSeries a s = exp (LSeries b s)

theorem ThetaInput.selberg (H : ThetaInput q a) (A : Arithmetic a)
    (G : FiniteGrowth (function q a)) : IsSelberg (function q a) := by
  have hd := H.dirichlet A.growth
  refine ⟨⟨a, A.normalized, A.growth, hd⟩,
    ⟨0, function q a, H.entire, G, by simp⟩, ⟨gamma25 q, H.equation⟩, ?_⟩
  obtain ⟨b, hb, h25, he⟩ := A.logarithm
  refine ⟨b, hb, ⟨0, 25, by norm_num, by norm_num, fun n _ => by simpa using h25 n⟩, ?_⟩
  intro s hs
  refine ⟨LSeriesSummable_of_le_const_mul_rpow hs ⟨25, fun n _ => ?_⟩,
    (hd s hs).LSeries_eq.symm.trans (he s hs)⟩
  simpa using h25 n

end SelbergZeros
end

/-! ## SelbergZeros/Theta.lean -/

/-! Continuity, summation and rapid decay of the Gaussian theta series. -/
noncomputable section
namespace SelbergZeros
open Set Filter Asymptotics MeasureTheory
open scoped ComplexConjugate

variable {a : ℕ → ℂ} {q : ℝ}

theorem theta_majorant (ha : a 0 = 0) (hg : Ramanujan a)
    {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => ‖a n‖ * Real.exp (-rate q n * t) := by
  have H := scale_sum (q := q) ha (hg.summable (s := (2 : ℂ)) (by norm_num))
  have hex : ((weight : ℂ) * 2).re = ((25 : ℕ) : ℝ) := by norm_num [weight, Complex.mul_re]
  simp only [hex, Real.rpow_natCast] at H
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (H.mul_right ((Nat.factorial 25 : ℝ) / t^25))
  have hp := rate_pos q n
  have hx := Real.pow_div_factorial_le_exp _ (mul_pos hp ht).le 25
  have hf : (0 : ℝ) < Nat.factorial 25 := by exact_mod_cast Nat.factorial_pos _
  have hu := one_div_le_one_div_of_le (by positivity) hx
  rw [one_div_div, mul_pow, one_div, ← Real.exp_neg, ← neg_mul] at hu
  calc
    _ ≤ ‖a n‖ * ((Nat.factorial 25 : ℝ) / ((rate q n)^25 * t^25)) :=
      mul_le_mul_of_nonneg_left hu (norm_nonneg _)
    _ = _ := by ring

theorem theta_hasSum (ha : a 0 = 0) (hg : Ramanujan a) (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
    HasSum (fun n => a n * (Real.exp (-rate q n * t) : ℂ)) (theta q a t) := by
  refine (Summable.of_norm_bounded (theta_majorant (q := q) ha hg ht) (fun n => ?_)).hasSum
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem theta_continuous (ha : a 0 = 0) (hg : Ramanujan a) :
    ContinuousOn (theta q a) (Ioi 0) := by
  apply continuousOn_of_forall_continuousAt
  intro t ht
  have ht' : 0 < t := ht
  have hc : ContinuousOn (theta q a) (Ioi (t/2)) := by
    refine continuousOn_tsum
      (f := fun n x => a n * (Real.exp (-rate q n * x) : ℂ)) (fun n => ?_)
      (theta_majorant (q := q) ha hg (half_pos ht')) (fun n x hx => ?_)
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (le_of_lt (show t / 2 < x from hx))
          (neg_nonpos.mpr (rate_pos q n).le))) (norm_nonneg _)
  exact hc.continuousAt (Ioi_mem_nhds (half_lt_self ht'))

def decay (q : ℝ) := Real.exp (-q / weight) / 2
theorem decay_pos (q : ℝ) : 0 < decay q := half_pos (Real.exp_pos _)

theorem decay_le (q : ℝ) (n : ℕ) : 2 * decay q ≤ rate q n := by
  unfold decay rate
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hn : 0 ≤ Real.log (n : ℝ) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact Real.log_nonneg (Nat.one_le_cast.mpr hn)
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) weight_pos.le)

theorem theta_exp_bound (q : ℝ) (ha : a 0 = 0) (hg : Ramanujan a) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
      ‖theta q a t‖ ≤ B * Real.exp (-decay q * t) := by
  let v : ℕ → ℝ := fun n => ‖a n‖ * Real.exp (-rate q n * (1/2))
  have hv : Summable v := theta_majorant (q := q) ha hg (by norm_num)
  refine ⟨|∑' n, v n| + 1, by positivity, fun t ht => ?_⟩
  have hb : (∑' n, v n) ≤ |∑' n, v n| + 1 := by linarith [le_abs_self (∑' n, v n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
  refine tsum_of_norm_bounded (hv.hasSum.mul_right _) (fun n => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold v
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right (decay_le q n) (show 0 ≤ t by linarith),
    mul_le_mul_of_nonneg_left ht (rate_pos q n).le]

theorem makeThetaInput (ha : a 0 = 0) (hr : ∀ n, conj (a n) = a n) (hg : Ramanujan a)
    (hf : ∀ t : ℝ, 0 < t → theta q a (1/t) = (↑(t ^ weight) : ℂ) * theta q a t) :
    ThetaInput q a := by
  refine ⟨ha, hr, theta_hasSum ha hg,
    (theta_continuous ha hg).locallyIntegrableOn measurableSet_Ioi, ?_, hf⟩
  intro r
  obtain ⟨B, _, hB⟩ := theta_exp_bound q ha hg
  refine IsBigO.trans ?_ (isLittleO_exp_neg_mul_rpow_atTop (decay_pos q) r).isBigO
  refine IsBigO.of_bound B ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hB x hx

end SelbergZeros
end

/-! ## SelbergZeros/ReciprocalGamma.lean -/

/-! A quadratic exponential bound is enough for the finite-order axiom.
It follows directly from Euler's finite products for Gamma. -/
noncomputable section
namespace SelbergZeros
open Finset Filter Complex

private def cost (z : ℂ) (k : ℝ) : ℝ :=
  z.re * k⁻¹ + ‖z‖^2 * (1 / k^2) / 2

private theorem factor_bound (z : ℂ) {k : ℝ} (hk : 0 < k) :
    ‖z + (k : ℂ)‖ ≤ k * Real.exp (cost z k) := by
  have he : ‖z + (k : ℂ)‖ ^ 2 = k^2 * (cost z k + cost z k + 1) := by
    rw [Complex.sq_norm, normSq_add, normSq_eq_norm_sq, normSq_ofReal, conj_ofReal,
      mul_re, ofReal_re, ofReal_im]
    unfold cost
    field_simp
    ring
  have hu : ‖z + (k : ℂ)‖ ^ 2 ≤ (k * Real.exp (cost z k))^2 := by
    rw [he, mul_pow, sq (Real.exp _), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg _)
  exact le_of_sq_le_sq hu (by positivity)

private theorem square_sum (n : ℕ) :
    ∑ i ∈ range n, 1 / ((i : ℝ) + 1)^2 ≤ 2 := by
  let f : ℕ → ℝ := fun i => -(2 / ((i : ℝ)+1))
  calc
    _ ≤ ∑ i ∈ range n, (f (i+1) - f i) := by
      apply sum_le_sum
      intro i _
      unfold f
      push_cast
      field_simp
      linarith
    _ = _ := sum_range_sub f n
    _ ≤ _ := by
      simp only [f, Nat.cast_zero, zero_add, div_one]
      linarith [show 0 ≤ 2 / ((n : ℝ)+1) by positivity]

private theorem cost_sum (z : ℂ) {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ range n, cost z (↑i + 1)) - Real.log n * z.re ≤ ‖z‖ + ‖z‖^2 := by
  have hh : ∑ i ∈ range n, ((i : ℝ)+1)⁻¹ = (harmonic n : ℝ) := by
    simp [harmonic]
  have hl : 0 ≤ (harmonic n : ℝ) - Real.log n := by
    have hc : (0 : ℝ) < n := by exact_mod_cast hn
    have hu := Real.log_le_log hc (show (n : ℝ) ≤ ↑(n+1 : ℕ) by push_cast; linarith)
    exact sub_nonneg.mpr (hu.trans (log_add_one_le_harmonic n))
  have hr : (harmonic n : ℝ) - Real.log n ≤ 1 := by linarith [harmonic_le_one_add_log n]
  have hu := (mul_le_mul_of_nonneg_right (Complex.re_le_norm z) hl).trans
    (mul_le_of_le_one_right (norm_nonneg _) hr)
  unfold cost
  rw [sum_add_distrib, ← mul_sum, hh, ← sum_div, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (square_sum n) (sq_nonneg ‖z‖)]

private theorem finite_product (z : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖(GammaSeq z n)⁻¹‖ ≤ Real.exp (2 * ‖z‖ + ‖z‖^2) := by
  have hc : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  let A := ∑ i ∈ range n, cost z (↑i + 1)
  have hp : (∏ j ∈ range (n+1), ‖z + (j : ℂ)‖) ≤
      (n.factorial : ℝ) * Real.exp A * ‖z‖ := by
    rw [prod_range_succ', Nat.cast_zero, add_zero]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold A
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Real.exp_sum, ← prod_mul_distrib]
    refine prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
    simpa using factor_bound z (show (0 : ℝ) < i + 1 by positivity)
  rw [GammaSeq, inv_div, norm_div, norm_mul, norm_prod, norm_natCast_cpow_of_pos hn,
    Complex.norm_natCast, Real.rpow_def_of_pos hc]
  calc
    _ ≤ ((n.factorial : ℝ) * Real.exp A * ‖z‖) /
          (Real.exp (Real.log n * z.re) * (n.factorial : ℝ)) :=
      div_le_div_of_nonneg_right hp (by positivity)
    _ = Real.exp (A - Real.log n * z.re) * ‖z‖ := by
      rw [Real.exp_sub]
      field_simp
    _ ≤ Real.exp (‖z‖ + ‖z‖^2) * Real.exp ‖z‖ :=
      mul_le_mul (Real.exp_le_exp.mpr (cost_sum z hn))
        (by linarith [Real.add_one_le_exp ‖z‖]) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem reciprocal_gamma_bound (z : ℂ) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ Real.exp (2 * ‖z‖ + ‖z‖^2) := by
  by_cases hz : Complex.Gamma z = 0
  · rw [hz, inv_zero, norm_zero]
    exact (Real.exp_pos _).le
  refine le_of_tendsto ((GammaSeq_tendsto_Gamma z).inv₀ hz).norm ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact finite_product z hn

end SelbergZeros
end

/-! ## SelbergZeros/Growth.lean -/

/-! The finite-order axiom follows without invoking an unproved order estimate. -/
noncomputable section
namespace SelbergZeros
open MeasureTheory Set

private theorem log_bound {c A x t : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hx : x ≤ A) (ht : 1 ≤ t) :
    Real.log t * x + -(2*c)*t ≤ c⁻¹ * A^2 + -c * t := by
  have ht' : 0 ≤ t := by linarith
  have h := Real.log_le_rpow_div ht' (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at h
  have h1 : Real.log t * x ≤ 2 * Real.sqrt t * A :=
    (mul_le_mul_of_nonneg_left hx (Real.log_nonneg ht)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hA)
  have h2 : 2 * Real.sqrt t * A + -(2*c)*t ≤ c⁻¹ * A^2 + -c * t := by
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [mul_add c (c⁻¹ * A^2), ← mul_assoc c c⁻¹, mul_inv_cancel₀ hc.ne']
    nlinarith [sq_nonneg (c * Real.sqrt t - A),
      congrArg (fun w : ℝ => c^2 * w) (Real.sq_sqrt ht')]
  linarith

private theorem power_bound {c A x t : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hx : x ≤ A) (ht : 1 ≤ t) :
    t ^ x * Real.exp (-(2*c)*t) ≤ Real.exp (c⁻¹ * A^2) * Real.exp (-c*t) := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < t), ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (log_bound hc hA hx ht)

private theorem theta_power_bound {q B c A x : ℝ} {a : ℕ → ℂ} (H : ThetaInput q a)
    (hB : 0 < B) (hc : 0 < c)
    (hb : ∀ t : ℝ, 1 ≤ t → ‖theta q a t‖ ≤ B * Real.exp (-(2*c)*t))
    (hA : 0 ≤ A) (hx : x ≤ A) (hx' : weight - x ≤ A) {t : ℝ} (ht : 0 < t) :
    t ^ x * ‖theta q a t‖ ≤ B * Real.exp (c⁻¹ * A^2) * Real.exp (-c*t) := by
  have hpos : 0 ≤ t ^ x := (Real.rpow_pos_of_pos ht _).le
  rcases le_total 1 t with hl | hl
  · refine (mul_le_mul_of_nonneg_left (hb t hl) hpos).trans ?_
    rw [mul_left_comm, mul_assoc B]
    exact mul_le_mul_of_nonneg_left (power_bound hc hA hx hl) hB.le
  · have hi : 1 ≤ 1 / t := (le_div_iff₀ ht).mpr (by linarith)
    have hθ := H.symmetry (1/t) (one_div_pos.mpr ht)
    rw [one_div_one_div] at hθ
    rw [hθ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos (one_div_pos.mpr ht) _).le, ← mul_assoc]
    have he : t ^ x * (1/t) ^ weight = (1/t) ^ (weight - x) := by
      rw [sub_eq_add_neg, Real.rpow_add (one_div_pos.mpr ht), Real.rpow_neg_eq_inv_rpow,
        one_div, inv_inv, mul_comm]
    rw [he]
    refine (mul_le_mul_of_nonneg_left (hb _ hi) (by positivity :
      0 ≤ (1/t) ^ (weight-x))).trans ?_
    rw [mul_left_comm, mul_assoc B]
    apply mul_le_mul_of_nonneg_left _ hB.le
    refine (power_bound hc hA hx' hi).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (hl.trans hi) (neg_nonpos.mpr hc.le))) (Real.exp_pos _).le

theorem completed_bound {q : ℝ} {a : ℕ → ℂ} (H : ThetaInput q a) (ha : Ramanujan a) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ s : ℂ, ‖completed q a s‖ ≤
      B * Real.exp (c⁻¹ * (26 * (1 + ‖s‖))^2) := by
  obtain ⟨B,hB,hb⟩ := theta_exp_bound q H.zero ha
  let c := decay q / 2
  have hc : 0 < c := half_pos (decay_pos q)
  have he : 2 * c = decay q := by unfold c; ring
  refine ⟨B/c, c, by positivity, hc, fun s => ?_⟩
  let A := 26 * (1 + ‖s‖)
  let x := ((weight : ℂ) * s - 1).re
  have hA : 0 ≤ A := by unfold A; positivity
  have hx : x ≤ A ∧ weight - x ≤ A := by
    unfold A x
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re]
    unfold weight
    obtain ⟨h1,h2⟩ := abs_le.mp (Complex.abs_re_le_norm s)
    constructor <;> linarith [norm_nonneg s]
  let R := B * Real.exp (c⁻¹ * A^2)
  have hn := neg_neg_of_pos hc
  have hi : IntegrableOn (fun t => R * Real.exp (-c*t)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi hn 0).const_mul R
  unfold completed mellin
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    exact theta_power_bound H hB hc (by rw [he]; exact hb) hA hx.1 hx.2 ht
  · rw [integral_const_mul, integral_exp_mul_Ioi hn, mul_zero, Real.exp_zero, neg_div_neg_eq]
    unfold R A
    exact le_of_eq (by ring)

theorem ThetaInput.growth {q : ℝ} {a : ℕ → ℂ} (H : ThetaInput q a) (ha : Ramanujan a) :
    FiniteGrowth (function q a) := by
  obtain ⟨B,c,hB,hc,h⟩ := completed_bound H ha
  refine ⟨|q| + 25 + weight^2 + B + c⁻¹ * 26^2, by positivity, 2, fun s => ?_⟩
  have hq : (-(q * s) : ℂ).re ≤ |q| * ‖s‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hw : ‖(weight : ℂ) * s‖ = weight * ‖s‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg weight_pos.le]
  have hg := reciprocal_gamma_bound ((weight : ℂ) * s)
  rw [hw] at hg
  rw [function, norm_mul, norm_mul, Complex.norm_exp]
  refine (mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hq) hg (norm_nonneg _) (Real.exp_pos _).le)
    (h s) (norm_nonneg _) (by positivity)).trans ?_
  have hbe : B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbe
    (Real.exp_pos _).le) (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : ‖s‖ ≤ (1 + ‖s‖)^2 := by nlinarith [norm_nonneg s]
  have h2 : 1 ≤ (1 + ‖s‖)^2 := by nlinarith [norm_nonneg s]
  have h3 : ‖s‖^2 ≤ (1 + ‖s‖)^2 := by nlinarith [norm_nonneg s]
  unfold weight
  linarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg q),
    mul_le_mul_of_nonneg_left h2 hB.le]

end SelbergZeros
end

/-! ## SelbergZeros/Ramanujan.lean -/

/-! A deliberately loose prime-power bound suffices for Ramanujan. -/
noncomputable section
namespace SelbergZeros
open Filter Finset

private theorem local_growth {ε : ℝ} (he : 0 < ε) :
    ∃ (C : ℝ) (M : ℕ), 1 ≤ C ∧ ∀ p : ℕ, p.Prime → ∀ k : ℕ,
    ((k : ℝ)+1)^25 ≤ (if p < M then C else 1) * ((p:ℝ)^k)^ε := by
  let r := (2 : ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) he
  have hr' : 0 < r := by linarith
  obtain ⟨B,hB⟩ := (tendsto_pow_const_div_const_pow_of_one_lt 25 hr).bddAbove_range
  have ht : Tendsto (fun p : ℕ => (p : ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop ((2:ℝ)^25)))
  let C := max 1 (B*r)
  have hc : 1 ≤ C := le_max_left _ _
  refine ⟨C,M,hc,fun p hp k => ?_⟩
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0:ℝ) ≤ p := by positivity
  rw [← Real.rpow_natCast_mul h0, mul_comm (↑k : ℝ) ε, Real.rpow_mul_natCast h0]
  by_cases hx : p < M
  · rw [if_pos hx]
    have hb : ((↑(k+1 : ℕ) : ℝ)^25 / r^(k+1)) ≤ B := hB ⟨k+1,rfl⟩
    rw [div_le_iff₀ (by positivity), Nat.cast_add, Nat.cast_one, pow_succ r k, mul_comm (r^k),
      ← mul_assoc] at hb
    exact hb.trans (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hr'.le
      (Real.rpow_le_rpow (by norm_num) hp' he.le) k) (by positivity) (by linarith))
  · rw [if_neg hx, one_mul]
    have h2 : (k : ℝ)+1 ≤ 2^k := by
      exact_mod_cast (show k + 1 ≤ 2^k from Nat.lt_two_pow_self)
    calc
      _ ≤ ((2 : ℝ)^k)^25 := pow_le_pow_left₀ (by positivity) h2 _
      _ = ((2 : ℝ)^25)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (hM p (le_of_not_gt hx)) _

theorem ramanujan_of_local {a : ℕ → ℂ} (hone : a 1 = 1)
    (hm : ∀ m n : ℕ, Nat.Coprime m n → a (m*n) = a m * a n)
    (hl : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ‖a (p^k)‖ ≤ ((k : ℝ)+1)^25) : Ramanujan a := by
  intro ε he
  obtain ⟨C,M,hc,h⟩ := local_growth he
  refine ⟨C^M, fun n hn => ?_⟩
  have hprod : ∏ p ∈ n.primeFactors, (p : ℝ)^(n.factorization p) = (n : ℝ) := by
    have hh : ∏ p ∈ n.primeFactors, p^(n.factorization p) = n :=
      Nat.factorization_prod_pow_eq_self hn
    exact_mod_cast hh
  have hcard : (n.primeFactors.filter (· < M)).card ≤ M := by
    rw [← card_range M]
    exact card_le_card fun p hp => mem_range.mpr (by simpa using (mem_filter.mp hp).2)
  have hf : a n = ∏ p ∈ n.primeFactors, a (p^(n.factorization p)) :=
    Nat.multiplicative_factorization a hm hone hn
  rw [hf, norm_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((if p < M then C else 1) *
          ((p : ℝ)^n.factorization p)^ε) :=
      prod_le_prod (fun p _ => norm_nonneg _) fun p hp =>
        (hl p (Nat.prime_of_mem_primeFactors hp) _).trans (h p (Nat.prime_of_mem_primeFactors hp) _)
    _ = C ^ (n.primeFactors.filter (· < M)).card * (n:ℝ)^ε := by
      rw [prod_mul_distrib, ← prod_filter, prod_const,
        Real.finset_prod_rpow _ _ (by intros; positivity), hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hcard) (by positivity)

end SelbergZeros
end

/-! ## SelbergZeros/EulerLog.lean -/

/-! The logarithm is a single Dirichlet series, indexed by positive prime powers. -/
noncomputable section
namespace SelbergZeros
open Complex Finset
open scoped ComplexConjugate

abbrev RootTable := Nat.Primes → Fin 25 → ℂ

def powerIndex (x : Nat.Primes × ℕ) := (x.1 : ℕ) ^ (x.2+1)

theorem powerIndex_inj : Function.Injective powerIndex := by
  rintro ⟨p,k⟩ ⟨q,j⟩ h
  have he := Nat.Prime.pow_inj p.property q.property (m := k) (n := j) h
  exact Prod.ext (Subtype.ext he.1) he.2

def logCoeff (α : RootTable) : ℕ → ℂ :=
  Function.extend powerIndex
    (fun x => ∑ j : Fin 25, α x.1 j ^ (x.2+1) / ((x.2+1 : ℕ) : ℂ)) (fun _ => 0)

theorem logCoeff_at (α : RootTable) (p : Nat.Primes) (k : ℕ) :
    logCoeff α (powerIndex (p,k)) = ∑ j, α p j ^ (k+1) / ((k+1 : ℕ) : ℂ) :=
  powerIndex_inj.extend_apply _ _ (p,k)

theorem logCoeff_off (α : RootTable) {n : ℕ} (h : n ∉ Set.range powerIndex) :
    logCoeff α n = 0 := Function.extend_apply' _ _ _ h

theorem logCoeff_support (α : RootTable) (n : ℕ) (h : logCoeff α n ≠ 0) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ n = p ^ k := by
  by_cases hn : n ∈ Set.range powerIndex
  · obtain ⟨⟨p,k⟩,rfl⟩ := hn
    exact ⟨p, k+1, p.property, by omega, rfl⟩
  · exact (h (logCoeff_off α hn)).elim

variable {α : RootTable}

theorem logCoeff_bound (hα : ∀ p j, ‖α p j‖ = 1) (n : ℕ) :
    ‖logCoeff α n‖ ≤ 25 := by
  by_cases hn : n ∈ Set.range powerIndex
  · obtain ⟨⟨p,k⟩,rfl⟩ := hn
    rw [logCoeff_at]
    calc
      _ ≤ ∑ j : Fin 25, ‖α p j ^ (k+1) / ((k+1 : ℕ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 25, (1 : ℝ) := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_div, norm_pow, hα, one_pow, Complex.norm_natCast]
        exact div_le_one_of_le₀ (by simp) (by positivity)
      _ = _ := by norm_num
  · simp [logCoeff_off α hn]

def atPrime (p : Nat.Primes) (s : ℂ) := ((p : ℕ) : ℂ)^(-s)

theorem prime_small (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) : ‖atPrime p s‖ < 1 := by
  have hp := p.property
  rw [atPrime, Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

def localLog (α : RootTable) (s : ℂ) (p : Nat.Primes) :=
  ∑ j, -Complex.log (1 - α p j * atPrime p s)

theorem localLog_sum (hα : ∀ p j, ‖α p j‖ = 1) {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    HasSum (fun k => LSeries.term (logCoeff α) s (powerIndex (p,k))) (localLog α s p) := by
  have h1 (j : Fin 25) : ‖α p j * atPrime p s‖ < 1 := by
    rw [norm_mul, hα, one_mul]
    exact prime_small p hs
  have h2 (j : Fin 25) :
      HasSum (fun k : ℕ => (α p j * atPrime p s)^(k+1) / ((k+1 : ℕ) : ℂ))
        (-Complex.log (1 - α p j * atPrime p s)) := by
    have hh := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log (h1 j))
    simpa using hh
  refine (hasSum_sum (s := univ) (fun j _ => h2 j)).congr_fun fun k => ?_
  have h0 : logCoeff α 0 = 0 := by
    apply logCoeff_off
    rintro ⟨⟨q,l⟩,he⟩
    exact (pow_ne_zero _ q.property.ne_zero) he
  rw [LSeries.term_def₀ h0, logCoeff_at, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [powerIndex, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul, atPrime, mul_pow]
  ring

theorem logCoeff_euler (hα : ∀ p j, ‖α p j‖ = 1) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (∏ j, (1 - α p j * atPrime p s))⁻¹)
      (Complex.exp (LSeries (logCoeff α) s)) := by
  have hb : LSeriesSummable (logCoeff α) s :=
    LSeriesSummable_of_le_const_mul_rpow hs ⟨25, fun n _ => by simpa using logCoeff_bound hα n⟩
  have hsum : HasSum (LSeries.term (logCoeff α) s) (LSeries (logCoeff α) s) := hb.LSeriesHasSum
  have happ := (powerIndex_inj.hasSum_iff (f := LSeries.term (logCoeff α) s)
    (fun n hn => by simp [LSeries.term, logCoeff_off α hn])).mpr hsum
  have h1 := happ.prod_fiberwise (g := localLog α s) (localLog_sum hα hs)
  refine h1.cexp.congr_fun ?_
  intro p
  rw [Function.comp_apply, localLog, Complex.exp_sum, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hn : 1 - α p j * atPrime p s ≠ 0 := by
    intro he
    have ht : ‖α p j * atPrime p s‖ < 1 := by
      rw [norm_mul, hα, one_mul]
      exact prime_small p hs
    rw [← sub_eq_zero.mp he, norm_one] at ht
    exact lt_irrefl _ ht
  rw [Complex.exp_neg, Complex.exp_log hn]

/-- Concrete obligations for the output of the convolution algebra. -/
structure EulerExpansion (a : ℕ → ℂ) (c : Nat.Primes → ℝ) : Prop where
  zero : a 0 = 0
  one : a 1 = 1
  reals : ∀ n, conj (a n) = a n
  mult : ∀ m n : ℕ, Nat.Coprime m n → a (m*n) = a m * a n
  majorant : ∀ p : ℕ, p.Prime → ∀ k : ℕ, ‖a (p^k)‖ ≤ ((k : ℝ)+1)^25
  euler : ∀ s : ℂ, 1 < s.re →
    HasProd (fun p : Nat.Primes => (P (c p) (atPrime p s))⁻¹) (LSeries a s)

def Splitting : Prop :=
  ∀ t : ℝ, |t| ≤ 1 → ∃ β : Fin 25 → ℂ, (∀ j, P t (β j) = 0) ∧
    ∀ x : ℂ, P t x = ∏ j, (1 - β j * x)

theorem EulerExpansion.arithmetic {a : ℕ → ℂ} {c : Nat.Primes → ℝ}
    (E : EulerExpansion a c) (hc : ∀ p, |c p| ≤ 1) (hf : Splitting) : Arithmetic a := by
  choose α hα he using fun p => hf (c p) (hc p)
  have hu : ∀ p j, ‖α p j‖ = 1 := fun p j => root_on_circle (hc p) (hα p j)
  refine ⟨E.one, ramanujan_of_local E.one E.mult E.majorant, logCoeff α,
    logCoeff_support α, logCoeff_bound hu, fun s hs => ?_⟩
  exact (E.euler s hs).unique ((logCoeff_euler hu hs).congr_fun (fun p => by rw [he p]))

end SelbergZeros
end

/-! ## SelbergZeros/Splitting.lean -/

noncomputable section
namespace SelbergZeros
open Polynomial

def reversed (t : ℝ) : ℂ[X] := X^25 - C (t : ℂ) * X^24 + C (t : ℂ) * X^1 - 1

theorem reversed_eval (t : ℝ) (x : ℂ) : (reversed t).eval x = -P t x := by
  simp [reversed, P_expand]
  ring

theorem reversed_degree (t : ℝ) : (reversed t).natDegree = 25 ∧ (reversed t).Monic := by
  have hd : (reversed t).natDegree ≤ 25 := by unfold reversed; compute_degree
  have hl : (reversed t).coeff 25 = 1 := by
    norm_num [reversed, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_C_mul_X, coeff_one]
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero hd (hl ▸ one_ne_zero),
    monic_of_natDegree_le_of_coeff_eq_one 25 hd hl⟩

theorem splitting : Splitting := by
  intro t _
  let f := reversed t
  obtain ⟨hd,hm⟩ := reversed_degree t
  have hs := IsAlgClosed.splits f
  have hl : f.roots.toList.length = 25 := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots]
    exact hd
  let e := finCongr hl.symm
  let β : Fin 25 → ℂ := fun j => f.roots.toList.get (e j)
  have he (y : ℂ) : (∏ j, (y - β j)) = -P t y := by
    rw [← reversed_eval]
    change (∏ j, (y - f.roots.toList.get (e j))) = f.eval y
    rw [hs.eval_eq_prod_roots_of_monic hm,
      e.prod_comp (fun i => y - f.roots.toList.get i)]
    have hh := Fin.prod_univ_fun_getElem f.roots.toList (fun z => y - z)
    refine hh.trans ?_
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  refine ⟨β, fun j => ?_, fun x => ?_⟩
  · have hzero : (∏ i, (β j - β i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
    rw [he, neg_eq_zero] at hzero
    exact hzero
  · by_cases hx : x = 0
    · simp [hx, P]
    calc
      _ = x^25 * (∏ j, (1/x - β j)) := by
        rw [he, mul_neg, P_reciprocal t hx, neg_neg]
      _ = ∏ j, (x * (1/x - β j)) := by
        rw [Finset.prod_mul_distrib]
        simp
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        rw [mul_sub, mul_one_div_cancel hx, mul_comm]

end SelbergZeros
end

/-! ## SelbergZeros/PowerSeries.lean -/

/-! From the formal reciprocal at each prime to all Dirichlet and Euler axioms. -/
noncomputable section
namespace SelbergZeros
open PowerSeries Finset
open scoped ComplexConjugate

def denominator (t : ℝ) : PowerSeries ℂ :=
  1 - C (t : ℂ) * X + C (t : ℂ) * X^24 - X^25

def geometric (z : ℂ) : PowerSeries ℂ := mk (fun k => z^k)

theorem geometric_mul (z : ℂ) : geometric z * (1 - C z * X) = 1 := by
  rw [mul_sub, mul_one, ← mul_assoc]
  apply PowerSeries.ext
  rintro (_|n)
  · rw [map_sub, coeff_zero_mul_X, geometric, coeff_mk, pow_zero, sub_zero, coeff_zero_one]
  · rw [map_sub, coeff_succ_mul_X, coeff_mul_C, geometric, coeff_mk, coeff_mk, pow_succ,
      sub_self, coeff_one, if_neg (Nat.succ_ne_zero _)]

private theorem denominator_prod {t : ℝ} {β : Fin 25 → ℂ}
    (h : ∀ x : ℂ, P t x = ∏ j, (1 - β j * x)) :
    denominator t = ∏ j, (1 - C (β j) * X) := by
  have he : 1 - Polynomial.C (t : ℂ) * Polynomial.X +
      Polynomial.C (t : ℂ) * Polynomial.X^24 - Polynomial.X^25 =
      ∏ j, (1 - Polynomial.C (β j) * Polynomial.X) := by
    apply Polynomial.funext
    intro x
    simpa [P_expand, Polynomial.eval_prod] using h x
  have hh := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) he
  rw [map_sub, map_add, map_sub, map_one, map_mul, map_mul, map_pow, map_pow, map_prod] at hh
  simpa [denominator] using hh

theorem inverse_product {t : ℝ} {β : Fin 25 → ℂ} {f : PowerSeries ℂ}
    (h : ∀ x : ℂ, P t x = ∏ j, (1 - β j * x)) (hf : f * denominator t = 1) :
    f = ∏ j, geometric (β j) := by
  have h1 : (∏ j, geometric (β j)) * denominator t = 1 := by
    rw [denominator_prod h, ← prod_mul_distrib]
    simp only [geometric_mul, prod_const_one]
  calc
    _ = f * ((∏ j, geometric (β j)) * denominator t) := by rw [h1, mul_one]
    _ = _ := by rw [mul_left_comm, hf, mul_one]

private theorem product_coeff_bound (β : Fin 25 → ℂ) (h : ∀ j, ‖β j‖ = 1)
    (I : Finset (Fin 25)) (k : ℕ) :
    ‖coeff k (∏ j ∈ I, geometric (β j))‖ ≤ ((k : ℝ) + 1)^I.card := by
  induction I using Finset.induction_on generalizing k with
  | empty =>
    rw [prod_empty, coeff_one, card_empty, pow_zero]
    split <;> simp
  | @insert j I hj ih =>
    rw [prod_insert hj, coeff_mul, card_insert_of_notMem hj]
    refine le_trans (norm_sum_le _ _) ?_
    calc
      _ ≤ ∑ _kl ∈ antidiagonal k, ((k : ℝ) + 1)^I.card := by
        refine sum_le_sum fun kl hkl => ?_
        rw [norm_mul, geometric, coeff_mk, norm_pow, h, one_pow, one_mul]
        have hl : kl.2 ≤ k := Nat.le_of_lt_succ (Finset.Nat.antidiagonal.snd_lt hkl)
        exact (ih _).trans (pow_le_pow_left₀ (by positivity)
          (add_le_add_left (Nat.cast_le.mpr hl) _) _)
      _ = _ := by
        rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          pow_succ, mul_comm]

private theorem series_mul {f g : PowerSeries ℂ} {x a b : ℂ}
    (h : HasSum (fun k => coeff k f * x^k) a)
    (h' : HasSum (fun k => coeff k g * x^k) b) :
    HasSum (fun k => coeff k (f*g) * x^k) (a*b) := by
  have h1 := h.summable.norm
  have h2 := h'.summable.norm
  rw [← h.tsum_eq, ← h'.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2]
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2).of_norm.hasSum.congr_fun ?_
  intro n
  rw [coeff_mul, sum_mul]
  refine sum_congr rfl fun kl hkl => ?_
  rw [← mem_antidiagonal.mp hkl, pow_add]
  ring

private theorem product_series (β : Fin 25 → ℂ) (h : ∀ j, ‖β j‖ = 1)
    {x : ℂ} (hx : ‖x‖ < 1) (I : Finset (Fin 25)) :
    HasSum (fun k => coeff k (∏ j ∈ I, geometric (β j)) * x^k)
      (∏ j ∈ I, (1 - β j * x)⁻¹) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun k => ?_
    by_cases hk : k = 0 <;> simp [coeff_one, hk]
  | @insert j I hj ih =>
    rw [prod_insert hj, prod_insert hj]
    refine series_mul ?_ ih
    have hu : ‖β j * x‖ < 1 := by rw [norm_mul, h, one_mul]; exact hx
    refine (hasSum_geometric_of_norm_lt_one hu).congr_fun fun k => ?_
    rw [geometric, coeff_mk, mul_pow]

/-- This formal identity is the exact local condition required from the infinite product. -/
structure Recipe (a : ℕ → ℂ) (c : Nat.Primes → ℝ) : Prop where
  zero : a 0 = 0
  one : a 1 = 1
  reals : ∀ n, conj (a n) = a n
  mult : ∀ m n : ℕ, Nat.Coprime m n → a (m*n) = a m * a n
  inverse : ∀ p : Nat.Primes,
    PowerSeries.mk (fun k => a ((p : ℕ)^k)) * denominator (c p) = 1

variable {a : ℕ → ℂ} {c : Nat.Primes → ℝ}

theorem Recipe.expansion (R : Recipe a c) (hc : ∀ p, |c p| ≤ 1) : EulerExpansion a c := by
  choose β hβ hp using fun p => splitting (c p) (hc p)
  have hu (p : Nat.Primes) : ∀ j, ‖β p j‖ = 1 :=
    fun j => root_on_circle (hc p) (hβ p j)
  have hf (p : Nat.Primes) := inverse_product (hp p) (R.inverse p)
  have hm (p : ℕ) (h : p.Prime) (k : ℕ) : ‖a (p^k)‖ ≤ ((k:ℝ)+1)^25 := by
    let r : Nat.Primes := ⟨p,h⟩
    have hh := product_coeff_bound (β r) (hu r) univ k
    rw [← hf r, coeff_mk, card_univ, Fintype.card_fin] at hh
    exact hh
  refine ⟨R.zero, R.one, R.reals, R.mult, hm, fun s hs => ?_⟩
  have hsum : Summable (LSeries.term a s) :=
    (ramanujan_of_local R.one R.mult hm).summable hs
  have h1 : LSeries.term a s 1 = 1 := by simp [R.one]
  have hmult : ∀ {m n}, Nat.Coprime m n →
      LSeries.term a s (m*n) = LSeries.term a s m * LSeries.term a s n := by
    intro m n hmn
    have he := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) (-s)
    simp only [Complex.ofReal_natCast] at he
    simp only [LSeries.term_def₀ R.zero, R.mult _ _ hmn, Nat.cast_mul, he]
    ring
  refine (EulerProduct.eulerProduct_hasProd h1 hmult hsum.norm (LSeries.term_zero _ _)).congr_fun ?_
  intro p
  have he := product_series (β p) (hu p) (prime_small p hs) univ
  rw [← hf p, Finset.prod_inv_distrib, ← hp p] at he
  refine Eq.symm (HasSum.tsum_eq (he.congr_fun ?_))
  intro k
  rw [LSeries.term_def₀ R.zero, coeff_mk, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul, atPrime]

theorem Recipe.arithmetic (R : Recipe a c) (hc : ∀ p, |c p| ≤ 1) : Arithmetic a :=
  (R.expansion hc).arithmetic hc splitting

end SelbergZeros
end

/-! ## SelbergZeros/Rouche.lean -/

/-! The simple-zero case of Rouché used in the proof of Theorem 1.1.
It is proved here using the maximum modulus principle. -/
noncomputable section
namespace SelbergZeros
open Metric Complex
open scoped ComplexConjugate Topology

def OneSimpleZero (g : ℂ → ℂ) (c : ℂ) (r : ℝ) : Prop :=
  ∃ a ∈ ball c r, g a = 0 ∧ deriv g a ≠ 0 ∧ ∀ z ∈ ball c r, g z = 0 → z = a

variable {c : ℂ} {r : ℝ} {f g h : ℂ → ℂ}

private theorem strictMax (hr : 0 < r) (hd : DifferentiableOn ℂ h (closedBall c r))
    {R : ℝ} (hb : ∀ z ∈ sphere c r, ‖h z‖ < R) : ∀ z ∈ closedBall c r, ‖h z‖ < R := by
  have hc : DiffContOnCl ℂ h (ball c r) :=
    DifferentiableOn.diffContOnCl (by rwa [closure_ball c hr.ne'])
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨c, mem_ball_self hr⟩ hc
  rw [frontier_ball c hr.ne'] at hw
  rw [closure_ball c hr.ne'] at hmax
  exact fun z hz => lt_of_le_of_lt (hmax hz) (hb w hw)

private theorem boundary_ne (hb : ∀ z ∈ sphere c r, ‖g z - f z‖ < ‖f z‖) :
    ∀ z ∈ sphere c r, g z ≠ 0 := by
  intro z hz h0
  have h1 := hb z hz
  rw [h0, zero_sub, norm_neg] at h1
  exact lt_irrefl _ h1

private theorem existence (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall c r))
    (hg : DifferentiableOn ℂ g (closedBall c r)) (h0 : f c = 0)
    (hb : ∀ z ∈ sphere c r, ‖g z - f z‖ < ‖f z‖) : ∃ a ∈ ball c r, g a = 0 := by
  by_contra! hno
  have hn : ∀ z ∈ closedBall c r, g z ≠ 0 := by
    intro z hz
    rcases (mem_closedBall.mp hz).eq_or_lt with he|hl
    · exact boundary_ne hb z (mem_sphere.mpr he)
    · exact hno z hl
  have hd : DifferentiableOn ℂ (fun z => exp (-(f z / g z))) (closedBall c r) :=
    (hf.div hg hn).neg.cexp
  have he : ∀ z ∈ sphere c r, ‖exp (-(f z / g z))‖ < 1 := by
    intro z hz
    have hu := boundary_ne hb z hz
    have h1 : ‖1 - f z / g z‖ < ‖f z / g z‖ := by
      rw [← div_self hu, ← sub_div, norm_div, norm_div]
      exact div_lt_div_of_pos_right (hb z hz) (norm_pos_iff.mpr hu)
    have h2 := pow_lt_pow_left₀ h1 (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    rw [Complex.sq_norm, Complex.sq_norm, normSq_sub, normSq_one, one_mul, conj_re] at h2
    rw [norm_exp, neg_re, Real.exp_lt_one_iff]
    linarith
  have h1 := strictMax hr hd he c (mem_closedBall_self hr.le)
  simp [h0] at h1

private def diskFactor (r : ℝ) (a x : ℂ) := (r : ℂ)^2 - conj a * x

private theorem disk_norm (r : ℝ) (a x : ℂ) :
    ‖diskFactor r a x‖^2 - r^2 * ‖x - a‖^2 = (r^2 - ‖a‖^2) * (r^2 - ‖x‖^2) := by
  simp only [Complex.sq_norm, normSq_apply]
  simp only [diskFactor, sub_re, sub_im, mul_re, mul_im,
    pow_two, ofReal_re, ofReal_im, conj_re, conj_im]
  ring

private theorem disk_inside {a x : ℂ} (ha : ‖a‖ < r) (hx : ‖x‖ < r) :
    r * ‖x - a‖ < ‖diskFactor r a x‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [mul_pow]
  apply sub_pos.mp
  rw [disk_norm]
  exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ ha (norm_nonneg _) (by decide)))
    (sub_pos.mpr (pow_lt_pow_left₀ hx (norm_nonneg _) (by decide)))

private theorem disk_ne {a x : ℂ} (ha : ‖a‖ < r) (hx : ‖x‖ < r) :
    diskFactor r a x ≠ 0 :=
  norm_pos_iff.mp (lt_of_le_of_lt (mul_nonneg ((norm_nonneg _).trans ha.le) (norm_nonneg _))
    (disk_inside ha hx))

private theorem fixed_slope (hr : 0 < r) (hd : DifferentiableOn ℂ h (closedBall c r))
    (hb : ∀ z ∈ closedBall c r, ‖h z‖ < r) {a : ℂ} (ha : a ∈ ball c r)
    (he : h a = a - c) (z : ℂ) (hz : z ∈ ball c r) (hz' : h z = z - c) :
    ‖dslope h a z‖ < 1 := by
  let A := a - c
  have ha' : ‖A‖ < r := by simpa [A, mem_ball, dist_eq_norm] using ha
  let F : ℂ → ℂ := diskFactor r A
  have hF : Differentiable ℂ F :=
    differentiable_const _ |>.sub (differentiable_id.const_mul _)
  let L : ℂ → ℂ := fun y => dslope h a y * F (y-c) / F (h y)
  have hn : ∀ y ∈ closedBall c r, F (h y) ≠ 0 :=
    fun y hy => disk_ne ha' (hb y hy)
  have hL : DifferentiableOn ℂ L (closedBall c r) := by
    have hs := (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem ha)).mpr hd
    exact (hs.mul (hF.comp (differentiable_id.sub_const c)).differentiableOn).div
      (hF.comp_differentiableOn hd) hn
  have hbound : ∀ y ∈ sphere c r, ‖L y‖ < 1 := by
    intro y hy
    have hs := sphere_subset_closedBall hy
    have hy' : ‖y-c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hy
    have heq : ‖F (y-c)‖ = r * ‖y-a‖ := by
      have hh := disk_norm r A (y-c)
      rw [hy', sub_self, mul_zero, sub_eq_zero, ← mul_pow] at hh
      have hu : y - c - A = y - a := by unfold A; abel
      rw [hu] at hh
      exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr.le (norm_nonneg _))).mp hh
    have hmul := sub_smul_dslope h a y
    rw [he, smul_eq_mul] at hmul
    unfold L
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hn y hs)), norm_mul, heq,
      mul_comm ‖dslope h a y‖, mul_assoc, ← norm_mul, hmul]
    exact disk_inside ha' (hb y hs)
  have ht := strictMax hr hL hbound z (ball_subset_closedBall hz)
  have hnz := hn z (ball_subset_closedBall hz)
  unfold L at ht
  rw [hz'] at ht hnz
  rwa [mul_div_cancel_right₀ _ hnz] at ht

theorem rouche_one (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall c r)) (hg : DifferentiableOn ℂ g (closedBall c r))
    (h0 : f c = 0) (hd : deriv f c ≠ 0)
    (hu : ∀ z ∈ closedBall c r, f z = 0 → z = c)
    (hb : ∀ z ∈ sphere c r, ‖g z - f z‖ < ‖f z‖) : OneSimpleZero g c r := by
  let d := dslope f c
  have dd : DifferentiableOn ℂ d (closedBall c r) :=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds c hr)).mpr hf
  have eq (z : ℂ) : (z - c) * d z = f z := by
    simpa [smul_eq_mul, h0] using sub_smul_dslope f c z
  have hn : ∀ z ∈ closedBall c r, d z ≠ 0 := by
    intro z hz hzero
    have he := eq z
    rw [hzero, mul_zero] at he
    have hzc := hu z hz he.symm
    subst z
    exact hd ((dslope_same _ _).symm.trans hzero)
  let h : ℂ → ℂ := (fun z => z-c) - g/d
  have dh : DifferentiableOn ℂ h (closedBall c r) :=
    (differentiableOn_id.sub_const c).sub (hg.div dd hn)
  have hm : ∀ z ∈ closedBall c r, ‖h z‖ < r := by
    apply strictMax hr dh
    intro z hz
    have hdz := hn z (sphere_subset_closedBall hz)
    have he : h z * d z = f z - g z := by
      simp only [h, Pi.sub_apply, Pi.div_apply, sub_mul, eq z, div_mul_cancel₀ _ hdz]
    have h1 := hb z hz
    rw [norm_sub_rev, ← he, ← eq z, norm_mul, norm_mul,
      ← dist_eq_norm, mem_sphere.mp hz] at h1
    exact (mul_lt_mul_iff_left₀ (norm_pos_iff.mpr hdz)).mp h1
  obtain ⟨a, ha, hga⟩ := existence hr hf hg h0 hb
  have fix (z : ℂ) (hz : g z = 0) : h z = z-c := by simp [h, hz]
  have hs := fixed_slope hr dh hm ha (fix _ hga)
  refine ⟨a,ha,hga,?_,?_⟩
  · intro hn'
    have hlim := closedBall_mem_nhds_of_mem ha
    have hu' := hs a ha (fix _ hga)
    have hda := hn a (ball_subset_closedBall ha)
    have dg := hg.differentiableAt hlim
    have dd' := dd.differentiableAt hlim
    rw [dslope_same, show h = (fun z => id z - c) - g/d from rfl,
      deriv_sub (differentiableAt_id.sub_const _) (dg.div dd' hda), deriv_sub_const,
      deriv_id, deriv_div dg dd' hda, hga, hn'] at hu'
    simp at hu'
  · intro z hz hgz
    by_contra hne
    have hw := sub_smul_dslope h a z
    rw [smul_eq_mul, fix _ hga, fix _ hgz, sub_sub_sub_cancel_right] at hw
    have hw' : dslope h a z = 1 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hne) (hw.trans (mul_one _).symm)
    have hl := hs z hz (fix _ hgz)
    rw [hw', norm_one] at hl
    exact lt_irrefl _ hl

end SelbergZeros
end

/-! ## SelbergZeros/Disks.lean -/

/-! SelbergZeros, pages 5–6. Write L = log N. -/
noncomputable section
namespace SelbergZeros
open Metric Complex Set Filter
open scoped ComplexConjugate

def box : Set ℂ := Icc lo hi ×ℂ Icc (-3) 3
def center (L : ℝ) (j : ℤ) : ℂ :=
  ((9 / 16 : ℝ) : ℂ) + ((2 * Real.pi * j / (16*L) : ℝ) : ℂ) * I
def radius (L : ℝ) := 1 / (16 * L)
def allowed (L : ℝ) (j : ℤ) := |2 * Real.pi * j| ≤ 32 * L
def Z (s : ℂ) := riemannZeta (25 * s)
def model (L : ℝ) (s : ℂ) := Z s * (1 - exp ((9 - 16 * s) * L))
def Disks (L : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ j : ℤ, allowed L j → OneSimpleZero F (center L j) (radius L)

theorem model_cpow {N : ℕ} (hn : 0 < N) (s : ℂ) :
    model (Real.log N) s = riemannZeta (25*s) * (1 - (N:ℂ) ^ (9-16*s)) := by
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [model, Z, cpow_def_of_ne_zero hn', ofReal_log (Nat.cast_nonneg N),
    ofReal_natCast, mul_comm (9-16*s)]

theorem zeta_regular {s : ℂ} (hs : s ∈ box) :
    Z s ≠ 0 ∧ DifferentiableAt ℂ Z s := by
  have h := (mem_reProdIm.mp hs).1.1
  unfold lo at h
  have hu : 1 < ((25:ℂ)*s).re := by
    rw [mul_re, re_ofNat, im_ofNat]
    linarith
  have hn : (25:ℂ)*s ≠ 1 := fun he => by rw [he, one_re] at hu; exact lt_irrefl _ hu
  exact ⟨riemannZeta_ne_zero_of_one_lt_re hu,
    (differentiableAt_riemannZeta hn).comp s (differentiableAt_id.const_mul _)⟩

theorem zeta_lower : ∃ b : ℝ, 0 < b ∧ ∀ s ∈ box, b ≤ ‖Z s‖ := by
  have hc : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc
  have he : box.Nonempty := ⟨(lo : ℂ), by norm_num [box, lo, hi, mem_reProdIm]⟩
  have hd : DifferentiableOn ℂ Z box :=
    fun s hs => (zeta_regular hs).2.differentiableWithinAt
  obtain ⟨s,hs,hmin⟩ := hc.exists_isMinOn he hd.continuousOn.norm
  exact ⟨‖Z s‖, norm_pos_iff.mpr (zeta_regular hs).1, fun _ ht => hmin ht⟩

variable {L : ℝ} {j : ℤ}

theorem radius_pos (hl : 10 ≤ L) : 0 < radius L :=
  one_div_pos.mpr (by linarith)

theorem center_re (L : ℝ) (j : ℤ) : (center L j).re = 9/16 := by
  simp only [center, add_re, mul_re, I_re, I_im, ofReal_im, ofReal_re]
  ring
theorem center_im (L : ℝ) (j : ℤ) : (center L j).im = 2*Real.pi*j/(16*L) := by
  simp only [center, add_im, mul_im, I_re, I_im, ofReal_im, ofReal_re]
  ring

theorem disk_interior (hl : 10 ≤ L) (hj : allowed L j) {s : ℂ}
    (hs : s ∈ closedBall (center L j) (radius L)) :
    lo < s.re ∧ s.re < hi ∧ -3 ≤ s.im ∧ s.im ≤ 3 := by
  have hp : 0 < 16 * L := by linarith
  have hr : radius L < (1/80 : ℝ) := (div_lt_iff₀ hp).mpr (by linarith)
  have hc : |(center L j).im| ≤ 2 := by
    rw [center_im, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    unfold allowed at hj
    linarith
  rw [mem_closedBall, dist_eq_norm] at hs
  have h1 := abs_le.mp ((abs_re_le_norm _).trans hs)
  have h2 := abs_le.mp ((abs_im_le_norm _).trans hs)
  rw [sub_re, center_re] at h1
  rw [sub_im] at h2
  unfold lo hi
  obtain ⟨h3,h4⟩ := abs_le.mp hc
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith⟩

theorem disk_subset (hl : 10 ≤ L) (hj : allowed L j) :
    closedBall (center L j) (radius L) ⊆ box := by
  intro s hs
  obtain ⟨h1,h2,h3,h4⟩ := disk_interior hl hj hs
  exact mem_reProdIm.mpr ⟨⟨h1.le,h2.le⟩, h3,h4⟩

def zoom (L : ℝ) (j : ℤ) (s : ℂ) := ((16*L : ℝ) : ℂ) * (s - center L j)

theorem zoom_norm (hl : 10 ≤ L) (j : ℤ) (s : ℂ) :
    ‖zoom L j s‖ = 16*L * dist s (center L j) := by
  rw [zoom, norm_mul, norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 16*L), dist_eq_norm]

theorem centered (hl : 10 ≤ L) (j : ℤ) : model L =
    fun s => Z s * (1 - exp (-zoom L j s)) := by
  have hn : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  funext s
  have hu : -zoom L j s = (9 - 16*s)*L + j*(2 * (Real.pi : ℂ) * I) := by
    unfold zoom center
    push_cast
    field_simp
    ring
  rw [model, hu, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

theorem circle_margin {w : ℂ} (hw : ‖w‖ = 1) :
    3 - Real.exp 1 ≤ ‖1 - exp (-w)‖ := by
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (-w) 2
  norm_num [Finset.sum_range_succ, Nat.factorial, hw] at h
  have he : exp (-w) - (1 + -w) = exp (-w) - 1 + w := by ring
  have ht := norm_sub_le (exp (-w) - (1 + -w)) (exp (-w) - 1)
  rw [he] at h
  rw [he, add_sub_cancel_left, hw] at ht
  rw [norm_sub_rev]
  linarith

theorem model_only (hl : 10 ≤ L) (hj : allowed L j) {z : ℂ}
    (hz : z ∈ closedBall (center L j) (radius L)) (he : model L z = 0) : z = center L j := by
  have hp : 0 < 16 * L := by linarith
  have hw : ‖-zoom L j z‖ ≤ 1 := by
    rw [norm_neg, zoom_norm hl, mul_comm, ← le_div_iff₀ hp]
    exact hz
  rw [centered hl j] at he
  have h1 := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (zeta_regular (disk_subset hl hj hz)).1)
  have h2 := abs_le.mp ((abs_im_le_norm _).trans hw)
  have h3 : -zoom L j z = 0 :=
    exp_inj_of_neg_pi_lt_of_le_pi (by linarith [Real.two_le_pi])
      (by linarith [Real.two_le_pi]) (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])
      (by rw [exp_zero]; exact h1.symm)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp h3)).resolve_left
    (ofReal_ne_zero.mpr hp.ne'))

theorem model_deriv (hl : 10 ≤ L) (hj : allowed L j) :
    deriv (model L) (center L j) ≠ 0 := by
  let c := center L j
  have hZ := zeta_regular (disk_subset hl hj (mem_closedBall_self (radius_pos hl).le))
  have hz : HasDerivAt (zoom L j) ((16*L : ℝ) : ℂ) c := by
    simpa only [mul_one] using (((hasDerivAt_id' c).sub_const c).const_mul ((16*L : ℝ) : ℂ))
  have hv := hZ.2.hasDerivAt.mul (hz.neg.cexp.const_sub 1)
  have hc : zoom L j c = 0 := by simp [zoom, c]
  rw [centered hl j]
  have hn : ((16 * L : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  change deriv (Z * fun s => 1 - exp ((-zoom L j) s)) (center L j) ≠ 0
  rw [hv.deriv]
  change deriv Z c * (1 - exp (-zoom L j c)) + Z c * -(exp (-zoom L j c) * -((16*L : ℝ) : ℂ)) ≠ 0
  rw [hc, neg_zero, exp_zero, sub_self, mul_zero, zero_add, one_mul, neg_neg]
  exact mul_ne_zero hZ.1 hn

theorem disks_of_close {F : ℂ → ℂ} {b : ℝ} (hZ : ∀ s ∈ box, b ≤ ‖Z s‖)
    (hl : 10 ≤ L) (hd : Differentiable ℂ F)
    (he : ∀ s ∈ box, ‖F s - model L s‖ < b * (3 - Real.exp 1)) :
    Disks L F := by
  intro j hj
  have sub := disk_subset hl hj
  have hp := radius_pos hl
  have hf : DifferentiableOn ℂ (model L) (closedBall (center L j) (radius L)) := by
    have hz : DifferentiableOn ℂ Z (closedBall (center L j) (radius L)) :=
      fun z hz => (zeta_regular (sub hz)).2.differentiableWithinAt
    exact hz.mul (((((differentiableOn_id.const_mul (16:ℂ)).const_sub 9).mul_const
      (L : ℂ)).cexp).const_sub 1)
  refine rouche_one hp hf hd.differentiableOn ?_ (model_deriv hl hj)
    (fun z hz => model_only hl hj hz) ?_
  · rw [centered hl j]
    simp [zoom]
  · intro s hs
    have hs' := sub (sphere_subset_closedBall hs)
    have hw : ‖zoom L j s‖ = 1 := by
      rw [zoom_norm hl, mem_sphere.mp hs, radius, mul_one_div_cancel (by linarith : 16*L ≠ 0)]
    refine (he s hs').trans_le ?_
    rw [centered hl j, norm_mul]
    exact mul_le_mul (hZ _ hs') (circle_margin hw) (by linarith [Real.exp_one_lt_three])
      (norm_nonneg _)

end SelbergZeros
end

/-! ## SelbergZeros/Theorem11.lean -/

/-! SelbergZeros, Theorem 1.1 and the final implication for the full-class conjecture. -/
noncomputable section
namespace SelbergZeros
open Metric Complex Filter
open scoped ComplexConjugate

def logQ (N : ℕ) := weight * Real.log ((N : ℝ)^4 / Real.pi)

/-- All arithmetic and analytic conclusions, independently of the zero statement. -/
structure Member25 (N : ℕ) (F : ℂ → ℂ) : Prop where
  selberg : IsSelberg F
  entire : Differentiable ℂ F
  finite : FiniteGrowth F
  equation : (gamma25 (logQ N)).Equation F
  degree : (gamma25 (logQ N)).degree = 25
  realSymm : ∀ s, F (conj s) = conj (F s)
  factors : ∃ (a : ℕ → ℂ) (c : Nat.Primes → ℝ),
    (∀ n, conj (a n) = a n) ∧ (∀ p, |c p| ≤ 1) ∧
    (∀ p x, P (c p) x = 0 → ‖x‖ = 1) ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (F s) ∧
      HasProd (fun p : Nat.Primes => (P (c p) (atPrime p s))⁻¹) (F s))

theorem member_of_theta {N : ℕ} {a : ℕ → ℂ} {c : Nat.Primes → ℝ}
    (R : Recipe a c) (hc : ∀ p, |c p| ≤ 1) (H : ThetaInput (logQ N) a) :
    Member25 N (function (logQ N) a) := by
  have E := R.expansion hc
  have A := E.arithmetic hc splitting
  have hg := H.growth A.growth
  refine ⟨H.selberg A hg, H.entire, hg, H.equation, degree25 _, ?_,
    ⟨a,c,R.reals,hc,fun p _ h => root_on_circle (hc p) h, fun s hs => ?_⟩⟩
  · intro s
    unfold function
    simp only [map_mul, map_inv₀, ← Complex.exp_conj, ← Complex.Gamma_conj, H.conjugate,
      map_neg, Complex.conj_ofReal]
  · have hd := H.dirichlet A.growth s hs
    exact ⟨hd, hd.LSeries_eq ▸ E.euler s hs⟩

def Theorem11 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ F : ℂ → ℂ, Member25 N F ∧ Disks (Real.log N) F

/-- Uniformity means that the same constant works for all large N and every point of the box. -/
def Proposition52 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ F : ℂ → ℂ, Member25 N F ∧
    ∀ s ∈ box, ‖F s - model (Real.log N) s‖ ≤ C * (N : ℝ) ^ (-(5/2 : ℝ))

theorem large_log : ∀ᶠ N : ℕ in atTop, 10 ≤ Real.log N :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)

theorem Proposition52.theorem11 (h : Proposition52) : Theorem11 := by
  obtain ⟨C,_,hf⟩ := h
  obtain ⟨b,hb,hZ⟩ := zeta_lower
  have ht : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(5/2 : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/2)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C)
  have he := ht.eventually (gt_mem_nhds (mul_pos hb (sub_pos.mpr Real.exp_one_lt_three)))
  unfold Theorem11
  filter_upwards [hf, large_log, he] with N hf hN he
  obtain ⟨F,hF,hfit⟩ := hf
  exact ⟨F,hF,disks_of_close hZ hN hF.entire (fun s hs => (hfit s hs).trans_lt he)⟩

theorem conj_center (L : ℝ) (j : ℤ) : conj (center L j) = center L (-j) := by
  apply Complex.ext
  · rw [conj_re, center_re, center_re]
  · rw [conj_im, center_im, center_im, Int.cast_neg]
    ring

theorem conj_disk {L : ℝ} {j : ℤ} {s : ℂ} (h : s ∈ ball (center L j) (radius L)) :
    conj s ∈ ball (center L (-j)) (radius L) := by
  rw [← conj_center, mem_ball, dist_eq_norm, ← map_sub, norm_conj]
  exact (show ‖s - center L j‖ < radius L from by rwa [mem_ball, dist_eq_norm] at h)

theorem central_real {N : ℕ} {F : ℂ → ℂ} (hF : Member25 N F)
    (hN : 10 ≤ Real.log N) (hd : Disks (Real.log N) F) :
    ∃ x ∈ Set.Ioo lo hi, F x = 0 ∧ deriv F x ≠ 0 := by
  have hj : allowed (Real.log N) 0 := by simp [allowed]; linarith
  obtain ⟨a,ha,hz,hs,hu⟩ := hd 0 hj
  have hca := conj_disk ha
  rw [neg_zero] at hca
  have hre := hu (conj a) hca (by rw [hF.realSymm, hz, map_zero])
  obtain ⟨hl, hh, _⟩ := disk_interior hN hj (ball_subset_closedBall ha)
  exact ⟨a.re, ⟨hl,hh⟩, by rw [conj_eq_iff_re.mp hre]; exact hz,
    by rw [conj_eq_iff_re.mp hre]; exact hs⟩

theorem conjugate_pair {N : ℕ} {F : ℂ → ℂ} (hF : Member25 N F)
    (hN : 10 ≤ Real.log N) (hd : Disks (Real.log N) F) :
    ∃ z ∈ ball (center (Real.log N) 1) (radius (Real.log N)),
      conj z ∈ ball (center (Real.log N) (-1)) (radius (Real.log N)) ∧
      0 < z.im ∧ lo < z.re ∧ z.re < hi ∧ F z = 0 ∧ F (conj z) = 0 := by
  have hj : allowed (Real.log N) 1 := by
    unfold allowed
    rw [Int.cast_one, mul_one, abs_of_pos Real.two_pi_pos]
    linarith [Real.pi_le_four]
  obtain ⟨z,hz,h0,_⟩ := hd 1 hj
  obtain ⟨hl,hh,_⟩ := disk_interior hN hj (ball_subset_closedBall hz)
  refine ⟨z,hz,conj_disk hz,?_,hl,hh,h0,by rw [hF.realSymm,h0,map_zero]⟩
  have h1 : radius (Real.log N) < (center (Real.log N) 1).im := by
    rw [center_im, Int.cast_one, mul_one]
    exact div_lt_div_of_pos_right (by linarith [Real.two_le_pi]) (by linarith)
  rw [mem_ball, dist_eq_norm] at hz
  have h2 := abs_lt.mp ((abs_im_le_norm _).trans_lt hz)
  rw [sub_im] at h2
  linarith

theorem Theorem11.realCounterexample (h : Theorem11) : RealCounterexample := by
  obtain ⟨N,hn,F,hF,hd⟩ := (large_log.and h).exists
  obtain ⟨x,hx,hz,_⟩ := central_real hF hn hd
  exact ⟨F,hF.selberg,hF.entire,x,hx,hz⟩

theorem Theorem11.refutes (h : Theorem11) : ¬ SelbergGRH :=
  h.realCounterexample.refutes

end SelbergZeros
end

/-! ## SelbergZeros/Construction.lean -/

/-! SelbergZeros §§2–4. A single block and the same coefficients throughout. -/
noncomputable section
namespace SelbergZeros
open Filter Finset

def FirstBlock (N : ℕ) (S : Finset ℕ) : Prop :=
  Block N S ∧ ∀ p ∈ S, ∀ q : ℕ, InWindow ((N : ℝ)^16) q → q < p → q ∈ S

theorem ShortIntervalPrimes.firstBlocks (h : ShortIntervalPrimes) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, FirstBlock N S := by
  classical
  filter_upwards [h.blocks] with N hn
  have he : ∃ k : ℕ, ∃ S : Finset ℕ, Block N S ∧ ∑ p ∈ S, p = k := by
    obtain ⟨S,hS⟩ := hn
    exact ⟨_,S,hS,rfl⟩
  obtain ⟨S,hS,hk⟩ := Nat.find_spec he
  refine ⟨S,hS,fun p hp q hq hlt => ?_⟩
  by_contra hno
  have hnot : q ∉ S.erase p := fun h => hno (mem_erase.mp h).2
  have hT : Block N (insert q (S.erase p)) := by
    constructor
    · rw [card_insert_of_notMem hnot, card_erase_of_mem hp, Nat.sub_add_cancel
        (card_pos.mpr ⟨p,hp⟩), hS.1]
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hq
      · exact hS.2 _ (mem_erase.mp ha).2
  have hl := Nat.find_min' he (m := ∑ x ∈ insert q (S.erase p), x) ⟨_,hT,rfl⟩
  rw [sum_insert hnot, ← hk, ← add_sum_erase S (fun x => x) hp] at hl
  exact hlt.not_ge (Nat.le_of_add_le_add_right hl)

def Y (N : ℕ) := N^25
def R (N : ℕ) := (N:ℝ)⁻¹
def rNode (N n : ℕ) := (n : ℝ)^(1/25 : ℝ) / (N : ℝ)^2

variable {X U E H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup H] [Module ℝ H]

/-- In the intended instance H is the space of radial tempered distributions.
D takes values in the tail-prime subspace, and C.push includes those back into E.
The measure norm in E has been divided by N^30. -/
structure Realization (N : ℕ) (S : Finset ℕ) (C : Correction X U E)
    (H : Type) [AddCommGroup H] [Module ℝ H] where
  read : X → ℕ → ℂ
  coord : Nat.Primes → U → ℝ
  J : E →ₗ[ℝ] H
  fourier : H →ₗ[ℝ] H
  invol : ∀ h, fourier (fourier h) = h
  kernel : ∀ μ, J (C.K μ) = fourier (J (μ - C.push μ))
  atom : ∀ p μ, |coord p (-C.D μ)| ≤ (63/128 : ℝ) * ‖μ‖
  recipe : ∀ u, ‖u‖ ≤ (1/10 : ℝ) →
    Recipe (read (C.coeff u)) (fun p =>
      if (p : ℕ) ∈ S then -1 else if Y N < (p : ℕ) then coord p u else 0)
  gaussian : ∀ x, fourier (J (C.V x)) = J (C.V x) →
    ∀ t : ℝ, 0 < t → theta (logQ N) (read x) (1/t) =
      (↑(t ^ weight) : ℂ) * theta (logQ N) (read x) t

namespace Realization
variable {N : ℕ} {S : Finset ℕ} {C : Correction X U E}
    (A : Realization N S C H) [CompleteSpace E]

def param (u : U) (p : Nat.Primes) : ℝ :=
  if (p : ℕ) ∈ S then -1 else if Y N < (p : ℕ) then A.coord p u else 0

def FN (u : U) := function (logQ N) (A.read (C.coeff u))

theorem param_bound (u : U) (hu : ‖u‖ ≤ (1/10 : ℝ)) (he : C.T (C.seed u) = u)
    (p : Nat.Primes) : |A.param u p| ≤ 1 := by
  unfold param
  split
  · norm_num
  · split
    · exact (C.atom_bound _ (A.atom p) u hu he).le
    · norm_num

theorem invariant (u : U) (he : C.T (C.seed u) = u) :
    A.fourier (A.J (C.V (C.coeff u))) = A.J (C.V (C.coeff u)) := by
  rw [C.symmetry_form u he, map_add A.J, A.kernel, map_add A.fourier, A.invol, add_comm]

theorem member (u : U) (hu : ‖u‖ ≤ (1/10 : ℝ)) (he : C.T (C.seed u) = u) :
    Member25 N (A.FN u) := by
  have h : Recipe (A.read (C.coeff u)) (A.param u) := A.recipe u hu
  have hc := A.param_bound u hu he
  have hθ := makeThetaInput h.zero h.reals (h.arithmetic hc).growth
    (A.gaussian _ (A.invariant u he))
  exact member_of_theta h hc hθ

end Realization
end SelbergZeros
end

/-! ## SelbergZeros/Sparse.lean -/

/-! Page 6. The complete list of nonzero coefficients up to the strict cutoff Y. -/
noncomputable section
namespace SelbergZeros
open PowerSeries Finset

variable {a : ℕ → ℂ} {c : Nat.Primes → ℝ} {S : Finset ℕ} {N : ℕ}

theorem Recipe.at_prime (h : Recipe a c) (p : Nat.Primes) : a p = c p := by
  have hc := congrArg (coeff (1 : ℕ)) (h.inverse p)
  simp only [denominator, mul_sub, mul_add, mul_one, ← mul_assoc, map_sub, map_add,
    coeff_mul_X_pow', coeff_one, coeff_succ_mul_X, coeff_mul_C, coeff_mk, pow_zero,
    h.one, one_mul, pow_one] at hc
  norm_num at hc
  exact sub_eq_zero.mp hc

theorem Recipe.at_zero_parameter (h : Recipe a c) (p : Nat.Primes) (hz : c p = 0)
    (k : ℕ) : a ((p : ℕ)^k) = if 25 ∣ k then 1 else 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h0 : k = 0
    · simp [h0, h.one]
    have hc := h.inverse p
    simp only [denominator, hz, Complex.ofReal_zero, map_zero, zero_mul,
      sub_zero, add_zero, mul_sub, mul_one] at hc
    have he := congrArg (coeff k) hc
    rw [map_sub, coeff_mk, coeff_mul_X_pow', coeff_one, if_neg h0, sub_eq_zero] at he
    rw [he]
    split_ifs with h1 h2 h3
    · rw [coeff_mk, ih _ (by omega), if_pos (by omega)]
    · rw [coeff_mk, ih _ (by omega), if_neg (by omega)]
    · omega
    · rfl

/-- Exact local parameters up to the cutoff. The behavior above Y is immaterial. -/
def LowPrimes (N : ℕ) (S : Finset ℕ) (c : Nat.Primes → ℝ) : Prop :=
  ∀ p : Nat.Primes, (p : ℕ) < Y N → c p = if (p : ℕ) ∈ S then -1 else 0

private theorem unit_or_zero (h : Recipe a c) (hl : LowPrimes N S c) {n : ℕ}
    (hn : 0 < n) (hy : n < Y N) (hnp : ∀ p ∈ S, ¬p ∣ n) (hne : a n ≠ 0) :
    (∃ k : ℕ, n = k^25) ∧ a n = 1 := by
  have hf := Nat.multiplicative_factorization a h.mult h.one hn.ne'
  have hv (p : ℕ) (hp : p ∈ n.primeFactors) :
      25 ∣ n.factorization p ∧ a (p ^ n.factorization p) = 1 := by
    let r : Nat.Primes := ⟨p, Nat.prime_of_mem_primeFactors hp⟩
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hc : c r = 0 :=
      (hl r ((Nat.le_of_dvd hn hd).trans_lt hy)).trans
        (if_neg (fun hm => hnp p hm hd))
    have he : a (p ^ n.factorization p) = if 25 ∣ n.factorization p then 1 else 0 :=
      h.at_zero_parameter r hc _
    split at he
    · exact ⟨by assumption, he⟩
    · exact (hne (hf.trans (prod_eq_zero hp he))).elim
  refine ⟨⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 25), ?_⟩,
    hf.trans (prod_eq_one (fun p hp => (hv p hp).2))⟩
  rw [← prod_pow]
  refine (Nat.factorization_prod_pow_eq_self hn.ne').symm.trans ?_
  apply prod_congr rfl
  intro p hp
  rw [← pow_mul, Nat.mul_comm, Nat.mul_div_cancel' (hv p hp).1]

theorem Recipe.support_below (h : Recipe a c) (hl : LowPrimes N S c)
    (b : Block N S) (hN : 2 ≤ N) {n : ℕ} (hy : n < Y N) (hne : a n ≠ 0) :
    (∃ k : ℕ, 0 < k ∧ k < N ∧ n = k^25 ∧ a n = 1) ∨
    (∃ p ∈ S, ∃ k : ℕ, 0 < k ∧ k < N ∧ n = p*k^25 ∧ a n = -1) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun e => hne (e ▸ h.zero))
  have small {k : ℕ} (hk : k^25 < Y N) : k < N :=
    lt_of_not_ge (fun ge => hk.not_ge (Nat.pow_le_pow_left ge 25))
  by_cases hnp : ∀ p ∈ S, ¬p ∣ n
  · obtain ⟨⟨k, rfl⟩,he⟩ := unit_or_zero h hl hn hy hnp hne
    exact .inl ⟨k,Nat.pos_of_ne_zero (by intro hk; simp [hk] at hn),small hy,rfl,he⟩
  push Not at hnp
  obtain ⟨p,hp,m,rfl⟩ := hnp
  have hm := Nat.pos_of_ne_zero (show m ≠ 0 by intro h0; simp [h0] at hn)
  have hy' := (Nat.le_of_dvd hn (dvd_mul_left m p)).trans_lt hy
  have no (q : ℕ) (hq : q ∈ S) (hd : q ∣ m) : False :=
    (b.separation hN hp hq).2.not_ge ((Nat.mul_le_mul_left p (Nat.le_of_dvd hm hd)).trans hy.le)
  let r : Nat.Primes := ⟨p,(b.2 p hp).1⟩
  have hc : a p = -1 := by
    change a (r : ℕ) = -1
    rw [h.at_prime r, hl r (b.separation hN hp hp).1, if_pos hp]
    simp
  have he := h.mult p m ((b.2 p hp).1.coprime_iff_not_dvd.mpr (no p hp))
  have hne' : a m ≠ 0 := by intro hz; simp [he,hz] at hne
  obtain ⟨⟨k,rfl⟩,he'⟩ := unit_or_zero h hl hm hy' no hne'
  exact .inr ⟨p,hp,k,Nat.pos_of_ne_zero (by intro hk; simp [hk] at hm),
    small hy',rfl,by rw [he,hc,he',mul_one]⟩

private theorem no_block_dvd (b : Block N S) {p k : ℕ} (hp : p ∈ S)
    (hk : k < N) (hk0 : 0 < k) : ¬p ∣ k^25 := by
  intro hd
  have hm := Nat.le_of_dvd hk0 ((b.2 p hp).1.dvd_of_dvd_pow hd)
  have he : N^16 < p := by exact_mod_cast (b.2 p hp).2.1
  exact (hk.trans_le (Nat.le_self_pow (by decide : 16 ≠ 0) N)).not_ge (he.le.trans hm)

theorem Recipe.at_power25 (h : Recipe a c) (hl : LowPrimes N S c)
    (b : Block N S) {k : ℕ} (hk0 : 0 < k) (hk : k < N) : a (k^25) = 1 := by
  have hy : k^25 < Y N := Nat.pow_lt_pow_left hk (by decide)
  have hp0 : 0 < k^25 := by positivity
  rw [Nat.multiplicative_factorization a h.mult h.one hp0.ne']
  apply prod_eq_one
  intro p hp
  let r : Nat.Primes := ⟨p, Nat.prime_of_mem_primeFactors hp⟩
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hc : c r = 0 := (hl r ((Nat.le_of_dvd hp0 hd).trans_lt hy)).trans
    (if_neg (fun hm => no_block_dvd b hm hk hk0 hd))
  refine (h.at_zero_parameter r hc _).trans (if_pos ?_)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact ⟨_, rfl⟩

theorem Recipe.at_block_power (h : Recipe a c) (hl : LowPrimes N S c)
    (b : Block N S) (hN : 2 ≤ N) {p k : ℕ} (hp : p ∈ S)
    (hk0 : 0 < k) (hk : k < N) : a (p*k^25) = -1 := by
  let r : Nat.Primes := ⟨p,(b.2 p hp).1⟩
  have hc : a p = -1 := by
    change a (r : ℕ) = -1
    rw [h.at_prime r, hl r (b.separation hN hp hp).1, if_pos hp]
    simp
  rw [h.mult _ _ ((b.2 p hp).1.coprime_iff_not_dvd.mpr (no_block_dvd b hp hk hk0)),
    hc, h.at_power25 hl b hk0 hk, mul_one]

def kRange (N p : ℕ) : Finset ℕ := (Ico 1 N).filter (fun k => p*k^25 < Y N)

def sparseSum (N : ℕ) (S : Finset ℕ) (f : ℕ → ℂ) :=
  (∑ k ∈ kRange N 1, f (k^25)) - ∑ p ∈ S, ∑ k ∈ kRange N p, f (p*k^25)

private theorem eq_aux (b : Block N S) {p q k l : ℕ}
    (hp : p ∈ S) (hq : q ∈ insert 1 S) (hl : l ∈ kRange N q)
    (he : p*k^25 = q*l^25) : p = q := by
  have hd : p ∣ q*l^25 := he ▸ dvd_mul_right p (k^25)
  obtain ⟨hl0,hln⟩ := mem_Ico.mp (mem_filter.mp hl).1
  have hq' := ((b.2 p hp).1.dvd_mul.mp hd).resolve_right (no_block_dvd b hp hln hl0)
  rcases mem_insert.mp hq with rfl | hq
  · exact ((b.2 p hp).1.not_dvd_one hq').elim
  · exact (Nat.prime_dvd_prime_iff_eq (b.2 p hp).1 (b.2 q hq).1).mp hq'

theorem Recipe.sum_below (h : Recipe a c) (hl : LowPrimes N S c)
    (b : Block N S) (hN : 2 ≤ N) (f : ℕ → ℂ) :
    ∑ n ∈ Ico 1 (Y N), a n * f n = sparseSum N S f := by
  have h1 : 1 ∉ S := fun hh => (b.2 1 hh).1.ne_one rfl
  have hp0 (p : ℕ) (hp : p ∈ insert 1 S) : 0 < p := by
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.one_pos
    · exact (b.2 p hp).1.pos
  have ha (p : ℕ) (hp : p ∈ insert 1 S) (k : ℕ) (hk : k ∈ kRange N p) :
      a (p*k^25) = if p = 1 then 1 else -1 := by
    obtain ⟨hk0,hk'⟩ := mem_Ico.mp (mem_filter.mp hk).1
    rcases mem_insert.mp hp with rfl | hp
    · rw [one_mul, h.at_power25 hl b hk0 hk', if_pos rfl]
    · rw [if_neg (b.2 p hp).1.ne_one, h.at_block_power hl b hN hp hk0 hk']
  let T := (Ico 1 (Y N)).filter (fun n => a n ≠ 0)
  have hx : ∑ n ∈ T, a n * f n = ∑ n ∈ Ico 1 (Y N), a n * f n := by
    apply sum_subset (filter_subset _ _)
    intro n hn ht
    have hz : a n = 0 := by_contra (fun he => ht (mem_filter.mpr ⟨hn,he⟩))
    rw [hz, zero_mul]
  rw [← hx]
  have hr : sparseSum N S f =
      ∑ p ∈ insert 1 S, ∑ k ∈ kRange N p, (if p = 1 then (1:ℂ) else -1) * f (p*k^25) := by
    rw [sum_insert h1, sparseSum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · simp
    · apply sum_congr rfl
      intro p hp
      simp [(b.2 p hp).1.ne_one]
  rw [hr, sum_sigma']
  symm
  apply sum_bij (fun i _ => i.1 * i.2^25)
  · rintro ⟨p,k⟩ hi
    obtain ⟨hp,hk⟩ := mem_sigma.mp hi
    obtain ⟨hg,hy⟩ := mem_filter.mp hk
    have hpos : 0 < p := hp0 p hp
    have hk0 : 0 < k := (mem_Ico.mp hg).1
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨show 0 < p*k^25 by positivity, hy⟩, ?_⟩
    change a (p*k^25) ≠ 0
    rw [ha p hp k hk]
    split <;> norm_num
  · rintro ⟨p,k⟩ hi ⟨q,l⟩ hj he
    obtain ⟨hp,hk⟩ := mem_sigma.mp hi
    obtain ⟨hq,hll⟩ := mem_sigma.mp hj
    change p*k^25 = q*l^25 at he
    have hp' : p ∈ insert 1 S := hp
    have hq' : q ∈ insert 1 S := hq
    have eq : p = q := by
      rcases mem_insert.mp hp' with hpi | hpi
      · rcases mem_insert.mp hq' with hqi | hqi
        · exact hpi.trans hqi.symm
        · exact (eq_aux b hqi hp' hk he.symm).symm
      · exact eq_aux b hpi hq' hll he
    subst q
    have hkl := (Nat.pow_left_inj (by decide : 25 ≠ 0)).mp (Nat.mul_left_cancel (hp0 p hp') he)
    subst l
    rfl
  · intro n hn
    obtain ⟨hn',hnz⟩ := mem_filter.mp hn
    have hy := (mem_Ico.mp hn').2
    rcases h.support_below hl b hN hy hnz with ⟨k,hk,hkn,hke,_⟩ | ⟨p,hp,k,hk,hkn,hke,_⟩
    · refine ⟨⟨1,k⟩,mem_sigma.mpr ⟨mem_insert_self _ _,mem_filter.mpr
        ⟨mem_Ico.mpr ⟨hk,hkn⟩,?_⟩⟩,?_⟩
      · simpa [hke] using hy
      · exact (one_mul _).trans hke.symm
    · exact ⟨⟨p,k⟩,mem_sigma.mpr ⟨mem_insert_of_mem hp,mem_filter.mpr
        ⟨mem_Ico.mpr ⟨hk,hkn⟩,hke ▸ hy⟩⟩,hke.symm⟩
  · rintro ⟨p,k⟩ hi
    obtain ⟨hp,hk⟩ := mem_sigma.mp hi
    exact congrArg (· * f (p*k^25)) (ha p hp k hk).symm

end SelbergZeros
end

/-! ## SelbergZeros/Replacement.lean -/

/-! The last approximation on page 6, uniformly on the full rectangle. -/
noncomputable section
namespace SelbergZeros
open Filter Complex Set Finset

def withBlock (S : Finset ℕ) (s : ℂ) :=
  Z s * (1 - ∑ p ∈ S, (p : ℂ)^(-s))

theorem zeta_upper : ∃ B : ℝ, 0 < B ∧ ∀ s ∈ box, ‖Z s‖ ≤ B := by
  have hc : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc
  have he : box.Nonempty := ⟨(lo : ℂ), by norm_num [box, lo, hi, mem_reProdIm]⟩
  have hd : DifferentiableOn ℂ Z box :=
    fun s hs => (zeta_regular hs).2.differentiableWithinAt
  obtain ⟨s,hs,hmax⟩ := hc.exists_isMaxOn he hd.continuousOn.norm
  exact ⟨‖Z s‖, norm_pos_iff.mpr (zeta_regular hs).1, fun _ ht => hmax ht⟩

private theorem log_shift {N p : ℕ} (hn : 1 ≤ N) (hp : InWindow ((N:ℝ)^16) p) :
    0 ≤ Real.log (p : ℝ) - 16 * Real.log (N : ℝ) ∧
    Real.log (p : ℝ) - 16 * Real.log (N : ℝ) ≤ (N:ℝ)^(-(16/5:ℝ)) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  obtain ⟨_,hl,hh⟩ := hp
  have hx : 0 < (N:ℝ)^16 := by positivity
  have hy : 0 < (p:ℝ) := hx.trans hl
  have he : 16 * Real.log (N:ℝ) = Real.log ((N:ℝ)^16) := by rw [Real.log_pow]; norm_num
  rw [he]
  refine ⟨sub_nonneg.mpr (Real.log_le_log hx hl.le),?_⟩
  rw [← Real.log_div hy.ne' hx.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans ?_
  have eq : ((N:ℝ)^16)^((4:ℝ)/5) = (N:ℝ)^(-(16/5:ℝ)) * (N:ℝ)^16 := by
    rw [← Real.rpow_natCast_mul hn'.le, ← Real.rpow_add_natCast hn'.ne']
    norm_num
  rw [sub_le_iff_le_add, div_le_iff₀ hx, add_mul, one_mul, ← eq, add_comm]
  exact hh

private theorem prime_error {N p : ℕ} (hn : 1 ≤ N) (hp : InWindow ((N:ℝ)^16) p)
    {s : ℂ} (hs : s ∈ box) :
    ‖(p : ℂ)^(-s) - exp ((-16*s) * (Real.log N : ℂ))‖ ≤
       4 * Real.exp 4 * (N:ℝ)^(-16*s.re - 16/5) := by
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hn' : 0 < (N : ℝ) := by linarith
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
  have hS : ‖s‖ ≤ 4 := by
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := mem_reProdIm.mp hs
    unfold lo at h1
    unfold hi at h2
    have h5 : |s.im| ≤ 3 := abs_le.mpr ⟨h3,h4⟩
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos (by linarith : 0 < s.re)]
    linarith
  let d := Real.log p - 16 * Real.log (N : ℝ)
  let a := (-16*s) * (Real.log N : ℂ)
  let u := -s * (d : ℂ)
  have he : (p : ℂ)^(-s) = exp (a + u) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hp.1.ne_zero)]
    congr 1
    unfold a u d
    rw [ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_log hp'.le, ofReal_natCast]
    ring
  have ha : ‖exp a‖ = (N:ℝ)^(-16*s.re) := by
    rw [norm_exp, Real.rpow_def_of_pos hn']
    congr 1
    unfold a
    simp only [mul_re, ofReal_re, ofReal_im, neg_re, neg_im, re_ofNat, im_ofNat]
    ring
  obtain ⟨hd,hd'⟩ := log_shift hn hp
  have hu : ‖u‖ ≤ 4 * (N:ℝ)^(-(16/5:ℝ)) := by
    rw [show u = -s * (d:ℂ) from rfl, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hd]
    exact mul_le_mul hS hd' hd (by norm_num)
  have hu' : ‖u‖ ≤ 4 := by
    have hx := Real.rpow_le_rpow_of_exponent_le hN (by norm_num : -(16/5:ℝ) ≤ 0)
    rw [Real.rpow_zero] at hx
    linarith
  have hx : ‖exp u - 1‖ ≤ ‖u‖ * Real.exp ‖u‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp u 1
  change ‖(p : ℂ)^(-s) - exp a‖ ≤ _
  rw [he, exp_add, ← mul_sub_one, norm_mul, ha]
  refine (mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul hu (Real.exp_le_exp.mpr hu')
    (Real.exp_pos _).le (by positivity))) (by positivity :
      0 ≤ (N:ℝ)^(-16*s.re))).trans ?_
  rw [sub_eq_add_neg, Real.rpow_add hn']
  exact le_of_eq (by ring)

theorem replacement {N : ℕ} {S : Finset ℕ} (b : Block N S) (hn : 1 ≤ N)
    {B : ℝ} (hb : ∀ s ∈ box, ‖Z s‖ ≤ B) {s : ℂ} (hs : s ∈ box) :
    ‖withBlock S s - model (Real.log N) s‖ ≤
      (B * (4 * Real.exp 4)) * (N:ℝ)^(9 - 16*s.re - 16/5) := by
  let a := exp ((-16*s) * (Real.log N : ℂ))
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have he : exp ((9-16*s) * (Real.log N : ℂ)) = ∑ _p ∈ S, a := by
    rw [sum_const, nsmul_eq_mul, b.1, Nat.cast_pow]
    have hn9 : (N:ℂ)^9 = exp (9 * (Real.log N : ℂ)) := by
      rw [← ofReal_natCast, ← ofReal_pow, ← ofReal_ofNat (n := 9), ← ofReal_mul,
        ← ofReal_exp, mul_comm (9:ℝ), Real.exp_mul, Real.exp_log hn', Real.rpow_ofNat]
    rw [hn9]
    unfold a
    rw [← exp_add]
    congr 1
    ring
  rw [withBlock, model, he, ← mul_sub, sub_sub_sub_cancel_left, norm_mul,
      norm_sub_rev, ← Finset.sum_sub_distrib]
  refine (mul_le_mul (hb _ hs) ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun p hp => prime_error hn (b.2 p hp) hs)))
    (norm_nonneg _) ((norm_nonneg _).trans (hb _ hs))).trans ?_
  rw [sum_const, nsmul_eq_mul, b.1, Nat.cast_pow,
    show 9 - 16*s.re - 16/5 = 9 + (-16*s.re - 16/5) by ring, Real.rpow_add hn',
    Real.rpow_ofNat]
  exact le_of_eq (by ring)

end SelbergZeros
end

/-! ## SelbergZeros/Truncation.lean -/

/-! Page 6. Sum the reflected error and extend the finite Dirichlet sums.
A common summable majorant k^(-7/4) suffices for both applications. -/
noncomputable section
namespace SelbergZeros
open Finset Complex

def majorant (k : ℕ) := (k:ℝ)^(-(7/4:ℝ))
def W := ∑' k : ℕ, majorant k
theorem W_sum : HasSum majorant W :=
  (Real.summable_nat_rpow.mpr (by norm_num : -(7/4:ℝ) < -1)).hasSum
theorem W_nonneg : 0 ≤ W := tsum_nonneg fun k => by unfold majorant; positivity

variable {N p : ℕ} {S : Finset ℕ} {t L : ℝ} {s : ℂ}

private theorem one_sum {f : ℕ → ℂ} {g : ℕ → ℂ} {z : ℂ}
    (ht : 7/100 ≤ t) (hL : 0 ≤ L)
    (hg : HasSum g z) (hg0 : g 0 = 0)
    (h : ∀ k : ℕ, 0 < k →
      ‖(if k ∈ kRange N p then f (p*k^25) else 0) - g k‖ ≤ L * (↑(p*k^25) : ℝ)^(-t)) :
    ‖(∑ k ∈ kRange N p, f (p*k^25)) - z‖ ≤ L * (p:ℝ)^(-t) * W := by
  let v (k : ℕ) := if k ∈ kRange N p then f (p*k^25) else 0
  have hv : HasSum v (∑ k ∈ kRange N p, f (p*k^25)) := by
    have e : ∑ k ∈ kRange N p, v k = ∑ k ∈ kRange N p, f (p*k^25) :=
      sum_congr rfl fun k hk => if_pos hk
    rw [← e]
    exact hasSum_sum_of_ne_finset_zero fun k hk => if_neg hk
  apply (hv.sub hg).norm_le_of_bounded (W_sum.mul_left _)
  intro k
  rcases k.eq_zero_or_pos with rfl | hk
  · have h0 : 0 ∉ kRange N p := by simp [kRange]
    simp only [v, if_neg h0, hg0, sub_zero, norm_zero]
    unfold majorant
    positivity
  refine (h k hk).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by positivity), ← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ?_ ?_) (by positivity)
  · exact_mod_cast hk
  · push_cast
    linarith

theorem sparse_bound (b : Block N S) (hN : 1 ≤ N) (ht : 7/100 ≤ t) (hL : 0 ≤ L)
    (f : ℕ → ℂ) (g : ℕ → ℕ → ℂ) (z : ℕ → ℂ)
    (hg : ∀ p : ℕ, 0 < p → HasSum (g p) (z p)) (hg0 : ∀ p, g p 0 = 0)
    (h : ∀ p k : ℕ, 0 < p → 0 < k →
      ‖(if k ∈ kRange N p then f (p*k^25) else 0) - g p k‖ ≤ L * (↑(p*k^25) : ℝ)^(-t)) :
    ‖sparseSum N S f - (z 1 - ∑ p ∈ S, z p)‖ ≤
      2 * W * L * (N : ℝ) ^ (max 0 (9 - 16*t)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hw := W_nonneg
  have hp (p : ℕ) (hp : 0 < p) :=
    one_sum (N := N) (p := p) (f := f) ht hL (hg p hp) (hg0 p) (fun k hk => h p k hp hk)
  have he := hp 1 Nat.one_pos
  simp only [one_mul, Nat.cast_one, Real.one_rpow, mul_one] at he
  have he' : ‖∑ p ∈ S, ((∑ k ∈ kRange N p, f (p*k^25)) - z p)‖ ≤
      W * L * (N:ℝ) ^ (9 - 16*t) := by
    calc
      _ ≤ ∑ _p ∈ S, L * ((N:ℝ)^16)^(-t) * W := by
        apply norm_sum_le_of_le
        intro p hps
        refine (hp p (b.2 p hps).1.pos).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ?_ hL) hw)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (b.range hN hps).1.le (by linarith)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, b.1, Nat.cast_pow, ← block_power N hN t]
        ring
  rw [sum_sub_distrib] at he'
  unfold sparseSum
  rw [sub_sub_sub_comm]
  apply (norm_sub_le _ _).trans
  apply (add_le_add he he').trans
  have h0 := Real.one_le_rpow hN' (le_max_left (0:ℝ) (9-16*t))
  have h1 := Real.rpow_le_rpow_of_exponent_le hN' (le_max_right (0:ℝ) (9-16*t))
  nlinarith [mul_le_mul_of_nonneg_left h0 (mul_nonneg hw hL),
    mul_le_mul_of_nonneg_left h1 (mul_nonneg hw hL)]

def dirichletCut (N : ℕ) (a : ℕ → ℂ) (s : ℂ) :=
  ∑ n ∈ Finset.Ico 1 (Y N), a n * (n : ℂ)^(-s)

private theorem full_zeta (hs : s ∈ box) (p : ℕ) (_hp : 0 < p) :
    HasSum (fun k : ℕ => if k = 0 then (0 : ℂ) else (↑(p*k^25) : ℂ)^(-s))
      ((p:ℂ)^(-s) * Z s) := by
  have hl := (mem_reProdIm.mp hs).1.1
  unfold lo at hl
  have ht : 1 < ((25:ℂ)*s).re := by
    rw [mul_re, re_ofNat, im_ofNat]
    linarith
  have hz : HasSum (LSeries.term 1 (25*s)) (Z s) := LSeriesHasSum_one ht
  apply (hz.mul_left _).congr_fun
  intro k
  by_cases hk : k = 0
  · simp [hk]
  rw [if_neg hk, LSeries.term_of_ne_zero hk, Pi.one_apply, one_div, ← cpow_neg, ← mul_neg,
    Nat.cast_mul]
  have he := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg (k^25)) (-s)
  simp only [Complex.ofReal_natCast] at he
  rw [he, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
  norm_num

variable {a : ℕ → ℂ} {c : Nat.Primes → ℝ}

theorem Recipe.truncation (r : Recipe a c) (hl : LowPrimes N S c)
    (b : Block N S) (hN : 2 ≤ N) (hs : s ∈ box) :
    ‖dirichletCut N a s - withBlock S s‖ ≤ 2 * W * (N : ℝ)^(-(4:ℝ)) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' : 0 < (N:ℝ) := by linarith
  have hx := (mem_reProdIm.mp hs).1
  unfold lo hi at hx
  let t := s.re - 12/25
  have ht : 7/100 ≤ t := by unfold t; linarith [hx.1]
  let g (p k : ℕ) := if k = 0 then (0 : ℂ) else (↑(p*k^25) : ℂ)^(-s)
  let z (p : ℕ) := (p:ℂ)^(-s) * Z s
  have hz : withBlock S s = z 1 - ∑ p ∈ S, z p := by
    unfold withBlock z
    rw [← sum_mul, Nat.cast_one, Complex.one_cpow]
    ring
  unfold dirichletCut
  rw [r.sum_below hl b hN, hz]
  have hw := W_nonneg
  apply (sparse_bound b (by omega) ht (show 0 ≤ (N:ℝ)^(-(12:ℝ)) by positivity)
    (fun n => (n:ℂ)^(-s)) g z (full_zeta hs) (by intro p; simp [g]) ?_).trans
  · rw [mul_assoc, ← Real.rpow_add hn']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hn
    rw [add_comm, ← le_sub_iff_add_le]
    unfold t
    apply max_le <;> linarith [hx.1]
  intro p k hp hk
  unfold g
  rw [if_neg hk.ne']
  by_cases hkg : k ∈ kRange N p
  · rw [if_pos hkg, sub_self, norm_zero]
    positivity
  have hy : N^25 ≤ p*k^25 := by
    by_contra! h
    have hkn : k < N := by
      by_contra! h'
      have hkp : k^25 ≤ p*k^25 := Nat.le_mul_of_pos_left _ hp
      exact h.not_ge ((Nat.pow_le_pow_left h' _).trans hkp)
    exact hkg (mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,hkn⟩,h⟩)
  have hnp : (0 : ℝ) < ↑(p*k^25) := by positivity
  rw [if_neg hkg, zero_sub, norm_neg, Complex.norm_natCast_cpow_of_pos (by positivity),
    neg_re, show -s.re = -(12/25) + -t by unfold t; ring, Real.rpow_add hnp]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hy' : (N:ℝ)^25 ≤ ↑(p*k^25) := by exact_mod_cast hy
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hy' (by norm_num : -(12/25:ℝ) ≤ 0)).trans ?_
  rw [← Real.rpow_natCast_mul hn'.le]
  norm_num

/-- Summation step in the reflected-integral estimate, before discarding exponents. -/
theorem Recipe.reflected_sum (r : Recipe a c) (hl : LowPrimes N S c)
    (b : Block N S) (hN : 2 ≤ N) (hs : s ∈ box) (hL : 0 ≤ L)
    {f : ℕ → ℂ} (h : ∀ n : ℕ, 0 < n → n < Y N → ‖f n‖ ≤ L * (n:ℝ)^(-(1-s.re))) :
    ‖∑ n ∈ Ico 1 (Y N), a n * f n‖ ≤
      2 * W * L * (N:ℝ) ^ max 0 (9 - 16*(1-s.re)) := by
  have hx := (mem_reProdIm.mp hs).1.2
  unfold hi at hx
  rw [r.sum_below hl b hN]
  have hv := sparse_bound b (by omega) (show 7/100 ≤ 1 - s.re by linarith)
    hL f (fun _ _ => 0) (fun _ => 0) (fun _ _ => hasSum_zero) (by simp)
  simp only [sum_const_zero, sub_zero] at hv
  apply hv
  intro p k hp hk
  split
  · rename_i hkg
    exact h _ (by positivity) (mem_filter.mp hkg).2
  · rw [norm_zero]
    positivity

theorem Realization.low {X U E H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup H] [Module ℝ H] {C : Correction X U E} (A : Realization N S C H)
    (u : U) : LowPrimes N S (A.param u) := by
  intro p hp
  simp [Realization.param, not_lt.mpr hp.le]

end SelbergZeros
end

/-! ## SelbergZeros/Reflected.lean -/

/-! Completing the two gamma integrals on page 6, uniformly in s and N. -/
noncomputable section
namespace SelbergZeros
open MeasureTheory Set Complex

def AN (N : ℕ) (s : ℂ) := (gamma25 (logQ N)).factor s
def gKernel (s : ℂ) (r : ℝ) : ℂ :=
  ∫ t : ℝ in Ioi 1, (Real.exp (-Real.pi * t * r^2) : ℂ) *
    ((t : ℂ) ^ ((weight : ℂ)*s) + (t : ℂ) ^ ((weight : ℂ)*(1-s))) / t

variable {N n : ℕ} {s : ℂ}

theorem rate_node (hn : 0 < n) (hN : 0 < N) :
    rate (logQ N) n = Real.pi * (rNode N n)^2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have he := rate_rpow (logQ N) (2/25) hn.ne'
  rw [show weight * (2/25) = 1 by norm_num [weight], Real.rpow_one, logQ,
      mul_comm weight, mul_assoc, show weight * (2/25) = 1 by norm_num [weight], mul_one,
      Real.exp_log (by positivity)] at he
  rw [logQ, mul_comm weight, he, div_div_eq_mul_div, rNode, div_pow, ← Real.rpow_mul_natCast hn'.le]
  norm_num
  ring

private def strand (N n : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  (t:ℂ)^((weight:ℂ)*s - 1) * (Real.exp (-rate (logQ N) n * t):ℂ)

private theorem strand_int (N n : ℕ) (hs : 0 < s.re) :
    IntegrableOn (strand N n s) (Ioi 0) := by
  have hs' : 0 < ((weight:ℂ)*s).re := by
    simpa [mul_re] using mul_pos weight_pos hs
  have hr := rate_pos (logQ N) n
  have hi := Complex.GammaIntegral_convergent hs'
  rw [← mul_zero (rate (logQ N) n), ← integrableOn_Ioi_comp_mul_left_iff _ _ hr] at hi
  refine IntegrableOn.congr_fun (hi.const_mul
    (1 / (rate (logQ N) n : ℂ)^((weight:ℂ)*s - 1))) ?_ measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  unfold strand
  simp_rw [mul_comm (↑(Real.exp _) : ℂ), ← mul_assoc, neg_mul, ofReal_mul]
  rw [mul_cpow_ofReal_nonneg hr.le ht.le, ← mul_assoc, one_div, inv_mul_cancel₀, one_mul]
  rw [Ne, cpow_eq_zero_iff, not_and_or]
  exact Or.inl (ofReal_ne_zero.mpr hr.ne')

private theorem strand_full (N : ℕ) (hn : 0 < n) (hs : 0 < s.re) :
    ∫ t : ℝ in Ioi 0, strand N n s t = AN N s * (n:ℂ)^(-s) := by
  have hs' : 0 < ((weight:ℂ)*s).re := by simpa [mul_re] using mul_pos weight_pos hs
  have hr := rate_pos (logQ N) n
  have he := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs' hr
  simp_rw [← ofReal_mul, ← ofReal_neg, ← ofReal_exp, ← neg_mul (rate (logQ N) n)] at he
  unfold strand
  rw [he, one_div, inv_cpow _ _ (arg_ofReal_of_nonneg hr.le ▸ Real.pi_pos.ne),
    rate_cpow _ _ hn.ne', inv_div, AN, factor25, cpow_neg, div_eq_mul_inv]
  ring

private theorem strand_small (N n : ℕ) (hs : 1 ≤ weight * s.re) :
    ‖∫ t : ℝ in Ioc 0 1, strand N n s t‖ ≤ 1 := by
  have hf : volume (Ioc (0:ℝ) 1) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  refine (norm_setIntegral_le_of_norm_le_const (C := 1) hf ?_).trans (by
    norm_num [Real.volume_real_Ioc])
  intro t ht
  rw [strand, norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, norm_real, Real.norm_eq_abs,
    Real.abs_exp, sub_re, mul_re, ofReal_re, ofReal_im, one_re]
  exact mul_le_one₀ (Real.rpow_le_one ht.1.le ht.2 (by linarith)) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (rate_pos _ _).le) ht.1.le))

private theorem strand_approx (N : ℕ) (hn : 0 < n) (hs : 1 ≤ weight * s.re) :
    ‖(∫ t : ℝ in Ioi 1, strand N n s t) - AN N s * (n:ℂ)^(-s)‖ ≤ 1 := by
  have hr : 0 < s.re := by unfold weight at hs; linarith
  have hi := strand_int N n hr
  have he := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1)))
  rw [Ioc_union_Ioi_eq_Ioi (by norm_num), strand_full N hn hr] at he
  rw [he, add_comm, sub_add_cancel_left, norm_neg]
  exact strand_small _ _ hs

private theorem split_kernel (hN : 0 < N) (hn : 0 < n) (hs : s ∈ box) :
    gKernel s (rNode N n) =
      (∫ t : ℝ in Ioi 1, strand N n s t) + ∫ t : ℝ in Ioi 1, strand N n (1-s) t := by
  have hx := (mem_reProdIm.mp hs).1
  unfold lo hi at hx
  have hu := Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num)
  rw [← integral_add ((strand_int N n (by linarith [hx.1] : 0 < s.re)).mono_set hu)
    ((strand_int N n (by rw [sub_re, one_re]; linarith [hx.2] : 0 < (1-s).re)).mono_set hu)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h0 : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [show 1 < t from ht])
  dsimp only [strand]
  rw [cpow_sub _ _ h0, cpow_sub _ _ h0, cpow_one, rate_node hn hN,
    show -(Real.pi * rNode N n ^ 2) * t = -Real.pi * t * rNode N n ^ 2 by ring]
  ring

theorem kernel_unscaled (hN : 0 < N) (hn : 0 < n) (hs : s ∈ box) :
    ‖gKernel s (rNode N n) - AN N s * (n:ℂ)^(-s)‖ ≤
      2 + ‖AN N (1-s)‖ * (n:ℝ)^(-(1-s.re)) := by
  have hx := (mem_reProdIm.mp hs).1
  unfold lo hi at hx
  have h1 := strand_approx N hn (show 1 ≤ weight * s.re by unfold weight; linarith [hx.1])
  have h2 := strand_approx N hn (show 1 ≤ weight * (1-s).re by
    rw [sub_re,one_re]; unfold weight; linarith [hx.2])
  have h3 := norm_le_norm_sub_add (∫ t : ℝ in Ioi 1, strand N n (1-s) t)
    (AN N (1-s) * (n:ℂ)^(-(1-s)))
  rw [norm_mul, norm_natCast_cpow_of_pos hn, neg_re, sub_re, one_re] at h3
  rw [split_kernel hN hn hs, add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith)

private theorem A_ne (N : ℕ) (hs : 0 < s.re) : AN N s ≠ 0 := by
  rw [AN, factor25]
  apply mul_ne_zero (exp_ne_zero _)
  apply Gamma_ne_zero_of_re_pos
  simpa [mul_re] using mul_pos weight_pos hs

private theorem A_cont (N : ℕ) (hs : 0 < s.re) : ContinuousAt (AN N) s := by
  have he : AN N = fun z : ℂ => exp (logQ N * z) * Gamma (weight * z) :=
    funext (factor25 _)
  rw [he]
  have hg : DifferentiableAt ℂ Gamma ((weight:ℂ)*s) := by
    apply Complex.differentiableAt_Gamma
    intro m he
    have hh : 0 < ((weight:ℂ)*s).re := by simpa [mul_re] using mul_pos weight_pos hs
    rw [he, neg_re, natCast_re] at hh
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  exact (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)).mul
    (hg.continuousAt.comp (continuousAt_const.mul continuousAt_id))

theorem A_scaling (hN : 0 < N) (s : ℂ) :
    ‖AN N s‖ = (N:ℝ)^(50*s.re) * ‖AN 1 s‖ := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : logQ N = 50 * Real.log (N:ℝ) + logQ 1 := by
    unfold logQ weight
    rw [Real.log_div (by positivity) Real.pi_pos.ne', Real.log_pow, Nat.cast_one, one_pow,
        Real.log_div one_ne_zero Real.pi_pos.ne', Real.log_one]
    norm_num
    ring
  rw [AN, factor25, AN, factor25, norm_mul, norm_mul, norm_exp, norm_exp,
    mul_re, mul_re, ofReal_re, ofReal_re, ofReal_im, ofReal_im,
    zero_mul, sub_zero, sub_zero, he, add_mul, Real.exp_add,
    Real.rpow_def_of_pos hN', show 50 * Real.log (N:ℝ) * s.re = Real.log (N:ℝ) * (50*s.re)
      by ring, mul_assoc]

theorem uniform_A : ∃ D : ℝ, 0 < D ∧ ∀ s ∈ box, ∀ N : ℕ, 0 < N →
    ‖(AN N s)⁻¹‖ ≤ D * (N:ℝ)^(-(50*s.re)) ∧
    ‖AN N (1-s)‖ ≤ D * (N:ℝ)^(50*(1-s.re)) := by
  have hc : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc
  have h1 : ContinuousOn (fun s => (AN 1 s)⁻¹) box := by
    intro s hs
    have hl := (mem_reProdIm.mp hs).1.1
    unfold lo at hl
    have hp : 0 < s.re := by linarith
    exact ((A_cont 1 hp).inv₀ (A_ne _ hp)).continuousWithinAt
  have h2 : ContinuousOn (fun s => AN 1 (1-s)) box := by
    intro s hs
    have hl := (mem_reProdIm.mp hs).1.2
    unfold hi at hl
    have hp : 0 < (1-s).re := by rw [sub_re, one_re]; linarith
    exact ((A_cont 1 hp).comp (continuousAt_const.sub continuousAt_id)).continuousWithinAt
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn h1
  obtain ⟨d,hd⟩ := hc.exists_bound_of_continuousOn h2
  refine ⟨1 + |b| + |d|,by positivity, fun s hs N hN => ?_⟩
  constructor
  · rw [norm_inv, A_scaling hN, mul_inv_rev, ← norm_inv,
      ← Real.rpow_neg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [hb s hs,le_abs_self b,abs_nonneg d]
  · rw [A_scaling hN, sub_re, one_re, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [hd s hs,le_abs_self d,abs_nonneg b]

theorem reflected_pointwise : ∃ M : ℝ, 0 < M ∧ ∀ N : ℕ, 0 < N → ∀ s ∈ box,
    ∀ n : ℕ, 0 < n → n < Y N →
    ‖(AN N s)⁻¹ * gKernel s (rNode N n) - (n : ℂ)^(-s)‖ ≤
      M * (N:ℝ)^(50*(1-2*s.re)) * (n:ℝ)^(-(1-s.re)) := by
  obtain ⟨D,hD,h⟩ := uniform_A
  refine ⟨D * (2+D),by positivity, fun N hN s hs n hn hy => ?_⟩
  obtain ⟨h1,h2⟩ := h s hs N hN
  have hx := (mem_reProdIm.mp hs).1
  unfold lo hi at hx
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hu : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hsmall : (n:ℝ) ≤ (N:ℝ)^25 := by exact_mod_cast (show n ≤ N^25 from hy.le)
  have he : 1 ≤ (N:ℝ)^(50*(1-s.re)) * (n:ℝ)^(-(1-s.re)) := by
    rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, one_le_div (by positivity)]
    refine (Real.rpow_le_rpow hn'.le hsmall (by linarith [hx.2] : 0 ≤ 1-s.re)).trans ?_
    rw [← Real.rpow_natCast_mul hN'.le]
    apply Real.rpow_le_rpow_of_exponent_le hu
    push_cast
    linarith [hx.2]
  have h0 := A_ne N (show 0 < s.re by linarith [hx.1])
  have herr := kernel_unscaled hN hn hs
  rw [show (AN N s)⁻¹ * gKernel s (rNode N n) - (n:ℂ)^(-s) =
      (AN N s)⁻¹ * (gKernel s (rNode N n) - AN N s * (n:ℂ)^(-s)) by
        rw [mul_sub, inv_mul_cancel_left₀ h0], norm_mul]
  have hu' := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (n:ℝ)^(-(1-s.re)))
  refine (mul_le_mul h1 (herr.trans (show _ ≤
    (2+D) * (N:ℝ)^(50*(1-s.re)) * (n:ℝ)^(-(1-s.re)) by linarith))
    (norm_nonneg _) (by positivity)).trans ?_
  rw [show 50*(1-2*s.re) = -(50*s.re) + 50*(1-s.re) by ring, Real.rpow_add hN']
  exact le_of_eq (by ring)

end SelbergZeros
end

/-! ## SelbergZeros/Uniform.lean -/

/-! SelbergZeros §5. Exact finite cut, normalization, intermediate expressions, and the
uniform error budget. CutConclusion supplies both operator estimates of Lemma 5.1. -/
noncomputable section
namespace SelbergZeros
open MeasureTheory Set

def cutSum (N : ℕ) (a : ℕ → ℂ) (s : ℂ) :=
  (AN N s)⁻¹ * ∑ n ∈ Finset.Ico 1 (Y N), a n * gKernel s (rNode N n)

def err (N : ℕ) (x : ℝ) := (N:ℝ)^x

variable {X U E H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup H] [Module ℝ H] [CompleteSpace E]
    {N : ℕ} {S : Finset ℕ} {C : Correction X U E}

/-- Each bound must be proved with a common constant M, independent of N, u and s.
The functional G is integration against g_s divided by A_N(s). -/
structure Estimates (A : Realization N S C H) (M : ℝ) (u : U) (s : ℂ) : Prop where
  cut : ∃ G : E →L[ℝ] ℂ, G (C.V (C.coeff u)) = A.FN u s ∧
    ‖G‖ * ‖C.K‖ ≤ M * err N (25 - 50*s.re) ∧
    ‖G (C.V (C.seed u) - C.push (C.V (C.seed u))) - cutSum N (A.read (C.coeff u)) s‖ ≤
      M * err N (10 - 25*s.re)

def uniformConstant (C M B : ℝ) := C + 2*W*M + 2*W + B*(4*Real.exp 4)

namespace Estimates
variable {A : Realization N S C H} {M : ℝ} {u : U} {s : ℂ}

private theorem lower_exp (hn : 1 ≤ N) (hm : 0 < M) {x : ℝ} (h : x ≤ -(5/2)) :
    M * err N x ≤ M * err N (-(5/2)) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h) hm.le

theorem lemma51 (e : Estimates A M u s) (hn : 1 ≤ N) (hm : 0 < M) (hs : s ∈ box)
    (hu : ‖u‖ ≤ (1/10 : ℝ)) (he : C.T (C.seed u) = u) :
    ‖A.FN u s - cutSum N (A.read (C.coeff u)) s‖ ≤ 3 * M * err N (-(5/2)) := by
  obtain ⟨G,hG,hk,ht⟩ := e.cut
  have hx := (Complex.mem_reProdIm.mp hs).1
  obtain ⟨_,_,_,hb,_⟩ := rectangle_margins hx.1 hx.2
  obtain ⟨hk',ht'⟩ := max_le_iff.mp hb
  let μ := C.lift (C.seed u)
  have hμ : ‖μ‖ ≤ 2 := by
    unfold μ
    linarith [C.inverse_estimate (C.lift_eq (C.seed u)), C.seed_bound u hu]
  have hp : ‖C.push (C.K μ)‖ ≤ ‖C.K‖ * ‖μ‖ :=
    (C.V_le _).trans ((C.i_le _).trans ((C.D_le _).trans (C.K.le_opNorm μ)))
  have hsmall : ‖G (C.push (C.K μ))‖ ≤ M * err N (-(5/2)) * 2 := by
    calc
      _ ≤ ‖G‖ * ‖C.push (C.K μ)‖ := G.le_opNorm _
      _ ≤ ‖G‖ * (‖C.K‖ * ‖μ‖) := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = ‖G‖ * ‖C.K‖ * ‖μ‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul (hk.trans (lower_exp hn hm hk')) hμ (norm_nonneg _)
        (mul_nonneg hm.le (Real.rpow_nonneg (by positivity) _))
  have hs' := C.split u he
  rw [← hG, hs', map_add, add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith [ht.trans (lower_exp hn hm ht')])

end Estimates

/-- Lemma 5.1 in its context, with the coefficient data and membership already proved
in §§3–4. As in Proposition52, a single constant and a single F per N are required. -/
def Lemma51 : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∃ (S : Finset ℕ) (a : ℕ → ℂ) (c : Nat.Primes → ℝ) (F : ℂ → ℂ),
      Block N S ∧ Recipe a c ∧ LowPrimes N S c ∧ Member25 N F ∧
      ∀ s ∈ box, ‖F s - cutSum N a s‖ ≤ D * err N (-(5/2))

namespace Estimates
theorem proposition52 {M D : ℝ} {a : ℕ → ℂ} {c : Nat.Primes → ℝ} {F : ℂ → ℂ} {s : ℂ}
    (hn : 2 ≤ N) (hm : 0 < M) (hs : s ∈ box)
    (b : Block N S) {B : ℝ} (hb : 0 < B) (hZ : ∀ s ∈ box, ‖Z s‖ ≤ B)
    (r : Recipe a c) (hl : LowPrimes N S c)
    (h1 : ‖F s - cutSum N a s‖ ≤ D * err N (-(5/2)))
    (href : ∀ n : ℕ, 0 < n → n < Y N →
      ‖(AN N s)⁻¹ * gKernel s (rNode N n) - (n : ℂ)^(-s)‖ ≤
        M * err N (50*(1 - 2*s.re)) * (n:ℝ)^(-(1-s.re))) :
    ‖F s - model (Real.log N) s‖ ≤ uniformConstant D M B * err N (-(5/2)) := by
  have hx := (Complex.mem_reProdIm.mp hs).1
  obtain ⟨_,_,_,_,hr,_,hp⟩ := rectangle_margins hx.1 hx.2
  have hn1 : 1 ≤ N := by omega
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn1
  have hw := W_nonneg
  have hc : cutSum N a s - dirichletCut N a s =
      ∑ n ∈ Finset.Ico 1 (Y N), a n * ((AN N s)⁻¹ * gKernel s (rNode N n) - (n:ℂ)^(-s)) := by
    rw [cutSum, dirichletCut, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have h2 : ‖cutSum N a s - dirichletCut N a s‖ ≤
      (2 * W * M) * err N (-(5/2)) := by
    rw [hc]
    have hL : 0 ≤ M * err N (50*(1 - 2*s.re)) := by unfold err; positivity
    refine (r.reflected_sum hl b hn hs hL href).trans ?_
    unfold err
    rw [← mul_assoc, mul_assoc (2 * W * M), ← Real.rpow_add hn0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn1) (hr.trans (by norm_num))) (by positivity)
  have h3 := (r.truncation hl b hn hs).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ N by exact_mod_cast hn1)
    (show -(4:ℝ) ≤ -(5/2) by norm_num)) (by positivity : 0 ≤ 2*W))
  have h4 := (replacement b hn1 hZ hs).trans (lower_exp (x := 9 - 16*s.re - 16/5) hn1
    (by positivity : 0 < B * (4 * Real.exp 4)) (hp.trans (by norm_num)))
  have t1 := norm_sub_le_norm_sub_add_norm_sub (F s) (cutSum N a s) (dirichletCut N a s)
  have t2 := norm_sub_le_norm_sub_add_norm_sub (F s) (dirichletCut N a s) (withBlock S s)
  have t3 := norm_sub_le_norm_sub_add_norm_sub (F s) (withBlock S s) (model (Real.log N) s)
  unfold uniformConstant
  unfold err at *
  linarith

end Estimates

theorem Lemma51.proposition52 (h : Lemma51) : Proposition52 := by
  obtain ⟨D,hd,h⟩ := h
  obtain ⟨M,hm,href⟩ := reflected_pointwise
  obtain ⟨B,hb,hZ⟩ := zeta_upper
  have hw := W_nonneg
  refine ⟨uniformConstant D M B,by unfold uniformConstant; positivity,?_⟩
  filter_upwards [h,Filter.eventually_ge_atTop (2:ℕ)] with N h hn
  obtain ⟨S,a,c,F,b,r,hl,hf,hcut⟩ := h
  exact ⟨F,hf,fun s hs => Estimates.proposition52 hn hm hs b hb hZ r hl
    (hcut s hs) (href N (by omega) s hs)⟩

theorem Lemma51.theorem11 (h : Lemma51) : Theorem11 :=
  h.proposition52.theorem11

end SelbergZeros
end

/-! ## SelbergZeros/Bridge.lean -/

/-!
This module joins the construction to the disk argument. SphereConclusion proves
the operator input. PrimeInput supplies the prime estimate under Zeta.ZeroFree.
-/
noncomputable section
namespace SelbergZeros
open Filter

/-- Produce actual Banach spaces, the maps in (3)–(6), the coefficient identities
and the uniform bounds for Lemma 5.1. The fixed point is derived. -/
def Implements (N : ℕ) (S : Finset ℕ) (M : ℝ) : Prop :=
  ∃ (X U E H : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : NormedAddCommGroup U) (_ : NormedSpace ℝ U) (_ : CompleteSpace U)
      (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : AddCommGroup H) (_ : Module ℝ H)
      (C : Correction X U E) (A : Realization N S C H),
    ∀ u : U, ‖u‖ ≤ (1/10 : ℝ) → C.T (C.seed u) = u →
      ∀ s ∈ box, Estimates A M u s

/-- The order of the quantifiers is essential. In particular M is fixed before N. -/
def ConstructionTask : Prop :=
  ShortIntervalPrimes → ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, FirstBlock N S → Implements N S M

theorem lemma51_of_inputs (primes : ShortIntervalPrimes)
    (build : ConstructionTask) : Lemma51 := by
  obtain ⟨M,hm,h⟩ := build primes
  refine ⟨3*M,by positivity,?_⟩
  filter_upwards [h,primes.firstBlocks,eventually_ge_atTop (1:ℕ)] with N h hS hn
  obtain ⟨S,hS⟩ := hS
  obtain ⟨X,U,E,H,nX,vX,nU,vU,cU,nE,vE,cE,nH,vH,C,A,he⟩ := h S hS
  obtain ⟨u,hu,hfix⟩ := C.solve
  exact ⟨S,A.read (C.coeff u),A.param u,A.FN u,hS.1,A.recipe u hu,A.low u,
    A.member u hu hfix,fun s hs => (he u hu hfix s hs).lemma51 hn hm hs hu hfix⟩

theorem proposition52_of_inputs (primes : ShortIntervalPrimes)
    (build : ConstructionTask) : Proposition52 :=
  (lemma51_of_inputs primes build).proposition52

theorem theorem11_of_inputs (primes : ShortIntervalPrimes)
    (build : ConstructionTask) : Theorem11 :=
  (proposition52_of_inputs primes build).theorem11

theorem not_selbergGRH_of_inputs (primes : ShortIntervalPrimes)
    (build : ConstructionTask) : ¬ SelbergGRH :=
  (theorem11_of_inputs primes build).refutes

end SelbergZeros
end

/-! ## SelbergZeros/Weighted.lean -/

/-! The space of §2 represented by its weighted coordinates. Index zero is ignored. -/
noncomputable section
namespace SelbergZeros
open Finset Filter

abbrev Seq := lp (fun _ : ℕ => ℝ) 1

def wt (n : ℕ) := (n : ℝ)^(-(3/5:ℝ))
theorem wt_nonneg (n : ℕ) : 0 ≤ wt n := by unfold wt; positivity
theorem wt_pos {n : ℕ} (hn : 0 < n) : 0 < wt n := by unfold wt; positivity
@[simp] theorem wt_zero : wt 0 = 0 := by norm_num [wt, Real.zero_rpow]
@[simp] theorem wt_one : wt 1 = 1 := by simp [wt]
theorem wt_mul (m n : ℕ) : wt (m*n) = wt m * wt n := by
  simp only [wt, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
theorem wt_pow (p k : ℕ) : wt (p^k) = wt p ^ k := by
  rw [wt, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_comm,
    Real.rpow_mul_natCast (Nat.cast_nonneg _), wt]

def readSeq (x : Seq) (n : ℕ) : ℂ := ↑(x n / wt n)
@[simp] theorem read_zero (x : Seq) : readSeq x 0 = 0 := by simp [readSeq]
@[simp] theorem read_add (x y : Seq) (n : ℕ) :
    readSeq (x+y) n = readSeq x n + readSeq y n := by
  simp [readSeq, add_div]

theorem seq_norm (x : Seq) : ‖x‖ = ∑' n, |x n| := by
  simpa [Real.norm_eq_abs] using lp.norm_eq_tsum_rpow (by norm_num : 0 < (1:ENNReal).toReal) x

theorem seq_sum (x : Seq) : HasSum (fun n => |x n|) ‖x‖ := by
  have h : Summable (fun n => |x n|) := by
    simpa [Real.norm_eq_abs] using Memℓp.summable (by norm_num : 0 < (1:ENNReal).toReal) (lp.memℓp x)
  rw [seq_norm]
  exact h.hasSum

theorem seq_finite (x : Seq) (s : Finset ℕ) : ∑ n ∈ s, |x n| ≤ ‖x‖ :=
  by
    rw [seq_norm]
    exact (seq_sum x).summable.sum_le_tsum s (fun n _ => abs_nonneg _)

/-- The nonnegative partial sums used to prove absolute convergence. -/
def mass (L : ℕ) (f : ℕ → ℝ) : ℝ := ∑ n ∈ range L, |f n|

theorem mass_nonneg (L : ℕ) (f : ℕ → ℝ) : 0 ≤ mass L f := by unfold mass; positivity

theorem mass_le (L : ℕ) (x : Seq) : mass L x ≤ ‖x‖ := seq_finite x _

theorem mass_add (L : ℕ) (f g : ℕ → ℝ) :
    mass L (f+g) ≤ mass L f + mass L g := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_le_sum fun n _ => abs_add_le _ _

theorem mass_sub (L : ℕ) (f g : ℕ → ℝ) :
    mass L (f-g) ≤ mass L f + mass L g := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_le_sum fun n _ => abs_sub _ _

theorem mass_finset {f : ℕ → ℝ} {M : ℝ} (h : ∀ L, mass L f ≤ M) (s : Finset ℕ) :
    ∑ n ∈ s, |f n| ≤ M := by
  obtain ⟨L,hL⟩ := s.bddAbove
  exact (sum_le_sum_of_subset_of_nonneg (f := fun n => |f n|) (s := s) (t := range (L+1))
    (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (hL hn))) (fun _ _ _ => abs_nonneg _)).trans (h _)

theorem seq_norm_le {x : Seq} {M : ℝ} (h : ∀ L, mass L x ≤ M) : ‖x‖ ≤ M :=
  le_of_tendsto' (seq_sum x) (mass_finset h)

theorem mem_of_mass {f : ℕ → ℝ} {M : ℝ} (h : ∀ L, mass L f ≤ M) : Memℓp f 1 := by
  apply memℓp_gen' (C := M)
  intro s
  simpa [Real.norm_eq_abs] using mass_finset h s

/-- Only use this totalization on vectors whose mass bound has been proved. -/
def toSeq (f : ℕ → ℝ) : Seq := by
  classical
  exact if hf : Memℓp f 1 then ⟨f,hf⟩ else 0

theorem toSeq_val {f : ℕ → ℝ} {M : ℝ} (h : ∀ L, mass L f ≤ M) : ⇑(toSeq f) = f := by
  rw [toSeq, dif_pos (mem_of_mass h)]

def delta1 : Seq := lp.single 1 1 1
theorem delta1_val (n : ℕ) : delta1 n = if n = 1 then 1 else 0 := by
  by_cases hn : n = 1
  · subst n
    simp [delta1]
  · simp [delta1, hn]
@[simp] theorem delta1_norm : ‖delta1‖ = 1 := by
  rw [delta1, lp.norm_single (by norm_num)]
  exact norm_one

def PrimeSupport (f : ℕ → ℝ) : Prop := ∀ n : ℕ, ¬n.Prime → f n = 0

end SelbergZeros
end

/-! ## SelbergZeros/EulerRecipe.lean -/

/-! §3.1. Construct the Euler coefficients, without a pointwise restriction on c.
The coefficient of a given index uses only the primes dividing that index. -/
noncomputable section
namespace SelbergZeros
open PowerSeries

def localDen (t : ℝ) : PowerSeries ℝ := 1 - C t * X + C t * X^24 - X^25
def recSeries (t : ℝ) := (localDen t).invOfUnit 1

theorem rec_mul (t : ℝ) : recSeries t * localDen t = 1 :=
  PowerSeries.invOfUnit_mul _ _ (by simp [localDen])

theorem rec_zero (t : ℝ) : coeff 0 (recSeries t) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, recSeries, constantCoeff_invOfUnit]
  simp

def raw (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else n.factorization.prod (fun p k => coeff k (recSeries (c p)))

@[simp] theorem raw_zero (c : ℕ → ℝ) : raw c 0 = 0 := by simp [raw]
@[simp] theorem raw_one (c : ℕ → ℝ) : raw c 1 = 1 := by simp [raw]

theorem raw_mul (c : ℕ → ℝ) {m n : ℕ} (h : Nat.Coprime m n) :
    raw c (m*n) = raw c m * raw c n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  simp only [raw, if_neg hm, if_neg hn, if_neg (mul_ne_zero hm hn),
    Nat.factorization_mul_of_coprime h]
  exact Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors _

theorem raw_pow (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    raw c (p^k) = coeff k (recSeries (c p)) := by
  rw [raw, if_neg (pow_ne_zero _ hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index (rec_zero (c p))]

theorem raw_recipe (c : ℕ → ℝ) : Recipe (fun n => (raw c n : ℂ)) (fun p => c p) := by
  refine ⟨by simp, by simp, fun n => Complex.conj_ofReal _, fun m n h => ?_, fun p => ?_⟩
  · rw [raw_mul c h, Complex.ofReal_mul]
  have he : PowerSeries.mk (fun k => (raw c ((p:ℕ)^k):ℂ)) =
      PowerSeries.map Complex.ofRealHom (recSeries (c p)) := by
    ext k
    rw [coeff_mk, coeff_map, raw_pow c p.2]
    rfl
  rw [he]
  have h := congrArg (PowerSeries.map Complex.ofRealHom) (rec_mul (c p))
  simpa only [localDen, denominator, map_mul, map_one, map_sub, map_add, map_C, map_pow,
    map_X] using h

/-- Dilation of an arithmetic function by p^d, with zeros elsewhere. -/
def pull (f : ℕ → ℝ) (p d n : ℕ) := if p^d ∣ n then f (n/p^d) else 0

theorem pull_raw (c : ℕ → ℝ) {p m : ℕ} (hp : p.Prime) (hm : Nat.Coprime p m)
    (k d : ℕ) : pull (raw c) p d (p^k*m) =
      (if d ≤ k then coeff (k-d) (recSeries (c p)) else 0) * raw c m := by
  simp only [pull, (hm.pow_left d).dvd_mul_right, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  split_ifs with h
  · rw [mul_comm, Nat.mul_div_assoc _ (pow_dvd_pow p h), Nat.pow_div h hp.pos, mul_comm,
      raw_mul c (hm.pow_left _), raw_pow c hp]
  · simp

theorem rec_coeff (t : ℝ) {k : ℕ} (hk : k ≠ 0) :
    coeff k (recSeries t) =
      t * (if 1 ≤ k then coeff (k-1) (recSeries t) else 0) -
      t * (if 24 ≤ k then coeff (k-24) (recSeries t) else 0) +
      (if 25 ≤ k then coeff (k-25) (recSeries t) else 0) := by
  have he := congrArg (coeff k) (rec_mul t)
  unfold localDen at he
  rw [mul_sub, mul_add, mul_sub, mul_one, ← mul_assoc, ← mul_assoc,
    map_sub, map_add, map_sub] at he
  have hx (a : PowerSeries ℝ) : coeff k (a*X) = if 1 ≤ k then coeff (k-1) a else 0 := by
    simpa using coeff_mul_X_pow' a 1 k
  rw [hx, coeff_mul_X_pow', coeff_mul_X_pow', coeff_mul_C, coeff_mul_C, coeff_one, if_neg hk] at he
  split_ifs at * <;> linarith

theorem raw_recurrence (c : ℕ → ℝ) {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n) :
    raw c n = c p * pull (raw c) p 1 n - c p * pull (raw c) p 24 n + pull (raw c) p 25 n := by
  let k := n.factorization p
  let m := n / p^k
  have hm : Nat.Coprime p m := Nat.coprime_ordCompl hp hn.ne'
  have hk : 0 < k := hp.factorization_pos_of_dvd hn.ne' hd
  have he : n = p^k*m := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  rw [he, raw_mul c (hm.pow_left k), raw_pow c hp, pull_raw c hp hm, pull_raw c hp hm,
    pull_raw c hp hm, rec_coeff _ hk.ne']
  ring

end SelbergZeros
end

/-! ## SelbergZeros/Dilation.lean -/

/-! Sum the factors of §3.1 by their least prime. Nondecreasing tuples of
primes have the same least-prime recursion, including repeated prime powers. -/
noncomputable section
namespace SelbergZeros
open Finset

def layer (d : ℕ) (b f : ℕ → ℝ) (n : ℕ) :=
  if 1 < n then b n.minFac * pull f n.minFac d n else 0

theorem layer_mass (L d : ℕ) (b f : ℕ → ℝ) :
    mass L (layer d b f) ≤ (∑ p ∈ Ico 2 L, |b p|) * mass L f := by
  let s := (range L).filter (fun n => 1 < n ∧ n.minFac^d ∣ n)
  let a (n : ℕ) := (n.minFac, n / n.minFac^d)
  let g (t : ℕ × ℕ) := |b t.1| * |f t.2|
  have hinj : Set.InjOn a s := by
    intro m hm n hn he
    change m ∈ s at hm
    change n ∈ s at hn
    have eq := congrArg (fun t : ℕ × ℕ => t.1^d * t.2) he
    simpa only [a, Nat.mul_div_cancel' (mem_filter.mp hm).2.2,
      Nat.mul_div_cancel' (mem_filter.mp hn).2.2] using eq
  have sub : s.image a ⊆ Ico 2 L ×ˢ range L := by
    intro i hi
    obtain ⟨n,h,rfl⟩ := mem_image.mp hi
    obtain ⟨hn,hs,_⟩ := mem_filter.mp h
    have hn' := mem_range.mp hn
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨(Nat.minFac_prime hs.ne').two_le,
      (Nat.minFac_le (by omega : 0 < n)).trans_lt hn'⟩,
      mem_range.mpr ((Nat.div_le_self _ _).trans_lt hn')⟩
  calc
    _ = ∑ n ∈ s, |layer d b f n| := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn h
      by_cases h1 : 1 < n
      · have hd : ¬n.minFac^d ∣ n := fun he => h (mem_filter.mpr ⟨hn,h1,he⟩)
        simp [layer,h1,pull,hd]
      · simp [layer,h1]
    _ = ∑ i ∈ s.image a, g i := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro n hn
      obtain ⟨_,hs,hd⟩ := mem_filter.mp hn
      simp only [layer, if_pos hs, pull, if_pos hd, abs_mul, g, a]
    _ ≤ ∑ i ∈ Ico 2 L ×ˢ range L, g i :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    _ = _ := by
      rw [sum_product, sum_mul]
      simp only [g, mass, mul_sum]

theorem layer_unit (c : ℕ → ℝ) (hc : PrimeSupport c) : layer 1 c delta1 = c := by
  funext n
  by_cases hp : n.Prime
  · simp [layer,hp.one_lt, hp.minFac_eq,pull, Nat.div_self hp.pos,delta1_val]
  rw [hc n hp]
  by_cases hn : 1 < n
  · have hd : n/n.minFac ≠ 1 := by
      intro hh
      have he := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      rw [hh, mul_one] at he
      exact hp (he ▸ Nat.minFac_prime hn.ne')
    simp [layer, hn, pull, Nat.minFac_dvd, delta1_val, hd]
  · simp [layer, hn]

theorem layer_sub_left (d : ℕ) (b c f : ℕ → ℝ) :
    layer d (b-c) f = layer d b f - layer d c f := by
  funext n
  simp only [layer, Pi.sub_apply]
  split <;> ring

theorem layer_sub_right (d : ℕ) (b f g : ℕ → ℝ) :
    layer d b (f-g) = layer d b f - layer d b g := by
  funext n
  simp only [layer,pull,Pi.sub_apply]
  split_ifs <;> ring

def extra (c : ℕ → ℝ) (p : ℕ) := c p * wt p ^ 23
def lastPower (p : ℕ) := wt p ^ 25

theorem extra_le {p : ℕ} (hp : 2 ≤ p) : wt p ^ 23 ≤ (1 : ℝ) / 2^13 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have eq : wt p ^ 23 = (p:ℝ)^(-(69/5:ℝ)) := by
    rw [wt, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  rw [eq]
  calc
    _ ≤ (2:ℝ)^(-(69/5:ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp' (by norm_num)
    _ ≤ (2:ℝ)^(-(13:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = _ := by rw [Real.rpow_neg (by norm_num)]; norm_num

theorem lastPower_eq (p : ℕ) : lastPower p = ((p:ℝ)^15)⁻¹ := by
  rw [lastPower, wt, ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show (-(3/5:ℝ)) * (↑(25:ℕ):ℝ) = -(15:ℝ) by norm_num,
    Real.rpow_neg (Nat.cast_nonneg _)]
  norm_num

private theorem telescoping {p : ℕ} (hp : 3 ≤ p) :
    |lastPower p| ≤ (1/3^13 : ℝ) * (1/((p:ℝ)-1) - 1/(p:ℝ)) := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0:ℝ) < p := by linarith
  have h1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
  rw [lastPower_eq, abs_of_nonneg (by positivity)]
  have he : 1/((p:ℝ)-1) - 1/(p:ℝ) = 1/(((p:ℝ)-1)*p) := by field_simp; ring
  rw [he, one_div, one_div, ← mul_inv]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (p:ℝ)^13 * ((p:ℝ) * p) := mul_le_mul
      (pow_le_pow_left₀ (by norm_num) hp' 13)
      (mul_le_mul_of_nonneg_right (by linarith) h0.le) (by positivity) (by positivity)
    _ = _ := by ring


theorem lastPower_le (L : ℕ) : ∑ p ∈ Ico 2 L, |lastPower p| ≤ (1/25000:ℝ) := by
  by_cases h : 3 ≤ L
  · have hh : ∑ p ∈ Ico 3 L, |lastPower p| ≤ (1/3^13 : ℝ) * (1/2) := by
      calc
        _ ≤ ∑ p ∈ Ico 3 L, (1/3^13:ℝ) * (1/((p:ℝ)-1) - 1/(p:ℝ)) :=
          sum_le_sum fun p hp => telescoping (mem_Ico.mp hp).1
        _ = (1/3^13:ℝ) * (-(1/((L:ℝ)-1)) - -(1/((3:ℝ)-1))) := by
          rw [← mul_sum]
          congr 1
          have he := Finset.sum_Ico_sub (fun n => -(1/((n:ℝ)-1))) h
          simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
            neg_sub_neg, Nat.cast_ofNat] using he
        _ ≤ _ := by
          have hL : (3:ℝ) ≤ L := by exact_mod_cast h
          have h0 : 0 < (L:ℝ)-1 := by linarith
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [one_div_pos.mpr h0]
    rw [← sum_Ico_consecutive _ (by decide : 2 ≤ 3) h, show Ico 2 3 = {2} by decide,
      sum_singleton, lastPower_eq]
    norm_num
    linarith
  · rw [Ico_eq_empty_of_le (by omega : L ≤ 2),sum_empty]
    norm_num

theorem extra_total (L : ℕ) (c : Seq) : ∑ p ∈ Ico 2 L, |extra c p| ≤ (1/2^13:ℝ) * ‖c‖ := by
  calc
    _ ≤ ∑ p ∈ Ico 2 L, (1/2^13:ℝ) * |c p| := by
      apply sum_le_sum
      intro p hp
      rw [extra, abs_mul, abs_of_nonneg (pow_nonneg (wt_nonneg _) _),mul_comm]
      exact mul_le_mul_of_nonneg_right (extra_le (mem_Ico.mp hp).1) (abs_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (seq_finite c _) (by positivity)

def firstTwo (c f : ℕ → ℝ) := layer 1 c f - layer 24 (extra c) f
def rows (c f : ℕ → ℝ) := firstTwo c f + layer 25 lastPower f
def coeffs (c : ℕ → ℝ) (n : ℕ) := raw (fun p => c p / wt p) n * wt n

theorem pull_wt (a : ℕ → ℝ) (p d n : ℕ) :
    pull a p d n * wt n = wt p ^ d * pull (fun j => a j * wt j) p d n := by
  unfold pull
  split_ifs with h
  · have he : wt n = wt p ^ d * wt (n/p^d) := by
      rw [← wt_pow, ← wt_mul, Nat.mul_div_cancel' h]
    rw [he]
    ring
  · ring

theorem coeffs_eq (c : ℕ → ℝ) : coeffs c = ⇑delta1 + rows c (coeffs c) := by
  funext n
  by_cases hn : 1 < n
  · let p := n.minFac
    let a := raw (fun q => c q / wt q)
    have hp : p.Prime := Nat.minFac_prime hn.ne'
    have hpos := wt_pos hp.pos
    simp only [Pi.add_apply, Pi.sub_apply, rows, firstTwo, layer, if_pos hn,
      delta1_val, if_neg hn.ne', zero_add, extra, lastPower]
    change a n * wt n = c p * pull (fun j => a j * wt j) p 1 n -
      c p * wt p^23 * pull (fun j => a j * wt j) p 24 n +
      wt p^25 * pull (fun j => a j * wt j) p 25 n
    have he : a n = c p / wt p * pull a p 1 n - c p / wt p * pull a p 24 n + pull a p 25 n :=
      raw_recurrence _ hp (by omega) (Nat.minFac_dvd n)
    rw [he, add_mul, sub_mul, mul_assoc, mul_assoc, pull_wt, pull_wt, pull_wt]
    field_simp
  · have h : n = 0 ∨ n = 1 := by omega
    rcases h with rfl | rfl <;> simp [coeffs, delta1_val, rows, firstTwo, layer]

theorem rows_sub_right (c f g : ℕ → ℝ) : rows c (f-g) = rows c f - rows c g := by
  simp only [rows, firstTwo, layer_sub_right]
  abel

theorem firstTwo_sub_left (c d f : ℕ → ℝ) : firstTwo (c-d) f = firstTwo c f - firstTwo d f := by
  have he : extra (c-d) = extra c - extra d := by
    funext p
    simp [extra, sub_mul]
  simp only [firstTwo, he, layer_sub_left]
  abel

theorem firstTwo_sub_right (c f g : ℕ → ℝ) :
    firstTwo c (f-g) = firstTwo c f - firstTwo c g := by
  simp only [firstTwo, layer_sub_right]
  abel

theorem rows_sub_left (c d f : ℕ → ℝ) : rows c f - rows d f = firstTwo (c-d) f := by
  rw [firstTwo_sub_left,rows,rows,add_sub_add_right_eq_sub]

end SelbergZeros
end

/-! ## SelbergZeros/Higher.lean -/

/-! The two bounds (6) on the actual higher-order Euler terms.
The partial sums need no convergence assumption. -/
noncomputable section
namespace SelbergZeros
open Finset

def layerRest (c : ℕ → ℝ) := layer 25 lastPower delta1 - layer 24 (extra c) delta1
def residual (c : ℕ → ℝ) := coeffs c - ⇑delta1
def higher (c : ℕ → ℝ) := residual c - c

theorem firstTwo_mass (L : ℕ) (c : Seq) (f : ℕ → ℝ) :
    mass L (firstTwo c f) ≤ (1+1/2^13) * ‖c‖ * mass L f := by
  have hc := seq_finite c (Ico 2 L)
  have he := extra_total L c
  have hm := mass_nonneg L f
  apply (mass_sub _ _ _).trans
  apply (add_le_add (layer_mass _ _ _ _) (layer_mass _ _ _ _)).trans
  linarith [mul_le_mul_of_nonneg_right hc hm, mul_le_mul_of_nonneg_right he hm]

theorem rows_mass (L : ℕ) (c : Seq) (hc : ‖c‖ ≤ 1/8) (f : ℕ → ℝ) :
    mass L (rows c f) ≤ (63/500) * mass L f := by
  have hm := mass_nonneg L f
  apply (mass_add _ _ _).trans
  apply (add_le_add (firstTwo_mass L c f) (layer_mass _ _ _ _)).trans
  linarith [mul_le_mul_of_nonneg_right hc hm, mul_le_mul_of_nonneg_right (lastPower_le L) hm]

theorem residual_eq (c : ℕ → ℝ) : residual c = rows c (coeffs c) := by
  unfold residual
  exact sub_eq_of_eq_add' (coeffs_eq c)

theorem coeffs_mass (L : ℕ) (c : Seq) (hc : ‖c‖ ≤ 1/8) :
    mass L (coeffs c) ≤ 500/437 := by
  have h := mass_add L delta1 (rows c (coeffs c))
  rw [← coeffs_eq] at h
  linarith [mass_le L delta1, delta1_norm, rows_mass L c hc (coeffs c)]

theorem residual_mass (L : ℕ) (c : Seq) (hc : ‖c‖ ≤ 1/8) :
    mass L (residual c) ≤ 63/437 := by
  rw [residual_eq]
  exact (rows_mass L c hc _).trans (by linarith [coeffs_mass L c hc])

theorem residual_sub (c d : ℕ → ℝ) :
    residual c - residual d = rows c (residual c - residual d) + firstTwo (c-d) (coeffs d) := by
  have h : residual c - residual d = coeffs c - coeffs d := by
    simp only [residual, sub_sub_sub_cancel_right]
  conv_rhs => rw [h, rows_sub_right, ← rows_sub_left]
  rw [residual_eq,residual_eq]
  abel

theorem residual_lip (L : ℕ) (c d : Seq) (hc : ‖c‖ ≤ 1/8) (hd : ‖d‖ ≤ 1/8) :
    mass L (residual c - residual d) ≤ (1+1/2^13)*(500/437)^2 * ‖c-d‖ := by
  have h := mass_add L (rows c (residual c - residual d)) (firstTwo (c-d : Seq) (coeffs d))
  change mass L (rows c (residual c - residual d) + firstTwo (⇑c - ⇑d) (coeffs d)) ≤ _ at h
  rw [← residual_sub] at h
  have hi := (firstTwo_mass L (c-d) (coeffs d)).trans
    (mul_le_mul_of_nonneg_left (coeffs_mass L d hd) (by positivity))
  linarith [rows_mass L c hc (residual c - residual d)]

theorem higher_eq (c : ℕ → ℝ) (hp : PrimeSupport c) :
    higher c = rows c (residual c) + layerRest c := by
  have he : rows c (residual c) = rows c (coeffs c) - rows c delta1 := rows_sub_right _ _ _
  rw [he, ← residual_eq, higher, rows, firstTwo, layer_unit c hp, layerRest]
  abel

theorem higher_mass (L : ℕ) (c : Seq) (hc : ‖c‖ ≤ 1/8) (hp : PrimeSupport c) :
    mass L (higher c) ≤ 21/1000 := by
  have he : mass L delta1 ≤ 1 := (mass_le L delta1).trans_eq delta1_norm
  have hm := mass_nonneg L delta1
  have h24 := (layer_mass L 24 (extra c) delta1).trans (mul_le_mul
    (extra_total L c) he hm (by positivity))
  have h25 := (layer_mass L 25 lastPower delta1).trans (mul_le_mul
    (lastPower_le L) he hm (by positivity))
  rw [higher_eq c hp]
  exact (mass_add _ _ _).trans (by
    unfold layerRest
    linarith [mass_sub L (layer 25 lastPower delta1) (layer 24 (extra c) delta1),
      rows_mass L c hc (residual c), residual_mass L c hc])

theorem higher_sub (c d : ℕ → ℝ) (hc : PrimeSupport c) (hd : PrimeSupport d) :
    higher c - higher d =
      rows c (residual c - residual d) + firstTwo (c-d) (residual d) -
      layer 24 (extra (c-d)) delta1 := by
  have he : extra (c-d) = extra c - extra d := by funext p; simp [extra, sub_mul]
  rw [higher_eq c hc,higher_eq d hd, rows_sub_right, ← rows_sub_left, he, layer_sub_left,
    layerRest,layerRest]
  abel

theorem higher_lip (L : ℕ) (c d : Seq) (hc : ‖c‖ ≤ 1/8) (hd : ‖d‖ ≤ 1/8)
    (hp : PrimeSupport c) (hq : PrimeSupport d) :
    mass L (higher c - higher d) ≤ 1/3 * ‖c-d‖ := by
  have he : mass L delta1 ≤ 1 := (mass_le L delta1).trans_eq delta1_norm
  have h24 := (layer_mass L 24 (extra (c-d : Seq)) delta1).trans (mul_le_mul
    (extra_total L (c-d)) he (mass_nonneg _ _) (by positivity))
  have hr := (rows_mass L c hc _).trans (mul_le_mul_of_nonneg_left
    (residual_lip L c d hc hd) (by positivity))
  have hf := (firstTwo_mass L (c-d) _).trans (mul_le_mul_of_nonneg_left
    (residual_mass L d hd) (by positivity))
  rw [higher_sub _ _ hp hq]
  apply (mass_sub _ _ _).trans
  apply (add_le_add (mass_add _ _ _) h24).trans
  exact (add_le_add_left (add_le_add hr hf) _).trans (by linarith [norm_nonneg (c-d)])

def EulerU (c : Seq) := toSeq (higher c)
theorem EulerU_val (c : Seq) (hc : ‖c‖ ≤ 1/8) (hp : PrimeSupport c) :
    ⇑(EulerU c) = higher c := toSeq_val fun L => higher_mass L c hc hp

theorem EulerU_bound (c : Seq) (hc : ‖c‖ ≤ 1/8) (hp : PrimeSupport c) :
    ‖EulerU c‖ ≤ 21/1000 := by
  apply seq_norm_le
  intro L
  rw [EulerU_val c hc hp]
  exact higher_mass L c hc hp

theorem EulerU_lip (c d : Seq) (hc : ‖c‖ ≤ 1/8) (hd : ‖d‖ ≤ 1/8)
    (hp : PrimeSupport c) (hq : PrimeSupport d) :
    ‖EulerU c - EulerU d‖ ≤ 1/3 * ‖c-d‖ := by
  apply seq_norm_le
  intro L
  change mass L (⇑(EulerU c) - ⇑(EulerU d)) ≤ _
  rw [EulerU_val c hc hp,EulerU_val d hd hq]
  exact higher_lip L c d hc hd hp hq

theorem EulerU_coeffs (c : Seq) (hc : ‖c‖ ≤ 1/8) (hp : PrimeSupport c) :
    readSeq (delta1 + c + EulerU c) = fun n => ↑(raw (fun p => c p / wt p) n) := by
  funext n
  by_cases hn : n = 0
  · simp [hn]
  have he : ⇑(delta1 + c + EulerU c) = coeffs c := by
    change ⇑delta1 + ⇑c + ⇑(EulerU c) = _
    rw [EulerU_val c hc hp, higher, residual]
    abel
  rw [readSeq, he, coeffs, mul_div_cancel_right₀ _ (wt_pos (Nat.pos_of_ne_zero hn)).ne']

end SelbergZeros
end

/-! ## SelbergZeros/BlockSeq.lean -/

/-! The two disjoint pieces of the prescribed parameters, in weighted coordinates.
The tail is represented by a contractive projection on a copy of the full space. -/
noncomputable section
namespace SelbergZeros
open Finset Filter

def tailPred (N n : ℕ) := n.Prime ∧ Y N < n
instance (N n : ℕ) : Decidable (tailPred N n) := by unfold tailPred; infer_instance

def projectTail (N : ℕ) (u : Seq) : Seq :=
  ⟨fun n => if tailPred N n then u n else 0, by
    refine memℓp_gen' (C := ‖u‖) fun s => ?_
    apply le_trans _ (seq_finite u s)
    apply sum_le_sum
    intro n _
    split <;> simp [Real.norm_eq_abs]⟩

theorem projectTail_le (N : ℕ) (u : Seq) : ‖projectTail N u‖ ≤ ‖u‖ := by
  apply seq_norm_le
  intro L
  apply le_trans _ (mass_le L u)
  apply sum_le_sum
  intro n _
  change |if tailPred N n then u n else (0:ℝ)| ≤ _
  split <;> simp

def tail (N : ℕ) : Seq →L[ℝ] Seq :=
  LinearMap.mkContinuous
    { toFun := projectTail N
      map_add' := by
        intro u v
        apply lp.ext
        funext n
        change (if tailPred N n then u n + v n else 0) =
          (if tailPred N n then u n else 0) + (if tailPred N n then v n else 0)
        split <;> simp
      map_smul' := by
        intro r u
        apply lp.ext
        funext n
        change (if tailPred N n then r * u n else 0) = r * (if tailPred N n then u n else 0)
        split <;> simp }
    1 (fun u => by rw [one_mul]; exact projectTail_le _ _)

theorem tail_apply (N n : ℕ) (u : Seq) :
    tail N u n = if tailPred N n then u n else 0 := rfl
theorem tail_le (N : ℕ) (u : Seq) : ‖tail N u‖ ≤ ‖u‖ := projectTail_le _ _
theorem tail_below {N n : ℕ} (h : n ≤ Y N) (u : Seq) : tail N u n = 0 := by
  simp [tail_apply, tailPred, not_lt.mpr h]
theorem tail_supported (N : ℕ) (u : Seq) : PrimeSupport (tail N u) := by
  intro n h
  simp [tail_apply,tailPred,h]

def negBlock (S : Finset ℕ) : Seq :=
  ⟨fun n => if n ∈ S then -wt n else 0, by
    refine memℓp_gen' (C := ∑ p ∈ S, wt p) fun s => ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    have he : ∀ n : ℕ, |if n ∈ S then -wt n else 0| = if n ∈ S then wt n else 0 := by
      intro n
      split <;> simp [abs_of_nonneg (wt_nonneg n)]
    simp_rw [he, ← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun p _ _ => wt_nonneg p)⟩

theorem negBlock_apply (S : Finset ℕ) (n : ℕ) :
    negBlock S n = if n ∈ S then -wt n else 0 := rfl

theorem negBlock_le (S : Finset ℕ) : ‖negBlock S‖ ≤ ∑ p ∈ S, wt p := by
  apply seq_norm_le
  intro L
  have he (n : ℕ) : |negBlock S n| = if n ∈ S then wt n else 0 := by
    rw [negBlock_apply]
    split <;> simp [abs_of_nonneg (wt_nonneg n)]
  unfold mass
  simp_rw [he, ← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun p _ _ => wt_nonneg p)

theorem negBlock_small : ∀ᶠ N : ℕ in atTop, ∀ S, Block N S → ‖negBlock S‖ ≤ 1/40 := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^(-(3/5:ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/5)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/40)),
    eventually_ge_atTop (1:ℕ)] with N hN hn
  exact fun S b => (negBlock_le S).trans ((b.weight_bound hn).trans hN.le)

def eulerC (N : ℕ) (S : Finset ℕ) (u : Seq) := negBlock S + tail N u
def tailCoord (N : ℕ) (p : Nat.Primes) (u : Seq) := (tail N u) p / wt p

variable {N : ℕ} {S : Finset ℕ} {u : Seq}
theorem eulerC_prime (b : Block N S) (u : Seq) : PrimeSupport (eulerC N S u) := by
  intro n hn
  have h : n ∉ S := fun hs => hn (b.2 n hs).1
  change negBlock S n + tail N u n = _
  rw [tail_supported N u n hn,negBlock_apply,if_neg h,add_zero]

theorem eulerC_bound (hv : ‖negBlock S‖ ≤ 1/40) (hu : ‖u‖ ≤ 1/10) :
    ‖eulerC N S u‖ ≤ 1/8 := by
  exact (norm_add_le _ _).trans (by linarith [tail_le N u])

theorem eulerC_lip (N : ℕ) (S : Finset ℕ) (u v : Seq) :
    ‖eulerC N S u - eulerC N S v‖ ≤ ‖u-v‖ := by
  rw [eulerC,eulerC,add_sub_add_left_eq_sub, ← map_sub]
  exact tail_le _ _

theorem eulerC_param (b : Block N S) (hN : 2 ≤ N) (u : Seq) (p : Nat.Primes) :
    eulerC N S u p / wt p =
      if (p:ℕ) ∈ S then -1 else if Y N < (p:ℕ) then tailCoord N p u else 0 := by
  change (negBlock S p + tail N u p) / wt p = _
  rw [negBlock_apply]
  by_cases hp : (p:ℕ) ∈ S
  · rw [if_pos hp,if_pos hp,tail_below (b.separation hN hp hp).1.le,
      add_zero,neg_div,div_self (wt_pos p.2.pos).ne']
  rw [if_neg hp,if_neg hp,zero_add]
  split
  · rfl
  · rename_i h
    rw [tail_below (not_lt.mp h),zero_div]

theorem eulerC_recipe (b : Block N S) (hN : 2 ≤ N) (hv : ‖negBlock S‖ ≤ 1/40)
    (hu : ‖u‖ ≤ 1/10) :
    Recipe (readSeq (delta1 + (negBlock S + EulerU (eulerC N S u)) + tail N u))
      (fun p => if (p:ℕ) ∈ S then -1 else if Y N < (p:ℕ) then tailCoord N p u else 0) := by
  have he : delta1 + (negBlock S + EulerU (eulerC N S u)) + tail N u =
      delta1 + eulerC N S u + EulerU (eulerC N S u) := by unfold eulerC; abel
  rw [he, EulerU_coeffs _ (eulerC_bound hv hu) (eulerC_prime b u)]
  simp_rw [← eulerC_param b hN u]
  exact raw_recipe _

end SelbergZeros
end

/-! ## SelbergZeros/Radial.lean -/

/-! Supply the concrete §3 construction to the main argument. What is required
of the radial operators is independent of the block of negative coefficients. -/
noncomputable section
namespace SelbergZeros
open Filter Finset

structure Radial (N : ℕ) (E H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup H] [Module ℝ H] where
  V : Seq →L[ℝ] E
  D : E →L[ℝ] Seq
  K : E →L[ℝ] E
  V_le : ∀ x, ‖V x‖ ≤ ‖x‖
  D_le : ∀ μ, ‖D μ‖ ≤ ‖μ‖
  K_le : ∀ μ, ‖K μ‖ ≤ (1/64 : ℝ) * ‖μ‖
  De : D (V delta1) = 0
  J : E →ₗ[ℝ] H
  fourier : H →ₗ[ℝ] H
  invol : ∀ h, fourier (fourier h) = h
  kernel : ∀ μ, J (K μ) = fourier (J (μ - V (tail N (D μ))))
  atom : ∀ p μ, |tailCoord N p (-D μ)| ≤ (63/128 : ℝ) * ‖μ‖
  gaussian : ∀ x, fourier (J (V x)) = J (V x) →
    ∀ t : ℝ, 0 < t → theta (logQ N) (readSeq x) (1/t) =
      (↑(t ^ weight) : ℂ) * theta (logQ N) (readSeq x) t

variable {N : ℕ} {S : Finset ℕ} {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup H] [Module ℝ H] (R : Radial N E H)

def Radial.correction (b : Block N S) (hv : ‖negBlock S‖ ≤ 1/40) :
    Correction Seq Seq E where
  V := R.V
  D := R.D
  K := R.K
  i := tail N
  e := delta1
  v := negBlock S
  U u := EulerU (eulerC N S u)
  V_le := R.V_le
  D_le := R.D_le
  K_le := R.K_le
  i_le := tail_le N
  e_le := delta1_norm.le
  De := R.De
  v_le := hv
  U_le u hu := EulerU_bound _ (eulerC_bound hv hu) (eulerC_prime b u)
  U_lip u w hu hw :=
    (EulerU_lip _ _ (eulerC_bound hv hu) (eulerC_bound hv hw)
      (eulerC_prime b u) (eulerC_prime b w)).trans
        (mul_le_mul_of_nonneg_left (eulerC_lip N S u w) (by norm_num))

def Radial.realization (b : Block N S) (hN : 2 ≤ N) (hv : ‖negBlock S‖ ≤ 1/40) :
    Realization N S (R.correction b hv) H where
  read := readSeq
  coord := tailCoord N
  J := R.J
  fourier := R.fourier
  invol := R.invol
  kernel := R.kernel
  atom := R.atom
  recipe _ hu := eulerC_recipe b hN hv hu
  gaussian := R.gaussian

/-- An estimate on every test vector. Only the identity for the full Mellin transform
requires theta symmetry. Both analytic bounds are independent of the Euler product. -/
def Radial.Cut (M : ℝ) : Prop :=
  ∀ s ∈ box, ∃ G : E →L[ℝ] ℂ,
    (∀ x, ThetaInput (logQ N) (readSeq x) → Ramanujan (readSeq x) →
      G (R.V x) = function (logQ N) (readSeq x) s) ∧
    ‖G‖ * ‖R.K‖ ≤ M * err N (25-50*s.re) ∧
    ∀ x, ‖G (R.V x - R.V (tail N (R.D (R.V x)))) - cutSum N (readSeq x) s‖ ≤
      M * err N (10-25*s.re) * ‖x‖

theorem Radial.implements [CompleteSpace E] {M : ℝ} (hm : 0 < M) (hc : R.Cut M)
    (b : Block N S) (hN : 2 ≤ N) (hv : ‖negBlock S‖ ≤ 1/40) : Implements N S (2*M) := by
  let C := R.correction b hv
  let A := R.realization b hN hv
  refine ⟨Seq,Seq,E,H, inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,C,A,?_⟩
  intro u hu he s hs
  obtain ⟨G,hG,hk,ht⟩ := hc s hs
  have hr : Recipe (readSeq (C.coeff u)) (A.param u) := A.recipe u hu
  have ha := (hr.arithmetic (A.param_bound u hu he)).growth
  have hθ := makeThetaInput hr.zero hr.reals ha (A.gaussian _ (A.invariant u he))
  refine ⟨G, hG _ hθ ha, hk.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by unfold err; positivity)
  have heq : cutSum N (readSeq (C.coeff u)) s = cutSum N (readSeq (C.seed u)) s := by
    unfold cutSum
    congr 1
    apply sum_congr rfl
    intro n hn
    change readSeq (C.seed u + tail N u) n * _ = _
    rw [read_add, show readSeq (tail N u) n = 0 by
      rw [readSeq,tail_below (mem_Ico.mp hn).2.le]; simp, add_zero]
  change ‖G (R.V (C.seed u) - R.V (tail N (R.D (R.V (C.seed u))))) -
    cutSum N (readSeq (C.coeff u)) s‖ ≤ _
  rw [heq]
  apply (ht _).trans
  have hb : ‖C.seed u‖ ≤ 2 := by linarith [C.seed_bound u hu]
  refine (mul_le_mul_of_nonneg_left hb (by unfold err; positivity)).trans_eq ?_
  ring

def RadialTask : Prop :=
  ShortIntervalPrimes → ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop,
    ∃ (E H : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : AddCommGroup H) (_ : Module ℝ H) (r : Radial N E H), r.Cut M

theorem construction_of_radial (h : RadialTask) : ConstructionTask := by
  intro primes
  obtain ⟨M,hm,hM⟩ := h primes
  refine ⟨2*M,by positivity,?_⟩
  filter_upwards [hM,negBlock_small,eventually_ge_atTop (2:ℕ)] with N h hS hN
  obtain ⟨E,H,nE,vE,cE,nH,vH,r,hr⟩ := h
  exact fun S b => r.implements hm hr b.1 hN (hS S b.1)

theorem theorem11_of_radial (p : ShortIntervalPrimes) (h : RadialTask) : Theorem11 :=
  theorem11_of_inputs p (construction_of_radial h)

end SelbergZeros
end

/-! ## SelbergZeros/Testing.lean -/

/-! A dual-space implementation of the normalized radial measures.
Only Gaussian test values are needed for the Fourier identity. Bounded functions
allow atomic prime averages to depend discontinuously on the radius. -/
noncomputable section
namespace SelbergZeros
open Finset Filter
open scoped ENNReal

abbrev Test := lp (fun _ : ℝ => ℝ) ∞
abbrev MeasureSpace25 := Test →L[ℝ] ℝ

def testOf (f : ℝ → ℝ) {B : ℝ} (h : ∀ r, |f r| ≤ B) : Test :=
  ⟨f,memℓp_infty ⟨B,by
    rintro _ ⟨r,rfl⟩
    exact (Real.norm_eq_abs _).trans_le (h r)⟩⟩

theorem test_le (f : Test) (r : ℝ) : |f r| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  exact lp.norm_apply_le_norm (by simp) f r

theorem test_norm {f : Test} {B : ℝ} (h : ∀ r, |f r| ≤ B) : ‖f‖ ≤ B :=
  lp.norm_le_of_forall_le ((abs_nonneg _).trans (h 0)) fun r =>
    (Real.norm_eq_abs _).trans_le (h r)

def evalRadius (r : ℝ) : MeasureSpace25 :=
  LinearMap.mkContinuous
    { toFun := fun f : Test => f r
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (fun f => by rw [Real.norm_eq_abs, one_mul]; exact test_le f r)

theorem evalRadius_le (r : ℝ) : ‖evalRadius r‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul,Real.norm_eq_abs]
    exact test_le f r

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {B : ℝ} {a : ℕ → F}

theorem seq_series (h : ∀ n, ‖a n‖ ≤ B) (x : Seq) : Summable (fun n => x n • a n) := by
  refine ((seq_sum x).summable.mul_right B).of_norm_bounded ?_
  intro n
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

def seqMap (a : ℕ → F) {B : ℝ} (h : ∀ n, ‖a n‖ ≤ B) : Seq →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun x : Seq => ∑' n, x n • a n
      map_add' := by
        intro x y
        change ∑' n, (x n + y n) • a n = _
        simp_rw [add_smul]
        exact (seq_series h x).tsum_add (seq_series h y)
      map_smul' := by
        intro r x
        change ∑' n, (r * x n) • a n = r • ∑' n, x n • a n
        simp_rw [mul_smul]
        exact (seq_series h x).tsum_const_smul r }
    B (fun x => by
      rw [mul_comm]
      apply (seq_series h x).hasSum.norm_le_of_bounded ((seq_sum x).mul_right B)
      intro n
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h n) (abs_nonneg _))

theorem seqMap_sum (h : ∀ n, ‖a n‖ ≤ B) (x : Seq) :
    HasSum (fun n => x n • a n) (seqMap a h x) := (seq_series h x).hasSum

theorem seqMap_le (h : ∀ n, ‖a n‖ ≤ B) (x : Seq) :
    ‖seqMap a h x‖ ≤ B * ‖x‖ := by
  rw [mul_comm]
  apply (seqMap_sum h x).norm_le_of_bounded ((seq_sum x).mul_right B)
  intro n
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h n) (abs_nonneg _)

theorem seqMap_single (h : ∀ n, ‖a n‖ ≤ B) (n : ℕ) (v : ℝ) :
    seqMap a h (lp.single 1 n v) = v • a n := by
  have he := seqMap_sum h (lp.single 1 n v)
  exact he.unique ((hasSum_ite_eq n (v • a n)).congr_fun (fun i => by
    by_cases hi : i = n
    · subst i; simp
    · simp [hi]))

def atomN (N n : ℕ) : MeasureSpace25 := if n = 0 then 0 else evalRadius (rNode N n)

theorem atomN_le (N n : ℕ) : ‖atomN N n‖ ≤ 1 := by
  unfold atomN
  split
  · simp
  · exact evalRadius_le _

def radialV (N : ℕ) := seqMap (atomN N) (atomN_le N)

theorem radialV_le (N : ℕ) (x : Seq) : ‖radialV N x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using seqMap_le (atomN_le N) x

theorem radialV_single (N n : ℕ) (v : ℝ) :
    radialV N (lp.single 1 n v) = v • atomN N n := seqMap_single (atomN_le N) n v

theorem radialV_sum (N : ℕ) (x : Seq) (f : Test) :
    HasSum (fun n => x n * atomN N n f) (radialV N x f) := by
  exact (ContinuousLinearMap.apply ℝ ℝ f).hasSum (seqMap_sum (atomN_le N) x)

theorem radialV_one (N : ℕ) : radialV N delta1 = evalRadius (rNode N 1) := by
  rw [delta1, radialV_single, one_smul, atomN, if_neg one_ne_zero]

/-- Transpose of a bounded family of functionals. -/
def transposeTest (k : ℝ → MeasureSpace25) {b : ℝ} (hk : ∀ r, ‖k r‖ ≤ b) :
    Test →L[ℝ] Test :=
  LinearMap.mkContinuous
    { toFun := fun f => testOf (fun r => k r f) (B := b * ‖f‖)
        (fun r => (Real.norm_eq_abs _).symm.trans_le ((k r).le_of_opNorm_le (hk r) f))
      map_add' := by
        intro f g
        apply lp.ext
        funext r
        exact map_add (k r) f g
      map_smul' := by
        intro a f
        apply lp.ext
        funext r
        exact map_smul (k r) a f }
    b fun f => test_norm fun r =>
      (Real.norm_eq_abs _).symm.trans_le ((k r).le_of_opNorm_le (hk r) f)

def radialK (k : ℝ → MeasureSpace25) {b : ℝ} (hk : ∀ r, ‖k r‖ ≤ b) :
    MeasureSpace25 →L[ℝ] MeasureSpace25 :=
  LinearMap.mkContinuous
    { toFun := fun μ => μ.comp (transposeTest k hk)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    b (fun μ => by
      rw [mul_comm]
      refine (μ.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hk 0)) ?_
      exact fun f => test_norm fun r =>
        (Real.norm_eq_abs _).symm.trans_le ((k r).le_of_opNorm_le (hk r) f))

theorem radialK_norm {k : ℝ → MeasureSpace25} {b : ℝ} (hk : ∀ r, ‖k r‖ ≤ b) :
    ‖radialK k hk‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hk 0))
  intro μ
  rw [mul_comm]
  refine (μ.opNorm_comp_le (transposeTest k hk)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hk 0))
  exact fun f => test_norm fun r =>
    (Real.norm_eq_abs _).symm.trans_le ((k r).le_of_opNorm_le (hk r) f)

end SelbergZeros
end

/-! ## SelbergZeros/Averaging.lean -/

/-! The transpose of the normalized prime averages of §2.1, with values in ℓ¹. -/
noncomputable section
namespace SelbergZeros
open Finset Filter

def columnTest (a : ℝ → Seq) (ha : ∀ r, ‖a r‖ ≤ 1) (p : ℕ) : Test :=
  testOf (fun r => a r p) (B := 1) (fun r =>
    (Real.norm_eq_abs _).symm.trans_le ((lp.norm_apply_le_norm (by simp) (a r) p).trans (ha r)))

private def polarity (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
private theorem polarity_mul (x : ℝ) : polarity x * x = |x| := by
  unfold polarity
  split
  · rw [one_mul, abs_of_nonneg (by assumption)]
  · rw [neg_one_mul, abs_of_neg (by linarith)]
private theorem abs_polarity (x : ℝ) : |polarity x| = 1 := by unfold polarity; split <;> norm_num

variable {a : ℝ → Seq} (ha : ∀ r, ‖a r‖ ≤ 1)

theorem column_mass (μ : MeasureSpace25) (L : ℕ) :
    mass L (fun p => μ (columnTest a ha p)) ≤ ‖μ‖ := by
  let c (p : ℕ) := polarity (μ (columnTest a ha p))
  let t := ∑ p ∈ range L, c p • columnTest a ha p
  have ht : ‖t‖ ≤ 1 := by
    apply test_norm
    intro r
    change |evalRadius r t| ≤ _
    unfold t
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    simp only [abs_mul, c, abs_polarity, one_mul]
    exact (seq_finite (a r) (range L)).trans (ha r)
  have he : mass L (fun p => μ (columnTest a ha p)) = μ t := by
    unfold t mass
    rw [map_sum]
    simp only [map_smul, smul_eq_mul,c,polarity_mul]
  rw [he]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le ((μ.le_opNorm t).trans
    (mul_le_of_le_one_right (norm_nonneg _) ht)))

def primeD (a : ℝ → Seq) (ha : ∀ r, ‖a r‖ ≤ 1) : MeasureSpace25 →L[ℝ] Seq :=
  LinearMap.mkContinuous
    { toFun := fun μ => (⟨fun p => μ (columnTest a ha p),mem_of_mass (column_mass ha μ)⟩ : Seq)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (fun μ => by rw [one_mul]; exact seq_norm_le (column_mass ha μ))

theorem primeD_apply (μ : MeasureSpace25) (n : ℕ) :
    primeD a ha μ n = μ (columnTest a ha n) := rfl
theorem primeD_le (μ : MeasureSpace25) : ‖primeD a ha μ‖ ≤ ‖μ‖ :=
  seq_norm_le (column_mass ha μ)

@[simp] theorem primeD_eval (r : ℝ) : primeD a ha (evalRadius r) = a r := lp.ext (funext fun _ => rfl)

theorem primeD_tail {N : ℕ} (ht : ∀ r n, ¬tailPred N n → a r n = 0)
    (μ : MeasureSpace25) : tail N (primeD a ha μ) = primeD a ha μ := by
  apply lp.ext
  funext n
  rw [tail_apply]
  split
  · rfl
  · rename_i hn
    have hz : columnTest a ha n = 0 := lp.ext (funext fun r => ht r n hn)
    rw [primeD_apply,hz,map_zero]

theorem primeD_atom {N : ℕ} (hb : ∀ r n, |a r n| ≤ (63/128:ℝ) * wt n)
    (p : Nat.Primes) (μ : MeasureSpace25) :
    |tailCoord N p (-primeD a ha μ)| ≤ (63/128:ℝ)*‖μ‖ := by
  have hw := wt_pos p.2.pos
  rw [tailCoord,tail_apply]
  split
  · change |-(μ (columnTest a ha p)) / wt p| ≤ _
    rw [abs_div,abs_neg,abs_of_pos hw, div_le_iff₀ hw]
    have hn : ‖columnTest a ha p‖ ≤ (63/128:ℝ) * wt p := test_norm (fun r => hb r p)
    exact (Real.norm_eq_abs _).symm.trans_le ((μ.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (by ring)))
  · rw [zero_div,abs_zero]
    positivity

end SelbergZeros
end

/-! ## SelbergZeros/Pairing.lean -/

/-! A Gaussian tends to zero at infinity. This permits testing the transpose
of the prime averages by uniform convergence of the column series. -/
noncomputable section
namespace SelbergZeros
open Finset Filter

variable {a : ℝ → Seq} (ha : ∀ r, ‖a r‖ ≤ 1) {N : ℕ}

def averagedTest (N : ℕ) (a : ℝ → Seq) (ha : ∀ r, ‖a r‖ ≤ 1) (f : Test) : Test :=
  testOf (fun r => radialV N (a r) f) (B := ‖f‖)
    (fun r => (Real.norm_eq_abs _).symm.trans_le (((radialV N (a r)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((radialV_le N (a r)).trans (ha r)))))

theorem test_remainder (N : ℕ) (x : Seq) (f : Test) (s : Finset ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ n ∉ s, |atomN N n f| ≤ ε) :
    |(∑ n ∈ s, x n * atomN N n f) - radialV N x f| ≤ ε*‖x‖ := by
  let g (n : ℕ) := if n ∈ s then x n * atomN N n f else 0
  have hg : HasSum g (∑ n ∈ s, x n * atomN N n f) := by
    have e : ∑ n ∈ s, g n = ∑ n ∈ s, x n * atomN N n f := sum_congr rfl fun n hn => if_pos hn
    rw [← e]
    exact hasSum_sum_of_ne_finset_zero fun n hn => if_neg hn
  rw [← Real.norm_eq_abs, mul_comm]
  apply (hg.sub (radialV_sum N x f)).norm_le_of_bounded ((seq_sum x).mul_right ε)
  intro n
  unfold g
  split
  · rw [sub_self,norm_zero]
    exact mul_nonneg (abs_nonneg _) he
  · rename_i hn
    rw [zero_sub,norm_neg,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (h n hn) (abs_nonneg _)

theorem averaged_sum {f : Test} (hf : Tendsto (fun n => atomN N n f) atTop (nhds 0)) :
    HasSum (fun p => (atomN N p f) • columnTest a ha p) (averagedTest N a ha f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' := half_pos he
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hf) _ he')
  filter_upwards [eventually_ge_atTop (range L)] with s hs
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (test_norm (B := ε/2) ?_) (half_lt_self he)
  intro r
  change |evalRadius r (∑ n ∈ s, (atomN N n f) • columnTest a ha n) -
    radialV N (a r) f| ≤ _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  have hev : ∀ n, evalRadius r (columnTest a ha n) = a r n := fun _ => rfl
  simp_rw [hev, mul_comm (atomN N _ f)]
  refine (test_remainder _ _ _ _ he'.le (fun n hn => ?_)).trans
    (mul_le_of_le_one_right he'.le (ha r))
  have hl : L ≤ n := le_of_not_gt fun h => hn (hs (mem_range.mpr h))
  simpa [Real.dist_eq] using (hL n hl).le

theorem primeD_pairing (μ : MeasureSpace25) {f : Test}
    (hf : Tendsto (fun n => atomN N n f) atTop (nhds 0)) :
    μ (averagedTest N a ha f) = radialV N (primeD a ha μ) f := by
  have h := μ.hasSum (averaged_sum ha hf)
  apply HasSum.unique h
  apply (radialV_sum _ _ _).congr_fun
  intro n
  rw [primeD_apply, map_smul,smul_eq_mul,mul_comm]

end SelbergZeros
end

/-! ## SelbergZeros/GaussianTests.lean -/

/-! Gaussian pairing for the normalized measure representation.
The Fourier involution here is its action on Gaussian tests. -/
noncomputable section
namespace SelbergZeros
open Filter Finset

abbrev Time := { t : ℝ // 0 < t }
abbrev GaussValues := Time → ℝ
def reciprocalTime (t : Time) : Time := ⟨(t:ℝ)⁻¹, inv_pos.mpr t.2⟩

@[simp] theorem reciprocalTime_twice (t : Time) : reciprocalTime (reciprocalTime t) = t :=
  Subtype.ext (inv_inv _)

def gaussFourier : GaussValues →ₗ[ℝ] GaussValues where
  toFun h t := ((t:ℝ)^weight)⁻¹ * h (reciprocalTime t)
  map_add' := by intro f g; funext t; simp [mul_add]
  map_smul' := by intro c f; funext t; simp; ring

theorem gauss_invol (f : GaussValues) : gaussFourier (gaussFourier f) = f := by
  funext t
  change ((t:ℝ)^weight)⁻¹ * (((reciprocalTime t : ℝ)^weight)⁻¹ *
    f (reciprocalTime (reciprocalTime t))) = _
  rw [reciprocalTime_twice, show (reciprocalTime t : ℝ) = (t:ℝ)⁻¹ from rfl,
    Real.inv_rpow t.2.le, inv_inv, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos t.2 weight).ne']

def testGaussFn (t : Time) (r : ℝ) :=
  if 0 < r then r^15 * Real.exp (-Real.pi * (t:ℝ) * r^2) else 0

theorem testGauss_zero (t : Time) :
    Tendsto (testGaussFn t) atTop (nhds 0) := by
  have hc := mul_pos Real.pi_pos t.2
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (15/2) _ hc).comp
    (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [Function.comp_apply, testGaussFn, if_pos hr, ← Real.rpow_natCast_mul hr.le,
    ← neg_mul]
  norm_num

theorem testGauss_bound (t : Time) : ∃ B, ∀ r, |testGaussFn t r| ≤ B := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((testGauss_zero t).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨max 1 (L^15),fun r => ?_⟩
  by_cases hr : 0 < r
  · have hpos : 0 ≤ testGaussFn t r := by rw [testGaussFn,if_pos hr]; positivity
    rw [abs_of_nonneg hpos]
    rcases le_total L r with h|h
    · exact (hL r h).le.trans (le_max_left _ _)
    · rw [testGaussFn,if_pos hr]
      refine le_trans ?_ (le_max_right _ _)
      refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans
        (pow_le_pow_left₀ hr.le h _)
      rw [neg_mul, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (mul_pos Real.pi_pos t.2).le (sq_nonneg _))
  · rw [testGaussFn,if_neg hr,abs_zero]
    exact zero_le_one.trans (le_max_left _ _)

def gaussTest (t : Time) : Test := testOf _ (testGauss_bound t).choose_spec
theorem gauss_pos (t : Time) {r : ℝ} (hr : 0 < r) :
    gaussTest t r = r^15 * Real.exp (-Real.pi * (t:ℝ) * r^2) := if_pos hr
theorem gauss_nonpos (t : Time) {r : ℝ} (hr : r ≤ 0) :
    gaussTest t r = 0 := if_neg (not_lt.mpr hr)

def gaussJ : MeasureSpace25 →ₗ[ℝ] GaussValues where
  toFun μ t := μ (gaussTest t)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable {N n : ℕ}

theorem rNode_pos (hN : 0 < N) (hn : 0 < n) : 0 < rNode N n := by unfold rNode; positivity

theorem node_weight (N n : ℕ) :
    (rNode N n)^15 = (wt n)⁻¹ / (N:ℝ)^30 := by
  rw [rNode, div_pow, wt, Real.rpow_neg (Nat.cast_nonneg _), inv_inv,
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _), ← pow_mul]
  norm_num

theorem node_tends (hN : 0 < N) : Tendsto (rNode N) atTop atTop := by
  exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/25)).comp
    tendsto_natCast_atTop_atTop).atTop_div_const (by positivity : 0 < (N:ℝ)^2)

theorem gauss_atom_tends (hN : 0 < N) (t : Time) :
    Tendsto (fun n => atomN N n (gaussTest t)) atTop (nhds 0) := by
  apply ((testGauss_zero t).comp (node_tends hN)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [atomN, if_neg hn.ne']
  rfl

theorem theta_as_pair (hN : 0 < N) (x : Seq) (t : Time) :
    theta (logQ N) (readSeq x) t = ((N:ℝ)^30 * gaussJ (radialV N x) t : ℝ) := by
  unfold theta
  apply HasSum.tsum_eq
  have hh := Complex.ofRealCLM.hasSum ((radialV_sum N x (gaussTest t)).mul_left ((N:ℝ)^30))
  refine hh.congr_fun (fun n => ?_)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [atomN]
  rw [atomN,if_neg hn.ne', rate_node hn hN, readSeq]
  change _ = ((↑((N:ℝ)^30 * (x n * gaussTest t (rNode N n)))) : ℂ)
  rw [gauss_pos _ (rNode_pos hN hn), show -Real.pi * (t:ℝ) * (rNode N n)^2 =
    -(Real.pi * (rNode N n)^2) * (t:ℝ) by ring, node_weight, ← Complex.ofReal_mul]
  congr 1
  have hc := wt_pos hn
  have hnp : (0:ℝ) < N := by exact_mod_cast hN
  field_simp

theorem theta_of_invariant (hN : 0 < N) (x : Seq)
    (hi : gaussFourier (gaussJ (radialV N x)) = gaussJ (radialV N x)) (t : ℝ) (ht : 0 < t) :
    theta (logQ N) (readSeq x) (1/t) = (↑(t ^ weight) : ℂ) * theta (logQ N) (readSeq x) t := by
  let T : Time := ⟨t,ht⟩
  have hh := congrFun hi T
  change (t ^ weight)⁻¹ * gaussJ (radialV N x) (reciprocalTime T) = gaussJ (radialV N x) T at hh
  have he := congrArg (fun z : ℝ => t^weight * z) hh
  dsimp only at he
  rw [mul_inv_cancel_left₀ (Real.rpow_pos_of_pos ht weight).ne'] at he
  rw [one_div]
  change theta _ _ (reciprocalTime T) = _ * theta _ _ T
  rw [theta_as_pair hN _ (reciprocalTime T), theta_as_pair hN _ T, he, ← Complex.ofReal_mul]
  congr 1
  ring

end SelbergZeros
end

/-! ## SelbergZeros/Windows.lean -/

/-! Equations (1) and (2) at all real radii. The windows are chosen simultaneously
for each large N. We average over every prime in the window. -/
noncomputable section
namespace SelbergZeros
open Finset Filter

def position (N : ℕ) (r : ℝ) : ℝ := ((N:ℝ)^2*r)^25

theorem node_position {N : ℕ} (hN : 0 < N) (n : ℕ) :
    position N (rNode N n) = n := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [position,rNode, mul_div_cancel₀ _ (by positivity), ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem position_strict {N : ℕ} (hN : 0 < N) : StrictMono (position N) := by
  have h : Odd 25 := by decide
  intro r s hrs
  exact h.strictMono_pow (mul_lt_mul_of_pos_left hrs (by positivity : 0 < (N:ℝ)^2))

theorem node_cutoff {N : ℕ} (hN : 0 < N) (n : ℕ) :
    rNode N n < R N ↔ n < Y N := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have he : position N (R N) = (N:ℝ)^25 := by
    unfold position R
    rw [sq, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
  rw [← (position_strict hN).lt_iff_lt, node_position hN, he]
  unfold Y
  exact_mod_cast Iff.rfl

theorem position_ge {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : R N ≤ r) :
    (N:ℝ)^25 ≤ position N r := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have h := (position_strict hN).monotone hr
  simpa only [R,position,sq,mul_assoc,mul_inv_cancel₀ hn.ne',mul_one] using h

/-- All primes in the half-open interval of equation (1). -/
def primesNear (x : ℝ) : Finset ℕ := by
  classical
  exact (range (⌊x + x^(4/5:ℝ)⌋₊+1)).filter (InWindow x)

theorem mem_primesNear {x : ℝ} {p : ℕ} : p ∈ primesNear x ↔ InWindow x p := by
  classical
  rw [primesNear,mem_filter]
  exact ⟨And.right, fun h => ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.2.2)),h⟩⟩

def window (N : ℕ) (r : ℝ) := if r < R N then ∅ else primesNear (position N r)
theorem window_node {N : ℕ} (hN : 0 < N) {n : ℕ} (hn : Y N ≤ n) :
    window N (rNode N n) = primesNear (n:ℝ) := by
  rw [window, if_neg (mt (node_cutoff hN _).mp hn.not_gt), node_position hN]

structure Enough (N : ℕ) : Prop where
  large : 2 ≤ N
  count : ∀ x : ℝ, (N:ℝ)^25 ≤ x → 4*x^(3/5:ℝ) ≤ (primesNear x).card

theorem ShortIntervalPrimes.enough (h : ShortIntervalPrimes) :
    ∀ᶠ N : ℕ in atTop, Enough N := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually
    (eventually_ge_atTop (4:ℝ))
  have hg : Tendsto (fun n : ℕ => (n:ℝ)^25) atTop atTop :=
    (tendsto_pow_atTop (by decide : 25 ≠ 0)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X,hX⟩ := eventually_atTop.1 (h.many.and (ht.and (eventually_gt_atTop (0:ℝ))))
  filter_upwards [hg.eventually (eventually_ge_atTop X),eventually_ge_atTop (2:ℕ)] with N hN hn
  refine ⟨hn, fun x hx => ?_⟩
  obtain ⟨⟨S,hS,hs⟩,hp,h0⟩ := hX x (le_trans hN hx)
  have hc : S ⊆ primesNear x := fun p h => mem_primesNear.mpr (hS p h)
  calc
    _ ≤ x^(1/10:ℝ)*x^(3/5:ℝ) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = x^(7/10:ℝ) := by rw [← Real.rpow_add h0]; norm_num
    _ ≤ _ := hs.trans (by exact_mod_cast card_le_card hc)

namespace Enough
variable {N : ℕ} (h : Enough N) {r : ℝ} {p : ℕ}

include h

theorem pos : 0 < N := by have := h.large; omega
theorem cast_pos : 0 < (N:ℝ) := by exact_mod_cast h.pos
theorem r_pos : 0 < R N := inv_pos.mpr h.cast_pos
theorem pos_x (hr : R N ≤ r) : 0 < position N r :=
  lt_of_lt_of_le (pow_pos h.cast_pos _) (position_ge h.pos hr)

theorem window_count (hr : R N ≤ r) :
    4*((N:ℝ)^2*r)^15 ≤ (window N r).card := by
  have hp := h.r_pos.trans_le hr
  have hl := h.count _ (position_ge h.pos hr)
  rw [window, if_neg hr.not_gt]
  unfold position at hl
  rw [← Real.rpow_natCast_mul (by positivity), show (↑(25:ℕ):ℝ) * (3/5) = 15 by norm_num] at hl
  norm_num at hl
  exact hl

theorem window_pos (hr : R N ≤ r) : (0:ℝ) < (window N r).card := by
  have hp := h.r_pos.trans_le hr
  have hn := h.cast_pos
  exact lt_of_lt_of_le (by positivity) (h.window_count hr)

omit h in
theorem window_info (hp : p ∈ window N r) : R N ≤ r ∧ InWindow (position N r) p := by
  unfold window at hp
  split at hp
  · simp at hp
  · exact ⟨le_of_not_gt (by assumption),mem_primesNear.mp hp⟩

theorem above (hp : p ∈ window N r) : tailPred N p := by
  obtain ⟨hr,hp',hx,_⟩ := window_info hp
  refine ⟨hp',?_⟩
  unfold Y
  exact_mod_cast (position_ge h.pos hr).trans_lt hx

theorem node_shift (hp : p ∈ window N r) :
    r ≤ rNode N p ∧ rNode N p - r ≤ r * (position N r)^(-(1/5:ℝ)) := by
  obtain ⟨hr,_,hlo,hhi⟩ := window_info hp
  have hx := h.pos_x hr
  have h0 := h.r_pos.trans_le hr
  have h1 : 1 ≤ (p:ℝ) / position N r := (one_le_div hx).mpr hlo.le
  have h2 : (p:ℝ) / position N r ≤ 1 + (position N r)^(-(1/5:ℝ)) := by
    rw [div_le_iff₀ hx,add_mul,one_mul,← Real.rpow_add_one hx.ne']
    norm_num
    exact hhi
  have h3 : rNode N p = r * (((p:ℝ) / position N r)^(1/25:ℝ)) := by
    have hn := h.cast_pos
    rw [rNode,Real.div_rpow (by positivity) hx.le,position,
      ← Real.rpow_natCast_mul (by positivity), show (↑(25:ℕ):ℝ)*(1/25)=1 by norm_num,
      Real.rpow_one]
    field_simp
  rw [h3]
  refine ⟨le_mul_of_one_le_right h0.le (Real.one_le_rpow h1 (by norm_num)),?_⟩
  have h4 := Real.rpow_le_rpow_of_exponent_le h1 (show (1/25:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at h4
  linarith [mul_le_mul_of_nonneg_left (h4.trans h2) h0.le]

end Enough
end SelbergZeros
end

/-! ## SelbergZeros/PrimeColumns.lean -/

/-! The operator D of §2 on the normalized radial dual. -/
noncomputable section
namespace SelbergZeros
open Finset Filter

def columnScale (N : ℕ) (r : ℝ) : ℝ := ((N:ℝ)^2*r)^15 / (window N r).card

def column (N : ℕ) (r : ℝ) : Seq :=
  ⟨fun p => if p ∈ window N r then columnScale N r * wt p else 0, by
    refine memℓp_gen' (C := ∑ p ∈ window N r, |columnScale N r * wt p|) fun s => ?_
    simp only [ENNReal.toReal_one,Real.rpow_one,Real.norm_eq_abs]
    have he (p : ℕ) : |if p ∈ window N r then columnScale N r * wt p else (0:ℝ)| =
        if p ∈ window N r then |columnScale N r * wt p| else 0 := by split <;> simp
    simp_rw [he, ← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun p _ _ => abs_nonneg _)⟩

theorem column_apply (N p : ℕ) (r : ℝ) :
    column N r p = if p ∈ window N r then columnScale N r * wt p else 0 := rfl
theorem column_below {N : ℕ} {r : ℝ} (hr : r < R N) : column N r = 0 := by
  apply lp.ext
  funext p
  simp [column_apply,window,hr]

theorem column_pair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (N : ℕ) (r : ℝ) (L : MeasureSpace25 →L[ℝ] F) :
    L (radialV N (column N r)) =
      ∑ p ∈ window N r, (columnScale N r * wt p) • L (atomN N p) := by
  have hh := L.hasSum (seqMap_sum (atomN_le N) (column N r))
  have hz : ∀ n ∉ window N r, L (column N r n • atomN N n) = 0 := by
    intro n hn
    simp [column_apply,hn]
  refine hh.unique ?_
  have he : (∑ p ∈ window N r, L (column N r p • atomN N p)) =
      ∑ p ∈ window N r, (columnScale N r * wt p) • L (atomN N p) := by
    apply sum_congr rfl
    intro p hp
    rw [column_apply,if_pos hp,map_smul]
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero hz

namespace Enough
variable {N : ℕ} (h : Enough N) {r : ℝ} {p : ℕ}
include h

theorem scale_bound (hr : R N ≤ r) : 0 ≤ columnScale N r ∧ columnScale N r ≤ 1/4 := by
  have hpos := h.window_pos hr
  have h0 := h.r_pos.trans_le hr
  unfold columnScale
  exact ⟨by positivity, (div_le_iff₀ hpos).mpr (by linarith [h.window_count hr])⟩

theorem column_atom (r : ℝ) (p : ℕ) :
    |column N r p| ≤ (63/128:ℝ) * wt p := by
  rw [column_apply]
  split
  · rename_i hp
    obtain ⟨h0,h1⟩ := h.scale_bound (window_info hp).1
    rw [abs_of_nonneg (mul_nonneg h0 (wt_nonneg _))]
    exact mul_le_mul_of_nonneg_right (by linarith) (wt_nonneg _)
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (wt_nonneg _)

theorem column_entry (hp : p ∈ window N r) :
    |column N r p| ≤ ((window N r).card:ℝ)⁻¹ := by
  obtain ⟨hr,hp',_⟩ := window_info hp
  have h0 := h.r_pos.trans_le hr
  have hl := (h.node_shift hp).1
  have he : ((N:ℝ)^2 * r)^15 ≤ (wt p)⁻¹ := by
    calc
      _ ≤ ((N:ℝ)^2*rNode N p)^15 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hl (by positivity)) _
      _ = (wt p)⁻¹ := by
        rw [mul_pow,node_weight,←pow_mul]
        have hn := h.cast_pos
        norm_num
        field_simp
  have hw := wt_pos hp'.pos
  rw [column_apply,if_pos hp,abs_of_nonneg (mul_nonneg (h.scale_bound hr).1 hw.le)]
  rw [columnScale,div_mul_eq_mul_div, ← one_div]
  rw [← one_div (wt p)] at he
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hw).mp he) (Nat.cast_nonneg _)

theorem column_le (r : ℝ) : ‖column N r‖ ≤ 1 := by
  by_cases hr : r < R N
  · simp [column_below hr]
  have hw := h.window_pos (le_of_not_gt hr)
  apply seq_norm_le
  intro L
  calc
    _ = ∑ n ∈ (range L).filter (· ∈ window N r), |column N r n| := by
      symm
      exact sum_subset (filter_subset _ _) fun n hn hnot => by
        have hno : n ∉ window N r := fun hp => hnot (mem_filter.mpr ⟨hn,hp⟩)
        simp [column_apply,hno]
    _ ≤ ∑ n ∈ window N r, |column N r n| :=
      sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ _n ∈ window N r, ((window N r).card:ℝ)⁻¹ :=
      sum_le_sum fun _ hp => h.column_entry hp
    _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hw.ne']

theorem column_tail (r : ℝ) (p : ℕ) (ht : ¬tailPred N p) : column N r p = 0 := by
  rw [column_apply,if_neg (fun hp => ht (h.above hp))]

end Enough

def radialD {N : ℕ} (h : Enough N) := primeD (column N) h.column_le

variable {N : ℕ} (h : Enough N)
theorem radialD_le (μ : MeasureSpace25) : ‖radialD h μ‖ ≤ ‖μ‖ := primeD_le h.column_le μ
theorem radialD_tail (μ : MeasureSpace25) : tail N (radialD h μ) = radialD h μ :=
  primeD_tail h.column_le h.column_tail μ
theorem radialD_atom (p : Nat.Primes) (μ : MeasureSpace25) :
    |tailCoord N p (-radialD h μ)| ≤ (63/128:ℝ)*‖μ‖ :=
  primeD_atom h.column_le h.column_atom p μ

theorem radialD_eval (r : ℝ) : radialD h (evalRadius r) = column N r := primeD_eval h.column_le r

theorem radialD_e : radialD h (radialV N delta1) = 0 := by
  have hl : 1 < Y N := one_lt_pow₀ (show 1 < N from h.large) (by decide : (25:ℕ) ≠ 0)
  rw [radialV_one,radialD_eval,column_below ((node_cutoff h.pos _).mpr hl)]

include h in
theorem gauss_average (r : ℝ) (t : Time) :
    radialV N (column N r) (gaussTest t) =
    (r^15 / (window N r).card) *
      ∑ p ∈ window N r, Real.exp (-Real.pi*(t:ℝ)*(rNode N p)^2) := by
  have hh := column_pair N r (ContinuousLinearMap.apply ℝ ℝ (gaussTest t))
  change radialV N (column N r) (gaussTest t) = _ at hh
  rw [hh,mul_sum]
  apply sum_congr rfl
  intro p hp
  have hp0 := (h.above hp).1.pos
  have hw := wt_pos hp0
  have hc := h.window_pos (Enough.window_info hp).1
  have hn := h.cast_pos
  change _ * atomN N p (gaussTest t) = _
  rw [atomN, if_neg hp0.ne']
  change _ * gaussTest t (rNode N p) = _
  rw [gauss_pos _ (rNode_pos h.pos hp0),node_weight, columnScale]
  field_simp

end SelbergZeros
end

/-! ## SelbergZeros/KernelReduction.lean -/

/-! Reduction of Lemma 2.1 to two estimates on one radius and a pair of radii.
The operator is the transpose of the normalized, uniformly bounded columns. -/
noncomputable section
namespace SelbergZeros
open Finset Filter

def reflectedGauss (t : Time) (r : ℝ) : ℝ :=
  ((t:ℝ)^weight)⁻¹ * Real.exp (-Real.pi * (reciprocalTime t:ℝ) * r^2)

structure SphereEstimates (B : ℝ) : Prop where
  positive : 0 < B
  single : ∀ r : ℝ, 0 < r → ∃ k : MeasureSpace25, ‖k‖ ≤ B * r^5 ∧
    ∀ t : Time, k (gaussTest t) = r^15 * reflectedGauss t r
  pair : ∀ r u : ℝ, 0 < r → r ≤ u → u ≤ 2*r →
    ∃ k : MeasureSpace25, ‖k‖ ≤ B * r^4 * (u-r) ∧
      ∀ t : Time, k (gaussTest t) = r^15 * (reflectedGauss t r - reflectedGauss t u)

def response {N : ℕ} (h : Enough N) (r : ℝ) (t : Time) :=
  ((t:ℝ)^weight)⁻¹ * (gaussTest (reciprocalTime t) r -
    averagedTest N (column N) h.column_le (gaussTest (reciprocalTime t)) r)

variable {N : ℕ} {B : ℝ} (h : Enough N)

theorem response_below {r : ℝ} (hr : r < R N) (t : Time) :
    response h r t = if 0 < r then r^15 * reflectedGauss t r else 0 := by
  change _ * (_ - radialV N (column N r) (gaussTest (reciprocalTime t))) = _
  rw [column_below hr, map_zero, ContinuousLinearMap.zero_apply, sub_zero]
  split
  · rename_i h0
    rw [gauss_pos _ h0,reflectedGauss]
    ring
  · rename_i h0
    rw [gauss_nonpos _ (not_lt.mp h0), mul_zero]

theorem response_above {r : ℝ} (hr : R N ≤ r) (t : Time) :
    response h r t = ((window N r).card:ℝ)⁻¹ *
      ∑ p ∈ window N r, r^15 * (reflectedGauss t r - reflectedGauss t (rNode N p)) := by
  have hc := h.window_pos hr
  change _ * (_ - radialV N (column N r) (gaussTest (reciprocalTime t))) = _
  rw [gauss_average h, gauss_pos _ (h.r_pos.trans_le hr)]
  unfold reflectedGauss
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  field_simp

namespace Enough
variable {r : ℝ} {p : ℕ}
include h

theorem upper_radius (hp : p ∈ window N r) : rNode N p ≤ 2*r := by
  have hr := (window_info hp).1
  have h1 : (1:ℝ) ≤ position N r :=
    (one_le_pow₀ (Nat.one_le_cast.mpr h.pos)).trans (position_ge h.pos hr)
  have he := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : -(1/5:ℝ) ≤ 0)
  linarith [(h.node_shift hp).2,mul_le_mul_of_nonneg_left he (h.r_pos.le.trans hr)]

theorem pair_scale (hp : p ∈ window N r) :
    r^4 * (rNode N p - r) ≤ ((N:ℝ)^5)⁻¹ := by
  have hr := h.r_pos.trans_le (window_info hp).1
  have hn := h.cast_pos
  refine (mul_le_mul_of_nonneg_left (h.node_shift hp).2 (by positivity : 0 ≤ r^4)).trans ?_
  rw [position, ← Real.rpow_natCast_mul (by positivity),
    show (↑(25:ℕ):ℝ)*(-(1/5)) = -5 by norm_num,Real.rpow_neg (by positivity)]
  have he : r^4 * (r * ((((N:ℝ)^2*r)^((5:ℕ):ℝ))⁻¹)) = ((N:ℝ)^10)⁻¹ := by
    rw [Real.rpow_natCast]
    field_simp
  rw [show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,he]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr h.pos) (by decide))

end Enough

theorem column_witness (sp : SphereEstimates B) (r : ℝ) :
    ∃ k : MeasureSpace25, ‖k‖ ≤ B * ((N:ℝ)^5)⁻¹ ∧
      ∀ t : Time, k (gaussTest t) = response h r t := by
  have hb := sp.positive
  have hn := h.cast_pos
  by_cases hr : r < R N
  · by_cases h0 : 0 < r
    · obtain ⟨k,hk,hv⟩ := sp.single r h0
      refine ⟨k,hk.trans (mul_le_mul_of_nonneg_left ?_ hb.le),fun t => ?_⟩
      · simpa only [R,inv_pow] using pow_le_pow_left₀ h0.le hr.le 5
      · rw [hv,response_below h hr,if_pos h0]
    · exact ⟨0,by rw [norm_zero]; positivity,fun t => by
        rw [response_below h hr,if_neg h0]; rfl⟩
  have hr' := le_of_not_gt hr
  have hc := h.window_pos hr'
  have h0 := h.r_pos.trans_le hr'
  have haux : ∀ p : ℕ, ∃ k : MeasureSpace25, p ∈ window N r →
      ‖k‖ ≤ B * ((N:ℝ)^5)⁻¹ ∧ ∀ t : Time, k (gaussTest t) =
        r^15 * (reflectedGauss t r - reflectedGauss t (rNode N p)) := by
    intro p
    by_cases hp : p ∈ window N r
    · obtain ⟨k,hk,hv⟩ := sp.pair _ _ h0 (h.node_shift hp).1 (h.upper_radius hp)
      rw [mul_assoc] at hk
      exact ⟨k,fun _ => ⟨hk.trans (mul_le_mul_of_nonneg_left (h.pair_scale hp) hb.le),hv⟩⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose k hk using haux
  refine ⟨((window N r).card:ℝ)⁻¹ • ∑ p ∈ window N r, k p, ?_, ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le (window N r)
      (fun p hp => (hk p hp).1)) (by positivity : (0:ℝ) ≤ ((window N r).card:ℝ)⁻¹)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ hc.ne']
  · intro t
    rw [response_above h hr', ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.sum_apply]
    congr 1
    exact sum_congr rfl fun p hp => (hk p hp).2 t

theorem kernel_involution {k : ℝ → MeasureSpace25} (hk : ∀ r, ‖k r‖ ≤ B)
    (hv : ∀ r t, k r (gaussTest t) = response h r t) (μ : MeasureSpace25) :
    gaussJ (radialK k hk μ) =
      gaussFourier (gaussJ (μ - radialV N (tail N (radialD h μ)))) := by
  rw [radialD_tail]
  funext t
  let f := gaussTest (reciprocalTime t)
  have he : transposeTest k hk (gaussTest t) =
      ((t:ℝ)^weight)⁻¹ • (f - averagedTest N (column N) h.column_le f) :=
    lp.ext (funext fun r => hv r t)
  change μ (transposeTest k hk (gaussTest t)) =
      ((t:ℝ)^weight)⁻¹ * (μ f - radialV N (radialD h μ) f)
  rw [he,map_smul,map_sub,smul_eq_mul,primeD_pairing h.column_le μ (gauss_atom_tends h.pos _)]
  rfl

theorem radial_exists (sp : SphereEstimates B) (hs : B * ((N:ℝ)^5)⁻¹ ≤ 1/64) :
    ∃ R : Radial N MeasureSpace25 GaussValues,
      R.V = radialV N ∧ R.D = radialD h ∧ ‖R.K‖ ≤ B * ((N:ℝ)^5)⁻¹ := by
  choose k hk hv using column_witness h sp
  have hn := radialK_norm hk
  let r : Radial N MeasureSpace25 GaussValues :=
    { V := radialV N, D := radialD h, K := radialK k hk
      V_le := radialV_le N, D_le := radialD_le h
      K_le := fun μ => (radialK k hk).le_of_opNorm_le (hn.trans hs) μ
      De := radialD_e h
      J := gaussJ, fourier := gaussFourier, invol := gauss_invol
      kernel := kernel_involution h hk hv, atom := radialD_atom h
      gaussian := theta_of_invariant h.pos }
  exact ⟨r,rfl,rfl,hn⟩

end SelbergZeros
end

/-! ## SelbergZeros/SplitMellin.lean -/

/-! Equation (7) of the paper, as a complex integral on (1,∞). -/
noncomputable section
namespace SelbergZeros
open MeasureTheory Set Complex

def powers (s : ℂ) (t : ℝ) :=
  (t:ℂ)^((weight:ℂ)*s-1) + (t:ℂ)^((weight:ℂ)*(1-s)-1)

def integrand (s : ℂ) (b t : ℝ) := powers s t * (Real.exp (-b*t) : ℂ)

theorem kernel_integral (s : ℂ) (r : ℝ) :
    gKernel s r = ∫ t : ℝ in Ioi 1, integrand s (Real.pi*r^2) t := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [show 1 < t from ht])
  rw [integrand,powers,cpow_sub _ _ hn,cpow_sub _ _ hn,cpow_one,
    show -(Real.pi*r^2)*t = -Real.pi*t*r^2 by ring]
  ring

variable {q : ℝ} {a : ℕ → ℂ}

private theorem lower_mellin (H : ThetaInput q a) (z : ℂ) :
    (∫ t : ℝ in Ioc 0 1, (t:ℂ)^(z-1) • theta q a t) =
      ∫ t : ℝ in Ioi 1, (t:ℂ)^((weight:ℂ)-z-1) • theta q a t := by
  let f := (Iio (1:ℝ)).indicator (theta q a)
  have he : mellin f z = ∫ t : ℝ in Ioc 0 1, (t:ℂ)^(z-1) • theta q a t := by
    rw [mellin,integral_Ioc_eq_integral_Ioo,← Ioi_inter_Iio,inter_comm,← Measure.restrict_restrict
      (μ := volume) (s := Iio (1:ℝ)) (t := Ioi 0) measurableSet_Iio]
    unfold f
    rw [← Set.indicator_smul, integral_indicator measurableSet_Iio]
  rw [← he, ← neg_neg z, ← mellin_comp_inv]
  simp only [neg_neg]
  have hhi : Ioi (1:ℝ) = Ioi 0 ∩ Ioi 1 := by rw [Ioi_inter_Ioi, max_eq_right zero_le_one]
  rw [mellin,hhi,inter_comm,← Measure.restrict_restrict (μ := volume)
    (s := Ioi (1:ℝ)) (t := Ioi 0) measurableSet_Ioi,← integral_indicator (s := Ioi (1:ℝ)) measurableSet_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  have ht0 : 0 < t := ht
  have hn := ofReal_ne_zero.mpr ht0.ne'
  by_cases h : 1 < t
  · have hh : t⁻¹ ∈ Iio (1:ℝ) := (inv_lt_one₀ ht0).mpr h
    rw [show f t⁻¹ = theta q a (1/t) by rw [one_div]; exact indicator_of_mem hh _,
      H.symmetry t ht0,indicator_of_mem (show t ∈ Ioi (1:ℝ) from h),smul_eq_mul,smul_eq_mul, ← mul_assoc,
      ofReal_cpow ht0.le,← cpow_add _ _ hn]
    rw [show -z-1+(weight:ℂ) = (weight:ℂ)-z-1 by ring]
  · have hh : t⁻¹ ∉ Iio (1:ℝ) := mt (inv_lt_one₀ ht0).mp h
    rw [show f t⁻¹ = 0 from indicator_of_notMem hh _,smul_zero,
      indicator_of_notMem (show t ∉ Ioi (1:ℝ) from h)]

theorem theta_split (H : ThetaInput q a) (s : ℂ) :
    completed q a s = ∫ t : ℝ in Ioi 1, powers s t * theta q a t := by
  let z := (weight:ℂ)*s
  have hi : MellinConvergent (theta q a) z := (H.pair.hasMellin z).1
  have hj : MellinConvergent (theta q a) ((weight:ℂ)-z) := (H.pair.hasMellin _).1
  have hsub := Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1)
  unfold MellinConvergent at hi hj
  have hi' := hi.mono_set hsub
  have hj' := hj.mono_set hsub
  have he := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) hi'
  rw [Ioc_union_Ioi_eq_Ioi (by norm_num), lower_mellin H, add_comm, ← integral_add hi' hj'] at he
  refine he.trans (setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_))
  simp only [powers,smul_eq_mul,add_mul,mul_sub,mul_one,z]

end SelbergZeros
end

/-! ## SelbergZeros/CutBounds.lean -/

/-! Uniform bounds for the split Mellin kernel and differences of nearby rates. -/
noncomputable section
namespace SelbergZeros
open MeasureTheory Set Complex

def major (b a t : ℝ) := t^(a-1) * Real.exp (-b*t)
def topKernel (s : ℂ) (b : ℝ) := ∫ t : ℝ in Ioi 1, integrand s b t

variable {b c a t : ℝ} {s : ℂ}

theorem major_int (hb : 0 < b) (ha : 0 < a) : IntegrableOn (major b a) (Ioi 0) := by
  simpa only [Real.rpow_one,major] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a-1)
      (by norm_num : (1:ℝ) ≤ 1) hb

theorem major_upper (hb : 0 < b) (ha : 0 < a) :
    ∫ t in Ioi 1, major b a t ≤ b^(-a) * Real.Gamma a := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb
  simp only [← neg_mul,one_div,Real.inv_rpow hb.le,← Real.rpow_neg hb.le] at he
  refine le_trans ?_ he.le
  apply setIntegral_mono_set (major_int hb ha) _ (Filter.Eventually.of_forall
    (fun _ hx => (Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num)) hx))
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  change 0 ≤ major b a t
  change 0 < t at ht
  unfold major
  positivity

theorem powers_bound (hs : s ∈ box) (ht : 1 < t) (ha : weight*s.re ≤ a) :
    ‖powers s t‖ ≤ 2*t^(a-1) := by
  have hp : 0 < t := by linarith
  have hl := (mem_reProdIm.mp hs).1.1
  unfold lo at hl
  apply (norm_add_le _ _).trans
  rw [norm_cpow_eq_rpow_re_of_pos hp, norm_cpow_eq_rpow_re_of_pos hp,
      sub_re,sub_re,mul_re,mul_re,ofReal_re,ofReal_im,one_re, sub_re,one_re, two_mul]
  apply add_le_add
  · exact Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
  · apply Real.rpow_le_rpow_of_exponent_le ht.le
    unfold weight at *
    linarith

theorem integrand_bound (hs : s ∈ box) (ht : 1 < t) (ha : weight*s.re ≤ a) :
    ‖integrand s b t‖ ≤ 2 * major b a t := by
  rw [integrand,norm_mul,norm_real,Real.norm_eq_abs, Real.abs_exp,major, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (powers_bound hs ht ha) (Real.exp_pos _).le

theorem weight_upper (hs : s ∈ box) : weight*s.re ≤ 15/2 := by
  have hx := (mem_reProdIm.mp hs).1.2
  unfold hi at hx
  unfold weight
  linarith

theorem weight_positive (hs : s ∈ box) : 0 < weight*s.re := by
  have hx := (mem_reProdIm.mp hs).1.1
  unfold lo at hx
  exact mul_pos weight_pos (by linarith)

theorem integrand_int (hs : s ∈ box) (hb : 0 < b) :
    IntegrableOn (integrand s b) (Ioi 1) := by
  have hi := ((major_int hb (by norm_num : (0:ℝ) < 15/2)).mono_set
    (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))).const_mul (2:ℝ)
  have hc : ContinuousOn (integrand s b) (Ioi 1) := by
    have hc' (z : ℂ) : ContinuousOn (fun t : ℝ => (t:ℂ)^z) (Ioi 1) :=
      continuous_ofReal.continuousOn.cpow_const (by
        intro t ht
        exact ofReal_mem_slitPlane.mpr (by linarith [show 1 < t from ht]))
    exact ((hc' _).add (hc' _)).mul (continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  apply Integrable.mono' hi (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact integrand_bound hs ht (weight_upper hs)

theorem top_integral_bound (hs : s ∈ box) (hb : 0 < b) :
    ∫ t in Ioi 1, ‖integrand s b t‖ ≤ 2 * (b^(-(15/2:ℝ)) * Real.Gamma (15/2)) := by
  have ha : (0:ℝ) < 15/2 := by norm_num
  have hi := ((major_int hb ha).mono_set (Ioi_subset_Ioi
    (by norm_num : (0:ℝ) ≤ 1))).const_mul (2:ℝ)
  refine (setIntegral_mono_on (integrand_int hs hb).norm hi measurableSet_Ioi
    (fun t ht => integrand_bound hs ht (weight_upper hs))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (major_upper hb ha) (by norm_num)

theorem top_norm (hs : s ∈ box) (hb : 0 < b) :
    ‖topKernel s b‖ ≤ 2 * (b^(-(15/2:ℝ)) * Real.Gamma (15/2)) :=
  (norm_integral_le_integral_norm _).trans (top_integral_bound hs hb)

end SelbergZeros
end

/-! ## SelbergZeros/ShiftBounds.lean -/

/-! The derivative estimate used in Lemma 5.1, in finite-difference form. -/
noncomputable section
namespace SelbergZeros
open MeasureTheory Set Complex

variable {b c a t : ℝ} {s : ℂ}

private theorem diff_exp (ht : 0 ≤ t) (h : b ≤ c) :
    |Real.exp (-b*t) - Real.exp (-c*t)| ≤
      ((c-b)*t) * Real.exp (-b*t) := by
  have he := Real.add_one_le_exp ((b-c)*t)
  have he' : Real.exp ((b-c)*t) * Real.exp (-b*t) = Real.exp (-c*t) := by
    rw [← Real.exp_add, show (b-c)*t+ -b*t = -c*t by ring]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) ht)))]
  linarith [mul_le_mul_of_nonneg_right he (Real.exp_pos (-b*t)).le]

theorem integrand_diff (hs : s ∈ box) (ht : 1 < t) (h : b ≤ c) :
    ‖integrand s b t - integrand s c t‖ ≤ 2*(c-b)*major b (weight*s.re+1) t := by
  have ht0 : 0 < t := by linarith
  rw [integrand,integrand,← mul_sub, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (powers_bound hs ht le_rfl) (diff_exp ht0.le h)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [major, add_sub_cancel_right,show weight*s.re = (weight*s.re-1)+1 by ring]
  rw [add_sub_cancel_right,Real.rpow_add_one ht0.ne']
  ring

theorem top_diff (hs : s ∈ box) (hb : 0 < b) (h : b ≤ c) :
    ‖topKernel s b - topKernel s c‖ ≤
      2*(c-b)*(b^(-(weight*s.re+1))*Real.Gamma (weight*s.re+1)) := by
  have hc := hb.trans_le h
  have hp : 0 < weight*s.re+1 := by linarith [weight_positive hs]
  have hi := ((major_int hb hp).mono_set
    (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))).const_mul (2*(c-b))
  rw [topKernel,topKernel,←integral_sub (integrand_int hs hb) (integrand_int hs hc)]
  apply (norm_integral_le_of_norm_le hi ?_).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (major_upper hb hp) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr h))
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact integrand_diff hs ht h

theorem gamma_shift_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ box, Real.Gamma (weight*s.re+1) ≤ B := by
  have hc : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc
  have hd : ContinuousOn (fun s : ℂ => Real.Gamma (weight*s.re+1)) box := by
    intro s hs
    have hg : DifferentiableAt ℝ Real.Gamma (weight*s.re+1) := by
      apply Real.differentiableAt_Gamma
      intro m he
      linarith [weight_positive hs,(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have hlin : ContinuousAt (fun z : ℂ => weight*z.re+1) s := by fun_prop
    exact (hg.continuousAt.comp (f := fun z : ℂ => weight*z.re+1) hlin).continuousWithinAt
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hd
  refine ⟨|B|+1,by positivity,fun s hs => ?_⟩
  have h := hB s hs
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (by linarith [le_abs_self B]))

end SelbergZeros
end

/-! ## SelbergZeros/NodeBounds.lean -/

/-! Transfer the uniform kernel estimates to weighted sequence coordinates. -/
noncomputable section
namespace SelbergZeros
open MeasureTheory Set Complex

variable {N n p : ℕ} {s : ℂ}

theorem scale_nodes (hN : 0 < N) (hn : 0 < n) {σ : ℝ} (hσ : 0 ≤ σ) :
    (rate (logQ N) n)^(-(weight*σ)) ≤ (N:ℝ)^(50*σ) * (n:ℝ)^(-σ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [rate_node hn hN, Real.mul_rpow Real.pi_pos.le (sq_nonneg _)]
  have he := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi] : 1 ≤ Real.pi)
    (neg_nonpos.mpr (mul_nonneg weight_pos.le hσ))
  apply (mul_le_of_le_one_left (by positivity) he).trans_eq
  rw [rNode, ← Real.rpow_natCast_mul (by positivity), Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hn'.le, ← Real.rpow_natCast_mul hN'.le]
  have h1 : (1/25:ℝ) * ((↑(2:ℕ):ℝ) * -(weight*σ)) = -σ := by
    unfold weight
    push_cast
    ring
  have h2 : (↑(2:ℕ):ℝ) * ((↑(2:ℕ):ℝ) * -(weight*σ)) = -(50*σ) := by
    unfold weight
    push_cast
    ring
  rw [h1,h2,Real.rpow_neg hN'.le,div_inv_eq_mul,mul_comm]

def massConstant := 2 * Real.Gamma (15/2)

theorem massConstant_pos : 0 < massConstant :=
  mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num))

theorem integral_node_bound (hN : 0 < N) (hn : 0 < n) (hs : s ∈ box) :
    ∫ t : ℝ in Ioi 1, ‖integrand s (rate (logQ N) n) t‖ ≤
      massConstant * (N:ℝ)^30 * wt n := by
  have he := scale_nodes hN hn (by norm_num : (0:ℝ) ≤ 3/5)
  rw [show weight*(3/5)=15/2 by norm_num [weight],
    show (50:ℝ)*(3/5) = (↑(30:ℕ):ℝ) by norm_num,Real.rpow_natCast] at he
  refine (top_integral_bound hs (rate_pos _ _)).trans ?_
  unfold massConstant wt
  have hg := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 15/2)
  linarith [mul_le_mul_of_nonneg_right he hg.le]

theorem kernel_node (hN : 0 < N) (hn : 0 < n) (s : ℂ) :
    gKernel s (rNode N n) = topKernel s (rate (logQ N) n) := by
  rw [kernel_integral,topKernel,rate_node hn hN]

theorem g_node_bound (hN : 0 < N) (hn : 0 < n) (hs : s ∈ box) :
    ‖gKernel s (rNode N n)‖ ≤ massConstant * (N:ℝ)^30 * wt n := by
  rw [kernel_node hN hn]
  exact (norm_integral_le_integral_norm _).trans (integral_node_bound hN hn hs)

end SelbergZeros
end

/-! ## SelbergZeros/NodeShift.lean -/

/-! Uniform comparison of a Mellin kernel and a neighboring prime kernel.
The exponent before dividing by A_N is 10 + 25σ, as in Lemma 5.1. -/
noncomputable section
namespace SelbergZeros
open Complex Finset

variable {N n p : ℕ} {s : ℂ}

theorem node_rate_diff (h : Enough N) (hn : 0 < n) (hp : p ∈ window N (rNode N n)) :
    rate (logQ N) n ≤ rate (logQ N) p ∧
    rate (logQ N) p - rate (logQ N) n ≤
      3 * rate (logQ N) n * (n:ℝ)^(-(1/5:ℝ)) := by
  obtain ⟨hl,hu⟩ := h.node_shift hp
  rw [node_position h.pos] at hu
  have ht := h.upper_radius hp
  have hr := rNode_pos h.pos hn
  rw [rate_node hn h.pos,rate_node (h.above hp).1.pos h.pos]
  refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hl _) Real.pi_pos.le,?_⟩
  have he := mul_le_mul hu (show rNode N p + rNode N n ≤ 3 * rNode N n by linarith)
    (by linarith) (by positivity)
  linarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le]

theorem node_exponent (h : Enough N) (hn : Y N ≤ n) (hs : s ∈ box) :
    (n:ℝ)^(-(1/5:ℝ)) * ((N:ℝ)^(50*s.re)*(n:ℝ)^(-s.re)) ≤
      (N:ℝ)^(10+25*s.re)*wt n := by
  have hn' : (N:ℝ)^25 ≤ n := by exact_mod_cast hn
  have hN := h.cast_pos
  have hn0 := lt_of_lt_of_le (pow_pos hN 25) hn'
  have hx := (mem_reProdIm.mp hs).1.1
  unfold lo at hx
  have hu := Real.rpow_le_rpow_of_nonpos (pow_pos hN _) hn'
    (show 2/5-s.re ≤ 0 by linarith)
  rw [← Real.rpow_natCast_mul hN.le] at hu
  calc
    _ = (n:ℝ)^(2/5-s.re) * ((N:ℝ)^(50*s.re)*wt n) := by
      unfold wt
      rw [mul_left_comm _ ((N:ℝ)^(50*s.re)),mul_left_comm ((n:ℝ)^(2/5-s.re)) _,
        ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      ring_nf
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right hu (mul_nonneg (by positivity) (wt_nonneg _))).trans_eq
      rw [← mul_assoc, ← Real.rpow_add hN]
      push_cast
      ring_nf

theorem node_difference (h : Enough N) (hn : Y N ≤ n) {B : ℝ} (hb : 0 < B) (hs : s ∈ box)
    (hg : Real.Gamma (weight*s.re+1) ≤ B) (hp : p ∈ window N (rNode N n)) :
    ‖gKernel s (rNode N n) - gKernel s (rNode N p)‖ ≤
      6 * B * (N:ℝ)^(10+25*s.re)*wt n := by
  have hn0 : 0 < n := lt_of_lt_of_le (pow_pos h.pos _) hn
  have hx := (mem_reProdIm.mp hs).1.1
  unfold lo at hx
  have ha := weight_positive hs
  have hb' := rate_pos (logQ N) n
  obtain ⟨h1,h2⟩ := node_rate_diff h hn0 hp
  rw [kernel_node h.pos hn0,kernel_node h.pos (h.above hp).1.pos]
  apply (top_diff hs hb' h1).trans
  let b := rate (logQ N) n
  have hpos := Real.Gamma_pos_of_pos (show 0 < weight*s.re+1 by linarith)
  calc
    _ ≤ 2*(3*b*(n:ℝ)^(-(1/5:ℝ)))*(b^(-(weight*s.re+1))*B) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num))
        (mul_le_mul_of_nonneg_left hg (by positivity)) (by positivity) (by unfold b; positivity)
    _ = 6 * B * ((n:ℝ)^(-(1/5:ℝ))*b^(-(weight*s.re))) := by
      rw [neg_add,Real.rpow_add hb',Real.rpow_neg_one]
      field_simp
      ring
    _ ≤ _ := by
      rw [mul_assoc (6*B)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (node_exponent h hn hs)
      exact mul_le_mul_of_nonneg_left
        (scale_nodes h.pos hn0 (show 0 ≤ s.re by linarith)) (by positivity)

end SelbergZeros
end

/-! ## SelbergZeros/CutFunctional.lean -/

/-! The complex-valued test function for the normalized measure space, before
the final division by the factor A_N(s). -/
noncomputable section
namespace SelbergZeros
open MeasureTheory Set Complex Finset

def gTestFn (s : ℂ) (r : ℝ) :=
  if 0 < r then ((r^15:ℝ):ℂ)*gKernel s r else 0

variable {N n : ℕ} {s : ℂ}

theorem gTestFn_bound (hs : s ∈ box) (r : ℝ) : ‖gTestFn s r‖ ≤ massConstant := by
  by_cases hr : 0 < r
  · have hb : 0 < Real.pi * r^2 := by positivity
    have hg := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 15/2)
    have he : (Real.pi*r^2)^(-(15/2:ℝ)) ≤ (r^15)⁻¹ := by
      have hh := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr)
        (le_mul_of_one_le_left (sq_nonneg r) (by linarith [Real.two_le_pi] : 1 ≤ Real.pi))
        (by norm_num : -(15/2:ℝ) ≤ 0)
      rw [← Real.rpow_natCast_mul hr.le,
        show (↑(2:ℕ):ℝ)*(-(15/2)) = -15 by norm_num,Real.rpow_neg hr.le] at hh
      norm_num at hh
      exact hh
    rw [gTestFn, if_pos hr, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    change r^15 * ‖gKernel s r‖ ≤ _
    rw [kernel_integral]
    apply (mul_le_mul_of_nonneg_left (top_norm hs hb) (by positivity : 0 ≤ r^15)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he hg.le) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ r^15)).trans_eq
    unfold massConstant
    field_simp
  · rw [gTestFn,if_neg hr,norm_zero]
    exact massConstant_pos.le

def gRe (hs : s ∈ box) : Test :=
  testOf (fun r => (gTestFn s r).re) (B := massConstant)
    (fun r => (abs_re_le_norm _).trans (gTestFn_bound hs r))

def gIm (hs : s ∈ box) : Test :=
  testOf (fun r => (gTestFn s r).im) (B := massConstant)
    (fun r => (abs_im_le_norm _).trans (gTestFn_bound hs r))

def gAction (hs : s ∈ box) : MeasureSpace25 →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (gRe hs))) +
    Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (gIm hs)))

theorem gAction_norm (hs : s ∈ box) : ‖gAction hs‖ ≤ 2*massConstant := by
  have hre : ‖gRe hs‖ ≤ massConstant := test_norm (fun r =>
    (abs_re_le_norm _).trans (gTestFn_bound hs r))
  have him : ‖gIm hs‖ ≤ massConstant := test_norm (fun r =>
    (abs_im_le_norm _).trans (gTestFn_bound hs r))
  have hp := massConstant_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro μ
  change ‖(↑(μ (gRe hs)) : ℂ) + I * ↑(μ (gIm hs))‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_real,norm_mul,norm_I,one_mul,norm_real]
  linarith [(μ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hre (norm_nonneg μ)),
    (μ.le_opNorm _).trans (mul_le_mul_of_nonneg_left him (norm_nonneg μ))]

theorem gAction_eval (hs : s ∈ box) (r : ℝ) : gAction hs (evalRadius r) = gTestFn s r := by
  change ((gTestFn s r).re : ℂ) + I * ↑(gTestFn s r).im = _
  rw [mul_comm,Complex.re_add_im]

def gScaled (N : ℕ) (hs : s ∈ box) := ((N:ℝ)^30) • gAction hs
def normalizedG (N : ℕ) (hs : s ∈ box) := (AN N s)⁻¹ • gScaled N hs

theorem gScaled_norm (N : ℕ) (hs : s ∈ box) :
    ‖gScaled N hs‖ ≤ (N:ℝ)^30 * (2*massConstant) := by
  have hp := massConstant_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro μ
  rw [gScaled,ContinuousLinearMap.smul_apply,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (N:ℝ)^30),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((gAction hs).le_of_opNorm_le (gAction_norm hs) μ)
    (by positivity)

theorem gScaled_atom (hN : 0 < N) (hs : s ∈ box) (n : ℕ) :
    gScaled N hs (atomN N n) =
      ((wt n:ℂ)⁻¹ * gKernel s (rNode N n)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [atomN]
  rw [atomN, if_neg hn.ne',gScaled,ContinuousLinearMap.smul_apply,gAction_eval,
    gTestFn,if_pos (rNode_pos hN hn),Complex.real_smul, ← mul_assoc,← Complex.ofReal_mul,
    node_weight, mul_div_cancel₀ _ (by positivity), Complex.ofReal_inv]

theorem gScaled_sum (hN : 0 < N) (hs : s ∈ box) (x : Seq) :
    HasSum (fun n => readSeq x n * gKernel s (rNode N n)) (gScaled N hs (radialV N x)) := by
  apply ((gScaled N hs).hasSum (seqMap_sum (atomN_le N) x)).congr_fun
  intro n
  rw [map_smul,gScaled_atom hN hs,Complex.real_smul, readSeq, Complex.ofReal_div,
      div_eq_mul_inv, mul_assoc]

end SelbergZeros
end

/-! ## SelbergZeros/CutIdentity.lean -/

/-! Termwise integration in (7) for the actual weighted sequence. -/
noncomputable section
namespace SelbergZeros
open MeasureTheory Set Complex

variable {N : ℕ} {s : ℂ}

private theorem abs_integrals (hN : 0 < N) (hs : s ∈ box) (x : Seq) :
    Summable fun n : ℕ => ∫ t : ℝ in Ioi 1,
      ‖readSeq x n * integrand s (rate (logQ N) n) t‖ := by
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun n => ?_) ((seq_sum x).summable.mul_right (massConstant * (N:ℝ)^30))
  simp_rw [norm_mul,integral_const_mul]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
    exact mul_nonneg (abs_nonneg _) (mul_nonneg massConstant_pos.le (by positivity))
  apply (mul_le_mul_of_nonneg_left (integral_node_bound hN hn hs) (norm_nonneg _)).trans_eq
  have hw := wt_pos hn
  rw [readSeq,norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hw]
  field_simp

theorem gScaled_identity (hN : 0 < N) (hs : s ∈ box) (x : Seq)
    (ht : ThetaInput (logQ N) (readSeq x)) :
    gScaled N hs (radialV N x) = completed (logQ N) (readSeq x) s := by
  rw [theta_split ht]
  let F (n : ℕ) (t : ℝ) := readSeq x n * integrand s (rate (logQ N) n) t
  have he := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Ioi (1:ℝ))) (F := F)
    (fun n => (integrand_int hs (rate_pos _ _)).const_mul _) (abs_integrals hN hs x)
  have he' : (∫ t : ℝ in Ioi 1, ∑' n, F n t) =
      ∫ t : ℝ in Ioi 1, powers s t * theta (logQ N) (readSeq x) t := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t h => ?_)
    apply HasSum.tsum_eq
    have hh := ht.expansion t (by show 0 < t; linarith [show 1 < t from h])
    refine (hh.mul_left (powers s t)).congr_fun (fun n => ?_)
    unfold F integrand
    ring
  rw [he'] at he
  refine (gScaled_sum hN hs x).unique (he.congr_fun (fun n => ?_))
  unfold F
  rw [integral_const_mul]
  by_cases hn : n = 0
  · simp [hn]
  · rw [kernel_node hN (Nat.pos_of_ne_zero hn)]
    rfl

theorem normalized_identity (hN : 0 < N) (hs : s ∈ box) (x : Seq)
    (ht : ThetaInput (logQ N) (readSeq x)) :
    normalizedG N hs (radialV N x) = function (logQ N) (readSeq x) s := by
  rw [normalizedG,ContinuousLinearMap.smul_apply,smul_eq_mul, gScaled_identity hN hs x ht,
    AN,factor25, mul_inv, function, Complex.exp_neg]

end SelbergZeros
end

/-! ## SelbergZeros/CutError.lean -/

/-! The two regions of the cutoff in Lemma 5.1. -/
noncomputable section
namespace SelbergZeros
open Finset Complex

variable {N n : ℕ} (h : Enough N) {s : ℂ} {B : ℝ}

def discrepancy (h : Enough N) (hs : s ∈ box) : MeasureSpace25 →L[ℝ] ℂ :=
  gScaled N hs - (gScaled N hs).comp ((radialV N).comp (radialD h))

theorem discrepancy_atom (hn : Y N ≤ n) (hs : s ∈ box) :
    discrepancy h hs (atomN N n) =
      (↑(wt n * (window N (rNode N n)).card) : ℂ)⁻¹ *
        ∑ p ∈ window N (rNode N n), (gKernel s (rNode N n) - gKernel s (rNode N p)) := by
  have hn0 : 0 < n := lt_of_lt_of_le (pow_pos h.pos _) hn
  have hN := h.cast_pos
  have hw := wt_pos hn0
  have hc := h.window_pos (not_lt.mp (mt (node_cutoff h.pos n).mp (not_lt.mpr hn)))
  have he : radialD h (atomN N n) = column N (rNode N n) := by
    rw [atomN, if_neg hn0.ne', radialD_eval]
  rw [discrepancy,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,he,column_pair,gScaled_atom h.pos hs,
    sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub,mul_sum]
  have hc' : ((window N (rNode N n)).card : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hw' : (wt n:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  congr 1
  · push_cast
    field_simp
  apply sum_congr rfl
  intro p hp
  have hw'' : (wt p:ℂ) ≠ 0 := by exact_mod_cast (wt_pos (h.above hp).1.pos).ne'
  have sc : columnScale N (rNode N n) = (wt n)⁻¹ / (window N (rNode N n)).card := by
    rw [columnScale,mul_pow,node_weight,←pow_mul]
    norm_num
    field_simp
  rw [gScaled_atom h.pos hs,sc,Complex.real_smul]
  push_cast
  field_simp

def truncatedAtom (N : ℕ) (s : ℂ) (n : ℕ) :=
  if n ∈ Ico 1 (Y N) then (wt n:ℂ)⁻¹ * gKernel s (rNode N n) else 0

theorem discrepancy_bound (hs : s ∈ box) (hb : 0 < B) (hg : Real.Gamma (weight*s.re+1) ≤ B)
    (n : ℕ) :
    ‖discrepancy h hs (atomN N n) - truncatedAtom N s n‖ ≤ 6*B*(N:ℝ)^(10+25*s.re) := by
  by_cases hn : Y N ≤ n
  · have hn0 : 0 < n := lt_of_lt_of_le (pow_pos h.pos _) hn
    have hw := wt_pos hn0
    have hc := h.window_pos (not_lt.mp (mt (node_cutoff h.pos n).mp (not_lt.mpr hn)))
    rw [truncatedAtom,if_neg (fun hm => not_lt.mpr hn (mem_Ico.mp hm).2),sub_zero,
      discrepancy_atom h hn hs,norm_mul,norm_inv,norm_real,Real.norm_of_nonneg (by positivity)]
    rw [inv_mul_le_iff₀ (by positivity)]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun p hp => node_difference h hn hb hs hg hp)).trans_eq
    rw [sum_const,nsmul_eq_mul]
    ring
  have hz : discrepancy h hs (atomN N n) = truncatedAtom N s n := by
    rcases n.eq_zero_or_pos with rfl | hn0
    · simp [atomN,truncatedAtom]
    have hl := lt_of_not_ge hn
    have hd : radialD h (atomN N n) = 0 := by
      rw [atomN,if_neg hn0.ne',radialD_eval,column_below ((node_cutoff h.pos n).mpr hl)]
    rw [discrepancy,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,hd,map_zero,map_zero,sub_zero,gScaled_atom h.pos hs,
      truncatedAtom,if_pos (mem_Ico.mpr ⟨hn0,hl⟩)]
  rw [hz,sub_self,norm_zero]
  positivity

theorem discrepancy_sum (hs : s ∈ box) (hb : 0 < B) (hg : Real.Gamma (weight*s.re+1) ≤ B)
    (x : Seq) : ‖discrepancy h hs (radialV N x) -
      ∑ n ∈ Ico 1 (Y N), readSeq x n * gKernel s (rNode N n)‖ ≤
      6*B*(N:ℝ)^(10+25*s.re) * ‖x‖ := by
  have ht : HasSum (fun n => x n • truncatedAtom N s n)
      (∑ n ∈ Ico 1 (Y N), readSeq x n * gKernel s (rNode N n)) := by
    have hh : HasSum (fun n => x n • truncatedAtom N s n)
        (∑ n ∈ Ico 1 (Y N), x n • truncatedAtom N s n) := hasSum_sum_of_ne_finset_zero (s := Ico 1 (Y N))
      (f := fun n => x n • truncatedAtom N s n) (fun n hn => by simp [truncatedAtom,hn])
    convert hh using 1
    apply sum_congr rfl
    intro n hn
    rw [truncatedAtom,if_pos hn,Complex.real_smul,readSeq,Complex.ofReal_div,div_eq_mul_inv,mul_assoc]
  have hm := (discrepancy h hs).hasSum (seqMap_sum (atomN_le N) x)
  rw [mul_comm _ ‖x‖]
  apply (hm.sub ht).norm_le_of_bounded ((seq_sum x).mul_right _)
  intro n
  simp only [map_smul, ← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (discrepancy_bound h hs hb hg n) (abs_nonneg _)

end SelbergZeros
end

/-! ## SelbergZeros/CutConclusion.lean -/

/-! Completing the uniform estimates required in Lemma 5.1. -/
noncomputable section
namespace SelbergZeros
open Filter Finset

variable {N : ℕ} (h : Enough N) {s : ℂ} {B D : ℝ}

theorem normalized_norm (hs : s ∈ box) :
    ‖normalizedG N hs‖ ≤ ‖(AN N s)⁻¹‖ * ((N:ℝ)^30 * (2*massConstant)) := by
  have hp := massConstant_pos
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro μ
  rw [normalizedG,ContinuousLinearMap.smul_apply,smul_eq_mul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((gScaled N hs).le_of_opNorm_le (gScaled_norm N hs) μ)
    (norm_nonneg _)

theorem normalized_K {K : MeasureSpace25 →L[ℝ] MeasureSpace25} (hN : 0 < N)
    (hs : s ∈ box) (hk : ‖K‖ ≤ B * ((N:ℝ)^5)⁻¹)
    (ha : ‖(AN N s)⁻¹‖ ≤ D * (N:ℝ)^(-(50*s.re))) (hd : 0 < D) :
    ‖normalizedG N hs‖ * ‖K‖ ≤ (D * (2*massConstant) * B) * err N (25-50*s.re) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hp := massConstant_pos
  apply (mul_le_mul ((normalized_norm hs).trans
    (mul_le_mul_of_nonneg_right ha (by positivity))) hk K.opNorm_nonneg (by positivity)).trans_eq
  rw [err,sub_eq_add_neg,Real.rpow_add hn,show (25:ℝ) = ↑(25:ℕ) by norm_num,Real.rpow_natCast]
  field_simp

theorem normalized_diff (hs : s ∈ box)
    (ha : ‖(AN N s)⁻¹‖ ≤ D * (N:ℝ)^(-(50*s.re))) (hd : 0 < D)
    (hb : 0 < B) (hg : Real.Gamma (weight*s.re+1) ≤ B) (x : Seq) :
    ‖normalizedG N hs (radialV N x - radialV N (tail N (radialD h (radialV N x)))) -
      cutSum N (readSeq x) s‖ ≤ (6*D*B) * err N (10-25*s.re) * ‖x‖ := by
  have hn := h.cast_pos
  rw [radialD_tail,normalizedG,ContinuousLinearMap.smul_apply,smul_eq_mul,cutSum,←mul_sub,
    norm_mul,map_sub]
  apply (mul_le_mul ha (discrepancy_sum h hs hb hg x) (norm_nonneg _) (by positivity)).trans_eq
  rw [err,show 10-25*s.re = -(50*s.re)+(10+25*s.re) by ring,Real.rpow_add hn (-(50*s.re)) (10+25*s.re)]
  ring

theorem small_sphere (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, B * ((N:ℝ)^5)⁻¹ ≤ 1/64 := by
  have hh : Tendsto (fun n : ℕ => B * ((n:ℝ)^5)⁻¹) atTop (nhds 0) := by
    simpa using (((tendsto_pow_atTop (by decide : (5:ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.const_mul B)
  exact (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/64))).mono fun _ he => le_of_lt he

theorem radialTask_of_sphere (sph : ∃ B, SphereEstimates B) : RadialTask := by
  intro primes
  obtain ⟨B,hB⟩ := sph
  obtain ⟨D,hd,hD⟩ := uniform_A
  obtain ⟨C,hc,hC⟩ := gamma_shift_bound
  have hb := hB.positive
  have hp := massConstant_pos
  refine ⟨max (D * (2*massConstant) * B) (6*D*C), by positivity, ?_⟩
  filter_upwards [primes.enough, small_sphere B] with N h hK
  obtain ⟨R,hv,hd',hk⟩ := radial_exists h hB hK
  refine ⟨MeasureSpace25,GaussValues,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,R,?_⟩
  intro s hs
  have ha := (hD s hs N h.pos).1
  refine ⟨normalizedG N hs,?_,?_,?_⟩
  · rw [hv]
    exact fun x ht _ => normalized_identity h.pos hs x ht
  · exact (normalized_K h.pos hs hk ha hd).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold err; positivity))
  · rw [hv,hd']
    intro x
    exact (normalized_diff h hs ha hd hc (hC s hs) x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (by unfold err; positivity)) (norm_nonneg _))

theorem theorem11_of_sphere (p : ShortIntervalPrimes) (h : ∃ B, SphereEstimates B) : Theorem11 :=
  theorem11_of_radial p (radialTask_of_sphere h)

end SelbergZeros
end

/-! ## SelbergZeros/SphereRecursion.lean -/

/-! Odd-dimensional radial Fourier densities. Starting in dimension one,
the antiderivative recurrence increases the dimension by two. The quantity
called density here includes the area element, thus in dimension 25 it
corresponds to A v^24 J(v) in the preprint. -/
noncomputable section
namespace SelbergZeros.Sphere
open Real Set

def base (x : ℝ) := 2 * cos (2 * π * x)

def H : ℕ → ℝ → ℝ
  | 0 => fun x => 2 * sin (2 * π * x)
  | 1 => fun x => (1 / (2 * π)) * H 0 x - x * base x
  | k+2 => fun x => ((2*(k:ℝ)+3) / (2*π)) * H (k+1) x - x^2 * H k x

def density : ℕ → ℝ → ℝ
  | 0 => base
  | k+1 => fun x => x * H k x

theorem H_zero (k : ℕ) : H k 0 = 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [H]
  | one => simp [H]
  | more k hk hk' => simp only [H,hk',hk]; ring

theorem H_step (k : ℕ) (x : ℝ) :
    H (k+1) x = ((2*(k:ℝ)+1)/(2*π)) * H k x - x * density k x := by
  cases k with
  | zero => simp [H,density]
  | succ k => rw [H,density]; push_cast; ring

theorem base_deriv (x : ℝ) :
    HasDerivAt base (-(2*π) * H 0 x) x := by
  unfold base
  rw [H]
  convert (((hasDerivAt_id' x).const_mul (2*π)).cos.const_mul 2) using 1
  ring

theorem H_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (H k) (2 * π * density k x) x := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [H,density,base]
    convert (((hasDerivAt_id' x).const_mul (2*π)).sin.const_mul 2) using 1
    ring
  | one =>
    rw [H]
    convert (((show HasDerivAt (H 0) (2*π * base x) x by
        rw [H,base]
        convert (((hasDerivAt_id' x).const_mul (2*π)).sin.const_mul 2) using 1
        ring).const_mul (1/(2*π))).sub ((hasDerivAt_id' x).mul (base_deriv x))) using 1
    rw [density]
    field_simp
    ring
  | more k hk hk' =>
    rw [H]
    convert ((hk'.const_mul ((2*(k:ℝ)+3)/(2*π))).sub
      (((hasDerivAt_id' x).pow 2).mul hk)) using 1
    rw [density,density]
    dsimp only [Pi.pow_apply]
    rw [H_step k]
    field_simp
    ring

theorem H_cont (k : ℕ) : Continuous (H k) :=
  continuous_iff_continuousAt.mpr (fun x => (H_deriv k x).continuousAt)

theorem density_cont (k : ℕ) : Continuous (density k) := by
  cases k with
  | zero => rw [density]; unfold base; fun_prop
  | succ k => rw [density]; exact continuous_id.mul (H_cont _)

theorem density_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (density (k+1)) (H k x + x * (2*π*density k x)) x := by
  rw [density]
  simpa only [one_mul] using (hasDerivAt_id' x).mul (H_deriv k x)

theorem base_le (x : ℝ) : |base x| ≤ 2 := by
  rw [base,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_cos_le_one (2*π*x)]

/-- A global bound at the origin, without any cancellation estimates at infinity. -/
theorem density_small (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 0 ≤ x → |density k x| ≤ C * x^(2*k) := by
  induction k with
  | zero => exact ⟨2, by norm_num, fun x _ => by simpa [density] using base_le x⟩
  | succ k ih =>
    obtain ⟨C,hC,hc⟩ := ih
    refine ⟨2*π*C, by positivity, fun x hx => ?_⟩
    have hh : |H k x| ≤ 2*π*C*x^(2*k)*x := by
      have hm := (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_deriv_le
        (fun y _ => (H_deriv k y).differentiableAt) (C := 2*π*C*x^(2*k))
        (fun y hy => by
          rw [(H_deriv k y).deriv,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
            mul_assoc (2*π) C]
          exact mul_le_mul_of_nonneg_left ((hc y hy.1).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hy.1 hy.2 _) hC.le)) (by positivity))
        (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)
      simpa only [H_zero,sub_zero, Real.norm_eq_abs, abs_of_nonneg hx] using hm
    rw [density,abs_mul,abs_of_nonneg hx]
    apply (mul_le_mul_of_nonneg_left hh hx).trans_eq
    rw [Nat.mul_succ,pow_add]
    ring

end SelbergZeros.Sphere
end

/-! ## SelbergZeros/CosineGaussian.lean -/

/-! Initial case of the radial Gaussian identity. -/
noncomputable section
namespace SelbergZeros.Sphere
open Real MeasureTheory Set

def heat (t x : ℝ) := exp (-(π*t) * x^2)

theorem heat_pos (t x : ℝ) : 0 < heat t x := exp_pos _

theorem heat_cont (t : ℝ) : Continuous (heat t) := by unfold heat; fun_prop

theorem heat_deriv (t x : ℝ) :
    HasDerivAt (heat t) (-(2*π*t) * x * heat t x) x := by
  unfold heat
  convert (((hasDerivAt_id' x).pow 2).const_mul (-(π*t))).exp using 1
  simp only [Pi.pow_apply]
  ring

theorem heat_int {t : ℝ} (ht : 0 < t) (m : ℕ) :
    IntegrableOn (fun x => x^m * heat t x) (Ioi 0) := by
  have hh := integrableOn_rpow_mul_exp_neg_mul_sq (mul_pos pi_pos ht)
    (show (-1:ℝ) < (m:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) m])
  simpa only [Real.rpow_natCast] using hh

theorem half_even {f : ℝ → ℝ} (hf : Integrable f) (he : ∀ x, f (-x) = f x) :
    (∫ x in Ioi (0:ℝ), 2 * f x) = ∫ x, f x := by
  have h := integral_comp_neg_Ioi 0 f
  simp_rw [he,neg_zero] at h
  rw [← integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hf,compl_Ioi, ← h,
    integral_const_mul,two_mul]

open Complex (I) in
theorem cosine_heat {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ in Ioi 0, density 0 x * heat t x) =
      (t^((1:ℝ)/2))⁻¹ * exp (-π/t) := by
  let b := ((π*t:ℝ):ℂ)
  let a := ((2*π:ℝ):ℂ)
  have hb : 0 < b.re := by simpa [b] using mul_pos pi_pos ht
  let F (x : ℝ) := Complex.exp (I*a*x) * Complex.exp (-b*x^2)
  have hi : Integrable F := by
    have hh := integrable_cexp_quadratic hb (I*a) 0
    simpa only [F,Complex.exp_add, add_zero, mul_comm (Complex.exp (-b*_))] using hh
  have re (x : ℝ) : (F x).re = cos (2*π*x) * heat t x := by
    have e : I*a*x = ((2*π*x:ℝ):ℂ) * I := by unfold a; push_cast; ring
    have e' : Complex.exp (-b*x^2) = (heat t x:ℂ) := by
      unfold b heat
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    unfold F
    rw [e,e',Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,Complex.exp_ofReal_mul_I_re]
  have hpart : (∫ x : ℝ in Ioi 0, density 0 x * heat t x) = (∫ x, F x).re := by
    have hr : (∫ x, (F x).re) = (∫ x, F x).re := integral_re hi
    rw [←hr,←half_even (f := fun x => (F x).re) hi.re (by
      intro x
      change (F (-x)).re = (F x).re
      rw [re,re,mul_neg,cos_neg]
      simp [heat])]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    change _ = 2 * (F x).re
    simp only [re,density,base,mul_assoc]
  have hpow : ((π:ℂ) / b) ^ (1 / 2 : ℂ) = (((t^((1:ℝ)/2))⁻¹:ℝ):ℂ) := by
    have ep : (π:ℂ) / b = (((t⁻¹:ℝ)):ℂ) := by
      unfold b
      push_cast
      field_simp
    rw [ep,← Real.inv_rpow ht.le,Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have he : -a^2 / (4*b) = ((-π/t : ℝ):ℂ) := by
    unfold a b
    push_cast
    field_simp
    ring
  rw [hpart]
  unfold F
  rw [fourierIntegral_gaussian hb a, hpow, he,← Complex.ofReal_exp,←Complex.ofReal_mul,
    Complex.ofReal_re]

end SelbergZeros.Sphere
end

/-! ## SelbergZeros/SphereDecay.lean -/

/-! The two decay bounds of Lemma 2.1, with the area element included. -/
noncomputable section
namespace SelbergZeros.Sphere
open Real Set

theorem H_large (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 1 ≤ x → |H k x| ≤ C * x^k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    refine ⟨2, by norm_num, fun x _ => ?_⟩
    rw [H,abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),pow_zero,mul_one]
    linarith [abs_sin_le_one (2*π*x)]
  | one =>
    refine ⟨1/(2*π)*2+2, by positivity, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    have hb : |H 0 x| ≤ 2 := by
      rw [H,abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_sin_le_one (2*π*x)]
    rw [H]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1 / (2*π)),abs_of_pos hx0,pow_one,
      add_mul,mul_comm 2 x]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (base_le x) hx0.le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb.trans (by linarith)) (by positivity)
  | more k hk hk' =>
    obtain ⟨A,hA,h₁⟩ := hk
    obtain ⟨B,hB,h₂⟩ := hk'
    let d := (2*(k:ℝ)+3)/(2*π)
    have hd : 0 < d := by unfold d; positivity
    refine ⟨d*B+A,by positivity,fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    rw [H]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hd,abs_of_nonneg (sq_nonneg x),add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((h₂ x hx).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx (by omega : k+1 ≤ k+2)) hB.le)) hd.le
    · apply (mul_le_mul_of_nonneg_left (h₁ x hx) (sq_nonneg _)).trans_eq
      rw [pow_add]
      ring

theorem density_large (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 1 ≤ x → |density k x| ≤ C * x^k := by
  cases k with
  | zero => exact ⟨2, by norm_num, fun x _ => by simpa [density] using base_le x⟩
  | succ k =>
    obtain ⟨A,hA,h₁⟩ := H_large k
    refine ⟨A,hA,fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    rw [density,abs_mul,abs_of_pos hx0]
    apply (mul_le_mul_of_nonneg_left (h₁ x hx) hx0.le).trans_eq
    rw [pow_succ]
    ring

theorem density_both (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    |density k x| ≤ C * x^(2*k) ∧ |density k x| ≤ C * x^k := by
  obtain ⟨A,hA,h₁⟩ := density_small k
  obtain ⟨B,hB,h₂⟩ := density_large k
  refine ⟨max A B, by positivity, fun x hx => ⟨(h₁ x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), ?_⟩⟩
  rcases le_total 1 x with hl|hs
  · exact (h₂ x hl).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · exact (h₁ x hx).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_of_le_one hx hs (by omega : k ≤ 2*k)) (by positivity) (by positivity))

/-- The area-weighted derivative and the density obey the same two global bounds
after one extra power of x is allowed at infinity. -/
def Decay (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    |density 12 x| + |x * deriv (density 12) x| ≤ C * x^24 ∧
    |density 12 x| + |x * deriv (density 12) x| ≤ C * x^13

theorem decay : ∃ C, Decay C := by
  obtain ⟨A,hA,h₁⟩ := density_both 12
  obtain ⟨B,hB,h₂⟩ := density_both 11
  refine ⟨2*A + 2*π*B,by positivity,fun x hx => ?_⟩
  have he : x * deriv (density 12) x = density 12 x + 2*π*x^2*density 11 x := by
    rw [(density_deriv 11 x).deriv]
    change x * (H 11 x + x * (2*π*density 11 x)) = x * H 11 x + _
    ring
  have ha := h₁ x hx
  have hb := h₂ x hx
  rw [he]
  have H := add_le_add_right (abs_add_le (density 12 x) (2*π*x^2*density 11 x)) |density 12 x|
  rw [abs_mul (2*π*x^2), abs_of_nonneg (by positivity : 0 ≤ 2*π*x^2)] at H
  have hmid : |density 12 x| ≤ A * x^13 := by
    rcases le_total 1 x with hl|hs
    · exact ha.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) hA.le)
    · exact ha.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hs (by decide)) hA.le)
  constructor
  · apply H.trans
    have he := mul_le_mul_of_nonneg_left hb.1 (by positivity : 0 ≤ 2*π*x^2)
    norm_num at he ha
    linarith
  · apply H.trans
    have he := mul_le_mul_of_nonneg_left hb.2 (by positivity : 0 ≤ 2*π*x^2)
    linarith

end SelbergZeros.Sphere
end

/-! ## SelbergZeros/SphereMoments.lean -/

/-! Gaussian pairing for all odd-dimensional densities by one integration by
parts per step. Uses the area-weighted density, so the scalar at t is t^(-k-1/2). -/
noncomputable section
namespace SelbergZeros.Sphere
open Real MeasureTheory Set Filter

variable {t : ℝ}

theorem density_heat_int (ht : 0 < t) (k : ℕ) :
    IntegrableOn (fun x => density k x * heat t x) (Ioi 0) := by
  obtain ⟨C,hC,h⟩ := density_small k
  apply ((heat_int ht (2*k)).const_mul C).mono'
    (((density_cont k).mul (heat_cont _)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_pos (heat_pos _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x (le_of_lt hx)) (heat_pos t x).le

theorem heat_tendsto (ht : 0 < t) (m : ℕ) :
    Tendsto (fun x : ℝ => x^m * heat t x) atTop (nhds 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m/2) _ (mul_pos pi_pos ht)).comp
    (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Function.comp_apply,← Real.rpow_natCast_mul hx.le,show (↑(2:ℕ):ℝ)*(m/2) = m by push_cast; ring,
    Real.rpow_natCast]
  rfl

theorem H_heat_tendsto (ht : 0 < t) (k : ℕ) :
    Tendsto (fun x => H k x * heat t x) atTop (nhds 0) := by
  obtain ⟨C,hC,h⟩ := density_small (k+1)
  have he : Tendsto (fun x : ℝ => C * (x^(2*(k+1)) * heat t x)) atTop (nhds 0) := by
    simpa using (heat_tendsto ht (2*(k+1))).const_mul C
  apply squeeze_zero_norm' _ he
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hi := h x hx0.le
  rw [density,abs_mul,abs_of_pos hx0] at hi
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (heat_pos _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left (abs_nonneg _) hx).trans hi)
    (heat_pos _ _).le

def moment (k : ℕ) (t : ℝ) := ∫ x in Ioi (0:ℝ), density k x * heat t x

theorem moment_step (ht : 0 < t) (k : ℕ) : t * moment (k+1) t = moment k t := by
  let f (x : ℝ) := H k x * heat t x
  let g (x : ℝ) := 2*π * (density k x * heat t x) - 2*π*t * (density (k+1) x * heat t x)
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt f (g x) x := by
    intro x _
    unfold f g
    convert (H_deriv k x).mul (heat_deriv t x) using 1
    rw [density]
    ring
  have hi := (density_heat_int ht k).const_mul (2*π)
  have hj := (density_heat_int ht (k+1)).const_mul (2*π*t)
  have hv := integral_Ioi_of_hasDerivAt_of_tendsto
    ((H_cont k).mul (heat_cont t) |>.continuousWithinAt) hd (hi.sub hj) (H_heat_tendsto ht k)
  unfold g at hv
  rw [integral_sub hi hj,integral_const_mul,integral_const_mul,Pi.mul_apply,H_zero,zero_mul,sub_zero] at hv
  unfold moment
  apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
  linarith

theorem moment_eq (ht : 0 < t) (k : ℕ) :
    moment k t = (t^((k:ℝ)+1/2))⁻¹ * exp (-π/t) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_add]
    exact cosine_heat ht
  | succ k ih =>
    apply mul_left_cancel₀ ht.ne'
    rw [moment_step ht,ih,Nat.cast_succ,show (k:ℝ)+1+1/2 = (k+1/2:ℝ)+1 by ring,
      Real.rpow_add ht ((k:ℝ)+1/2) 1,Real.rpow_one]
    field_simp

theorem moment_25 (ht : 0 < t) :
    moment 12 t = (t^weight)⁻¹ * exp (-π/t) := by
  rw [moment_eq ht,show ((12:ℕ):ℝ)+1/2 = weight by norm_num [weight]]

end SelbergZeros.Sphere
end

/-! ## SelbergZeros/SphereDifference.lean -/

/-! Uniform integrable majorants after substituting v = r y. -/
noncomputable section
namespace SelbergZeros.Sphere
open Real MeasureTheory Set

def envelope (v : ℝ) : ℝ := if v ≤ 1 then 1 else (v^2)⁻¹
theorem envelope_nonneg (v : ℝ) : 0 ≤ envelope v := by
  unfold envelope
  split <;> positivity

theorem envelope_int : IntegrableOn envelope (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) := by simp
    apply hi.congr_fun _ measurableSet_Ioc
    intro x hx
    simp [envelope,hx.2]
  · have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
      (by norm_num : (0:ℝ) < 1)
    apply hi.congr_fun _ measurableSet_Ioi
    intro x hx
    have h : 1 < x := hx
    change x^(-2:ℝ) = envelope x
    rw [envelope, if_neg (not_le.mpr h), Real.rpow_neg (by linarith : 0 ≤ x)]
    norm_num

def profile (v a : ℝ) := (v^15)⁻¹ * ((a^24)⁻¹ * density 12 (a*v))
def budget (C : ℝ) := C * 2^24

variable {C v a : ℝ}

theorem scaled_decay (hc : Decay C) (hv : 0 < v) (ha : 1 ≤ a) (ha' : a ≤ 2) :
    (v^15)⁻¹ * (|density 12 (a*v)| + |a*v*deriv (density 12) (a*v)|) ≤
      budget C * envelope v := by
  have ha0 : 0 < a := by linarith
  have hC := hc.1
  obtain ⟨hl,hu⟩ := hc.2 (a*v) (by positivity)
  have he := mul_le_mul_of_nonneg_right ha' hv.le
  unfold budget envelope
  split
  · rename_i h
    apply (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) he 24) hC.le)) (by positivity : 0 ≤ (v^15)⁻¹)).trans
    rw [mul_pow,mul_one,inv_mul_le_iff₀ (by positivity)]
    calc
      _ = C * 2^24 * v^24 := by ring
      _ ≤ C * 2^24 * v^15 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hv.le h (by decide)) (by positivity)
      _ = _ := mul_comm _ _
  · apply (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) he 13) hC.le)) (by positivity : 0 ≤ (v^15)⁻¹)).trans
    rw [mul_pow]
    calc
      _ = C * 2^13 * (v^2)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 13 ≤ 24)) hC.le) (by positivity)

theorem one_bound (hc : Decay C) (hv : 0 < v) :
    |profile v 1| ≤ budget C * envelope v := by
  have h := scaled_decay hc hv (le_refl 1) (by norm_num)
  rw [profile,one_pow,inv_one,one_mul,abs_mul,abs_of_pos (by positivity : 0 < (v^15)⁻¹)]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
    (by positivity)) h

theorem profile_deriv (v : ℝ) (ha : 0 < a) :
    HasDerivAt (profile v) ((v^15)⁻¹ * ((a^25)⁻¹ *
      (a*v*deriv (density 12) (a*v) - 24 * density 12 (a*v)))) a := by
  have hd : HasDerivAt (density 12) (deriv (density 12) (a*v)) (a*v) :=
    (density_deriv 11 (a*v)).differentiableAt.hasDerivAt
  have he := (hd.comp a ((hasDerivAt_id' a).mul_const v))
  have hi := ((hasDerivAt_id' a).pow 24).inv (by change a^24 ≠ 0; positivity)
  convert (hi.mul he).const_mul ((v^15)⁻¹) using 1
  simp only [Function.comp_apply,Pi.pow_apply,Pi.inv_apply]
  field_simp
  ring

theorem profile_deriv_bound (hc : Decay C) (hv : 0 < v) (ha : 1 ≤ a) (ha' : a ≤ 2) :
    ‖deriv (profile v) a‖ ≤ 24 * budget C * envelope v := by
  have ha0 : 0 < a := by linarith
  have he := scaled_decay hc hv ha ha'
  rw [(profile_deriv v ha0).deriv,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by
    positivity : 0 < (v^15)⁻¹),abs_of_pos (by positivity : 0 < (a^25)⁻¹)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_pow₀ ha))) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))
  rw [abs_mul (24:ℝ),abs_of_pos (by norm_num : (0:ℝ)<24)]
  have hh := mul_nonneg (by positivity : 0 ≤ (v^15)⁻¹) (abs_nonneg (a*v*deriv (density 12) (a*v)))
  linarith

theorem pair_bound (hc : Decay C) (hv : 0 < v) (ha : 1 ≤ a) (ha' : a ≤ 2) :
    |profile v 1 - profile v a| ≤ 24 * budget C * (a-1) * envelope v := by
  have hb : ∀ b ∈ Icc 1 a, DifferentiableAt ℝ (profile v) b :=
    fun b hb => (profile_deriv v (lt_of_lt_of_le zero_lt_one hb.1)).differentiableAt
  have he := (convex_Icc 1 a).norm_image_sub_le_of_norm_deriv_le hb
    (fun b h => profile_deriv_bound hc hv h.1 (h.2.trans ha'))
    (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha)
  rw [Real.norm_eq_abs,abs_sub_comm,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ha)] at he
  exact he.trans_eq (by ring)

end SelbergZeros.Sphere
end

/-! ## SelbergZeros/RadialIntegration.lean -/

/-! Pair the density with bounded tests, using the norm-preserving real
Hahn–Banach extension. Values on all positive-radius continuous tests are
specified by the ordinary Lebesgue integral. -/
noncomputable section
namespace SelbergZeros.Sphere
open MeasureTheory Set Filter

def mass := ∫ v in Ioi (0:ℝ), envelope v
theorem mass_nonneg : 0 ≤ mass := integral_nonneg envelope_nonneg

def regular : Submodule ℝ Test where
  carrier := {f | ContinuousOn (fun x => f x) (Ioi 0)}
  zero_mem' := continuousOn_const
  add_mem' := fun {_ _} hf hg => ContinuousOn.add hf hg
  smul_mem' := fun _ _ hf => continuousOn_const.mul hf

theorem regular_gauss (t : Time) : gaussTest t ∈ regular := by
  have hh : Continuous (fun x : ℝ => x^15 * Real.exp (-Real.pi*(t:ℝ)*x^2)) := by fun_prop
  exact hh.continuousOn.congr fun x hx => gauss_pos t hx

variable {ρ : ℝ → ℝ} {M r : ℝ}
    (hr : 0 < r) (hc : ContinuousOn ρ (Ioi 0)) (hb : ∀ v, 0 < v → |ρ v| ≤ M * envelope v)

include hb in
theorem test_major (f : Test) (r : ℝ) :
    ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), ‖ρ v * f (v/r)‖ ≤ M * envelope v * ‖f‖ := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  rw [Real.norm_eq_abs,abs_mul]
  have hi := hb v hv
  exact mul_le_mul hi (test_le f _) (abs_nonneg _) ((abs_nonneg _).trans hi)

include hr hc hb in
theorem test_int (f : regular) :
    IntegrableOn (fun v => ρ v * (f:Test) (v/r)) (Ioi 0) := by
  have hf : ContinuousOn (fun x => (f:Test) x) (Ioi (0:ℝ)) := f.2
  have hh := hf.comp (show ContinuousOn (fun x : ℝ => x/r) (Ioi (0:ℝ)) by fun_prop)
    (fun x hx => div_pos hx hr)
  exact ((envelope_int.const_mul M).mul_const ‖(f:Test)‖).mono'
    ((hc.mul hh).aestronglyMeasurable measurableSet_Ioi) (test_major hb _ _)

include hr hc hb in
theorem extend_integral (hm : 0 ≤ M) :
    ∃ k : MeasureSpace25, ‖k‖ ≤ M * mass ∧ ∀ t : Time,
      k (gaussTest t) = ∫ v in Ioi (0:ℝ), ρ v * gaussTest t (v/r) := by
  let L : regular →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ v in Ioi (0:ℝ), ρ v * (f:Test) (v/r)
      map_add' := by
        intro f g
        change (∫ v in Ioi (0:ℝ), ρ v * ((f:Test) (v/r) + (g:Test) (v/r))) = _
        simp_rw [mul_add]
        exact integral_add (test_int hr hc hb f) (test_int hr hc hb g)
      map_smul' := by
        intro c f
        change (∫ v in Ioi (0:ℝ), ρ v * (c * (f:Test) (v/r))) = c * _
        simp_rw [mul_left_comm _ c,integral_const_mul] }
  have hn : ∀ f : regular, ‖L f‖ ≤ M*mass * ‖f‖ := by
    intro f
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono_ae (test_int hr hc hb f).norm
      ((envelope_int.const_mul M).mul_const ‖(f:Test)‖) (test_major hb _ _)).trans_eq
    rw [integral_mul_const,integral_const_mul]
    rfl
  let L' := L.mkContinuous (M*mass) hn
  obtain ⟨k,hk,hkn⟩ := Real.exists_extension_norm_eq regular L'
  refine ⟨k,hkn.trans_le (L'.opNorm_le_bound (mul_nonneg hm mass_nonneg) hn),fun t => ?_⟩
  exact hk ⟨gaussTest t, regular_gauss t⟩

end SelbergZeros.Sphere
end

/-! ## SelbergZeros/ScaledGaussian.lean -/

/-! Scale the Gaussian identities exactly, retaining the normalization of the
weighted measure space. -/
noncomputable section
namespace SelbergZeros.Sphere
open Real MeasureTheory Set

variable {a r : ℝ}

theorem profile_cont (a : ℝ) : ContinuousOn (fun v => profile v a) (Ioi 0) := by
  refine ContinuousOn.mul ?_ (continuousOn_const.mul
    ((density_cont 12).comp (continuous_const.mul continuous_id)).continuousOn)
  exact (continuousOn_id.pow 15).inv₀ (fun x hx => pow_ne_zero _ (ne_of_gt hx))

theorem shifted_moment (hr : 0 < r) (ha : 0 < a) (t : Time) :
    moment 12 ((t:ℝ)/(a*r)^2) = (a*r)^25 * reflectedGauss t (a*r) := by
  have ht := t.2
  have hu : 0 < a*r := mul_pos ha hr
  have hp : ((a*r)^2)^weight = (a*r)^25 := by
    rw [← Real.rpow_natCast_mul hu.le]
    norm_num [weight]
  rw [moment_25 (by positivity), Real.div_rpow ht.le (sq_nonneg _),hp,reflectedGauss,
    show (reciprocalTime t:ℝ) = (t:ℝ)⁻¹ from rfl, div_eq_mul_inv (-π),inv_div,inv_div,div_eq_mul_inv,div_eq_mul_inv]
  ring_nf

theorem profile_transform (hr : 0 < r) (ha : 0 < a) (t : Time) :
    (∫ v in Ioi (0:ℝ), (r^5 * profile v a) * gaussTest t (v/r)) =
      r^15 * reflectedGauss t (a*r) := by
  let s := (t:ℝ)/(a*r)^2
  let g (x : ℝ) := density 12 x * heat s x
  have he : (∫ v in Ioi (0:ℝ), g (a*v)) = a⁻¹ * moment 12 s := by
    rw [integral_comp_mul_left_Ioi g 0 ha,mul_zero,smul_eq_mul]
    rfl
  calc
    _ = ∫ v in Ioi (0:ℝ), ((r^10)⁻¹*(a^24)⁻¹) * g (a*v) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v hv
      have hv' : 0 < v := hv
      dsimp only
      rw [gauss_pos _ (div_pos hv' hr)]
      have hex : -π*(t:ℝ)*(v/r)^2 = -(π*s)*(a*v)^2 := by unfold s; field_simp
      unfold profile g heat
      rw [hex]
      field_simp
    _ = _ := by
      rw [integral_const_mul,he,shifted_moment hr ha t]
      field_simp

end SelbergZeros.Sphere
end

/-! ## SelbergZeros/SphereConclusion.lean -/

/-! The two bounded functionals of Lemma 2.1, and the resulting theorem with
only the prime input (1). -/
noncomputable section
namespace SelbergZeros
open MeasureTheory Set

namespace Sphere

variable {C r a : ℝ} (hc : Decay C) (hr : 0 < r)

def scaled (r a v : ℝ) := r^5 * profile v a

theorem scaled_cont (r a : ℝ) : ContinuousOn (scaled r a) (Ioi 0) :=
  continuousOn_const.mul (profile_cont a)

include hc hr in
theorem single_major (v : ℝ) (hv : 0 < v) :
    |scaled r 1 v| ≤ r^5 * budget C * envelope v := by
  rw [scaled,abs_mul,abs_of_pos (by positivity : 0 < r^5),mul_assoc]
  exact mul_le_mul_of_nonneg_left (one_bound hc hv) (by positivity)

include hc hr in
theorem pair_major (ha : 1 ≤ a) (ha' : a ≤ 2) (v : ℝ) (hv : 0 < v) :
    |scaled r 1 v - scaled r a v| ≤ r^5 * (24 * budget C * (a-1)) * envelope v := by
  rw [scaled,scaled,←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < r^5),mul_assoc (r^5)]
  exact mul_le_mul_of_nonneg_left (pair_bound hc hv ha ha') (by positivity)

include hc hr in
theorem scaled_int (ha : 1 ≤ a) (ha' : a ≤ 2) (t : Time) :
    IntegrableOn (fun v => scaled r a v * gaussTest t (v/r)) (Ioi 0) := by
  apply test_int hr (scaled_cont r a) (M := r^5 * budget C + r^5 * (24 * budget C * (a-1)))
    _ (⟨gaussTest t,regular_gauss t⟩ : regular)
  intro v hv
  rw [add_mul]
  have h := abs_sub (scaled r 1 v) (scaled r 1 v - scaled r a v)
  rw [sub_sub_cancel] at h
  exact h.trans (add_le_add (single_major hc hr v hv) (pair_major hc hr ha ha' v hv))

def constant (C : ℝ) := 1 + 24 * budget C * mass

include hc in
theorem estimates : SphereEstimates (constant C) := by
  have hp := mass_nonneg
  have hb : 0 < budget C := mul_pos hc.1 (by positivity)
  have hc' : 24 * budget C * mass ≤ constant C := by unfold constant; linarith
  refine ⟨by unfold constant; positivity, ?_, ?_⟩
  · intro r hr
    obtain ⟨k,hk,hv⟩ := extend_integral hr (scaled_cont r 1) (single_major hc hr) (by positivity)
    refine ⟨k,hk.trans ?_,fun t => ?_⟩
    · have h1 : budget C * mass ≤ constant C := by nlinarith
      exact le_trans (by ring_nf; exact le_rfl : _ ≤ budget C * mass * r^5)
        (mul_le_mul_of_nonneg_right h1 (by positivity))
    · rw [hv]
      simpa only [one_mul,scaled] using profile_transform hr zero_lt_one t
  · intro r u hr hru hu
    let a := u/r
    have ha : 1 ≤ a := (one_le_div hr).mpr hru
    have ha' : a ≤ 2 := (div_le_iff₀ hr).mpr hu
    have hpos : 0 < a := by linarith
    have he : a*r = u := div_mul_cancel₀ _ hr.ne'
    obtain ⟨k,hk,hv⟩ := extend_integral hr ((scaled_cont r 1).sub (scaled_cont r a))
      (pair_major hc hr ha ha') (by have := sub_nonneg.mpr ha; positivity)
    refine ⟨k,hk.trans ?_,fun t => ?_⟩
    · rw [←he]
      have h : 0 ≤ a*r-r := sub_nonneg.mpr (he.symm ▸ hru)
      calc
        _ = 24 * budget C * mass * r^4 * (a*r-r) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (by positivity)) h
    · rw [hv]
      simp only [sub_mul]
      rw [integral_sub (scaled_int hc hr le_rfl (by norm_num) t) (scaled_int hc hr ha ha' t)]
      unfold scaled
      rw [profile_transform hr zero_lt_one,profile_transform hr hpos,one_mul,he,mul_sub]

end Sphere

theorem sphere_estimates : ∃ B, SphereEstimates B := by
  obtain ⟨C,h⟩ := Sphere.decay
  exact ⟨_,Sphere.estimates h⟩

theorem radialTask : RadialTask := radialTask_of_sphere sphere_estimates

theorem theorem11_of_primes (p : ShortIntervalPrimes) : Theorem11 :=
  theorem11_of_radial p radialTask

theorem not_selbergGRH_of_primes (p : ShortIntervalPrimes) : ¬ SelbergGRH :=
  (theorem11_of_primes p).refutes

end SelbergZeros
end

/-! ## SelbergZeros/ZetaEuler.lean -/

/-! Auxiliary prime argument. The Selberg-class hypothesis applies in particular
to the ordinary Riemann zeta function. Here we verify its Euler-log condition. -/
noncomputable section
namespace SelbergZeros.Zeta
open Complex

def b : ℕ → ℂ := Function.extend powerIndex
  (fun x => 1 / ((x.2+1 : ℕ) : ℂ)) (fun _ => 0)

theorem b_at (p : Nat.Primes) (k : ℕ) :
    b (powerIndex (p,k)) = 1 / ((k+1 : ℕ) : ℂ) :=
  powerIndex_inj.extend_apply _ _ (p,k)

theorem b_off {n : ℕ} (h : n ∉ Set.range powerIndex) : b n = 0 :=
  Function.extend_apply' _ _ _ h

theorem b_zero : b 0 = 0 := by
  apply b_off
  rintro ⟨⟨p,k⟩,hp⟩
  exact (pow_ne_zero _ p.property.ne_zero) hp

theorem b_bound (n : ℕ) : ‖b n‖ ≤ 1 := by
  by_cases hn : n ∈ Set.range powerIndex
  · obtain ⟨⟨p,k⟩,rfl⟩ := hn
    rw [b_at,norm_div,norm_one,norm_natCast]
    exact div_le_one_of_le₀ (by simp) (by positivity)
  · simp [b_off hn]

variable {s : ℂ}

theorem b_summable (hs : 1 < s.re) : LSeriesSummable b s :=
  LSeriesSummable_of_le_const_mul_rpow hs ⟨1,fun n _ => by simpa using b_bound n⟩

theorem b_log (hs : 1 < s.re) : riemannZeta s = exp (LSeries b s) := by
  have hh (p : Nat.Primes) : HasSum (fun k => LSeries.term b s (powerIndex (p,k)))
      (-Complex.log (1 - atPrime p s)) := by
    have hu := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log (prime_small p hs))
    have ht : HasSum (fun k : ℕ => atPrime p s ^ (k+1) / ((k+1:ℕ):ℂ))
        (-Complex.log (1-atPrime p s)) := by simpa using hu
    refine ht.congr_fun fun k => ?_
    rw [LSeries.term_def₀ b_zero,b_at]
    simp only [powerIndex, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
      Complex.cpow_nat_mul, atPrime]
    ring
  have hi : HasSum (LSeries.term b s) (LSeries b s) := (b_summable hs).LSeriesHasSum
  have ha := (powerIndex_inj.hasSum_iff (f := LSeries.term b s)
    (fun n hn => by simp [LSeries.term,b_off hn])).mpr hi
  refine (riemannZeta_eulerProduct_hasProd hs).unique
    ((ha.prod_fiberwise (g := fun p => -Complex.log (1-atPrime p s)) hh).cexp.congr_fun ?_)
  intro p
  have hn : 1-atPrime p s ≠ 0 := by
    intro he
    have h := prime_small p hs
    rw [←sub_eq_zero.mp he,norm_one] at h
    exact lt_irrefl _ h
  rw [Function.comp_apply,Complex.exp_neg,Complex.exp_log hn]
  rfl

theorem euler : EulerLog riemannZeta := by
  refine ⟨b,?_,⟨0,1,by norm_num,by norm_num,fun n _ => by simpa using b_bound n⟩,
    fun _ hs => ⟨b_summable hs,b_log hs⟩⟩
  intro n hn
  by_cases he : n ∈ Set.range powerIndex
  · obtain ⟨⟨p,k⟩,rfl⟩ := he
    exact ⟨p,k+1,p.property,by omega,rfl⟩
  exact (hn (b_off he)).elim

theorem lower_line : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s.re = 2 → c ≤ ‖riemannZeta s‖ := by
  have hi : Summable (fun n : ℕ => (n:ℝ)^(-(2:ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨Real.exp (-(∑' n : ℕ, (n:ℝ)^(-(2:ℝ)))),Real.exp_pos _, fun s hs => ?_⟩
  have hs' : 1 < s.re := by linarith
  have hb : ‖LSeries b s‖ ≤ (∑' n : ℕ, (n:ℝ)^(-(2:ℝ))) := by
    have hh : HasSum (LSeries.term b s) (LSeries b s) := (b_summable hs').LSeriesHasSum
    apply hh.norm_le_of_bounded hi.hasSum
    intro n
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [LSeries.term]; positivity
    rw [LSeries.term_def₀ b_zero,norm_mul,Complex.norm_natCast_cpow_of_pos hn,neg_re,hs]
    exact mul_le_of_le_one_left (by positivity) (b_bound _)
  rw [b_log hs',norm_exp,Real.exp_le_exp]
  linarith [(abs_le.mp (Complex.abs_re_le_norm (LSeries b s))).1]

end SelbergZeros.Zeta
end

/-! ## SelbergZeros/ZetaPole.lean -/

/-! Removal of the pole, conjugation, and the precise one-factor functional equation. -/
noncomputable section
namespace SelbergZeros.Zeta
open Filter Set Complex
open scoped ComplexConjugate Topology

def regularized : ℂ → ℂ := Function.update (fun s => (s-1)*riemannZeta s) 1 1
@[simp] theorem regularized_one : regularized 1 = 1 := Function.update_self _ _ _
theorem regularized_eq {s : ℂ} (h : s ≠ 1) : regularized s = (s-1)*riemannZeta s :=
  Function.update_of_ne h _ _

theorem regularized_near {s : ℂ} (h : s ≠ 1) :
    regularized =ᶠ[𝓝 s] fun z => (z-1)*riemannZeta z :=
  (show ∀ᶠ z : ℂ in 𝓝 s, z ≠ 1 from isOpen_ne.mem_nhds h).mono fun _ hz => regularized_eq hz

theorem entire : Differentiable ℂ regularized := by
  apply differentiableOn_univ.mp
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (c := (1:ℂ)) univ_mem).mp
  refine ⟨?_,continuousAt_update_same.mpr riemannZeta_residue_one⟩
  intro s hs
  have hn : s ≠ 1 := hs.2
  exact ((((show DifferentiableAt ℂ (fun z : ℂ => z-1) s by fun_prop).mul
    (differentiableAt_riemannZeta hn)).congr_of_eventuallyEq
      (regularized_near hn))).differentiableWithinAt

theorem conj_right {s : ℂ} (hs : 1 < s.re) :
    conj (riemannZeta (conj s)) = riemannZeta s := by
  rw [zeta_eq_tsum_one_div_nat_cpow (show 1 < (conj s).re from hs),
    zeta_eq_tsum_one_div_nat_cpow hs,Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  have h : (n:ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast,Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  rw [map_div₀,map_one,←Complex.conj_cpow _ _ h,map_natCast]

theorem conj_ne_one {s : ℂ} (h : s ≠ 1) : conj s ≠ 1 := by
  intro he
  apply h
  simpa using congrArg (starRingEnd ℂ) he

theorem regularized_conj (s : ℂ) : conj (regularized (conj s)) = regularized s := by
  have hd : Differentiable ℂ (conj ∘ regularized ∘ conj) := fun z => by
    simpa only [starRingEnd_self_apply] using (entire (conj z)).conj_conj
  have he : (conj ∘ regularized ∘ conj) = regularized := by
    apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := (2:ℂ))
      (fun z _ => hd.analyticAt z) (fun z _ => entire.analyticAt z)
    apply Eventually.frequently
    have hh : ∀ᶠ z : ℂ in 𝓝 (2:ℂ), 1 < z.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : 1 < (2:ℂ).re)
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with z hz
    have hn : z ≠ 1 := by intro h; rw [h,one_re] at hz; exact lt_irrefl _ hz
    have hn' : conj z ≠ 1 := conj_ne_one hn
    rw [Function.comp_apply, Function.comp_apply,regularized_eq hn',regularized_eq hn,
      map_mul,map_sub,map_one,starRingEnd_self_apply,conj_right hz]
  exact congrFun he s

theorem conjugate {s : ℂ} (hs : s ≠ 1) : conj (riemannZeta (conj s)) = riemannZeta s := by
  have h := regularized_conj s
  rw [regularized_eq (conj_ne_one hs),regularized_eq hs,
    map_mul,map_sub,map_one,starRingEnd_self_apply] at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs) h

def data : GammaData where
  logQ := -(Real.log Real.pi)/2
  r := 1
  scale := fun _ => 1/2
  shift := fun _ => 0
  pos := by norm_num
  admissible := by simp
  ε := 1
  unit := norm_one

theorem factor (s : ℂ) : data.factor s = Gammaℝ s := by
  simp [GammaData.factor,data,Gammaℝ_def]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    ← Complex.ofReal_log Real.pi_pos.le]
  congr 2 <;> ring

theorem factor_conj (s : ℂ) : conj (data.factor (conj s)) = data.factor s := by
  simp [GammaData.factor, data, ←Complex.exp_conj, ←Complex.Gamma_conj, map_ofNat]

theorem completed {s : ℂ} (h : s ≠ 0) (hn : data.factor s ≠ 0) :
    data.factor s * riemannZeta s = completedRiemannZeta s := by
  rw [factor] at hn ⊢
  rw [riemannZeta_def_of_ne_zero h,mul_div_cancel₀ _ hn]

theorem equation : data.Equation riemannZeta := by
  intro s h0 h1 hg hg'
  rw [show 1-conj s = conj (1-s) by simp] at hg' ⊢
  have hn : 1-s ≠ 1 := by simpa
  have hf : data.factor (1-s) ≠ 0 := by
    rw [←factor_conj]
    exact (map_ne_zero _).mpr hg'
  rw [map_mul,factor_conj,conjugate hn,show data.ε = 1 from rfl,one_mul,
    completed h0 hg,completed (sub_ne_zero.mpr (Ne.symm h1)) hf,completedRiemannZeta_one_sub]

end SelbergZeros.Zeta
end

/-! ## SelbergZeros/ZetaFraction.lean -/

/-! The fractional-part integral. This yields polynomial growth away from
the left half-plane and, later, a bound on the logarithmic derivative. -/
noncomputable section
namespace SelbergZeros.Zeta
open Filter Set Complex MeasureTheory Asymptotics
open scoped Topology

def rem (x : ℝ) : ℂ := if 1 < x then (⌊x⌋₊:ℂ) - x else 0
theorem rem_meas : Measurable rem := by
  unfold rem
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem rem_bound (x : ℝ) : ‖rem x‖ ≤ 1 := by
  rw [rem]
  split
  · rename_i h
    rw [← Complex.ofReal_natCast,←Complex.ofReal_sub,norm_real,Real.norm_eq_abs]
    have h₁ := Nat.floor_le (by linarith : 0 ≤ x)
    have h₂ := Nat.lt_floor_add_one x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp

theorem rem_local : LocallyIntegrableOn rem (Ioi 0) :=
  (locallyIntegrableOn_const (1:ℝ)).mono rem_meas.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using rem_bound x)

def frac (s : ℂ) := mellin rem (-s)

variable {s : ℂ}

theorem frac_diff (hs : 0 < s.re) : DifferentiableAt ℂ frac s := by
  have ht : rem =O[atTop] (fun x : ℝ => x^(-(0:ℝ))) :=
    isBigO_of_le _ (fun x => by simpa using rem_bound x)
  have he : rem =O[𝓝[>] 0] (fun x : ℝ => x^(-((-s).re-1))) := by
    apply IsBigO.of_bound 1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx
    rw [rem,if_neg (not_lt.mpr (le_of_lt hx)),norm_zero,one_mul]
    exact norm_nonneg _
  have hd := mellin_differentiableAt_of_isBigO_rpow rem_local ht
    (by simpa using hs : (-s).re < 0) he (by linarith)
  exact hd.comp s (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => -z) s)

theorem frac_integral (s : ℂ) :
    frac s = ∫ x in Ioi (1:ℝ), rem x * (x:ℂ)^(-(s+1)) := by
  rw [frac,mellin]
  let g (x : ℝ) := rem x * (x:ℂ)^(-(s+1))
  have he : (fun x : ℝ => (x:ℂ)^(-s-1) • rem x) = (Ioi (1:ℝ)).indicator g := by
    ext x
    by_cases h : 1 < x
    · rw [indicator_of_mem (show x ∈ Ioi (1:ℝ) from h),smul_eq_mul]
      unfold g
      rw [mul_comm,neg_add,sub_eq_add_neg]
    · simp [rem,h]
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi zero_le_one)]

theorem frac_major (_hs : 0 < s.re) :
    ∀ᵐ x ∂volume.restrict (Ioi (1:ℝ)), ‖rem x * (x:ℂ)^(-(s+1))‖ ≤ x^(-s.re-1) := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have h : 0 < x := lt_trans zero_lt_one hx
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos h,neg_re,add_re,one_re,neg_add,←sub_eq_add_neg]
  exact mul_le_of_le_one_left (by positivity) (rem_bound x)

theorem frac_int (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => rem x * (x:ℂ)^(-(s+1))) (Ioi 1) := by
  apply (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) zero_lt_one).mono' _
    (frac_major hs)
  exact rem_meas.aestronglyMeasurable.mul
    (integrableOn_Ioi_cpow_of_lt (show (-(s+1)).re < -1 by simp; exact hs) zero_lt_one).aestronglyMeasurable

theorem frac_le (hs : 0 < s.re) : ‖frac s‖ ≤ 1/s.re := by
  have he : -s.re-1 < -1 := by linarith
  rw [frac_integral]
  apply (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt he zero_lt_one)
    (frac_major hs)).trans_eq
  rw [integral_Ioi_rpow_of_lt he zero_lt_one,Real.one_rpow]
  ring

theorem floor_integral (hs : 1 < s.re) :
    riemannZeta s = s * ∫ x in Ioi (1:ℝ), (⌊x⌋₊:ℂ)*(x:ℂ)^(-(s+1)) := by
  have ho : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, ‖(1:ℂ)‖) =O[atTop]
      (fun n : ℕ => (n:ℝ)^(1:ℝ)) := by
    simp
    exact isBigO_refl _ _
  rw [← LSeries_one_eq_riemannZeta hs,LSeries_eq_mul_integral' (1 : ℕ → ℂ) zero_le_one hs ho]
  simp

theorem frac_zeta (hs : 1 < s.re) : riemannZeta s = s * (frac s + 1/(s-1)) := by
  have hp : 0 < s.re := by linarith
  have hu : (-s).re < -1 := by rw [neg_re]; linarith
  have hi : (∫ x in Ioi (1:ℝ), (x:ℂ)^(-s)) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt hu zero_lt_one,ofReal_one,Complex.one_cpow]
    rw [show -s+1 = -(s-1) by ring,neg_div_neg_eq]
  rw [floor_integral hs,frac_integral,←hi,
    ←integral_add (frac_int hp) (integrableOn_Ioi_cpow_of_lt hu zero_lt_one)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  dsimp only
  rw [rem,if_pos (show 1 < x from hx),sub_mul,sub_add_eq_add_sub]
  have he : (x:ℂ) * (x:ℂ)^(-(s+1)) = (x:ℂ)^(-s) := by
    rw [show -(s+1) = -s - 1 by ring,Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'),
      Complex.cpow_one,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hx0.ne')]
  rw [he,add_sub_cancel_right]

end SelbergZeros.Zeta
end

/-! ## SelbergZeros/ZetaRight.lean -/

/-! Continuation of the fractional-part formula and an explicit uniform bound. -/
noncomputable section
namespace SelbergZeros.Zeta
open Filter Set Complex
open scoped Topology

variable {s : ℂ}

theorem right_formula (hs : 0 < s.re) :
    regularized s = s * ((s-1) * frac s + 1) := by
  let U := {z : ℂ | 0 < z.re}
  let g (z : ℂ) := z * ((z-1)*frac z + 1)
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ g U := by
    intro z hz
    unfold g
    exact (show DifferentiableAt ℂ (fun w : ℂ => w*((w-1)*frac w+1)) z by
      have := frac_diff (show 0 < z.re from hz)
      fun_prop).differentiableWithinAt
  have he : regularized =ᶠ[𝓝 (2:ℂ)] g := by
    have hh : ∀ᶠ z : ℂ in 𝓝 (2:ℂ), 1 < z.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : 1 < (2:ℂ).re)
    filter_upwards [hh] with z hz
    have hn : z ≠ 1 := by intro h; rw [h,one_re] at hz; exact lt_irrefl _ hz
    unfold g
    rw [regularized_eq hn,frac_zeta hz]
    rw [mul_left_comm (z-1) z, mul_add (z-1), mul_div_cancel₀ _ (sub_ne_zero.mpr hn)]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => entire.analyticAt z) (hd.analyticOnNhd ho)
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : 0 < (2:ℂ).re) he hs

theorem right_bound (hs : 1/4 ≤ s.re) :
    ‖regularized s‖ ≤ 5 * (1 + ‖s‖)^2 := by
  have hp : 0 < s.re := by linarith
  have hf : ‖frac s‖ ≤ 4 := (frac_le hp).trans ((div_le_iff₀ hp).mpr (by linarith))
  have hz : ‖s-1‖ ≤ ‖s‖+1 := by simpa using norm_sub_le s 1
  rw [right_formula hp,norm_mul]
  have hb : ‖(s-1)*frac s+1‖ ≤ (‖s‖+1)*4+1 := by
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_mul]
    exact add_le_add_left (mul_le_mul hz hf (norm_nonneg _) (by positivity)) _
  apply (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
  nlinarith [norm_nonneg s]

theorem lower_regularized : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s.re = 2 → c ≤ ‖regularized s‖ := by
  obtain ⟨c,hc,h⟩ := lower_line
  refine ⟨c,hc,fun z hz => ?_⟩
  have hn : z ≠ 1 := by intro he; norm_num [he] at hz
  have hd : 1 ≤ ‖z-1‖ := by
    have h := re_le_norm (z-1)
    rw [sub_re,hz,one_re] at h
    linarith
  rw [regularized_eq hn,norm_mul]
  exact (h z hz).trans (le_mul_of_one_le_left (norm_nonneg _) hd)

end SelbergZeros.Zeta
end

/-! ## SelbergZeros/ZetaGamma.lean -/

/-! Bounds in the reflected half-plane for the finite-order condition. -/
noncomputable section
namespace SelbergZeros.Zeta
open MeasureTheory Set Complex

private theorem upper_log (z : ℂ) (hz : 0 ≤ z.re) (x : ℝ) (hx : 0 < x) :
    Real.log x * z.re ≤ 2 * ‖z‖^2 + x/2 := by
  have he := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ) < 1 / 2)
  rw [←Real.sqrt_eq_rpow] at he
  have hi := (mul_le_mul_of_nonneg_right he hz).trans
    (mul_le_mul_of_nonneg_left (re_le_norm z) (by positivity))
  nlinarith [Real.sq_sqrt hx.le, sq_nonneg (Real.sqrt x - 2*‖z‖)]

theorem shifted_gamma (z : ℂ) (hz : 0 < z.re) :
    ‖Gamma (z+1)‖ ≤ 2 * Real.exp (2*‖z‖^2) := by
  let c := Real.exp (2*‖z‖^2)
  have hn : (-(1/2):ℝ) < 0 := by norm_num
  have hi := (integrableOn_exp_mul_Ioi hn 0).const_mul c
  rw [Gamma_eq_integral (by simp; linarith : 0 < (z+1).re),GammaIntegral]
  apply (norm_integral_le_of_norm_le hi ?_).trans_eq
  · rw [integral_const_mul, integral_exp_mul_Ioi hn,mul_zero,Real.exp_zero]
    unfold c
    ring
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,add_sub_cancel_right,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0,Real.rpow_def_of_pos hx0]
    unfold c
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith [upper_log z hz.le x hx0]

theorem cosine_bound (z : ℂ) : ‖cos z‖ ≤ Real.exp ‖z‖ := by
  have he (w : ℂ) : ‖exp (w*I)‖ ≤ Real.exp ‖w‖ := by
    rw [norm_exp,Real.exp_le_exp]
    exact (re_le_norm _).trans_eq (by rw [norm_mul,norm_I,mul_one])
  rw [Complex.cos,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have hn := he (-z)
  rw [norm_neg] at hn
  linarith [norm_add_le (exp (z*I)) (exp (-z*I)),he z]

theorem reflected_factor (z : ℂ) (hz : 0 < z.re) :
    ‖(2 * ↑Real.pi : ℂ)^(-z)‖ ≤ 1 := by
  rw [show (2 * ↑Real.pi : ℂ) = ((2*Real.pi:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)

end SelbergZeros.Zeta
end

/-! ## SelbergZeros/ZetaMembership.lean -/

/-! The ordinary zeta function satisfies exactly the class axioms used here. -/
noncomputable section
namespace SelbergZeros.Zeta
open Set Complex

private theorem left_identity {s : ℂ} (hs : s.re ≤ 1/4) (h : 1 ≤ ‖s‖) :
    regularized s = -2 * (2 * ↑Real.pi : ℂ)^(-(1-s)) * Gamma ((1-s)+1) *
      cos (↑Real.pi*(1-s)/2) * riemannZeta (1-s) := by
  have hn : s ≠ 1 := by intro he; norm_num [he] at hs
  have hm : 1-s ≠ 1 := by intro he; simp at he; norm_num [he] at h
  have hu : ∀ n : ℕ, (1-s) ≠ -(n:ℂ) := by
    intro n he
    have hh := congrArg Complex.re he
    rw [sub_re,one_re,neg_re,natCast_re] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have he := riemannZeta_one_sub hu hm
  rw [sub_sub_cancel] at he
  rw [regularized_eq hn,he,Gamma_add_one _ (sub_ne_zero.mpr hn.symm)]
  ring

private theorem left_bound {s : ℂ} (hs : s.re ≤ 1/4) (h : 1 ≤ ‖s‖) :
    ‖regularized s‖ ≤ Real.exp ((82+Real.pi) * (1+‖s‖)^2) := by
  let z := 1-s
  let P := (1+‖s‖)^2
  have hz : 1/4 ≤ z.re := by unfold z; rw [sub_re,one_re]; linarith
  have hz0 : 0 < z.re := by linarith
  have hz' : z ≠ 1 := by intro he; simp [z] at he; norm_num [he] at h
  have hu : ‖z‖ ≤ 1+‖s‖ := by simpa [z] using norm_sub_le (1:ℂ) s
  have hp : ‖z‖ ≤ P := by unfold P; nlinarith
  have hf : ‖riemannZeta z‖ ≤ 20 * P := by
    have he := right_bound hz
    rw [regularized_eq hz',norm_mul,show z-1 = -s by unfold z; ring,norm_neg] at he
    apply ((le_mul_of_one_le_left (norm_nonneg _) h).trans he).trans
    unfold P
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖z‖)
      (by linarith : 1+‖z‖ ≤ 2*(1+‖s‖)) 2]
  have hg : ‖Gamma (z+1)‖ ≤ 2 * Real.exp (2*P) := by
    apply (shifted_gamma z hz0).trans
    have he : ‖z‖^2 ≤ P := pow_le_pow_left₀ (norm_nonneg _) hu 2
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hc : ‖cos (↑Real.pi*z/2)‖ ≤ Real.exp (Real.pi*P) := by
    apply (cosine_bound _).trans
    rw [Real.exp_le_exp,norm_div,norm_mul,Complex.norm_ofNat,norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    linarith [mul_le_mul_of_nonneg_left hp Real.pi_pos.le,mul_nonneg Real.pi_pos.le (norm_nonneg z)]
  rw [left_identity hs h,norm_mul,norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat]
  apply (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (reflected_factor z hz0) (by norm_num : (0:ℝ) ≤ 2)) hg (norm_nonneg _) (by norm_num))
      hc (norm_nonneg _) (by positivity)) hf (norm_nonneg _) (by positivity)).trans
  calc
    _ = 80*P*(Real.exp (2*P) * Real.exp (Real.pi*P)) := by ring
    _ ≤ Real.exp (80*P)*(Real.exp (2*P) * Real.exp (Real.pi*P)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (80*P)]) (by positivity)
    _ = _ := by rw [←Real.exp_add,←Real.exp_add]; unfold P; ring_nf

theorem finite : FiniteGrowth regularized := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    entire.continuous.continuousOn
  let A := 82+Real.pi+|B|
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A,ha,2,fun s => ?_⟩
  have hp : 1 ≤ (1+‖s‖)^2 := one_le_pow₀ (by simp)
  have hA : 82+Real.pi ≤ A := le_add_of_nonneg_right (abs_nonneg _)
  rcases le_total ‖s‖ 1 with h|h
  · have hb : ‖regularized s‖ ≤ B := hB s (by simpa using h)
    have h' : B ≤ A := by unfold A; linarith [le_abs_self B,Real.pi_pos]
    have hu := mul_le_mul_of_nonneg_left hp ha.le
    linarith [Real.add_one_le_exp (A*(1+‖s‖)^2)]
  rcases le_total s.re (1/4) with hs|hs
  · exact (left_bound hs h).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA
      (sq_nonneg _)))
  exact (right_bound hs).trans ((mul_le_mul_of_nonneg_right
    (show 5 ≤ A by linarith [Real.pi_pos]) (sq_nonneg _)).trans (by
      linarith [Real.add_one_le_exp (A*(1+‖s‖)^2)]))

theorem member : IsSelberg riemannZeta := by
  refine ⟨⟨1,rfl,?_,fun _ hs => LSeriesHasSum_one hs⟩,
    ⟨1,regularized,entire,finite,fun _ hs => by rw [pow_one,regularized_eq hs]⟩,
    ⟨data,equation⟩,euler⟩
  intro ε hε
  refine ⟨1,fun n hn => ?_⟩
  rw [Pi.one_apply,norm_one,one_mul]
  exact Real.one_le_rpow (by exact_mod_cast Nat.pos_of_ne_zero hn) hε.le

def ZeroFree : Prop := ∀ s : ℂ, 1/2 < s.re → regularized s ≠ 0

theorem zeroFree_of_grh (h : SelbergGRH) : ZeroFree := by
  intro s hs
  by_cases hn : s = 1
  · simp [hn]
  rw [regularized_eq hn]
  apply mul_ne_zero (sub_ne_zero.mpr hn)
  rcases lt_or_ge s.re 1 with hu|hu
  · exact fun hz => (ne_of_gt hs) (h _ member s (by linarith) hu hz)
  exact riemannZeta_ne_zero_of_one_le_re hu

end SelbergZeros.Zeta
end

/-! ## SelbergZeros/ZetaBranch.lean -/

/-! A logarithm of the normalized, pole-removed zeta function in each translated disk.
No branch cut for the principal logarithm is needed. -/
noncomputable section
namespace SelbergZeros.Zeta
open Complex Metric Set

def D (s : ℂ) := deriv regularized s / regularized s

variable (h : ZeroFree) {s c z : ℂ}

include h in
theorem D_diff (hs : 1/2 < s.re) : DifferentiableAt ℂ D s :=
  (entire.analyticAt s).deriv.differentiableAt.div (entire s) (h _ hs)

theorem disk_re (hc : c.re = 2) (hz : z ∈ ball (0:ℂ) (3/2)) :
    1/2 < (c+z).re := by
  rw [Complex.add_re,hc]
  linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1,mem_ball_zero_iff.mp hz]

include h in
theorem branch (hc : c.re = 2) : ∃ g : ℂ → ℂ, g 0 = 0 ∧
    ∀ z ∈ ball (0:ℂ) (3/2), HasDerivAt g (D (c+z)) z ∧
      exp (g z) * regularized c = regularized (c+z) := by
  let U := ball (0:ℂ) (3/2)
  have h0 : (0:ℂ) ∈ U := mem_ball_self (by norm_num)
  have hd : DifferentiableOn ℂ (fun z => D (c+z)) U := by
    intro z hz
    exact ((D_diff h (disk_re hc hz)).comp z
      (show DifferentiableAt ℂ (fun z => c+z) z by fun_prop)).differentiableWithinAt
  obtain ⟨G,hG⟩ := hd.isExactOn_ball
  let g (z : ℂ) := G z - G 0
  have hg (z : ℂ) (hz : z ∈ U) : HasDerivAt g (D (c+z)) z := (hG z hz).sub_const _
  have hg0 : g 0 = 0 := sub_self _
  let f (z : ℂ) := exp (-g z) * regularized (c+z)
  have hf (z : ℂ) (hz : z ∈ U) : HasDerivAt f 0 z := by
    have hu := (entire (c+z)).hasDerivAt.comp z ((hasDerivAt_id' z).const_add c)
    have hn := h _ (disk_re hc hz)
    unfold f
    convert (hg z hz).neg.cexp.mul hu using 1
    simp only [Function.comp_apply,D]
    field_simp
    ring
  refine ⟨g,hg0,fun z hz => ⟨hg z hz,?_⟩⟩
  have he := (show IsOpen U from isOpen_ball).is_const_of_deriv_eq_zero
    (convex_ball (0:ℂ) (3/2)).isPreconnected
    (fun w hw => (hf w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hf w hw).deriv) h0 hz
  change f 0 = f z at he
  unfold f at he
  rw [hg0,neg_zero,exp_zero,one_mul,add_zero,exp_neg] at he
  rw [he,mul_inv_cancel_left₀ (exp_ne_zero _)]

theorem disk_deriv {g : ℂ → ℂ} {M : ℝ} (hm : 0 < M) (hg : g 0 = 0)
    (hd : DifferentiableOn ℂ g (ball 0 (3/2)))
    (hr : ∀ z ∈ ball (0:ℂ) (3/2), (g z).re < M) (hz : ‖z‖ ≤ 29/20) :
    ‖deriv g z‖ ≤ 10000*M := by
  have bound (w : ℂ) (hw : ‖w‖ ≤ 59/40) : ‖g w‖ ≤ 119*M := by
    have hm' : w ∈ ball (0:ℂ) (3/2) := mem_ball_zero_iff.mpr (by linarith)
    apply (borelCaratheodory_zero hm hd (fun v hv => hr v hv) (by norm_num) hm' hg).trans
    apply (div_le_iff₀ (by linarith : 0 < 3/2-‖w‖)).mpr
    nlinarith
  have hin (w : ℂ) (hw : w ∈ ball z (1/40)) : ‖w‖ ≤ 59/40 := by
    have hu : ‖w-z‖ < 1/40 := by simpa [dist_eq_norm] using mem_ball.mp hw
    linarith [norm_le_norm_sub_add w z]
  have hsub : ball z (1/40) ⊆ ball (0:ℂ) (3/2) := fun w hw =>
    mem_ball_zero_iff.mpr (by linarith [hin w hw])
  have he : MapsTo g (ball z (1/40)) (closedBall (g z) (238*M)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    linarith [norm_sub_le (g w) (g z),bound w (hin w hw),bound z (by linarith)]
  exact (Complex.norm_deriv_le_div_of_mapsTo_ball (hd.mono hsub) he (by norm_num)).trans
    (by linarith)

end SelbergZeros.Zeta
end

/-! ## SelbergZeros/ZetaStrip.lean -/

/-! A weak power bound suffices for the absolutely convergent integrated
Perron formula. The line 11/20 lies strictly between 1/2 and 3/5. -/
noncomputable section
namespace SelbergZeros.Zeta
open Complex Metric Set

def height (u : ℝ) := 1 + |u|
theorem height_ge (u : ℝ) : 1 ≤ height u := le_add_of_nonneg_right (abs_nonneg _)
theorem height_pos (u : ℝ) : 0 < height u := zero_lt_one.trans_le (height_ge u)

private theorem convert_bound {c y t : ℝ} (hc : 0 < c)
    (hy : Real.exp y * c ≤ 125 * height t ^ 2) :
    y < (|Real.log (125/c)|+5) * height t ^ (1/2:ℝ) := by
  have ht := height_pos t
  have he : Real.exp y ≤ (125/c) * height t^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    exact hy
  have hh := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp,Real.log_mul (by positivity) (by positivity),Real.log_pow] at hh
  have hu := Real.log_le_rpow_div ht.le (by norm_num : (0:ℝ) < 1/2)
  have hl := Real.one_le_rpow (height_ge t) (by norm_num : (0:ℝ) ≤ 1/2)
  push_cast at hh
  nlinarith [le_abs_self (Real.log (125/c)),abs_nonneg (Real.log (125/c))]

theorem D_bound (h : ZeroFree) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 11/20 ≤ s.re → s.re ≤ 2 →
    ‖D s‖ ≤ C * height s.im ^ (1/2:ℝ) := by
  obtain ⟨b,hb,hb'⟩ := lower_regularized
  let A := |Real.log (125/b)|+5
  have hA : 0 < A := by unfold A; positivity
  refine ⟨10000*A,by positivity,fun s hl hu => ?_⟩
  let c : ℂ := 2+s.im*I
  have hc : c.re = 2 := by simp [c]
  have hc' : ‖c‖ ≤ 2 + |s.im| := by
    simpa [c,Real.norm_eq_abs] using norm_add_le (2:ℂ) ((s.im:ℂ)*I)
  obtain ⟨g,hg,hg'⟩ := branch h hc
  have hd : DifferentiableOn ℂ g (ball 0 (3/2)) :=
    fun z hz => (hg' z hz).1.differentiableAt.differentiableWithinAt
  have hz : ‖s-c‖ ≤ 29/20 := by
    rw [show s-c = ((s.re-2:ℝ):ℂ) by apply Complex.ext <;> simp [c], norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hin : s-c ∈ ball (0:ℂ) (3/2) := mem_ball_zero_iff.mpr (by linarith)
  have he := (hg' _ hin).1.deriv
  rw [add_sub_cancel] at he
  have ht := height_pos s.im
  rw [←he,mul_assoc]
  apply disk_deriv (by positivity) hg hd _ hz
  intro z hz'
  apply convert_bound hb
  have hr := disk_re hc hz'
  have hv := congrArg norm (hg' z hz').2
  rw [norm_mul,Complex.norm_exp] at hv
  apply (mul_le_mul_of_nonneg_left (hb' c hc) (Real.exp_pos _).le).trans
  rw [hv]
  apply (right_bound (by linarith : 1/4 ≤ (c+z).re)).trans
  have hh : 1 + ‖c+z‖ ≤ 5 * height s.im := by
    unfold height
    linarith [mem_ball_zero_iff.mp hz',norm_add_le c z, abs_nonneg s.im]
  nlinarith [pow_le_pow_left₀ (by positivity) hh 2]

theorem D_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) s = 1/(s-1) - D s := by
  have hn : s ≠ 1 := by intro he; norm_num [he] at hs
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  have he := ((hasDerivAt_id' s).sub_const 1).mul (differentiableAt_riemannZeta hn).hasDerivAt
  change HasDerivAt (fun z : ℂ => (z-1)*riemannZeta z) _ s at he
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,D,
    (regularized_near hn).deriv_eq,he.deriv,regularized_eq hn]
  field_simp [sub_ne_zero.mpr hn]
  ring

end SelbergZeros.Zeta
end

/-! ## SelbergZeros/Vertical.lean -/

/-! Vertical lines and the absolutely integrable Perron kernel. -/
noncomputable section
namespace SelbergZeros.Perron
open Complex MeasureTheory Zeta Filter

def line (σ t : ℝ) : ℂ := σ + t * I

@[simp] theorem line_re (σ t : ℝ) : (line σ t).re = σ := by simp [line]
@[simp] theorem line_im (σ t : ℝ) : (line σ t).im = t := by simp [line]
theorem line_cont (σ : ℝ) : Continuous (line σ) := by unfold line; fun_prop

def κ (s : ℂ) := (s*(s+1))⁻¹
def factor (x : ℝ) (s : ℂ) := (x:ℂ)^s * κ s

theorem ne {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  intro he
  simp [he] at hs

theorem κ_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ κ s := by
  have hn := ne hs
  have hp := ne (show 0 < (s+1).re by rw [add_re,one_re]; linarith)
  unfold κ
  fun_prop (disch := exact mul_ne_zero hn hp)

theorem factor_diff {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (factor x) s := by
  have h := κ_diff hs
  have h0 := Complex.ofReal_ne_zero.mpr hx.ne'
  unfold factor
  fun_prop (disch := exact Or.inl h0)

theorem size_lower {s : ℂ} (hs : 11/20 ≤ s.re) : height s.im ≤ 3 * ‖s‖ := by
  unfold height
  linarith [Complex.abs_im_le_norm s,Complex.re_le_norm s]

theorem κ_le {s : ℂ} (hs : 11/20 ≤ s.re) :
    ‖κ s‖ ≤ 9 * height s.im ^ (-(2:ℝ)) := by
  have hp := height_pos s.im
  have hh := size_lower hs
  have hu := size_lower (show 11/20 ≤ (s+1).re by rw [add_re,one_re]; linarith)
  rw [add_im,one_im,add_zero] at hu
  rw [κ,norm_inv,norm_mul,Real.rpow_neg hp.le]
  norm_num
  have hn : 0 < ‖s‖ := by linarith
  have hn' : 0 < ‖s+1‖ := by linarith
  field_simp
  nlinarith [mul_le_mul hh hu hp.le (by positivity)]

theorem height_int {r : ℝ} (hr : 1 < r) :
    Integrable (fun t => height t ^ (-r)) := by
  simpa only [Real.norm_eq_abs,height] using (integrable_one_add_norm (E := ℝ)
    (μ := volume) (r := r) (by simpa using hr))

theorem κ_int {σ : ℝ} (hs : 11/20 ≤ σ) : Integrable fun t => κ (line σ t) := by
  have hd : Continuous (fun t => κ (line σ t)) := by
    refine continuous_iff_continuousAt.mpr fun t =>
      (κ_diff (show 0 < (line σ t).re by rw [line_re]; linarith)).continuousAt.comp
        (line_cont σ).continuousAt
  apply ((height_int (by norm_num : (1:ℝ)<2)).const_mul 9).mono' hd.aestronglyMeasurable
  exact Eventually.of_forall fun t => by simpa using κ_le (s := line σ t) (by simpa)

theorem factor_norm {x : ℝ} (hx : 0 < x) (σ t : ℝ) :
    ‖factor x (line σ t)‖ = x^σ * ‖κ (line σ t)‖ := by
  rw [factor,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,line_re]

theorem factor_int {x σ : ℝ} (hx : 0 < x) (hs : 11/20 ≤ σ) :
    Integrable fun t => factor x (line σ t) := by
  have hd : Continuous (fun t => factor x (line σ t)) := by
    refine continuous_iff_continuousAt.mpr fun t =>
      (factor_diff hx (show 0 < (line σ t).re by rw [line_re]; linarith)).continuousAt.comp
        (line_cont σ).continuousAt
  apply ((κ_int hs).norm.const_mul (x^σ)).mono' hd.aestronglyMeasurable
  exact Eventually.of_forall fun t => (factor_norm hx σ t).le

def avg (f : ℝ → ℂ) : ℂ := ((2*Real.pi:ℝ)⁻¹:ℝ) • ∫ t : ℝ, f t

theorem avg_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    avg (fun t => f t - g t) = avg f - avg g := by
  rw [avg,avg,avg,integral_sub hf hg,smul_sub]

theorem avg_const (a : ℂ) (f : ℝ → ℂ) : avg (fun t => a * f t) = a * avg f := by
  rw [avg,avg,integral_const_mul,Complex.real_smul,Complex.real_smul,mul_left_comm]

end SelbergZeros.Perron
end

/-! ## SelbergZeros/PerronFourier.lean -/

/-! The Fourier transform of the continuous, once-integrated Perron weight. -/
noncomputable section
namespace SelbergZeros.Perron
open Complex MeasureTheory Set
open scoped FourierTransform

def pulse (σ : ℝ) (x : ℝ) :=
  if 0 < x then exp (-(σ:ℂ)*x) - exp (-((σ:ℂ)+1)*x) else 0

theorem pulse_cont (σ : ℝ) : Continuous (pulse σ) := by
  apply Continuous.if _ (by fun_prop) (by fun_prop)
  change ∀ x ∈ frontier (Ioi (0:ℝ)), _ = _
  rw [frontier_Ioi]
  simp

theorem pulse_int {σ : ℝ} (h : 0 < σ) : Integrable (pulse σ) := by
  have ha := integrableOn_exp_mul_complex_Ioi (by simp [h] : (-(σ:ℂ)).re < 0) 0
  have hb := integrableOn_exp_mul_complex_Ioi
    (by simp; linarith : (-((σ:ℂ)+1)).re < 0) 0
  exact IntegrableOn.integrable_indicator (ha.sub hb) measurableSet_Ioi

theorem pulse_fourier {σ : ℝ} (h : 0 < σ) (t : ℝ) :
    𝓕 (pulse σ) t = κ (line σ (2*Real.pi*t)) := by
  let z := line σ (2*Real.pi*t)
  have hz : 0 < z.re := by simpa [z]
  have ha : (-z).re < 0 := by simpa
  have hb : (-(z+1)).re < 0 := by rw [neg_re,add_re,one_re]; linarith
  let g (x : ℝ) := exp (-z*x) - exp (-(z+1)*x)
  have he : (fun x : ℝ => exp ((↑(-2*Real.pi*inner ℝ x t) : ℂ)*I) • pulse σ x) =
      (Ioi (0:ℝ)).indicator g := by
    funext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx),pulse,if_pos hx,smul_eq_mul,mul_sub,
        ←Complex.exp_add,←Complex.exp_add]
      unfold g z line
      simp only [RCLike.inner_apply,conj_trivial]
      push_cast
      congr 2 <;> ring
    simp [pulse,hx]
  rw [Real.fourier_eq',he,integral_indicator measurableSet_Ioi]
  unfold g
  rw [integral_sub (integrableOn_exp_mul_complex_Ioi ha 0)
    (integrableOn_exp_mul_complex_Ioi hb 0),integral_exp_mul_complex_Ioi ha,
    integral_exp_mul_complex_Ioi hb,ofReal_zero,mul_zero,mul_zero,exp_zero,κ]
  change -1 / -z - -1 / -(z+1) = (z*(z+1))⁻¹
  have hn := ne hz
  have hu := ne (show 0 < (z+1).re by rw [add_re,one_re]; linarith)
  field_simp
  ring

theorem pulse_inverse {σ : ℝ} (h : 11/20 ≤ σ) (x : ℝ) :
    avg (fun y => exp ((x:ℂ)*y*I) * κ (line σ y)) = pulse σ x := by
  have hp : 0 < σ := by linarith
  have hh : 0 < 2*Real.pi := by positivity
  have he : 𝓕 (pulse σ) = fun t => κ (line σ (2*Real.pi*t)) := funext (pulse_fourier hp)
  have hi : Integrable (𝓕 (pulse σ)) := by
    rw [he]
    exact (κ_int h).comp_mul_left' hh.ne'
  have hv := (pulse_int hp).fourierInv_fourier_eq hi (pulse_cont _ |>.continuousAt (x := x))
  rw [he,Real.fourierInv_eq'] at hv
  rw [←hv,avg,← abs_of_pos (inv_pos.mpr hh),←Measure.integral_comp_mul_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [smul_eq_mul,RCLike.inner_apply,conj_trivial]
  push_cast
  ring_nf

end SelbergZeros.Perron
end

/-! ## SelbergZeros/PerronKernel.lean -/

/-! Perron inversion and evaluation of the polar part by partial fractions. -/
noncomputable section
namespace SelbergZeros.Perron
open Complex MeasureTheory Set

variable {x σ : ℝ}

theorem kernel (hx : 0 < x) (hσ : 11/20 ≤ σ) :
    avg (fun y => factor x (line σ y)) = if 1 < x then 1 - 1/(x:ℂ) else 0 := by
  let L : ℂ := ↑(Real.log x)
  have he (y : ℝ) : factor x (line σ y) =
      exp (L*σ) * (exp (L*y*I) * κ (line σ y)) := by
    rw [factor,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),←ofReal_log hx.le,
      ←mul_assoc (exp _) (exp _),←Complex.exp_add]
    unfold L line
    ring_nf
  simp_rw [he]
  rw [avg_const,pulse_inverse hσ,pulse]
  simp only [Real.log_pos_iff hx.le]
  split
  · have hl : exp L = (x:ℂ) := by rw [show L = ↑(Real.log x) from rfl,← ofReal_exp,Real.exp_log hx]
    change exp (L*σ) * (exp (-↑σ*L) - exp (-(↑σ+1)*L)) = _
    rw [mul_sub,←Complex.exp_add,←Complex.exp_add,
      show L*σ + -↑σ*L = 0 by ring, show L*σ + -(↑σ+1)*L = -L by ring,
      exp_zero,exp_neg,hl,one_div]
  · rw [mul_zero]

theorem pole_factor (hx : 0 < x) (t : ℝ) :
    (1/(line 2 t-1)) * factor x (line 2 t) =
      (1/2:ℂ) * ((x:ℂ) * factor x (line 1 t) - factor x (line 2 t)) := by
  let z := line 1 t
  have he : line 2 t = z+1 := by unfold z line; push_cast; ring
  have hz : z.re = 1 := line_re _ _
  have hn := ne (by linarith : 0 < z.re)
  have hu := ne (show 0 < (z+1).re by rw [add_re,one_re]; linarith)
  have hv := ne (show 0 < (z+1+1).re by rw [add_re,add_re,one_re]; linarith)
  rw [he,add_sub_cancel_right]
  unfold factor κ
  rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'),Complex.cpow_one]
  change 1/z * ((↑x ^ z * ↑x) * ((z+1)*(z+1+1))⁻¹) =
    1/2 * (↑x * (↑x ^ z * (z*(z+1))⁻¹) - (↑x ^ z * ↑x) * ((z+1)*(z+1+1))⁻¹)
  field_simp
  ring

theorem pole_int (hx : 0 < x) :
    Integrable fun t => (1/(line 2 t-1)) * factor x (line 2 t) := by
  simp_rw [pole_factor hx]
  exact (((factor_int hx (by norm_num : (11:ℝ)/20 ≤ 1)).const_mul (x:ℂ)).sub
    (factor_int hx (by norm_num : (11:ℝ)/20 ≤ 2))).const_mul (1/2:ℂ)

theorem pole_value (hx : 1 < x) :
    (x:ℂ) * avg (fun t => (1/(line 2 t-1)) * factor x (line 2 t)) =
      ((x:ℂ)-1)^2 / 2 := by
  have hp := zero_lt_one.trans hx
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  have h1 : (11:ℝ)/20 ≤ 1 := by norm_num
  have h2 : (11:ℝ)/20 ≤ 2 := by norm_num
  simp_rw [pole_factor hp]
  rw [avg_const,avg_sub ((factor_int hp h1).const_mul (x:ℂ)) (factor_int hp h2),avg_const,
    kernel hp h1,kernel hp h2,if_pos hx]
  field_simp

end SelbergZeros.Perron
end

/-! ## SelbergZeros/ContourShift.lean -/

/-! Shift of an absolutely convergent vertical integral, with no poles in
the closed strip. The polar part is integrated separately in PerronKernel. -/
noncomputable section
namespace SelbergZeros.Perron
open Filter MeasureTheory Complex Set Zeta
open scoped Topology

def edge : ℝ := 11/20
theorem edge_le : edge ≤ 2 := by norm_num [edge]
theorem edge_gt : (1:ℝ)/2 < edge := by norm_num [edge]

def decayLine (t : ℝ) := height t ^ (-(3/2:ℝ))
theorem decayLine_int : Integrable decayLine := height_int (by norm_num)
theorem decayLine_pos (t : ℝ) : 0 < decayLine t := Real.rpow_pos_of_pos (height_pos _) _

theorem decayLine_lim : Tendsto decayLine atTop (𝓝 0) := by
  have ht : Tendsto height atTop atTop :=
    tendsto_atTop_mono' _ (by
      filter_upwards with t
      change t ≤ 1 + |t|
      linarith [le_abs_self t]) tendsto_id
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/2)).comp ht

variable {f : ℂ → ℂ} {B : ℝ}
    (hb : ∀ s : ℂ, edge ≤ s.re → s.re ≤ 2 → ‖f s‖ ≤ B * decayLine s.im)
    (hd : ∀ s : ℂ, edge ≤ s.re → s.re ≤ 2 → DifferentiableAt ℂ f s)

include hb hd in
theorem strip_int {σ : ℝ} (hl : edge ≤ σ) (hu : σ ≤ 2) :
    Integrable fun t => f (line σ t) := by
  have hc : Continuous (fun t => f (line σ t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hd (line σ t) (by simpa) (by simpa)).continuousAt.comp (line_cont σ).continuousAt
  exact (decayLine_int.const_mul B).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa using hb (line σ t) (by simpa) (by simpa))

include hb in
theorem horizontal {g : ℝ → ℝ} (hg : ∀ t, |g t| = |t|) :
    Tendsto (fun t => ∫ x in edge..(2:ℝ), f (line x (g t))) atTop (𝓝 0) := by
  have he : Tendsto (fun t => B * decayLine t * |2-edge|) atTop (𝓝 0) := by
    simpa using (decayLine_lim.const_mul B).mul_const |2-edge|
  apply squeeze_zero_norm' _ he
  filter_upwards with t
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le edge_le] at hx
  have hu := hb (line x (g t)) (by simpa using hx.1.le) (by simpa using hx.2)
  simpa only [line_im,decayLine,height,hg] using hu

include hd in
theorem rectangle (t : ℝ) :
    (∫ x in edge..(2:ℝ), f (line x (-t))) -
    (∫ x in edge..(2:ℝ), f (line x t)) +
    I • (∫ y in -t..t, f (line 2 y)) -
    I • (∫ y in -t..t, f (line edge y)) = 0 := by
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (line edge (-t)) (line 2 t)
  simp only [line_re,line_im] at hh
  apply hh
  intro z hz
  have hx : z.re ∈ uIcc edge (2:ℝ) := hz.1
  rw [uIcc_of_le edge_le] at hx
  exact (hd z hx.1 hx.2).differentiableWithinAt

include hb hd in
theorem move :
    avg (fun t => f (line 2 t)) = avg (fun t => f (line edge t)) := by
  have h₁ := horizontal hb (g := fun t => -t) (fun t => abs_neg t)
  have h₂ := horizontal hb (g := fun t => t) (fun t => rfl)
  have h₃ := intervalIntegral_tendsto_integral (strip_int hb hd edge_le le_rfl)
    tendsto_neg_atTop_atBot (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  have h₄ := intervalIntegral_tendsto_integral (strip_int hb hd le_rfl edge_le)
    tendsto_neg_atTop_atBot (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  have ht := (((h₁.sub h₂).add (h₃.const_smul I)).sub (h₄.const_smul I))
  have he := tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall (fun t => (rectangle hd t).symm)))
  rw [sub_self,zero_add,←smul_sub,smul_eq_zero] at he
  have heq := sub_eq_zero.mp (he.resolve_left I_ne_zero)
  rw [avg,avg,heq]

end SelbergZeros.Perron
end

/-! ## SelbergZeros/PerronSeries.lean -/

/-! Termwise inversion for the absolutely convergent von Mangoldt series. -/
noncomputable section
namespace SelbergZeros.Perron
open Complex MeasureTheory ArithmeticFunction Finset

def coeff (n : ℕ) : ℂ := ↑(vonMangoldt n)
def terms (x : ℝ) (n : ℕ) (t : ℝ) := LSeries.term coeff (line 2 t) n * factor x (line 2 t)
def riesz (x : ℝ) := ∑ n ∈ Icc 0 ⌊x⌋₊, vonMangoldt n * (x - (n:ℝ))
def dirichlet (x t : ℝ) := LSeries coeff (line 2 t) * factor x (line 2 t)

variable {x : ℝ} {n : ℕ}

theorem terms_norm (n : ℕ) (x t : ℝ) :
    ‖terms x n t‖ = ‖LSeries.term coeff 2 n‖ * ‖factor x (line 2 t)‖ := by
  rw [terms,norm_mul]
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [LSeries.term]
  rw [LSeries.term_of_ne_zero hn.ne',LSeries.term_of_ne_zero hn.ne',norm_div,norm_div,
    norm_natCast_cpow_of_pos hn,norm_natCast_cpow_of_pos hn,line_re]
  norm_num

theorem terms_abs (x : ℝ) : Summable (fun n => ∫ t : ℝ, ‖terms x n t‖) := by
  have hh : Summable (LSeries.term coeff 2) :=
    LSeriesSummable_vonMangoldt (by norm_num : 1 < (2:ℂ).re)
  simp_rw [terms_norm,integral_const_mul]
  exact hh.norm.mul_right _

theorem terms_eq (hx : 0 < x) (hn : 0 < n) (t : ℝ) :
    terms x n t = coeff n * factor (x/n) (line 2 t) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have he : (((x/(n:ℝ)):ℝ):ℂ) ^ line 2 t =
      (x:ℂ) ^ line 2 t / (n:ℂ) ^ line 2 t := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hx hp).ne'),
      ← ofReal_log (div_pos hx hp).le,Real.log_div hx.ne' hp.ne',ofReal_sub,
      ofReal_log hx.le,ofReal_log hp.le,ofReal_natCast,sub_mul,exp_sub,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
      cpow_def_of_ne_zero (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
  rw [terms,LSeries.term_of_ne_zero hn.ne',factor,factor,he]
  ring

theorem terms_int (hx : 0 < x) (n : ℕ) : Integrable (terms x n) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · unfold terms
    simp [LSeries.term]
  have h : 0 < x / n := by positivity
  rw [funext (terms_eq hx hn)]
  exact (factor_int h (by norm_num : (11:ℝ)/20 ≤ 2)).const_mul _

theorem dirichlet_sum (hx : 0 < x) :
    HasSum (fun n => avg (terms x n)) (avg (dirichlet x)) := by
  have hv := hasSum_integral_of_summable_integral_norm (terms_int hx) (terms_abs x)
  have he : (fun t => ∑' n, terms x n t) = dirichlet x := by
    funext t
    rw [dirichlet]
    have hi : HasSum (LSeries.term coeff (line 2 t)) (LSeries coeff (line 2 t)) :=
      (LSeriesSummable_vonMangoldt (by simp : 1 < (line 2 t).re)).LSeriesHasSum
    exact (hi.mul_right _).tsum_eq
  rw [he] at hv
  exact hv.const_smul _

theorem averaged_term (hx : 0 < x) (n : ℕ) :
    (x:ℂ) * avg (terms x n) =
    if n ∈ Icc 0 ⌊x⌋₊ then (↑(vonMangoldt n * (x - (n:ℝ))):ℂ) else 0 := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [avg,terms,LSeries.term]
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [funext (terms_eq hx hn), avg_const, kernel (div_pos hx hp) (by norm_num)]
  simp only [mem_Icc,Nat.zero_le,true_and,Nat.le_floor_iff hx.le,one_lt_div hp]
  rcases lt_trichotomy (n:ℝ) x with h|h|h
  · rw [if_pos h,if_pos h.le,coeff]
    push_cast
    have hu := ofReal_ne_zero.mpr hx.ne'
    have hm : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  · simp [h]
  · simp [not_le.mpr h,not_lt.mpr h.le]

theorem formula (hx : 0 < x) : (x:ℂ) * avg (dirichlet x) = (riesz x:ℂ) := by
  have he := (dirichlet_sum hx).mul_left (x:ℂ)
  have hs : HasSum (fun n => (x:ℂ)*avg (terms x n))
      (∑ n ∈ Icc 0 ⌊x⌋₊, (x:ℂ)*avg (terms x n)) := by
    exact hasSum_sum_of_ne_finset_zero fun n hn => by rw [averaged_term hx, if_neg hn]
  rw [he.unique hs,riesz,Complex.ofReal_sum]
  exact sum_congr rfl fun n hn => by rw [averaged_term hx,if_pos hn]

end SelbergZeros.Perron
end

/-! ## SelbergZeros/ShiftedBound.lean -/

/-! Uniform integrated error for the regular part of the logarithmic derivative. -/
noncomputable section
namespace SelbergZeros.Perron
open Complex MeasureTheory Zeta Filter

def rest (x : ℝ) (s : ℂ) := D s * factor x s

def DBound (C : ℝ) := ∀ s : ℂ, edge ≤ s.re → s.re ≤ 2 →
    ‖D s‖ ≤ C * height s.im ^ (1/2:ℝ)

variable {C x : ℝ} (hc : 0 < C) (hD : DBound C)

theorem rest_diff (h : ZeroFree) (hx : 0 < x) (s : ℂ) (hs : edge ≤ s.re) (_ : s.re ≤ 2) :
    DifferentiableAt ℂ (rest x) s := by
  have hh := edge_gt.trans_le hs
  exact (D_diff h hh).mul (factor_diff hx (by linarith))

include hc hD in
theorem rest_point (hx : 0 < x) (s : ℂ) (hs : edge ≤ s.re) (hu : s.re ≤ 2) :
    ‖rest x s‖ ≤ (9*C*x^s.re) * decayLine s.im := by
  have hp := height_pos s.im
  rw [rest,factor,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx]
  apply (mul_le_mul (hD s hs hu) (mul_le_mul_of_nonneg_left (κ_le hs) (by positivity))
    (by positivity) (by positivity)).trans_eq
  rw [decayLine,show -(3/2:ℝ) = 1/2 + -2 by norm_num,Real.rpow_add hp]
  ring

include hc hD in
theorem rest_strip (hx : 1 < x) (s : ℂ) (hs : edge ≤ s.re) (hu : s.re ≤ 2) :
    ‖rest x s‖ ≤ (9*C*x^(2:ℝ)) * decayLine s.im :=
  (rest_point hc hD (zero_lt_one.trans hx) s hs hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx.le hu) (by positivity)) (decayLine_pos _).le)

def lineMass := (2*Real.pi)⁻¹ * ∫ t : ℝ, decayLine t

theorem lineMass_nonneg : 0 ≤ lineMass :=
  mul_nonneg (by positivity) (integral_nonneg (fun t => (decayLine_pos t).le))

include hc hD in
theorem rest_bound (h : ZeroFree) (hx : 1 < x) :
    ‖avg (fun t => rest x (line 2 t))‖ ≤ 9 * C * lineMass * x^edge := by
  have hp := zero_lt_one.trans hx
  rw [move (rest_strip hc hD hx) (rest_diff h hp),avg,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2*Real.pi)⁻¹)]
  have he : ‖∫ t, rest x (line edge t)‖ ≤ ∫ t, 9*C*x^edge * decayLine t := by
    refine norm_integral_le_of_norm_le (decayLine_int.const_mul _) (Eventually.of_forall fun t => ?_)
    simpa only [line_re,line_im] using rest_point hc hD hp (line edge t)
      (by simp) (by simpa using edge_le)
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2*Real.pi)⁻¹)).trans_eq
  rw [integral_const_mul,lineMass]
  ring

end SelbergZeros.Perron
end

/-! ## SelbergZeros/RieszEstimate.lean -/

/-! The second primitive of the prime measure has error of order x^(31/20). -/
noncomputable section
namespace SelbergZeros.Perron
open Complex MeasureTheory Zeta ArithmeticFunction Finset

def estimate (B : ℝ) : Prop := ∀ x : ℝ, 1 < x →
    |riesz x - (x-1)^2/2| ≤ B * x^(31/20:ℝ)

theorem integrated (h : ZeroFree) : ∃ B, 0 < B ∧ estimate B := by
  obtain ⟨C,hc,hD⟩ := D_bound h
  have hm := lineMass_nonneg
  refine ⟨1 + 9*C*lineMass,by positivity,fun x hx => ?_⟩
  have hp := zero_lt_one.trans hx
  have hi := strip_int (rest_strip hc hD hx) (rest_diff h hp) edge_le le_rfl
  have he : dirichlet x = fun t => (1 / (line 2 t-1)) * factor x (line 2 t) -
      rest x (line 2 t) := by
    funext t
    unfold dirichlet coeff
    rw [D_eq (by simp : 1 < (line 2 t).re),sub_mul,rest]
  have hs := formula hp
  rw [he,avg_sub (pole_int hp) hi,mul_sub,pole_value hx] at hs
  have ht : ((riesz x - (x-1)^2/2 : ℝ):ℂ) = -((x:ℂ)*avg (fun t => rest x (line 2 t))) := by
    push_cast
    rw [← hs]
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,ht,norm_neg,norm_mul,norm_real,
    Real.norm_of_nonneg hp.le]
  apply (mul_le_mul_of_nonneg_left (rest_bound hc hD h hx) hp.le).trans
  have hpw : x^(31/20:ℝ) = x * x^edge := by
    rw [show (31/20:ℝ) = 1+edge by norm_num [edge],Real.rpow_add hp,Real.rpow_one]
  rw [hpw]
  linarith [mul_pos hp (Real.rpow_pos_of_pos hp edge)]

theorem riesz_upper {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    riesz y - riesz x ≤ (y-x) * Chebyshev.psi y := by
  rw [sub_le_comm,riesz,riesz,Chebyshev.psi_eq_sum_Icc,Finset.mul_sum,←Finset.sum_sub_distrib]
  have he (n : ℕ) : vonMangoldt n * (y - (n:ℝ)) - (y-x) * vonMangoldt n =
      vonMangoldt n * (x - (n:ℝ)) := by ring
  simp_rw [he]
  apply sum_le_sum_of_subset_of_nonpos (Icc_subset_Icc le_rfl (Nat.floor_mono h))
  intro n _ hn
  have ht : x < (n:ℝ) := lt_of_not_ge (fun hh => hn (mem_Icc.mpr
    ⟨Nat.zero_le n,(Nat.le_floor_iff hx).mpr hh⟩))
  exact mul_nonpos_of_nonneg_of_nonpos vonMangoldt_nonneg (sub_nonpos.mpr ht.le)

theorem riesz_lower {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    (y-x) * Chebyshev.psi x ≤ riesz y - riesz x := by
  rw [le_sub_iff_add_le,riesz,riesz,Chebyshev.psi_eq_sum_Icc,Finset.mul_sum,←Finset.sum_add_distrib]
  have he (n : ℕ) : (y-x) * vonMangoldt n + vonMangoldt n * (x - (n:ℝ)) =
      vonMangoldt n * (y - (n:ℝ)) := by ring
  simp_rw [he]
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.floor_mono h))
  intro n hn _
  exact mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr
    ((Nat.le_floor_iff (hx.trans h)).mp (mem_Icc.mp hn).2))

end SelbergZeros.Perron
end

/-! ## SelbergZeros/PrimeDifferences.lean -/

/-! A second difference over the interval from x to x+h gives a lower
bound for ψ(x+h)−ψ(x). The error exponent 31/20 is below 2·4/5. -/
noncomputable section
namespace SelbergZeros.Perron
open Filter Chebyshev

def width (x : ℝ) := x^(4/5:ℝ)
theorem width_pos {x : ℝ} (hx : 0 < x) : 0 < width x := Real.rpow_pos_of_pos hx _
theorem width_le {x : ℝ} (hx : 1 ≤ x) : width x ≤ x := by
  simpa [width] using Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (4/5:ℝ) ≤ 1)

theorem local_error {B : ℝ} (hb : 0 < B) (he : estimate B) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y → y ≤ x+width x →
      |riesz y - (y-1)^2/2| ≤ width x ^ 2 / 32 := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).eventually
    (eventually_ge_atTop (32*B*(2:ℝ)^(31/20:ℝ)))
  filter_upwards [ht,eventually_gt_atTop (1:ℝ)] with x he' hx
  intro y hl hu
  have hx0 := zero_lt_one.trans hx
  have hy0 := hx0.trans_le hl
  have hy : y ≤ 2*x := by linarith [width_le hx.le]
  apply (he y (hx.trans_le hl)).trans
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0.le hy
    (by norm_num : (0:ℝ) ≤ 31/20)) hb.le).trans
  rw [Real.mul_rpow (by norm_num) hx0.le,le_div_iff₀ (by norm_num : (0:ℝ)<32)]
  calc
    _ = 32 * B * (2:ℝ)^(31/20:ℝ) * x^(31/20:ℝ) := by ring
    _ ≤ x^(1/20:ℝ) * x^(31/20:ℝ) := mul_le_mul_of_nonneg_right he' (by positivity)
    _ = _ := by
      rw [←Real.rpow_add hx0,width,← Real.rpow_mul_natCast hx0.le]
      norm_num

theorem psi_step {x d : ℝ} (hx : 0 < x) (hd : 0 < d)
    (he : ∀ y : ℝ, x ≤ y → y ≤ x+d → |riesz y - (y-1)^2/2| ≤ d^2/32) :
    d/4 ≤ psi (x+d) - psi x := by
  have h₀ := (abs_le.mp (he x le_rfl (by linarith))).1
  have h₁ := (abs_le.mp (he (x+d/2) (by linarith) (by linarith))).2
  have h₂ := (abs_le.mp (he (x+d) (by linarith) le_rfl)).1
  have ha := riesz_lower hx.le (show x ≤ x+d/2 by linarith)
  have hb := riesz_upper (show 0 ≤ x+d/2 by linarith) (show x+d/2 ≤ x+d by linarith)
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith

theorem psi_interval (h : Zeta.ZeroFree) :
    ∀ᶠ x : ℝ in atTop, width x/4 ≤ psi (x+width x) - psi x := by
  obtain ⟨B,hb,he⟩ := integrated h
  filter_upwards [local_error hb he,eventually_gt_atTop (0:ℝ)] with x h' hx
  exact psi_step hx (width_pos hx) h'

end SelbergZeros.Perron
end

/-! ## SelbergZeros/PrimeInput.lean -/

/-! Removing higher prime powers and obtaining the precise interval and order
of magnitude of the lower bound (1) under the zero-free hypothesis. -/
noncomputable section
namespace SelbergZeros.Perron
open Filter Finset

theorem log_upper {x : ℝ} (hx : 2 ≤ x) : Real.log (x+width x) ≤ 2*Real.log x := by
  have hx0 : 0 < x := by linarith
  apply (Real.log_le_log (add_pos hx0 (width_pos hx0))
    (show x+width x ≤ x^2 by nlinarith [width_le (by linarith : 1 ≤ x)])).trans_eq
  rw [Real.log_pow]
  norm_num

theorem powers_loss :
    ∀ᶠ x : ℝ in atTop, 2 * Real.sqrt (x+width x) * Real.log (x+width x) ≤ width x/8 := by
  have hh := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).bound
    (by norm_num : (0:ℝ) < 1 / 64)
  filter_upwards [hh,eventually_ge_atTop (2:ℝ)] with x he hx
  have hx0 : 0 < x := by linarith
  have hw := width_pos hx0
  have hs : Real.sqrt (x+width x) ≤ 2*Real.sqrt x := by
    have hu := Real.sq_sqrt (add_pos hx0 hw).le
    nlinarith [Real.sq_sqrt hx0.le,Real.sqrt_nonneg x,Real.sqrt_nonneg (x+width x),
      width_le (by linarith : 1 ≤ x)]
  have hlog := Real.log_pos (by linarith : 1 < x)
  simp only [Real.norm_eq_abs,abs_of_pos hlog,abs_of_pos (Real.rpow_pos_of_pos hx0 _)] at he
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    ((log_upper hx).trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)))
    (Real.log_nonneg (by linarith)) (by positivity)).trans_eq
  have hpow : Real.sqrt x * x^(3/10:ℝ) = width x := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_add hx0,width]
    norm_num
  rw [← hpow]
  ring

theorem theta_interval (h : Zeta.ZeroFree) : ∀ᶠ x : ℝ in atTop,
    width x/8 ≤ Chebyshev.theta (x+width x) - Chebyshev.theta x := by
  filter_upwards [psi_interval h,powers_loss,eventually_gt_atTop (1:ℝ)] with x hp hl hx
  have hw := width_pos (zero_lt_one.trans hx)
  have he := (abs_le.mp (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
    (by linarith : 1 ≤ x+width x))).2
  linarith [Chebyshev.theta_le_psi x]

theorem theta_count {x : ℝ} (hx : 2 ≤ x) :
    Chebyshev.theta (x+width x) - Chebyshev.theta x ≤
      (primesNear x).card * (2 * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hw := width_pos hx0
  let A (y : ℝ) := (Icc 0 ⌊y⌋₊).filter Nat.Prime
  have hsub : A x ⊆ A (x+width x) := by
    apply filter_subset_filter
    exact Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith))
  have he : A (x+width x) \ A x = primesNear x := by
    apply Finset.ext
    intro p
    have memA (y : ℝ) (hy : 0 ≤ y) : p ∈ A y ↔ (p:ℝ) ≤ y ∧ p.Prime := by
      rw [show A y = (Icc 0 ⌊y⌋₊).filter Nat.Prime from rfl,Finset.mem_filter,
        Finset.mem_Icc,Nat.le_floor_iff hy]
      simp
    rw [Finset.mem_sdiff,memA _ (add_pos hx0 hw).le,memA _ hx0.le,mem_primesNear,InWindow]
    constructor
    · rintro ⟨⟨hu,hp⟩,hn⟩
      exact ⟨hp,lt_of_not_ge (fun hh => hn ⟨hh,hp⟩),hu⟩
    · rintro ⟨hp,hl,hu⟩
      exact ⟨⟨hu,hp⟩,fun hh => not_le.mpr hl hh.1⟩
  rw [Chebyshev.theta_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc]
  change (∑ p ∈ A (x+width x), Real.log p) - ∑ p ∈ A x, Real.log p ≤ _
  rw [← sum_sdiff_eq_sub hsub,he]
  apply (sum_le_sum (g := fun _ => 2 * Real.log x) ?_).trans_eq
  · rw [sum_const,nsmul_eq_mul]
  intro p hp
  have hh := mem_primesNear.mp hp
  exact (Real.log_le_log (hx0.trans hh.2.1) hh.2.2).trans (log_upper hx)

theorem short_intervals (h : Zeta.ZeroFree) : ShortIntervalPrimes := by
  refine ⟨1/16,by norm_num,?_⟩
  filter_upwards [theta_interval h,eventually_ge_atTop (2:ℝ)] with x ht hx
  refine ⟨primesNear x,fun _ hp => mem_primesNear.mp hp,?_⟩
  rw [div_le_iff₀ (Real.log_pos (by linarith : 1 < x))]
  have hh := ht.trans (theta_count hx)
  unfold width at hh
  linarith

end SelbergZeros.Perron
end

/-! ## SelbergZeros/PaperDefinition.lean -/

/-!
# A second statement of SelbergZeros

This file uses only Mathlib. It writes the sums explicitly, with indices
1, 2, …, and records absolute convergence as summability of the norms.
The functional equation is equality of meromorphic functions, expressed by
equality on a punctured neighborhood of **every** complex number. This covers
the singular points without using the arbitrary assigned values at poles.
-/
noncomputable section
namespace SelbergZeros.Paper
open Filter Complex
open scoped ComplexConjugate Topology

def seriesTerm (a : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  a (n+1) / ((n+1 : ℕ) : ℂ)^s

def absoluteSeries (a : ℕ → ℂ) (s w : ℂ) : Prop :=
  Summable (fun n => ‖seriesTerm a s n‖) ∧ HasSum (seriesTerm a s) w

def dirichlet (F : ℂ → ℂ) : Prop :=
  ∃ a : ℕ → ℂ, a 1 = 1 ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n:ℝ)^ε) ∧
    ∀ s : ℂ, 1 < s.re → absoluteSeries a s (F s)

def continuation (F : ℂ → ℂ) : Prop :=
  Meromorphic F ∧ ∃ (m : ℕ) (H : ℂ → ℂ) (A : ℝ) (k : ℕ),
    0 < A ∧ Differentiable ℂ H ∧
    (∀ s : ℂ, s ≠ 1 → H s = (s-1)^m * F s) ∧
    ∀ s : ℂ, ‖H s‖ ≤ Real.exp (A * (1+‖s‖)^k)

def symmetry (F : ℂ → ℂ) (degree : ℝ) : Prop :=
  ∃ (r : ℕ) (Q : ℝ) (lambda : Fin r → ℝ) (μ : Fin r → ℂ) (ω : ℂ),
    0 < Q ∧ (∀ j, 0 < lambda j) ∧ (∀ j, 0 ≤ (μ j).re) ∧ ‖ω‖ = 1 ∧
    2 * ∑ j, lambda j = degree ∧
    let Λ := fun s : ℂ => (Q:ℂ)^s * (∏ j, Gamma (lambda j * s + μ j)) * F s
    Meromorphic Λ ∧ Meromorphic (fun s => ω * conj (Λ (1-conj s))) ∧
    ∀ z : ℂ, ∀ᶠ s in 𝓝[≠] z, Λ s = ω * conj (Λ (1-conj s))

def logarithm (F : ℂ → ℂ) : Prop :=
  ∃ (b : ℕ → ℂ) (θ C : ℝ), θ < 1/2 ∧ 0 < C ∧
    (∀ n, b n ≠ 0 → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p^k) ∧
    (∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n:ℝ)^θ) ∧
    ∀ s : ℂ, 1 < s.re → ∃ w : ℂ, absoluteSeries b s w ∧ F s = Complex.exp w

def Member (F : ℂ → ℂ) (d : ℝ) : Prop :=
  dirichlet F ∧ continuation F ∧ symmetry F d ∧ logarithm F

/-- The original question in the critical-line parametrization. -/
def GRH : Prop :=
  ∀ (F : ℂ → ℂ) (d : ℝ), Member F d → ∀ ρ : ℂ,
    0 < ρ.re → ρ.re < 1 → F ρ = 0 →
    ∃ t : ℝ, ρ = (1:ℂ)/2 + t * I

end SelbergZeros.Paper
end

/-! ## SelbergZeros/PaperSeries.lean -/

/-! Explicit sums and meromorphic continuation in the independent formulation. -/
noncomputable section
namespace SelbergZeros.Paper
open Complex Filter Set
open scoped Topology

variable {F : ℂ → ℂ}

theorem absolute {s w : ℂ} {a : ℕ → ℂ} (ha : LSeriesHasSum a s w) :
    absoluteSeries a s w := by
  have hh : HasSum (LSeries.term a s) w := ha
  have hs : HasSum (seriesTerm a s) w := by
    have hu := (hasSum_nat_add_iff' 1).mpr hh
    unfold seriesTerm
    simpa [LSeries.term] using hu
  exact ⟨hs.summable.norm,hs⟩

theorem to_dirichlet (h : IsSelberg F) : dirichlet F := by
  obtain ⟨a,ha,hr,hs⟩ := h.1
  refine ⟨a,ha,?_,fun _ hz => absolute (hs _ hz)⟩
  intro ε hε
  obtain ⟨C,hC⟩ := hr ε hε
  refine ⟨max C 1,by positivity,fun n hn => ?_⟩
  exact (hC n (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem to_logarithm (h : IsSelberg F) : logarithm F := by
  obtain ⟨b,hb,⟨θ,C,hθ,hc,hu⟩,hs⟩ := h.2.2.2
  refine ⟨b,θ,C,hθ,hc,hb,fun n hn => hu n (by omega),?_⟩
  intro s h'
  exact ⟨_,absolute (hs s h').1.LSeriesHasSum,(hs s h').2⟩

theorem avoid (z a : ℂ) : ∀ᶠ s in 𝓝[≠] z, s ≠ a := by
  rcases eq_or_ne z a with rfl|hne
  · exact eventually_mem_nhdsWithin
  · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne)

theorem to_continuation (h : IsSelberg F) : continuation F := by
  obtain ⟨m,H,hd,⟨A,hA,k,hk⟩,he⟩ := h.2.1
  refine ⟨?_,m,H,A,k,hA,hd,he,hk⟩
  intro z
  have hu : Differentiable ℂ (fun s : ℂ => (s-1)^m) := by fun_prop
  apply ((hd.analyticAt z).meromorphicAt.div (hu.analyticAt z).meromorphicAt).congr
  filter_upwards [avoid z 1] with s hs
  change H s / (s-1)^m = F s
  rw [he s hs,mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hs))]

end SelbergZeros.Paper
end

/-! ## SelbergZeros/PaperFunctional.lean -/

/-! No pole conventions enter the meromorphic identity. The reciprocal of
each archimedean product is entire and nonzero at 1. Its zero set is isolated. -/
noncomputable section
namespace SelbergZeros.Paper
open Complex Filter Set
open scoped Topology ComplexConjugate

variable {F : ℂ → ℂ} (D : GammaData)

theorem factor_one : D.factor 1 ≠ 0 := by
  apply mul_ne_zero (exp_ne_zero _)
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Gamma_ne_zero_of_re_pos
  rw [mul_one,add_re,ofReal_re]
  exact add_pos_of_pos_of_nonneg (D.pos i) (D.admissible i)

theorem reciprocal : Differentiable ℂ (fun s => (D.factor s)⁻¹) := by
  simp only [GammaData.factor,mul_inv,←Complex.exp_neg,←Finset.prod_inv_distrib]
  apply Differentiable.mul (by fun_prop)
  apply Differentiable.fun_finset_prod
  intro i _
  exact differentiable_one_div_Gamma.comp
    (show Differentiable ℂ (fun s : ℂ => ↑(D.scale i)*s + D.shift i) by fun_prop)

theorem meromorphic_factor : Meromorphic D.factor := by
  intro z
  have hh : MeromorphicAt (fun s => ((D.factor s)⁻¹)⁻¹) z :=
    ((reciprocal D).analyticAt z).meromorphicAt.inv
  simpa only [inv_inv] using hh

theorem regular_nearby (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, D.factor s ≠ 0 := by
  by_contra he
  have hf : ∃ᶠ s in 𝓝[≠] z, D.factor s = 0 := by simpa [not_eventually] using he
  have hi : (fun s => (D.factor s)⁻¹) = (fun _ : ℂ => (0:ℂ)) := by
    apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := z)
      (fun s _ => (reciprocal D).analyticAt s) (fun _ _ => analyticAt_const)
    exact hf.mono fun s hs => by simp [hs]
  exact inv_ne_zero (factor_one D) (congrFun hi 1)

theorem reflect_nearby (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, D.factor (1-conj s) ≠ 0 := by
  let T (s : ℂ) := 1 - conj s
  have ht : Continuous T := continuous_const.sub continuous_conj
  have hm : MapsTo T {z}ᶜ {T z}ᶜ := by
    intro w hw he
    change 1-conj w = 1-conj z at he
    exact hw ((starRingEnd ℂ).injective (sub_right_inj.mp he))
  exact (ht.continuousWithinAt.tendsto_nhdsWithin hm).eventually (regular_nearby D (T z))

theorem germ_equation (h : D.Equation F) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, D.factor s * F s =
      D.ε * conj (D.factor (1-conj s) * F (1-conj s)) := by
  filter_upwards [avoid z 0,avoid z 1,regular_nearby D z,reflect_nearby D z] with s h0 h1 hg hg'
  exact h s h0 h1 hg hg'

theorem to_symmetry (hF : Meromorphic F) (h : D.Equation F) : symmetry F D.degree := by
  refine ⟨D.r,Real.exp D.logQ,D.scale,D.shift,D.ε,Real.exp_pos _,D.pos,D.admissible,D.unit,rfl,?_⟩
  have he (s : ℂ) : (↑(Real.exp D.logQ):ℂ)^s = exp (D.logQ*s) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ←ofReal_log (Real.exp_pos _).le,Real.log_exp]
  dsimp only
  simp_rw [he]
  have hm : Meromorphic (fun s => D.factor s * F s) :=
    fun z => (meromorphic_factor D z).fun_mul (hF z)
  exact ⟨hm,fun z => (hm z).congr (germ_equation D h z),germ_equation D h⟩

theorem member_with (hF : IsSelberg F) (h : D.Equation F) : Member F D.degree := by
  have hc := to_continuation hF
  exact ⟨to_dirichlet hF,hc,to_symmetry D hc.1 h,to_logarithm hF⟩

theorem member_of_selberg (hF : IsSelberg F) : ∃ d, Member F d := by
  obtain ⟨D,h⟩ := hF.2.2.1
  exact ⟨_,member_with D hF h⟩

end SelbergZeros.Paper
end

/-! ## SelbergZeros/Nonreal.lean -/

/-! A nonreal conjugate pair in either branch of the argument. -/
noncomputable section
namespace SelbergZeros

theorem Zeta.nonreal {s : ℂ} (hl : 1/2 < s.re) (hu : s.re < 1)
    (hz : riemannZeta s = 0) : s.im ≠ 0 := by
  intro hi
  have hp : 0 < s.re := by linarith
  have hs : s ≠ 1 := by intro he; simp [he] at hu
  have hs0 : s ≠ 0 := by intro he; simp [he] at hp
  have he := Zeta.right_formula hp
  rw [Zeta.regularized_eq hs,hz,mul_zero,eq_comm,mul_eq_zero] at he
  have he' := eq_neg_of_add_eq_zero_left (he.resolve_left hs0)
  have hn : ‖s-1‖ = 1 - s.re := by
    have hc : s = (s.re:ℂ) := by apply Complex.ext <;> simp [hi]
    rw [show s-1 = ((s.re-1:ℝ):ℂ) by push_cast; exact congrArg (· - 1) hc,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : s.re-1 < 0)]
    ring
  have ht := congrArg norm he'
  rw [norm_neg,norm_one,norm_mul,hn] at ht
  have hh := mul_le_mul_of_nonneg_left (Zeta.frac_le hp)
    (by linarith : 0 ≤ 1 - s.re)
  rw [ht,←mul_div_assoc,le_div_iff₀ hp] at hh
  linarith

open scoped ComplexConjugate in
theorem Zeta.pair {s : ℂ} (hl : 1/2 < s.re) (hu : s.re < 1)
    (hz : riemannZeta s = 0) :
    ∃ z : ℂ, 1/2 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧
      riemannZeta z = 0 ∧ riemannZeta (conj z) = 0 := by
  have hn := Zeta.nonreal hl hu hz
  have hs : s ≠ 1 := by intro he; simp [he] at hu
  have he := Zeta.conjugate hs
  rw [hz] at he
  have hc : riemannZeta (conj s) = 0 := (starRingEnd ℂ).injective (by rw [he,map_zero])
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨conj s,hl,hu,by rw [Complex.conj_im]; linarith,hc,by simpa⟩
  exact ⟨s,hl,hu,h,hz,hc⟩

theorem Zeta.paper : Paper.Member riemannZeta 1 := by
  have hd : Zeta.data.degree = 1 := by
    change 2 * ∑ _ : Fin 1, (1/2:ℝ) = 1
    norm_num
  exact hd ▸ Paper.member_with Zeta.data Zeta.member Zeta.equation

theorem Member25.paper {N : ℕ} {F : ℂ → ℂ} (h : Member25 N F) : Paper.Member F 25 :=
  h.degree ▸ Paper.member_with _ h.selberg h.equation

end SelbergZeros
end

/-! ## SelbergZeros/ZetaPower.lean -/

/-!
Preserving the degree and local factors in both cases. If ordinary zeta
has an off-line zero we can also use its 25th power. This observation
makes no claim of entireness or simplicity in that case.
-/
noncomputable section
namespace SelbergZeros
open scoped ComplexConjugate

/-- All 25 local reciprocal roots are on the unit circle, and the
Dirichlet series has real coefficients. -/
def Paper.Local25 (F : ℂ → ℂ) : Prop :=
  ∃ (a : ℕ → ℂ) (α : Nat.Primes → Fin 25 → ℂ),
    (∀ n, conj (a n) = a n) ∧ (∀ p j, ‖α p j‖ = 1) ∧
    ∀ s : ℂ, 1 < s.re → absoluteSeries a s (F s) ∧
      HasProd (fun p : Nat.Primes => (∏ j, (1 - α p j * ((p:ℕ):ℂ)^(-s)))⁻¹) (F s)

theorem Member25.local25 {N : ℕ} {F : ℂ → ℂ} (h : Member25 N F) : Paper.Local25 F := by
  obtain ⟨a,c,hr,hc,hu,hp⟩ := h.factors
  choose α hα hf using fun p => splitting (c p) (hc p)
  refine ⟨a,α,hr,fun p j => hu p _ (hα p j),fun s hs =>
    ⟨Paper.absolute (hp s hs).1,(hp s hs).2.congr_fun ?_⟩⟩
  intro p
  rw [hf p]
  rfl

namespace Zeta
open ArithmeticFunction Finset

def powerCoeffs (d : ℕ) := (↑ArithmeticFunction.zeta : ArithmeticFunction ℂ)^d

theorem power_mult (d : ℕ) : (powerCoeffs d).IsMultiplicative := by
  unfold powerCoeffs
  induction d with
  | zero => rw [pow_zero]; exact isMultiplicative_one
  | succ d ih => rw [pow_succ]; exact ih.mul isMultiplicative_zeta.natCast

theorem power_real (d n : ℕ) : conj (powerCoeffs d n) = powerCoeffs d n := by
  unfold powerCoeffs
  induction d generalizing n with
  | zero => rw [pow_zero, one_apply]; split <;> simp
  | succ d ih =>
    rw [pow_succ, coe_mul_zeta_apply, map_sum]
    exact sum_congr rfl fun i _ => ih i

theorem power_local (d : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ‖powerCoeffs d (p^k)‖ ≤ ((k:ℝ)+1)^d := by
  unfold powerCoeffs
  induction d generalizing k with
  | zero => rw [pow_zero,one_apply,pow_zero]; split <;> simp
  | succ d ih =>
    rw [pow_succ,coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp]
    refine (norm_sum_le _ _).trans ?_
    apply (sum_le_sum (g := fun _ => ((k:ℝ)+1)^d) ?_).trans
    · rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,pow_succ,mul_comm]
    intro i hi
    exact (ih i).trans (pow_le_pow_left₀ (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))) _) d)

theorem power_dirichlet (d : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => powerCoeffs (d+1) n) s (riemannZeta s ^ (d+1)) := by
  have hh : LSeriesHasSum (fun n => (↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s
      (riemannZeta s) := LSeriesHasSum_zeta hs
  unfold powerCoeffs
  induction d with
  | zero => simpa only [zero_add,pow_one] using hh
  | succ d ih =>
    rw [pow_succ _ (d+1),pow_succ _ (d+1)]
    exact LSeriesHasSum_mul ih hh

theorem power_prod (d : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ((1-atPrime p s)^d)⁻¹) (riemannZeta s ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    apply (ih.mul (riemannZeta_eulerProduct_hasProd hs)).congr_fun
    intro p
    rw [pow_succ,mul_inv]
    rfl

def ones : RootTable := fun _ _ => 1
theorem ones_unit (p : Nat.Primes) (j : Fin 25) : ‖ones p j‖ = 1 := norm_one

theorem power_prod25 {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (∏ j, (1 - ones p j * atPrime p s))⁻¹)
      (riemannZeta s ^ 25) := by
  apply (power_prod 25 hs).congr_fun
  intro p
  simp [ones]

theorem power_log : EulerLog (fun s => riemannZeta s ^ 25) := by
  refine ⟨logCoeff ones,logCoeff_support _,⟨0,25,by norm_num,by norm_num,fun n _ => ?_⟩,
    fun _ hs => ⟨?_,(power_prod25 hs).unique (logCoeff_euler ones_unit hs)⟩⟩
  · simpa using logCoeff_bound ones_unit n
  exact LSeriesSummable_of_le_const_mul_rpow hs ⟨25,fun n _ => by simpa using logCoeff_bound ones_unit n⟩

def powerData (d : ℕ) : GammaData :=
  { logQ := (d:ℝ) * data.logQ
    r := d
    scale := fun _ => 1/2
    shift := fun _ => 0
    pos := fun _ => by norm_num
    admissible := fun _ => by simp
    ε := 1
    unit := norm_one }

theorem power_degree (d : ℕ) : (powerData d).degree = d := by
  simp [GammaData.degree,powerData]
  ring

theorem power_factor (d : ℕ) (s : ℂ) : (powerData d).factor s = data.factor s ^ d := by
  simp only [GammaData.factor,powerData,data,prod_const,card_univ,Fintype.card_fin,
    pow_one, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
    Complex.exp_nat_mul,mul_pow]

theorem power_equation (d : ℕ) (hd : d ≠ 0) :
    (powerData d).Equation (fun s => riemannZeta s ^ d) := by
  intro s h0 h1 hg hg'
  rw [power_factor] at hg hg'
  have he := equation s h0 h1
    (by intro h; rw [h,zero_pow hd] at hg; contradiction)
    (by intro h; rw [h,zero_pow hd] at hg'; contradiction)
  rw [power_factor,power_factor,←mul_pow,←mul_pow,he,mul_pow,map_pow]
  simp [powerData,data]

theorem power_growth : FiniteGrowth (fun s => regularized s ^ 25) := by
  obtain ⟨A,hA,k,hk⟩ := finite
  refine ⟨(25:ℕ)*A,by positivity,k,fun s => ?_⟩
  rw [norm_pow,mul_assoc,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hk s) _

theorem power_member : IsSelberg (fun s => riemannZeta s ^ 25) := by
  have hm := power_mult 25
  refine ⟨⟨powerCoeffs 25,hm.map_one,ramanujan_of_local hm.map_one
    (fun _ _ h => hm.map_mul_of_coprime h) (fun _ hp k => power_local 25 hp k),
    fun _ hs => power_dirichlet 24 hs⟩,
    ⟨25,(fun z => regularized z ^ 25),entire.pow 25,power_growth,fun s hs => ?_⟩,
    ⟨powerData 25,power_equation 25 (by decide)⟩,power_log⟩
  simp only [regularized_eq hs,mul_pow]

theorem power_paper : Paper.Member (fun s => riemannZeta s ^ 25) 25 := by
  have hh := Paper.member_with _ power_member (power_equation 25 (by decide))
  rw [power_degree] at hh
  norm_num at hh
  exact hh

theorem power_local25 : Paper.Local25 (fun s => riemannZeta s ^ 25) :=
  ⟨powerCoeffs 25,ones,power_real 25,ones_unit,fun _ hs =>
    ⟨Paper.absolute (power_dirichlet 24 hs),power_prod25 hs⟩⟩

end Zeta
end SelbergZeros
end

/-! ## SelbergZeros.lean -/

/-!
# SelbergZeros. Zeros off the critical line in the Selberg class

The public statements are at the end of this file. The degree-25 construction
is proved from the paper's prime estimate (1). For the negative answer to
the full-class question, we supply (1) inside a proof by contradiction.

See Statement.lean for all quantifiers in the definition of the Selberg class.
-/
namespace SelbergZeros

/-- Earlier reductions, retained for comparison with the checkpoint packages. -/
theorem not_selbergGRH_of_radial (p : ShortIntervalPrimes) (h : RadialTask) : ¬ SelbergGRH :=
  (theorem11_of_radial p h).refutes

theorem not_selbergGRH_of_sphere (p : ShortIntervalPrimes) (h : ∃ B, SphereEstimates B) :
    ¬ SelbergGRH :=
  (theorem11_of_sphere p h).refutes

/-- Theorem 1.1, conditional only on the short-interval prime estimate (1). -/
theorem construction_from_short_intervals : ShortIntervalPrimes → Theorem11 :=
  theorem11_of_primes

theorem refute_of_prime_implication (h : Zeta.ZeroFree → ShortIntervalPrimes) :
    ¬ SelbergGRH := fun grh => not_selbergGRH_of_primes (h (Zeta.zeroFree_of_grh grh)) grh

/-- All the specified degree-25 disks if ordinary RH holds. -/
theorem theorem11_of_RH (h : RiemannHypothesis) : Theorem11 := by
  apply theorem11_of_primes
  apply Perron.short_intervals
  intro s hs
  by_cases hn : s = 1
  · simp [hn]
  rw [Zeta.regularized_eq hn]
  apply mul_ne_zero (sub_ne_zero.mpr hn)
  intro hz
  apply (ne_of_gt hs)
  apply h s hz _ hn
  rintro ⟨n,he⟩
  have hh := congrArg Complex.re he
  simp at hh
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Either ordinary zeta already has a zero in the right half of the open
critical strip, or the preprint's whole degree-25 family exists. -/
theorem alternative :
    (∃ s : ℂ, 1/2 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0) ∨ Theorem11 := by
  by_cases h : Zeta.ZeroFree
  · exact Or.inr (theorem11_of_primes (Perron.short_intervals h))
  unfold Zeta.ZeroFree at h
  push Not at h
  obtain ⟨s,hs,hz⟩ := h
  have hn : s ≠ 1 := by intro he; simp [he] at hz
  rw [Zeta.regularized_eq hn] at hz
  have hv := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)
  exact Or.inl ⟨s,hs,lt_of_not_ge (fun hu => riemannZeta_ne_zero_of_one_le_re hu hv),hv⟩

/-- An unconditional existential form of the answer, with the strict side specified. -/
theorem counterexample :
    ∃ (F : ℂ → ℂ) (s : ℂ), IsSelberg F ∧ 1/2 < s.re ∧ s.re < 1 ∧ F s = 0 := by
  rcases alternative with ⟨s,hs,hu,hz⟩|h
  · exact ⟨riemannZeta,s,Zeta.member,hs,hu,hz⟩
  obtain ⟨F,hF,_,x,⟨hl,hu⟩,hz⟩ := h.realCounterexample
  unfold lo at hl
  unfold hi at hu
  exact ⟨F,x,hF,by rw [Complex.ofReal_re]; linarith, by rw [Complex.ofReal_re]; linarith,hz⟩

/-- The generalized Riemann hypothesis for the full Selberg class is false. -/
theorem not_selbergGRH : ¬ SelbergGRH :=
  refute_of_prime_implication Perron.short_intervals

end SelbergZeros

namespace SelbergZeros.Paper
open scoped ComplexConjugate

/-- An unconditional pair of nonreal zeros in the right half of the open
critical strip. The degree is 1 in the zeta case and 25 in the constructed case. -/
theorem counterexample :
    ∃ (F : ℂ → ℂ) (d : ℝ) (z : ℂ), (d = 1 ∨ d = 25) ∧ Member F d ∧
      1/2 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ F z = 0 ∧ F (conj z) = 0 := by
  rcases SelbergZeros.alternative with ⟨s,hs,hu,hz⟩|h
  · obtain ⟨z,hz'⟩ := Zeta.pair hs hu hz
    exact ⟨riemannZeta,1,z,Or.inl rfl,Zeta.paper,hz'⟩
  obtain ⟨N,hn,F,hF,hd⟩ := (large_log.and h).exists
  obtain ⟨z,_,_,him,hl,hu,hz,hc⟩ := conjugate_pair hF hn hd
  unfold lo at hl
  unfold hi at hu
  exact ⟨F,25,z,Or.inr rfl,hF.paper,by linarith,by linarith,him,hz,hc⟩

/-- A degree-25 counterexample with real coefficients and 25 local roots
on the unit circle at every prime. In the first branch this uses the
25th power of zeta. No simplicity or entireness is asserted here. -/
theorem degree25_counterexample :
    ∃ (F : ℂ → ℂ) (z : ℂ), Member F 25 ∧ Local25 F ∧
      1/2 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ F z = 0 ∧ F (conj z) = 0 := by
  rcases SelbergZeros.alternative with ⟨s,hs,hu,hz⟩|h
  · obtain ⟨z,hl,hr,hi,h1,h2⟩ := Zeta.pair hs hu hz
    refine ⟨_,z,Zeta.power_paper,Zeta.power_local25,hl,hr,hi,?_,?_⟩
    · simp [h1]
    · simp [h2]
  obtain ⟨N,hn,F,hF,hd⟩ := (large_log.and h).exists
  obtain ⟨z,_,_,him,hl,hu,hz,hc⟩ := conjugate_pair hF hn hd
  unfold lo at hl
  unfold hi at hu
  exact ⟨F,z,hF.paper,hF.local25,by linarith,by linarith,him,hz,hc⟩

/-- The answer in the critical-line parametrization and explicit meromorphic
formulation of PaperDefinition.lean. -/
theorem not_GRH : ¬ GRH := by
  intro grh
  obtain ⟨F,d,z,_,hm,hl,hu,_,hz,_⟩ := counterexample
  obtain ⟨t,he⟩ := grh F d hm z (by linarith) hu hz
  have hh := congrArg Complex.re he
  norm_num [Complex.div_re] at hh
  linarith

end SelbergZeros.Paper

/-! ## Review.lean -/

/-!
# SelbergZeros in Mathlib vocabulary

The statement of 'expanded' uses no project-defined predicate or function.
There is just one sequence a, and the same table of 25 local parameters
gives both the Euler product and its absolutely convergent logarithm.
-/
noncomputable section
namespace SelbergZeros.Review
open Filter Complex
open scoped ComplexConjugate Topology

private theorem to_LSeries {a : ℕ → ℂ} {s w : ℂ}
    (h : Paper.absoluteSeries a s w) : LSeriesHasSum a s w := by
  apply (hasSum_nat_add_iff' (f := LSeries.term a s) 1).mp
  have ht : HasSum (fun n : ℕ => a (n+1) / ((n+1:ℕ):ℂ)^s) w := h.2
  simpa [LSeries.term] using ht

private theorem coefficients {a b : ℕ → ℂ} {F : ℂ → ℂ}
    (ha : ∀ s : ℂ, 1 < s.re → Paper.absoluteSeries a s (F s))
    (hb : ∀ s : ℂ, 1 < s.re → Paper.absoluteSeries b s (F s))
    {n : ℕ} (hn : n ≠ 0) : a n = b n := by
  have hh : 1 < (2:ℂ).re := by norm_num
  apply LSeries.eq_of_LSeries_eventually_eq
    ((to_LSeries (ha 2 hh)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    ((to_LSeries (hb 2 hh)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
    _ hn
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  exact (to_LSeries (ha x hx)).LSeries_eq.trans (to_LSeries (hb x hx)).LSeries_eq.symm

/-- A degree-25 Selberg-class counterexample, including a nonreal pair of
zeros, positive real parts of every gamma argument in the strip and the
stronger logarithmic coefficient bound with exponent zero. -/
theorem expanded :
    ∃ (F : ℂ → ℂ) (z : ℂ) (a b : ℕ → ℂ) (α : Nat.Primes → Fin 25 → ℂ),
      1/2 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ F z = 0 ∧ F (conj z) = 0 ∧
      (∀ t : ℝ, z ≠ (1:ℂ)/2 + t * I) ∧
      a 1 = 1 ∧ (∀ n, conj (a n) = a n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n:ℝ)^ε) ∧
      (∀ p j, ‖α p j‖ = 1) ∧
      (∀ n, b n ≠ 0 → ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p^k) ∧
      (∀ n, ‖b n‖ ≤ 25) ∧
      (∀ (p : Nat.Primes) (k : ℕ),
        b ((p:ℕ)^(k+1)) = ∑ j, α p j ^ (k+1) / ((k+1:ℕ):ℂ)) ∧
      (∀ s : ℂ, 1 < s.re →
        Summable (fun n : ℕ => ‖a (n+1) / ((n+1:ℕ):ℂ)^s‖) ∧
        HasSum (fun n : ℕ => a (n+1) / ((n+1:ℕ):ℂ)^s) (F s) ∧
        HasProd (fun p : Nat.Primes => (∏ j, (1 - α p j * ((p:ℕ):ℂ)^(-s)))⁻¹) (F s) ∧
        Summable (fun n : ℕ => ‖b (n+1) / ((n+1:ℕ):ℂ)^s‖) ∧
        F s = Complex.exp (∑' n : ℕ, b (n+1) / ((n+1:ℕ):ℂ)^s)) ∧
      Meromorphic F ∧ (∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ F s) ∧
      (∃ (m : ℕ) (H : ℂ → ℂ) (A : ℝ) (k : ℕ),
        0 < A ∧ Differentiable ℂ H ∧
        (∀ s : ℂ, s ≠ 1 → H s = (s-1)^m * F s) ∧
        ∀ s : ℂ, ‖H s‖ ≤ Real.exp (A * (1+‖s‖)^k)) ∧
      ∃ (r : ℕ) (Q : ℝ) (lambda : Fin r → ℝ) (μ : Fin r → ℂ) (ω : ℂ),
        0 < Q ∧ (∀ j, 0 < lambda j) ∧ (∀ j, 0 ≤ (μ j).re) ∧ ‖ω‖ = 1 ∧
        2 * ∑ j, lambda j = 25 ∧
        (∀ s : ℂ, 0 < s.re → ∀ j, 0 < (lambda j * s + μ j).re ∧
          DifferentiableAt ℂ Gamma (lambda j * s + μ j) ∧ Gamma (lambda j * s + μ j) ≠ 0) ∧
        let Λ := fun s : ℂ => (Q:ℂ)^s * (∏ j, Gamma (lambda j * s + μ j)) * F s
        Meromorphic Λ ∧ Meromorphic (fun s => ω * conj (Λ (1-conj s))) ∧
        ∀ w : ℂ, ∀ᶠ s in 𝓝[≠] w, Λ s = ω * conj (Λ (1-conj s)) := by
  obtain ⟨F,z,⟨⟨a',h1,hr,hd⟩,⟨hm,hc⟩,hf,_⟩,
    ⟨a,α,har,hu,hp⟩,hl,hrz,hi,hz,hzc⟩ := Paper.degree25_counterexample
  have he {n : ℕ} (hn : n ≠ 0) : a n = a' n :=
    coefficients (fun _ hs => (hp _ hs).1) hd hn
  refine ⟨F,z,a,logCoeff α,α,hl,hrz,hi,hz,hzc,?_,(he one_ne_zero).trans h1,har,?_,hu,
    logCoeff_support _,logCoeff_bound hu,logCoeff_at α,?_,hm,?_,hc,?_⟩
  · intro t h
    have hh := congrArg Complex.re h
    norm_num [Complex.div_re] at hh
    linarith
  · intro ε hε
    obtain ⟨C,hC,h⟩ := hr ε hε
    refine ⟨C,hC,fun n hn => ?_⟩
    rw [he (by omega : n ≠ 0)]
    exact h n hn
  · intro s hs
    obtain ⟨⟨has,ha⟩,hprod⟩ := hp s hs
    have hb : LSeriesSummable (logCoeff α) s :=
      LSeriesSummable_of_le_const_mul_rpow hs ⟨25,fun n _ => by simpa using logCoeff_bound hu n⟩
    have hh := Paper.absolute hb.LSeriesHasSum
    refine ⟨has,ha,hprod,hh.1,?_⟩
    change F s = Complex.exp (∑' n, Paper.seriesTerm (logCoeff α) s n)
    rw [hh.2.tsum_eq]
    exact hprod.unique (logCoeff_euler hu hs)
  · intro s hs
    obtain ⟨m,H,_,_,_,hh,h,_⟩ := hc
    have hpow : Differentiable ℂ (fun w : ℂ => (w-1)^m) := by fun_prop
    apply ((hh s).div (hpow s) (pow_ne_zero _ (sub_ne_zero.mpr hs))).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hs] with w hw
    change F w = H w / (w-1)^m
    rw [h w hw,mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hw))]
  obtain ⟨r,Q,l,u,ω,hQ,hp',ha,hω,hd',hf'⟩ := hf
  refine ⟨r,Q,l,u,ω,hQ,hp',ha,hω,hd',?_,hf'⟩
  intro s hs j
  have hpos : 0 < (l j * s + u j).re := by
    rw [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos (hp' j) hs) (ha j)
  refine ⟨hpos,differentiableAt_Gamma _ ?_,Gamma_ne_zero_of_re_pos hpos⟩
  intro n hn
  rw [hn,neg_re,natCast_re] at hpos
  linarith [Nat.cast_nonneg (α := ℝ) n]

end SelbergZeros.Review

#check SelbergZeros.Review.expanded
#print axioms SelbergZeros.Review.expanded
end

#check SelbergZeros.Paper.degree25_counterexample
#check SelbergZeros.Paper.counterexample
#check SelbergZeros.Paper.not_GRH
#print axioms SelbergZeros.not_selbergGRH
#print axioms SelbergZeros.Paper.degree25_counterexample
#print axioms SelbergZeros.Paper.counterexample
#print axioms SelbergZeros.Paper.not_GRH
