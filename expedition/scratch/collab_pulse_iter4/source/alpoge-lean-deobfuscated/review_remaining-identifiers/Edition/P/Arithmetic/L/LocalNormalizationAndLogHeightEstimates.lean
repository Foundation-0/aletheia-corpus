/- Reading edition
Constructs bounded normalizing exponents, relates finite place logarithms to orders, and
uses the product formula to bound absolute logarithms in terms of height.
-/

import Mathlib.NumberTheory.Primorial
import P.Arithmetic.L.LeadingMinorScalingEstimates
import P.Vojta.S.SelectedPlacePositiveLogBound
import P.Vojta.G.GlobalComparisonOfPlaceLogSums
import P.Arithmetic.T.TangentSystemHeightReductions

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.LocalAgreementHeightBound
open NumberField ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One Real
variable {F : Type} [Field F]

theorem exists_bounded_normalizing_exponent (w : AbsoluteValue F ℝ) {u x : F} {W : ℕ} (u0 : u ≠ 0) (hx : x ≠ 0) (hu : 0 < -log (w u))
    (h : |log (w x)| ≤ W * -log (w u)) :
    ∃ e : ℤ, e.natAbs ≤ W ∧ w (x / 1 * u ^ (-e)) ≤ 1 ∧ w (1 / x * u ^ (e + 1)) ≤ 1 := by
  have p₁ := w.pos hx
  have p₂ := w.pos u0
  have h₁ := (le_div_iff₀ hu).1 (Int.floor_le (-log (w x) / -log (w u)))
  have h₂ := (div_lt_iff₀ hu).1 (Int.lt_floor_add_one (-log (w x) / -log (w u)))
  generalize ⌊-log (w x) / -log (w u)⌋ = e at h₁ h₂
  have h₃ : (e : ℝ) ≤ W := le_of_mul_le_mul_right (by linarith [(abs_le.1 h).1]) hu
  have h₄ : (-W : ℝ) < e + 1 := lt_of_mul_lt_mul_right (by linarith [(abs_le.1 h).2]) hu.le
  have h₅ : e ≤ W := by exact_mod_cast h₃
  have h₆ : -(W : ℤ) < e + 1 := by exact_mod_cast h₄
  refine ⟨e, by omega, ?_, ?_⟩ <;> rw [← log_nonpos_iff (w.nonneg _), map_mul, map_zpow₀, map_div₀, map_one,
    log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity), log_one] <;>
    push_cast <;> linarith

variable [NumberField F]

def logPrimeNorm (w : FinitePlace F) : ℝ := log (Ideal.absNorm w.maximalIdeal.asIdeal)

theorem log_prime_norm_pos (w : FinitePlace F) : 0 < logPrimeNorm w :=
  log_pos (Nat.one_lt_cast.2 (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))

theorem log_place_eq_neg_order_mul (w : FinitePlace F) {x : F} (hx : x ≠ 0) : log (w x) = -(order w x * logPrimeNorm w) := by
  have hValuationNe : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hValuationNe,
    NNReal.coe_zpow, NNReal.coe_natCast, log_zpow, order, WithZero.toAdd_unzero_eq_log, Int.cast_neg, neg_mul, neg_neg,
    logPrimeNorm]

theorem integer_place_le_one (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem int_cast_place_le_one (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by simpa using integer_place_le_one w n

theorem int_place_eq_one_of_primorial (w : FinitePlace F) {W : ℕ} (h : w (primorial W : F) = 1) {e : ℤ} (h₀ : e ≠ 0)
    (he : e.natAbs ≤ W) : w (e : F) = 1 := by
  have nat : ∀ m : ℕ, w (m : F) ≤ 1 := fun m => by simpa using int_cast_place_le_one w m
  have key : ∀ m : ℕ, m ≠ 0 → m ≤ W → w (m : F) = 1 := fun m => by
    induction m using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul p m hp ih =>
      intro h₁ h₂
      have m0 : m ≠ 0 := right_ne_zero_of_mul h₁
      obtain ⟨c, hc⟩ : p ∣ primorial W := Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2
        (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right p m0.bot_lt).trans h₂)), hp⟩)
      rw [hc, Nat.cast_mul, map_mul] at h
      rw [Nat.cast_mul, map_mul, ih m0 ((Nat.le_mul_of_pos_left m hp.pos).trans h₂), mul_one]
      exact le_antisymm (nat p) (h.ge.trans (mul_le_of_le_one_right (apply_nonneg _ _) (nat c)))
  have := key e.natAbs (Int.natAbs_ne_zero.2 h₀) he
  rcases Int.natAbs_eq e with h' | h' <;> rw [h']
  · simpa using this
  · rw [Int.cast_neg, Int.cast_natCast]
    exact (w.1.map_neg _).trans this

theorem finite_log_place_support (y : F) : (Function.support fun w : FinitePlace F => log (w y)).Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w h e => h ((congrArg log e).trans log_one)

theorem product_formula_log3 {y : F} (hy : y ≠ 0) (T : Finset (FinitePlace F))
    (h : (Function.support fun w : FinitePlace F => log (w y)) ⊆ T) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) + ∑ w ∈ T, log (w y) = 0 :=
  SmallHeight.log_product_formula_finset y hy T fun w hw =>
    eq_one_of_pos_of_log_eq_zero (w.1.pos hy) (by_contra fun e => hw (h e))

theorem sum_abs_log_le_twice_degree_height (y : F) (T : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * |log (v y)| + ∑ w ∈ T, |log (w y)| ≤ 2 * (Module.finrank ℚ F * StatementData.ht y) := by
  have one : ∀ t : F, ∑ v : InfinitePlace F, (v.mult : ℝ) * posLog (v t) + ∑ w ∈ T, posLog (w t) ≤
      Height.logHeight₁ t := fun t => by
    classical
    obtain ⟨fin, le⟩ := AuxiliaryTower.selected_place_height_bound F Unit (fun _ => t) (fun _ => ()) fun _ => ()
    rw [finsum_eq_sum_of_support_subset (s := T ∪ fin.toFinset) _ fun w h => by simpa using Or.inr (by simpa using h),
      Fintype.sum_unique fun _ : Unit => Height.logHeight₁ t] at le
    exact le_trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun _ _ _ => posLog_nonneg)) le
  have := add_le_add (one y) (one y⁻¹)
  rw [StatementData.ht, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
  simp only [abs_log_eq_posLog_add_posLog_inv, mul_add, Finset.sum_add_distrib]
  simp only [map_inv₀, Height.logHeight₁_inv] at this
  linarith

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} {𝓛 : RationalPolynomialData σ r} {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F}

theorem local_model_log_estimate (hBound27 : IsTangentFrameAt 𝓛 c₀ x V A) (w : AbsoluteValue F ℝ) (integerShift :
    GaussianRayAgreement σ s 𝓛.s r) (u : Bool × Bool → Fˣ) (D l' : ℕ)
    {W : ℕ} (coordinateSetoid : integerShift.IsAdmissible12 W) (hu : ∀ b, w (u (b, integerShift.real)) ≤ 1) (hw :
        if integerShift.real then w 2 = 2 else IsNonarchimedean w)
    (hk : integerShift.kind = 1 → w (integerShift.e integerShift.i₀) = 1 ∧ ∀ l, w (integerShift.e l) ≤ 1)
    (hx : ∀ l, w (x l / 1 * (u (false, integerShift.real) : F) ^ (-integerShift.e l)) ≤ 1 ∧
      w (1 / x l * (u (false, integerShift.real) : F) ^ (integerShift.e l + if integerShift.kind = 2 then 1 else 0)) ≤ 1)
    (hB : (A.submatrix id integerShift.B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (integerShift.B j) = 0) →
      ∀ l, w (u (true, integerShift.real) * ((ν b + Matrix.vecMul y A) l / x l)) ≤ 1) {O : ℝ}
    (hO : ∀ C : Matrix σ σ F, C.det ≠ 0 → (∀ a, ∃ ρ : F, w (u (false, integerShift.real) * ρ) ≤ 1 ∧ (integerShift.kind ≠ 1 → ρ = 0) ∧
      ∀ l, w ((C * V) a l / x l - ρ * integerShift.e l) ≤ 1) → O ≤ -log (w C.det)) :
    ∃ κ : GaussianRayAgreement σ s 𝓛.s r, κ.Regular2 (normalizedColumnExchange ε x V A ν) W ∧
      (∀ i, w (differenceQuotient u κ.real (κ.differenceQuotientData (normalizedColumnExchange ε x V A ν) i)) ≤ 1) ∧
      log (w (differenceQuotient u κ.real (κ.scaledQuotientTuple (normalizedColumnExchange ε x V A ν) D W l'))) + l' * O ≤
        D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w (u (true, integerShift.real))) +
          (integerShift.kindShift D W - if integerShift.kind = 1 then (l' :
              ℝ) else 0) * -log (w (u (false, integerShift.real))) := by
  have x0 := hBound27.ne_zero
  have hV : ∀ a b, (normalizedColumnExchange ε x V A ν).x (.inl (ε b)) * (normalizedColumnExchange ε x V A ν).V
      (.inl (ε b)) a = if a = b then 1 else 0 :=
    fun a b => (mul_div_cancel₀ _ (x0 _)).trans ((hBound27.dual _ _).trans (by simp))
  have base : integerShift.base_proof (normalizedColumnExchange ε x V A ν) ≠ 0 := by
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
      inv_ne_zero (x0 (integerShift.B i))) hB.1)
    rw [← Matrix.det_transpose, ← Matrix.det_mul_column]
    exact congrArg Matrix.det (Matrix.ext fun i j => div_eq_inv_mul _ _)
  have col : ∀ a c l, (normalizedColumnExchange ε x V A ν).ν l a + ∑ k, (normalizedColumnExchange ε x V A ν).A l k * c k =
      (ν a + Matrix.vecMul c A) l / x l := fun a c l => by
    simp only [normalizedColumnExchange, Pi.add_apply, Matrix.vecMul, dotProduct, add_div, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨τ, p0, he, C, hC, hρ⟩ := exists_permutation_of_gaussian_bounds w integerShift
      (normalizedColumnExchange ε x V A ν) ε (u (false, integerShift.real)).ne_zero (hu false)
    (hu true) hV hw hk hx base fun a c h l => by
      rw [col]
      exact hB.2 a c (fun j => (div_eq_zero_iff.1 ((col a c _).symm.trans (h j))).resolve_right (x0 _)) l
  refine ⟨{integerShift with τ := τ}, ⟨coordinateSetoid, base.isUnit, fun i => (p0 i).isUnit⟩, he, ?_⟩
  have h₁ := congrArg log (GaussianRayAgreement.abs_last_lead_mul_abs_prod_eq_one {integerShift with τ := τ} _ w ε (fun h => (hk h).1) hV)
  have h₂ := congrArg (fun y => log (w y)) hC
  have C0 := right_ne_zero_of_mul_eq_one hC
  have h₃ := hO (C.submatrix ε.symm ε.symm) (by rwa [Matrix.det_submatrix_equiv_self]) fun a => by
    obtain ⟨ρ, ρ₁, ρ₂, hRhoBound⟩ := hρ (ε.symm a)
    refine ⟨ρ, ρ₁, ρ₂, fun l => (congrArg (fun y => w (y - _)) ?_).trans_le (hRhoBound l)⟩
    simp [Matrix.mul_apply, ← ε.sum_comp, Finset.sum_div, normalizedColumnExchange, mul_div_assoc]
  have hKindEval : (GaussianRayAgreement.kindOneTerm {integerShift with τ := τ} (s + r) : ℝ) * l' =
      if integerShift.kind = 1 then (l' : ℝ) else 0 := by
    simp [GaussianRayAgreement.kindOneTerm]
  have a₁ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 l)
  have a₂ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 (.inl l))
  have a₃ := w.pos (p0 (Fin.last _))
  have a₄ := w.pos (p0 ⟨s, by omega⟩)
  have a₅ := w.pos (u (false, integerShift.real)).ne_zero
  have a₆ := w.pos (u (true, integerShift.real)).ne_zero
  have a₇ := w.pos C0
  clear hO hB hx hk hw hu hρ he col base hV coordinateSetoid hC
  rw [Matrix.det_submatrix_equiv_self] at h₃
  replace h₁ := (log_mul a₃.ne' a₂.ne').symm.trans (h₁.trans log_one)
  simp only [map_mul, map_zpow₀, map_one, log_one] at h₂
  rw [log_mul (by positivity) a₇.ne', log_mul (by positivity) a₄.ne', log_zpow] at h₂
  change log (w ((∏ l, x l) ^ D * _ ^ l' / _ ^ l' * _ ^ (_ - (integerShift.kindShift D W :
      ℤ)) * _ ^ _)) + _ ≤ _
  rw [← hKindEval, map_mul, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, map_zpow₀, map_zpow₀,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_zpow, log_zpow]
  simp only [GaussianRayAgreement.scaledQuotientTuple]
  push_cast
  linear_combination (l' : ℝ) * h₁ - (l' : ℝ) * h₂ + mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) l')

theorem finite_bounded_local_configs (s' W : ℕ) : {κ : GaussianRayAgreement σ s s' r | κ.IsAdmissible12 W}.Finite :=
  (((Set.Finite.pi' fun _ : σ ⊕ Fin r => Set.finite_Icc (-W : ℤ) W).prod (Set.finite_univ (α := Fin 3 × Bool × (σ ⊕ Fin r) ×
    (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)))).image
    fun y => ⟨y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩).subset fun κ h =>
      ⟨⟨κ.e, κ.kind, κ.real, κ.i₀, κ.τ, κ.B⟩, ⟨fun l => by have := h.1 l; constructor <;> dsimp only <;> omega, trivial⟩, rfl⟩
end

end ArithmeticCore.UniformExplicitBoundsForm.LocalAgreementHeightBound
