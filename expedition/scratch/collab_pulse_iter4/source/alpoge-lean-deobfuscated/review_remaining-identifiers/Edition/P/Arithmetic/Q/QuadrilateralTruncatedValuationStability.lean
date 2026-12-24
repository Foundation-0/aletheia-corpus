/- Reading edition
Combines nonarchimedean error estimates and coordinate permutations to establish a
symmetry bound and directional stability of truncated valuation dimensions for
quadrilaterals.
-/

import P.Arithmetic.Q.QuadrilateralProofDependencies

noncomputable section

namespace ArithmeticCore.QuadrilateralBound

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples
open Equiv

namespace truncated_valuation_stability

def dimExp (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (size2 γ)

def logCorrectedDelta {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (U g : F) : F :=
  δ g - δ U / U * D g / logDeriv2 D U

def ApproximateDerivation {F : Type} [Field F] (N : F → ℝ) (δ : F → F) : Prop :=
  (∀ g h, N (δ (g + h) - δ g - δ h) ≤ N 2 * max (N g) (N h)) ∧
  (∀ g h, N (δ (g * h) - g * δ h - h * δ g) ≤ N 2 * (N g * N h)) ∧ N (δ 2 - 2) ≤ N 2 * N 2

def wt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) : ℝ :=
  (dimExp (w (b 0)) * dimExp (w (b 1))) ^ (1 / 4 : ℝ) / dimExp (maxCoordValuation w b) ^ (1 / 2 : ℝ)

def scaleMax (t θ : ℝ) : ℝ := max (max (t * θ ^ (1 / 7 : ℝ)) θ) t

def pointYCoefficient {F : Type} [Field F] (N : F → ℝ) (b : Fin 4 → F) : F :=
  if N (b 0) < N (b 1) then 1 / 7 else 0

def pointHeightMax {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ : ℝ) : ℝ :=
  max (t * θ) (max (ω * N (mixedQuadraticCorrection D δ b (pointYCoefficient N b))) (ω' * N (mixedQuadraticCorrection D δ (swapPairs3 b) (pointYCoefficient N (swapPairs3 b)))))

def BlockConditions {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ κ : ℝ) : Prop :=
  lam D b ≠ 0 ∧ ω * N (normalizedLogDerivRatio D b) ≤ κ * θ ∧
  ω * N (quadraticCorrection2 D b (if N (b 0) < N (b 1) then 1 / 7 else 1)) ≤ κ * θ ∧
  (N (b 0) = N (b 1) → N (normalizedLogDerivRatio D b) < 1 ∧ N (2 * normalizedHalfSymbol D δ b) ≤ t) ∧
  (N (b 2) = N (b 3) → N (logCorrectedDelta D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t ∧
    ω * N (normalizedLogDerivRatio D b) ≤ κ * ω')

theorem exists_lex_coordinates2 {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem dim_lex (r : ℝ) (n : ℤ) :
    size2 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [size2]

theorem valuation_order_lex (r : ℝ) (n : ℤ) :
    secondaryOrder ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [secondaryOrder]

theorem lex_mul_lex (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem dim_mul13 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : size2 (γ * η) = size2 γ + size2 η := by
  obtain ⟨r, n, rfl⟩ := exists_lex_coordinates2 hγ
  obtain ⟨r', n', rfl⟩ := exists_lex_coordinates2 hη
  rw [lex_mul_lex, dim_lex, dim_lex, dim_lex]

theorem budget_mul (a b : Γ) : dimExp (a * b) = dimExp a * dimExp b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [dimExp]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [dimExp]
  rw [dimExp, dimExp, dimExp, if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, dim_mul13 ha hb,
    Real.exp_add]

theorem budget_one : dimExp (1 : Γ) = 1 := by
  have h := budget_mul 1 1
  rw [one_mul] at h
  have hp : dimExp (1 : Γ) ≠ 0 := by
    rw [dimExp, if_neg one_ne_zero]
    exact Real.exp_ne_zero _
  exact mul_left_cancel₀ hp (h.symm.trans (mul_one _).symm)

theorem budget_div (a b : Γ) : dimExp (a / b) = dimExp a / dimExp b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [dimExp]
  have hi : dimExp b⁻¹ * dimExp b = 1 := by
    rw [← budget_mul, inv_mul_cancel₀ hb, budget_one]
  rw [div_eq_mul_inv, budget_mul, div_eq_mul_inv, eq_inv_of_mul_eq_one_left hi]

theorem budget_pow (a : Γ) (n : ℕ) : dimExp (a ^ n) = dimExp a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, budget_one]
  | succ n ih => rw [pow_succ, pow_succ, budget_mul, ih]

theorem budget_nonneg (a : Γ) : 0 ≤ dimExp a := by
  unfold dimExp
  split_ifs
  · exact le_refl 0
  · exact (Real.exp_pos _).le

theorem budget_eq_zero_iff2 (a : Γ) : dimExp a = 0 ↔ a = 0 := by
  unfold dimExp
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (Real.exp_ne_zero _), fun e => absurd e h⟩

theorem dim_le_of_le17 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : γ ≤ η) : size2 γ ≤ size2 η := by
  obtain ⟨r, n, rfl⟩ := exists_lex_coordinates2 hγ
  obtain ⟨r', n', rfl⟩ := exists_lex_coordinates2 hη
  rw [dim_lex, dim_lex]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem budget_mono3 {a b : Γ} (h : a ≤ b) : dimExp a ≤ dimExp b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [(budget_eq_zero_iff2 0).2 rfl]
    exact budget_nonneg b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm h zero_le)
  rw [dimExp, dimExp, if_neg ha, if_neg hb]
  exact Real.exp_le_exp.2 (dim_le_of_le17 ha hb h)

theorem lt_of_budget_lt {a b : Γ} (h : dimExp a < dimExp b) : a < b :=
  not_le.1 fun h' => absurd h (not_lt.2 (budget_mono3 h'))

theorem budget_max (a b : Γ) : dimExp (max a b) = max (dimExp a) (dimExp b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (budget_mono3 h)]
  · rw [max_eq_left h, max_eq_left (budget_mono3 h)]

theorem dim_eq_iff_budget_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 a = size2 b ↔ dimExp a = dimExp b := by
  rw [dimExp, dimExp, if_neg ha, if_neg hb]
  exact Real.exp_eq_exp.symm

theorem le_of_order_eq_of_budget_le {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : secondaryOrder a = secondaryOrder b)
    (hs : dimExp a ≤ dimExp b) : a ≤ b := by
  rw [dimExp, dimExp, if_neg ha, if_neg hb, Real.exp_le_exp] at hs
  obtain ⟨r, n, rfl⟩ := exists_lex_coordinates2 ha
  obtain ⟨r', n', rfl⟩ := exists_lex_coordinates2 hb
  rw [dim_lex, dim_lex] at hs
  rw [valuation_order_lex, valuation_order_lex] at ho
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases hs.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem exists_order_zero_budget (r : ℝ) (hr : 0 < r) : ∃ a : Γ, a ≠ 0 ∧ secondaryOrder a = 0 ∧ dimExp a = r := by
  refine ⟨((Multiplicative.ofAdd (toLex (Real.log r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ),
    WithZero.coe_ne_zero, ?_, ?_⟩
  · rw [valuation_order_lex, neg_zero]
  · rw [dimExp, if_neg WithZero.coe_ne_zero, dim_lex, Real.exp_log hr]

theorem budget_valuation_add_le_max {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    dimExp (w (g + h)) ≤ max (dimExp (w g)) (dimExp (w h)) := by
  rw [← budget_max]
  exact budget_mono3 (w.map_add g h)

theorem exists_budget_absolute_value (F : Type) [Field F] (w : Valuation F Γ) :
    ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = dimExp (w g) := by
  refine ⟨{ toFun := fun g => dimExp (w g)
            map_mul' := fun g h => by
              show dimExp (w (g * h)) = dimExp (w g) * dimExp (w h)
              rw [w.map_mul, budget_mul]
            nonneg' := fun g => budget_nonneg _
            eq_zero' := fun g => by
              show dimExp (w g) = 0 ↔ g = 0
              rw [budget_eq_zero_iff2, Valuation.zero_iff]
            add_le' := fun g h => by
              show dimExp (w (g + h)) ≤ dimExp (w g) + dimExp (w h)
              exact (budget_valuation_add_le_max w g h).trans
                (max_le_add_of_nonneg (budget_nonneg _) (budget_nonneg _)) },
    fun g h => budget_valuation_add_le_max w g h, fun g => rfl⟩

theorem approx_derivation_of_path (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsApproximateDerivation2 2 w δ) : ApproximateDerivation (fun g => dimExp (w g)) δ := by
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := budget_mono3 (hA.add g h)
    simp only [Nat.cast_ofNat] at this
    rwa [budget_mul, budget_max] at this
  · have := budget_mono3 (hA.mul g h)
    simp only [Nat.cast_ofNat] at this
    rwa [budget_mul, budget_mul] at this
  · have := budget_mono3 hA.prime
    simp only [Nat.cast_ofNat] at this
    rwa [budget_mul] at this

theorem max_valuation_spec (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    (∃ i, maxCoordValuation w b = w (b i)) ∧ ∀ j, w (b j) ≤ maxCoordValuation w b := by
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (b i))
    exact ⟨i, hi⟩
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem direction_budget_eq_base (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) : dimExp (S.w d g) = dimExp (S.projectedUnitValuation g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [dimExp, dimExp, if_neg ((Valuation.ne_zero_iff _).2 hg), if_neg ((Valuation.ne_zero_iff _).2 hg),
    S.size d g]

theorem budget_properties :
    (∀ a b : Γ, dimExp (a * b) = dimExp a * dimExp b) ∧ (∀ a b : Γ, dimExp (a / b) = dimExp a / dimExp b) ∧
    (∀ (a : Γ) (n : ℕ), dimExp (a ^ n) = dimExp a ^ n) ∧ (∀ a : Γ, 0 ≤ dimExp a) ∧
    (∀ a : Γ, dimExp a = 0 ↔ a = 0) ∧ (∀ a b : Γ, a ≤ b → dimExp a ≤ dimExp b) ∧
    (∀ a b : Γ, dimExp a < dimExp b → a < b) ∧ (∀ a b : Γ, dimExp (max a b) = max (dimExp a) (dimExp b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → (size2 a = size2 b ↔ dimExp a = dimExp b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → secondaryOrder a = secondaryOrder b → dimExp a ≤ dimExp b → a ≤ b) ∧
    (∀ r : ℝ, 0 < r → ∃ a : Γ, a ≠ 0 ∧ secondaryOrder a = 0 ∧ dimExp a = r) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ),
      ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = dimExp (w g)) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F),
      IsApproximateDerivation2 2 w δ → ApproximateDerivation (fun g => dimExp (w g)) δ) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F),
      (∃ i, maxCoordValuation w b = w (b i)) ∧ ∀ j, w (b j) ≤ maxCoordValuation w b) ∧
    (∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
      (S : DirectionalValuationSystem 2 K F D) d g, dimExp (S.w d g) = dimExp (S.projectedUnitValuation g)) := by
  exact ⟨budget_mul, budget_div, budget_pow, budget_nonneg,
    budget_eq_zero_iff2, fun _ _ h => budget_mono3 h, fun _ _ h => lt_of_budget_lt h,
    budget_max, fun _ _ ha hb => dim_eq_iff_budget_eq ha hb,
    fun _ _ ha hb ho hs => le_of_order_eq_of_budget_le ha hb ho hs, exists_order_zero_budget,
    fun F _ w => exists_budget_absolute_value F w, fun F _ w δ hA => approx_derivation_of_path F w δ hA,
    fun F _ w b => max_valuation_spec F w b, fun K F _ _ _ D S d g => direction_budget_eq_base K F D S d g⟩

theorem abs_sub_le_max {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) : N (a - b) ≤ max (N a) (N b) := by
  rw [sub_eq_add_neg, ← AbsoluteValue.map_neg N b]
  exact hN a (-b)

theorem approx_derivation_zero_one_neg {F : Type} [Field F] (N : AbsoluteValue F ℝ) (δ : F → F)
    (hδ : ApproximateDerivation N δ) : δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.2.1 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact N.eq_zero.1 (le_antisymm h (N.nonneg _))
  refine ⟨h0, ?_, ?_⟩
  · have h := hδ.2.1 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_one, mul_one, mul_one] at h
    exact h
  · intro g
    have h := hδ.1 g (-g)
    have e : δ (g + -g) - δ g - δ (-g) = -(δ (-g) + δ g) := by rw [add_neg_cancel, h0]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_neg, max_self] at h
    exact h

theorem approx_derivation_inv_error {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : ApproximateDerivation N δ) (U : F) (hU : U ≠ 0) : N (U * δ U⁻¹ + δ U / U) ≤ N 2 := by
  have h := hδ.2.1 U U⁻¹
  rw [mul_inv_cancel₀ hU, ← map_mul N, mul_inv_cancel₀ hU, AbsoluteValue.map_one,
    mul_one] at h
  have e : U * δ U⁻¹ + δ U / U = δ 1 - (δ 1 - U * δ U⁻¹ - U⁻¹ * δ U) := by
    rw [div_eq_inv_mul]; ring
  rw [e]
  exact (abs_sub_le_max N hN _ _).trans (max_le (approx_derivation_zero_one_neg N δ hδ).2.1 h)

theorem log_deriv_inv5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (U : F) (hU : U ≠ 0) : logDeriv2 D U⁻¹ = -logDeriv2 D U := by
  unfold logDeriv2
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem point_y_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    mixedQuadraticCorrection D δ b c = δ (normalizedLogDerivRatio D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (normalizedLogDerivRatio D b) / lam D b +
      c * normalizedLogDerivRatio D b * (δ (b 0 / b 1) / (b 0 / b 1) - normalizedLogDerivRatio D b * (δ (b 1 / b 3) / (b 1 / b 3))) := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hDerivRatio3 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam logDeriv2; field_simp
  have hDerivRatio4 : D (b 0 / b 1) = normalizedLogDerivRatio D b * lam D b * (b 0 / b 1) := by
    unfold normalizedLogDerivRatio logDeriv2; field_simp
  unfold mixedQuadraticCorrection normalizedHalfSymbol halfSymbol symbol
  rw [hDerivRatio3, hDerivRatio4]
  field_simp

theorem point_y_difference_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    mixedQuadraticCorrection D δ' b c - mixedQuadraticCorrection D δ b c =
      (δ' (normalizedLogDerivRatio D b) - δ (normalizedLogDerivRatio D b) - φ * D (normalizedLogDerivRatio D b)) +
      c * normalizedLogDerivRatio D b * ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) / (b 0 / b 1)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (quadraticCorrection2 D b c - normalizedLogDerivRatio D b) := by
  rw [point_y_expansion D δ' b c h2 hb hl, point_y_expansion D δ b c h2 hb hl]
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hDerivRatio3 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam logDeriv2; field_simp
  have hDerivRatio4 : D (b 0 / b 1) = normalizedLogDerivRatio D b * lam D b * (b 0 / b 1) := by
    unfold normalizedLogDerivRatio logDeriv2; field_simp
  unfold quadraticCorrection2
  rw [hDerivRatio3, hDerivRatio4]
  field_simp
  ring

theorem mixed_derivation_estimates {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : ApproximateDerivation N δ) :
    (δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g) ∧
    (∀ U g h, N (logCorrectedDelta D δ U (g * h) - g * logCorrectedDelta D δ U h - h * logCorrectedDelta D δ U g) ≤ N 2 * (N g * N h)) ∧
    (∀ U g h, N (logCorrectedDelta D δ U (g + h) - logCorrectedDelta D δ U g - logCorrectedDelta D δ U h) ≤ N 2 * max (N g) (N h)) ∧
    (∀ U, U ≠ 0 → logDeriv2 D U ≠ 0 → logCorrectedDelta D δ U U = 0) ∧
    (∀ U g, U ≠ 0 → logDeriv2 D U ≠ 0 → N (logCorrectedDelta D δ U⁻¹ g - logCorrectedDelta D δ U g) ≤ N 2 * N (D g / logDeriv2 D U)) ∧
    (∀ (δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F), (∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g) →
      (∀ i, b i ≠ 0) → lam D b ≠ 0 → N c ≤ 1 →
      N (mixedQuadraticCorrection D δ' b c - mixedQuadraticCorrection D δ b c) ≤ N 2 * max (N (normalizedLogDerivRatio D b)) (N (quadraticCorrection2 D b c))) ∧
    (∀ b : Fin 4 → F, (∀ i, b i ≠ 0) → lam D b ≠ 0 →
      N (logCorrectedDelta D δ (b 1 / b 3) (logDeriv2 D (b 2 / b 3) / lam D b) + mixedQuadraticCorrection D δ (swapPairs3 b) 0) ≤
        N 2 * max (N (logDeriv2 D (b 2 / b 3) / lam D b))
          (N (D (logDeriv2 D (b 2 / b 3) / lam D b) / lam D b))) := by
  obtain ⟨h0, h1, hneg⟩ := approx_derivation_zero_one_neg N δ hδ
  refine ⟨⟨h0, h1, hneg⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U g h
    have e : logCorrectedDelta D δ U (g * h) - g * logCorrectedDelta D δ U h - h * logCorrectedDelta D δ U g =
        δ (g * h) - g * δ h - h * δ g := by
      unfold logCorrectedDelta; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]; exact hδ.2.1 g h
  · intro U g h
    have e : logCorrectedDelta D δ U (g + h) - logCorrectedDelta D δ U g - logCorrectedDelta D δ U h = δ (g + h) - δ g - δ h := by
      unfold logCorrectedDelta; rw [map_add]; ring
    rw [e]; exact hδ.1 g h
  · intro U hU hom
    have hD : D U ≠ 0 := by intro h; apply hom; unfold logDeriv2; rw [h, zero_div]
    unfold logCorrectedDelta logDeriv2
    field_simp
    ring
  · intro U g hU hom
    have e : logCorrectedDelta D δ U⁻¹ g - logCorrectedDelta D δ U g = (U * δ U⁻¹ + δ U / U) * (D g / logDeriv2 D U) := by
      unfold logCorrectedDelta; rw [log_deriv_inv5 D U hU, div_inv_eq_mul]; ring
    rw [e, map_mul]
    exact mul_le_mul_of_nonneg_right (approx_derivation_inv_error N hN δ hδ U hU) (N.nonneg _)
  · intro δ' φ b c hφ hb hl hc
    have hr : ∀ g, g ≠ 0 → N ((δ' g - δ g - φ * D g) / g) ≤ N 2 := by
      intro g hg
      rw [map_div₀, div_le_iff₀ (N.pos hg)]
      exact hφ g
    have hNormTwoNonneg : 0 ≤ N 2 := N.nonneg 2
    by_cases h2 : (2 : F) = 0
    · have hN2 : N 2 = 0 := by rw [h2, map_zero]
      have hApproxDeriv : ∀ g, δ' g = δ g + φ * D g := by
        intro g
        have h := hφ g
        rw [hN2, zero_mul] at h
        have h' := N.eq_zero.1 (le_antisymm h (N.nonneg _))
        linear_combination h'
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have hb1 := hb 1
      have hBThreeNeZero2 := hb 3
      have hDerivRatio3 : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
        unfold lam logDeriv2; field_simp
      have e : mixedQuadraticCorrection D δ' b c - mixedQuadraticCorrection D δ b c = 0 := by
        unfold mixedQuadraticCorrection
        simp only [hApproxDeriv, h2, mul_zero, zero_mul, add_zero]
        rw [hDerivRatio3]
        field_simp
        ring
      rw [e, map_zero, hN2, zero_mul]
    · rw [point_y_difference_expansion D δ δ' φ b c h2 hb hl]
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
      have hA := hφ (normalizedLogDerivRatio D b)
      have hB := hr _ ha
      have hC := hr _ hx
      have hDataZ := abs_sub_le_max N hN (quadraticCorrection2 D b c) (normalizedLogDerivRatio D b)
      refine (abs_sub_le_max N hN _ _).trans (max_le ((hN _ _).trans (max_le ?_ ?_)) ?_)
      · exact hA.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hNormTwoNonneg)
      · rw [map_mul, map_mul]
        calc N c * N (normalizedLogDerivRatio D b) * N ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) /
              (b 0 / b 1)) ≤ 1 * N (normalizedLogDerivRatio D b) * N 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc (N.nonneg _)) hB (N.nonneg _)
                (mul_nonneg zero_le_one (N.nonneg _))
          _ = N 2 * N (normalizedLogDerivRatio D b) := by ring
          _ ≤ N 2 * max (N (normalizedLogDerivRatio D b)) (N (quadraticCorrection2 D b c)) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) hNormTwoNonneg
      · rw [map_mul]
        calc _ ≤ N 2 * max (N (quadraticCorrection2 D b c)) (N (normalizedLogDerivRatio D b)) := mul_le_mul hC hDataZ (N.nonneg _) hNormTwoNonneg
          _ = _ := by rw [max_comm]
  · intro b hb hl
    have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
    have hx' : swapPairs3 b 1 / swapPairs3 b 3 = (b 1 / b 3)⁻¹ := by simp [swapPairs3]
    have ha' : swapPairs3 b 0 / swapPairs3 b 1 = b 2 / b 3 := by simp [swapPairs3]
    have hLamSwap : lam D (swapPairs3 b) = -lam D b := by
      unfold lam; rw [hx', log_deriv_inv5 D _ hx]
    have hTermEq15 : normalizedLogDerivRatio D (swapPairs3 b) = -(logDeriv2 D (b 2 / b 3) / lam D b) := by
      unfold normalizedLogDerivRatio; rw [ha', hLamSwap, div_neg]
    have e : logCorrectedDelta D δ (b 1 / b 3) (logDeriv2 D (b 2 / b 3) / lam D b) + mixedQuadraticCorrection D δ (swapPairs3 b) 0 =
        (δ (-(logDeriv2 D (b 2 / b 3) / lam D b)) + δ (logDeriv2 D (b 2 / b 3) / lam D b)) -
        ((b 1 / b 3) * δ (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) *
          (D (logDeriv2 D (b 2 / b 3) / lam D b) / lam D b) := by
      unfold logCorrectedDelta mixedQuadraticCorrection
      rw [hTermEq15, hx', hLamSwap, map_neg, div_inv_eq_mul, show logDeriv2 D (b 1 / b 3) = lam D b from rfl]
      ring
    rw [e]
    refine (abs_sub_le_max N hN _ _).trans (max_le ?_ ?_)
    · exact (hneg _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
    · rw [map_mul]
      exact mul_le_mul (approx_derivation_inv_error N hN δ hδ _ hx) (le_max_right _ _) (N.nonneg _)
        (N.nonneg _)

theorem derivation_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hh : h ≠ 0) : D (g / h) = (D g * h - g * D h) / h ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem log_derivative_ratio_formulas {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) ∧
    normalizedLogDerivRatio D b = (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ∧
    D (normalizedLogDerivRatio D b) = (((D (D (b 0)) * b 1 - b 0 * D (D (b 1))) * b 3 +
        (D (b 0) * b 1 - b 0 * D (b 1)) * D (b 3)) * (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) -
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 * (D (b 0) * (D (b 1) * b 3 - b 1 * D (b 3)) +
        b 0 * (D (D (b 1)) * b 3 - b 1 * D (D (b 3))))) /
      (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ^ 2 := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hl : lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) := by
    unfold lam logDeriv2
    rw [derivation_div D _ _ h3]
    field_simp
  have ht : normalizedLogDerivRatio D b =
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) := by
    unfold normalizedLogDerivRatio
    rw [hl]
    unfold logDeriv2
    rw [derivation_div D _ _ h1]
    by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
    · rw [hQ]; simp
    · field_simp
  refine ⟨hl, ht, ?_⟩
  rw [ht]
  by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
  · rw [hQ]; simp
  · have hM : b 0 * (D (b 1) * b 3 - b 1 * D (b 3)) ≠ 0 := mul_ne_zero h0 hQ
    rw [derivation_div D _ _ hM]
    simp only [Derivation.leibniz, map_sub, smul_eq_mul]
    ring

theorem quadrilateral_permutation_formulas {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) :
    (∑ i, b i = 0 → normalizedLogDerivRatio D (swapPairs3 b) = (b 0 * normalizedLogDerivRatio D b + (b 0 + b 1)) / b 2 ∧
      quadraticCorrection2 D (swapPairs3 b) 1 = -(b 0 / b 2) * quadraticCorrection2 D b 1) ∧
    (1 + normalizedLogDerivRatio D b ≠ 0 → normalizedLogDerivRatio D (b ∘ Equiv.swap (0 : Fin 4) 1) = -(normalizedLogDerivRatio D b / (1 + normalizedLogDerivRatio D b)) ∧
      quadraticCorrection2 D (b ∘ Equiv.swap (0 : Fin 4) 1) c =
        -(quadraticCorrection2 D b 1 / (1 + normalizedLogDerivRatio D b) ^ 3) + (c - 1) * (normalizedLogDerivRatio D b / (1 + normalizedLogDerivRatio D b)) ^ 2) ∧
    (1 - logDeriv2 D (b 2 / b 3) / lam D b ≠ 0 →
      normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) = normalizedLogDerivRatio D b / (1 - logDeriv2 D (b 2 / b 3) / lam D b) ∧
      quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c =
        (quadraticCorrection2 D b c - normalizedLogDerivRatio D b * (logDeriv2 D (b 2 / b 3) / lam D b) +
          normalizedLogDerivRatio D b * (D (logDeriv2 D (b 2 / b 3) / lam D b) / lam D b) / (1 - logDeriv2 D (b 2 / b 3) / lam D b)) /
          (1 - logDeriv2 D (b 2 / b 3) / lam D b) ^ 2) ∧
    (b 0 + b 1 ≠ 0 →
      b 1 * scaledPairSumHalfSymbol D δ b / lam D b = -(logCorrectedDelta D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) / 2) := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  obtain ⟨hRatio0, t0, d0⟩ := log_derivative_ratio_formulas D b hb
  have ha : ∀ i, swapPairs3 b i ≠ 0 := by
    intro i; fin_cases i <;> simp [swapPairs3, hb]
  obtain ⟨l1, t1, d1⟩ := log_derivative_ratio_formulas D (swapPairs3 b) ha
  have hExchangeZero : swapPairs3 b 0 = b 2 := rfl
  have hReindex1 : swapPairs3 b 1 = b 3 := rfl
  have hExchangeThree : swapPairs3 b 3 = b 1 := rfl
  rw [hExchangeZero, hReindex1, hExchangeThree] at t1 d1
  rw [hReindex1, hExchangeThree] at l1
  obtain ⟨q, hQDef⟩ : ∃ q, q = D (b 1) * b 3 - b 1 * D (b 3) := ⟨_, rfl⟩
  have hqa : D (b 3) * b 1 - b 3 * D (b 1) = -q := by rw [hQDef]; ring
  rw [← hQDef] at hRatio0 t0 d0
  rw [hqa] at l1 t1 d1
  have hq : q ≠ 0 := by
    intro h; apply hl; rw [hRatio0, h, zero_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    rw [Fin.sum_univ_four] at hs
    have hd : D (b 0) + D (b 1) + D (b 2) + D (b 3) = 0 := by
      have := congrArg D hs
      simpa [map_add] using this
    have he : D (D (b 0)) + D (D (b 1)) + D (D (b 2)) + D (D (b 3)) = 0 := by
      have := congrArg D hd
      simpa [map_add] using this
    have hx2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hs
    have hD2Eq : D (b 2) = -(D (b 0) + D (b 1) + D (b 3)) := by linear_combination hd
    have hDD2Eq : D (D (b 2)) = -(D (D (b 0)) + D (D (b 1)) + D (D (b 3))) := by
      linear_combination he
    unfold quadraticCorrection2
    rw [d1, d0, t1, t0, l1, hRatio0]
    constructor
    · field_simp
      rw [hQDef, hD2Eq, hx2]
      ring
    · field_simp
      rw [hQDef, hDD2Eq, hD2Eq, hx2]
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 := fun i => hb _
    obtain ⟨hRatio2, t2, d2⟩ := log_derivative_ratio_formulas D (b ∘ Equiv.swap (0 : Fin 4) 1) hs'
    have hSwap23FixZero : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
    have hSwapOne4 : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
    have hSwapThree6 : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    rw [hSwap23FixZero, hSwapOne4, hSwapThree6] at t2 d2
    rw [hSwapOne4, hSwapThree6] at hRatio2
    obtain ⟨r, hrd⟩ : ∃ r, r = D (b 0) * b 3 - b 0 * D (b 3) := ⟨_, rfl⟩
    rw [← hrd] at t2 d2 hRatio2
    have hOnePlusTerm : 1 + normalizedLogDerivRatio D b = b 1 * r / (b 0 * q) := by
      rw [t0]
      field_simp
      rw [hrd, hQDef]
      ring
    have hr : r ≠ 0 := by
      intro h; apply h1t; rw [hOnePlusTerm, h, mul_zero, zero_div]
    unfold quadraticCorrection2
    rw [hOnePlusTerm, d2, d0, t2, t0, hRatio2, hRatio0]
    constructor
    · field_simp
      subst hQDef hrd
      ring
    · field_simp
      subst hQDef hrd
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
    obtain ⟨hRatio3, hTerm3, d3⟩ := log_derivative_ratio_formulas D (b ∘ Equiv.swap (2 : Fin 4) 3) hs'
    have hSwap23FixZero : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have hSwapOne4 : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have hSwapThree6 : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
    rw [hSwap23FixZero, hSwapOne4, hSwapThree6] at hTerm3 d3
    rw [hSwapOne4, hSwapThree6] at hRatio3
    obtain ⟨s, hSDef⟩ : ∃ s, s = D (b 1) * b 2 - b 1 * D (b 2) := ⟨_, rfl⟩
    rw [← hSDef] at hTerm3 d3 hRatio3
    have hRatioEq21 : logDeriv2 D (b 2 / b 3) / lam D b = -normalizedLogDerivRatio D (swapPairs3 b) := by
      rw [t1, hRatio0]
      unfold logDeriv2
      rw [derivation_div D _ _ h3]
      field_simp
    have h1B : 1 - logDeriv2 D (b 2 / b 3) / lam D b = b 3 * s / (b 2 * q) := by
      rw [hRatioEq21, t1]
      field_simp
      rw [hSDef, hQDef]
      ring
    have hs0 : s ≠ 0 := by
      intro h; apply h1t; rw [h1B, h, mul_zero, zero_div]
    unfold quadraticCorrection2
    rw [h1B, hRatioEq21, map_neg, d3, d1, d0, hTerm3, t1, t0, hRatio3, hRatio0]
    constructor
    · field_simp
    · field_simp
      subst hQDef hSDef
      ring
  · intro hNormEq45
    have hU : D (b 1 / b 3) ≠ 0 := by
      intro h; apply hl; unfold lam logDeriv2; rw [h, zero_div]
    unfold scaledPairSumHalfSymbol halfSymbol symbol logCorrectedDelta lam logDeriv2
    field_simp
    ring

theorem abs_add_sub_le {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B ∧ N (x - y) ≤ B :=
  ⟨(hN x y).trans (max_le hx hy), by
    rw [sub_eq_add_neg]; exact (hN x (-y)).trans (max_le hx (by rwa [AbsoluteValue.map_neg]))⟩

theorem mixed_error_decomposition {F : Type} [Field F] (m : F → F) (U s v0 v2 normalizedLogDerivRatio limitFactor Y Y' : F)
    (hVZeroDef : v0 = s - U) (hNormSqOne : v2 = -(1 + s)) (hU : m U = 0) (hY : Y = m normalizedLogDerivRatio) (h0 : m 0 = 0)
    (hG : v2 * limitFactor = v0 * normalizedLogDerivRatio + s) :
    U * Y - Y' - (1 + normalizedLogDerivRatio + limitFactor) * m s - s * (Y + Y') =
      (1 + s) * (m limitFactor - Y') +
        limitFactor * (m 1 + (m (v2 + (1 + s)) - m v2 - m (1 + s)) + (m (1 + s) - m 1 - m s)) -
        (m (v2 * limitFactor) - v2 * m limitFactor - limitFactor * m v2) - normalizedLogDerivRatio * (m (v0 + U) - m v0 - m U) +
        (m (v0 * normalizedLogDerivRatio) - v0 * m normalizedLogDerivRatio - normalizedLogDerivRatio * m v0) + (m (v0 * normalizedLogDerivRatio + s) - m (v0 * normalizedLogDerivRatio) - m s) := by
  have e1 : m (v2 * limitFactor) = m (v0 * normalizedLogDerivRatio + s) := by rw [hG]
  have e2 : m (v0 + U) = m s := by rw [hVZeroDef, sub_add_cancel]
  have hValFactor : m (v2 + (1 + s)) = 0 := by rw [hNormSqOne, neg_add_cancel, h0]
  rw [e1, e2, hValFactor, hU, hY]
  subst hVZeroDef hNormSqOne
  ring

theorem point_y_pair_exchange_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : ApproximateDerivation N δ)
    (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0) (hn : ∀ i, N (u i) = N (u 3))
    (hl : lam D u ≠ 0) :
    N (u 1 / u 3 * mixedQuadraticCorrection D δ u 0 - mixedQuadraticCorrection D δ (swapPairs3 u) 0 -
        (1 + normalizedLogDerivRatio D u + normalizedLogDerivRatio D (swapPairs3 u)) * logCorrectedDelta D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (u 0 + u 1) / u 3 * (mixedQuadraticCorrection D δ u 0 + mixedQuadraticCorrection D δ (swapPairs3 u) 0)) ≤
      N 2 * max (max (N (normalizedLogDerivRatio D u)) (N (normalizedLogDerivRatio D (swapPairs3 u))))
        (max (N ((u 0 + u 1) / u 3)) (N (D (normalizedLogDerivRatio D (swapPairs3 u)) / lam D u))) := by
  obtain ⟨⟨hApproxDelta, hδ1, -⟩, hmul, hMulBound36, hDerivEst2, hinv, -, -⟩ := mixed_derivation_estimates D N hN δ hδ
  obtain ⟨hC, -, -, -⟩ := quadrilateral_permutation_formulas D δ u 0 hu hl
  have hNormU3Pos : 0 < N (u 3) := N.pos (hu 3)
  have hq : ∀ i, N (u i / u 3) = 1 := fun i => by
    rw [map_div₀, hn i, div_self hNormU3Pos.ne']
  have hs1 : N ((u 0 + u 1) / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one hNormU3Pos]
    exact (hN _ _).trans (max_le (hn 0).le (hn 1).le)
  have h1s : N (1 + (u 0 + u 1) / u 3) ≤ 1 :=
    (hN _ _).trans (max_le (by rw [map_one]) hs1)
  have hRatioNeZero8 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hY' : mixedQuadraticCorrection D δ (swapPairs3 u) 0 = logCorrectedDelta D δ (u 1 / u 3)⁻¹ (normalizedLogDerivRatio D (swapPairs3 u)) := by
    have a1 : swapPairs3 u 1 = u 3 := rfl
    have a3 : swapPairs3 u 3 = u 1 := rfl
    simp only [mixedQuadraticCorrection, logCorrectedDelta, lam, a1, a3, inv_div, zero_mul, add_zero]
  have key := mixed_error_decomposition (logCorrectedDelta D δ (u 1 / u 3)) (u 1 / u 3) ((u 0 + u 1) / u 3) (u 0 / u 3)
    (u 2 / u 3) (normalizedLogDerivRatio D u) (normalizedLogDerivRatio D (swapPairs3 u)) (mixedQuadraticCorrection D δ u 0) (mixedQuadraticCorrection D δ (swapPairs3 u) 0)
    (by rw [add_div]; ring)
    (by field_simp [hu 3]; linear_combination hsum)
    (hDerivEst2 _ hRatioNeZero8 hl)
    (by simp only [mixedQuadraticCorrection, logCorrectedDelta, lam, zero_mul, add_zero])
    (by simp only [logCorrectedDelta, hApproxDelta, map_zero, zero_div, mul_zero, sub_zero])
    (by rw [(hC hs).1]; field_simp [hu 2, hu 3])
  rw [key]
  set M := max (max (N (normalizedLogDerivRatio D u)) (N (normalizedLogDerivRatio D (swapPairs3 u))))
    (max (N ((u 0 + u 1) / u 3)) (N (D (normalizedLogDerivRatio D (swapPairs3 u)) / lam D u))) with hM
  have t0 : 0 ≤ N 2 := N.nonneg 2
  have hA : N (normalizedLogDerivRatio D u) ≤ M := le_max_left _ _ |>.trans (le_max_left _ _)
  have hA' : N (normalizedLogDerivRatio D (swapPairs3 u)) ≤ M := le_max_right _ _ |>.trans (le_max_left _ _)
  have hS : N ((u 0 + u 1) / u 3) ≤ M := le_max_left _ _ |>.trans (le_max_right _ _)
  have hDerivTermBound : N (D (normalizedLogDerivRatio D (swapPairs3 u)) / lam D u) ≤ M := le_max_right _ _ |>.trans (le_max_right _ _)
  have hMNonneg : 0 ≤ M := (N.nonneg _).trans hA
  have T1 : N ((1 + (u 0 + u 1) / u 3) *
      (logCorrectedDelta D δ (u 1 / u 3) (normalizedLogDerivRatio D (swapPairs3 u)) - mixedQuadraticCorrection D δ (swapPairs3 u) 0)) ≤ N 2 * M := by
    rw [map_mul, hY', AbsoluteValue.map_sub]
    have := hinv (u 1 / u 3) (normalizedLogDerivRatio D (swapPairs3 u)) hRatioNeZero8 hl
    calc _ ≤ 1 * (N 2 * M) := by
          apply mul_le_mul h1s (this.trans (mul_le_mul_of_nonneg_left hDerivTermBound t0))
            (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have hm1 : N (logCorrectedDelta D δ (u 1 / u 3) 1) ≤ N 2 := by
    simp only [logCorrectedDelta, Derivation.map_one_eq_zero, mul_zero, zero_div, sub_zero]
    exact hδ1
  have hTermMixBound : N (normalizedLogDerivRatio D (swapPairs3 u) * (logCorrectedDelta D δ (u 1 / u 3) 1 +
      (logCorrectedDelta D δ (u 1 / u 3) (u 2 / u 3 + (1 + (u 0 + u 1) / u 3)) -
        logCorrectedDelta D δ (u 1 / u 3) (u 2 / u 3) -
        logCorrectedDelta D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3)) +
      (logCorrectedDelta D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3) - logCorrectedDelta D δ (u 1 / u 3) 1 -
        logCorrectedDelta D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA' ?_ (N.nonneg _) hMNonneg
    have hHeightAdd1 := (hMulBound36 (u 1 / u 3) (u 2 / u 3) (1 + (u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (hq 2).le h1s))
    have hHeightAdd2 := (hMulBound36 (u 1 / u 3) 1 ((u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (map_one N).le hs1))
    exact (abs_add_sub_le N hN (abs_add_sub_le N hN hm1 hHeightAdd1).1 hHeightAdd2).1
  have hMixDiffBound : N (logCorrectedDelta D δ (u 1 / u 3) (u 2 / u 3 * normalizedLogDerivRatio D (swapPairs3 u)) -
      u 2 / u 3 * logCorrectedDelta D δ (u 1 / u 3) (normalizedLogDerivRatio D (swapPairs3 u)) -
      normalizedLogDerivRatio D (swapPairs3 u) * logCorrectedDelta D δ (u 1 / u 3) (u 2 / u 3)) ≤ N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 2, one_mul]; exact hA'
  have hTermMixDiff : N (normalizedLogDerivRatio D u * (logCorrectedDelta D δ (u 1 / u 3) (u 0 / u 3 + u 1 / u 3) -
      logCorrectedDelta D δ (u 1 / u 3) (u 0 / u 3) - logCorrectedDelta D δ (u 1 / u 3) (u 1 / u 3))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA ?_ (N.nonneg _) hMNonneg
    exact (hMulBound36 _ _ _).trans (mul_le_of_le_one_right t0 (max_le (hq 0).le (hq 1).le))
  have T5 : N (logCorrectedDelta D δ (u 1 / u 3) (u 0 / u 3 * normalizedLogDerivRatio D u) -
      u 0 / u 3 * logCorrectedDelta D δ (u 1 / u 3) (normalizedLogDerivRatio D u) - normalizedLogDerivRatio D u * logCorrectedDelta D δ (u 1 / u 3) (u 0 / u 3)) ≤
      N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 0, one_mul]; exact hA
  have hMixSumDiff : N (logCorrectedDelta D δ (u 1 / u 3) (u 0 / u 3 * normalizedLogDerivRatio D u + (u 0 + u 1) / u 3) -
      logCorrectedDelta D δ (u 1 / u 3) (u 0 / u 3 * normalizedLogDerivRatio D u) - logCorrectedDelta D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      N 2 * M := by
    refine (hMulBound36 _ _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ hS) t0)
    rw [map_mul, hq 0, one_mul]; exact hA
  exact (abs_add_sub_le N hN (abs_add_sub_le N hN (abs_add_sub_le N hN (abs_add_sub_le N hN
    (abs_add_sub_le N hN T1 hTermMixBound).1 hMixDiffBound).2 hTermMixDiff).2 T5).1 hMixSumDiff).1

theorem abs_add_le_of_le2 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B :=
  (hN x y).trans (sup_le hx hy)

theorem abs_sub_le_of_le3 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x - y) ≤ B := by
  rw [sub_eq_add_neg]
  exact abs_add_le_of_le2 hN hx (by rwa [AbsoluteValue.map_neg])

theorem abs_one_add_of_lt_one {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {t : F} (ht : N t < 1) : N (1 + t) = 1 := by
  apply le_antisymm
  · exact (hN 1 t).trans (sup_le (by simp) ht.le)
  · by_contra h0
    have h := not_le.mp h0
    have h1 := hN (1 + t) (-t)
    simp only [add_neg_cancel_right, AbsoluteValue.map_neg, AbsoluteValue.map_one] at h1
    exact absurd h1 (not_le.mpr (max_lt h ht))

theorem twice_symbol_div_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) (hDhNeZero2 : D h ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (halfSymbol D δ g h / logDeriv2 D h) = δ g / g - δ h / h * (logDeriv2 D g / logDeriv2 D h) := by
  unfold halfSymbol symbol logDeriv2
  field_simp

theorem approx_derivation_one_le2 {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : ApproximateDerivation N δ) : N (δ 1) ≤ N 2 := by
  have h := hδ.2.1 1 1
  simp only [one_mul, AbsoluteValue.map_one, mul_one] at h
  rwa [sub_self, zero_sub, AbsoluteValue.map_neg] at h

theorem approx_derivation_neg_error {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : ApproximateDerivation N δ) (g : F) : N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.1 0 0
    simp only [add_zero, AbsoluteValue.map_zero, max_self, mul_zero] at h
    have h' : δ 0 - δ 0 - δ 0 = 0 := (AbsoluteValue.nonpos_iff N).mp h
    linear_combination -h'
  have h := hδ.1 g (-g)
  rw [add_neg_cancel, h0, AbsoluteValue.map_neg, max_self] at h
  calc N (δ (-g) + δ g) = N (0 - δ g - δ (-g)) := by
        rw [← AbsoluteValue.map_neg]; congr 1; ring
    _ ≤ N 2 * N g := h

theorem approx_log_deriv_mul_error {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : ApproximateDerivation N δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    N (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ N 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, div_le_iff₀ (mul_pos (N.pos hg) (N.pos hh))]
  exact hδ.2.1 g h

theorem approx_log_deriv_inv_error {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : ApproximateDerivation N δ) {g : F} (hg : g ≠ 0) :
    N (δ g⁻¹ / g⁻¹ + δ g / g) ≤ N 2 := by
  have h := hδ.2.1 g g⁻¹
  rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((N.pos hg).ne'), mul_one] at h
  have e : δ g⁻¹ / g⁻¹ + δ g / g = δ 1 - (δ 1 - g * δ g⁻¹ - g⁻¹ * δ g) := by
    field_simp
    ring
  rw [e]
  exact abs_sub_le_of_le3 hN (approx_derivation_one_le2 hδ) h

theorem approx_derivation_neg_frac_error {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : ApproximateDerivation N δ) {t : F} (ht : N t < 1) :
    N (δ (-t / (1 + t)) + δ t / (1 + t) ^ 2) ≤ N 2 * N t := by
  have hs := abs_one_add_of_lt_one hN ht
  have hs0 : (1 + t) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have hi : N (1 + t)⁻¹ = 1 := by rw [map_inv₀, hs, inv_one]
  have hNormNonneg12 : 0 ≤ N t := N.nonneg t
  have hBudgetLeOne : N t ≤ 1 := ht.le
  have hDeltaInv := hδ.2.1 (-t) (1 + t)⁻¹
  rw [AbsoluteValue.map_neg, hi, mul_one] at hDeltaInv
  have E2 := approx_derivation_neg_error hδ t
  have hAux := approx_log_deriv_inv_error hN hδ hs0
  have hDeltaOne := hδ.1 1 t
  rw [AbsoluteValue.map_one, max_eq_left hBudgetLeOne, mul_one] at hDeltaOne
  have hDeltaProp := approx_derivation_one_le2 hδ
  have key : δ (-t / (1 + t)) + δ t / (1 + t) ^ 2 =
      (δ (-t * (1 + t)⁻¹) - -t * δ (1 + t)⁻¹ - (1 + t)⁻¹ * δ (-t)) +
      (1 + t)⁻¹ * (δ (-t) + δ t) -
      t * (1 + t)⁻¹ * (δ (1 + t)⁻¹ / (1 + t)⁻¹ + δ (1 + t) / (1 + t)) +
      t * (1 + t)⁻¹ ^ 2 * ((δ (1 + t) - δ 1 - δ t) + δ 1) := by
    rw [div_eq_mul_inv (-t)]
    generalize δ (-t * (1 + t)⁻¹) = A
    generalize δ (1 + t)⁻¹ = C
    generalize δ (-t) = B
    generalize δ (1 + t) = S
    generalize δ t = T
    generalize δ 1 = O
    field_simp
    ring
  rw [key]
  refine abs_add_le_of_le2 hN (abs_sub_le_of_le3 hN (abs_add_le_of_le2 hN hDeltaInv ?_) ?_) ?_
  · rw [map_mul, hi, one_mul]
    exact E2
  · rw [map_mul, map_mul, hi, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left hAux hNormNonneg12
  · rw [map_mul, map_mul, map_pow, hi, one_pow, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left (abs_add_le_of_le2 hN hDeltaOne hDeltaProp) hNormNonneg12

theorem point_y_swap_first_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : ApproximateDerivation N δ)
    (b : Fin 4 → F) (c c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (ht : N (normalizedLogDerivRatio D b) < 1)
    (hc : N c' ≤ 1) (h2 : 0 < N 2) :
    N (mixedQuadraticCorrection D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' +
        (mixedQuadraticCorrection D δ b c - 2 * normalizedHalfSymbol D δ b * (D (normalizedLogDerivRatio D b) / (lam D b * (1 + normalizedLogDerivRatio D b)) + (c + c') * normalizedLogDerivRatio D b)) /
          (1 + normalizedLogDerivRatio D b) ^ 2) ≤
      N 2 * max (N (normalizedLogDerivRatio D b)) (N (quadraticCorrection2 D (b ∘ Equiv.swap (0 : Fin 4) 1) c')) := by
  have h2' : (2 : F) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at h2
    exact lt_irrefl _ h2
  have hBNonneg29 := hb 0
  have hb1 := hb 1
  have hBThreeNeZero2 := hb 3
  have hs := abs_one_add_of_lt_one hN ht
  have hs0 : 1 + normalizedLogDerivRatio D b ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have hSwap01At0 : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
  have hσ1 : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
  have hSwap01At3 : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
    simp [Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have ha0 : b 0 / b 1 ≠ 0 := div_ne_zero hBNonneg29 hb1
  have hRatioNeZero8 : b 1 / b 3 ≠ 0 := div_ne_zero hb1 hBThreeNeZero2
  have hA : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 / (b ∘ Equiv.swap (0 : Fin 4) 1) 1 =
      (b 0 / b 1)⁻¹ := by rw [hSwap01At0, hσ1, inv_div]
  have hU : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 / (b ∘ Equiv.swap (0 : Fin 4) 1) 3 =
      b 0 / b 1 * (b 1 / b 3) := by
    rw [hσ1, hSwap01At3]
    field_simp
  have hDerivNeZero11 : D (b 1 / b 3) ≠ 0 := by
    intro h
    apply hl
    show D (b 1 / b 3) / (b 1 / b 3) = 0
    rw [h, zero_div]
  have hLamSwap4 : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = lam D b * (1 + normalizedLogDerivRatio D b) := by
    show logDeriv2 D (_ / _) = logDeriv2 D (b 1 / b 3) * (1 + logDeriv2 D (b 0 / b 1) / logDeriv2 D (b 1 / b 3))
    rw [hU]
    unfold logDeriv2
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
  have hl' : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
    rw [hLamSwap4]
    exact mul_ne_zero hl hs0
  have hDerivProdNeZero : D (b 0 / b 1 * (b 1 / b 3)) ≠ 0 := by
    intro h
    apply hl'
    show D (_ / _) / (_ / _) = 0
    rw [hU, h, zero_div]
  have hBlockInv : logDeriv2 D (b 0 / b 1)⁻¹ = -logDeriv2 D (b 0 / b 1) := by
    unfold logDeriv2
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have htA : normalizedLogDerivRatio D (b ∘ Equiv.swap (0 : Fin 4) 1) = -normalizedLogDerivRatio D b / (1 + normalizedLogDerivRatio D b) := by
    show logDeriv2 D (_ / _) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = _
    rw [hA, hBlockInv, hLamSwap4]
    show -logDeriv2 D (b 0 / b 1) / (lam D b * (1 + normalizedLogDerivRatio D b)) =
      -(logDeriv2 D (b 0 / b 1) / lam D b) / (1 + normalizedLogDerivRatio D b)
    rw [neg_div, neg_div, div_div]
  have hDerivTermSwap : D (normalizedLogDerivRatio D (b ∘ Equiv.swap (0 : Fin 4) 1)) = -D (normalizedLogDerivRatio D b) / (1 + normalizedLogDerivRatio D b) ^ 2 := by
    rw [htA, Derivation.leibniz_div]
    simp only [smul_eq_mul, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hDoubleFormEq : 2 * normalizedHalfSymbol D δ b = δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1 / b 3) / (b 1 / b 3) * normalizedLogDerivRatio D b :=
    twice_symbol_div_log_deriv D δ _ _ ha0 hRatioNeZero8 hDerivNeZero11 h2'
  have hDoubleFormSwap : 2 * normalizedHalfSymbol D δ (b ∘ Equiv.swap (0 : Fin 4) 1) = δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ -
      δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
        normalizedLogDerivRatio D (b ∘ Equiv.swap (0 : Fin 4) 1) := by
    show 2 * (halfSymbol D δ (_ / _) (_ / _) / logDeriv2 D (_ / _)) = _ - _ * (logDeriv2 D (_ / _) / logDeriv2 D (_ / _))
    rw [hA, hU]
    exact twice_symbol_div_log_deriv D δ _ _ (inv_ne_zero ha0) (mul_ne_zero ha0 hRatioNeZero8) hDerivProdNeZero h2'
  have hyc : mixedQuadraticCorrection D δ b c = δ (normalizedLogDerivRatio D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (normalizedLogDerivRatio D b) / lam D b +
      c * normalizedLogDerivRatio D b * (2 * normalizedHalfSymbol D δ b) := by
    unfold mixedQuadraticCorrection
    ring
  have hPointYSwap : mixedQuadraticCorrection D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' =
      δ (normalizedLogDerivRatio D (b ∘ Equiv.swap (0 : Fin 4) 1)) -
        δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
          (D (normalizedLogDerivRatio D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1)) +
      c' * normalizedLogDerivRatio D (b ∘ Equiv.swap (0 : Fin 4) 1) * (2 * normalizedHalfSymbol D δ (b ∘ Equiv.swap (0 : Fin 4) 1)) := by
    unfold mixedQuadraticCorrection
    rw [hU]
    ring
  have hActionEq5 : quadraticCorrection2 D (b ∘ Equiv.swap (0 : Fin 4) 1) c' = normalizedLogDerivRatio D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      D (normalizedLogDerivRatio D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      c' * normalizedLogDerivRatio D (b ∘ Equiv.swap (0 : Fin 4) 1) ^ 2 := rfl
  have hX : D (normalizedLogDerivRatio D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) =
      -D (normalizedLogDerivRatio D b) / (1 + normalizedLogDerivRatio D b) ^ 2 / (lam D b * (1 + normalizedLogDerivRatio D b)) := by rw [hDerivTermSwap, hLamSwap4]
  have e1 := approx_derivation_neg_frac_error hN hδ ht
  have e2 := approx_log_deriv_mul_error hδ ha0 hRatioNeZero8
  have hValFactor := approx_log_deriv_inv_error hN hδ ha0
  rw [hPointYSwap, hyc, hDoubleFormSwap, hDoubleFormEq, hActionEq5]
  generalize D (normalizedLogDerivRatio D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = X
    at hX ⊢
  rw [htA]
  generalize δ (-normalizedLogDerivRatio D b / (1 + normalizedLogDerivRatio D b)) = dtPrime at e1 ⊢
  generalize δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) = P at e2 ⊢
  generalize δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ = Q at hValFactor ⊢
  generalize δ (b 0 / b 1) / (b 0 / b 1) = α at e2 hValFactor ⊢
  generalize δ (b 1 / b 3) / (b 1 / b 3) = β at e2 ⊢
  generalize δ (normalizedLogDerivRatio D b) = dt at e1 ⊢
  generalize D (normalizedLogDerivRatio D b) = d at hX ⊢
  generalize lam D b = l at hl hX ⊢
  generalize normalizedLogDerivRatio D b = t at ht hs hs0 hX e1 ⊢
  subst hX
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have hNormNonneg12 : 0 ≤ N t := N.nonneg t
  have hc0 : 0 ≤ N c' := N.nonneg c'
  have hT : N (-t / (1 + t)) = N t := by rw [map_div₀, AbsoluteValue.map_neg, hs, div_one]
  have key : -t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2 -
      (-t / (1 + t)) - c' * (-t / (1 + t)) ^ 2 = -d / (1 + t) ^ 2 / (l * (1 + t)) := by ring
  have hQuotBound : N (-d / (1 + t) ^ 2 / (l * (1 + t))) ≤
      max (N t)
        (N (-t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2)) := by
    conv_lhs => rw [← key]
    refine abs_sub_le_of_le3 hN (abs_sub_le_of_le3 hN (le_max_right _ _) ?_) ?_
    · rw [hT]
      exact le_max_left _ _
    · rw [map_mul, map_pow, hT]
      refine le_trans ?_ (le_max_left _ _)
      nlinarith [mul_le_mul hc ((pow_le_one₀ hNormNonneg12 ht.le : N t ^ 2 ≤ 1)) (sq_nonneg (N t))
          zero_le_one,
        mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) hNormNonneg12]
  calc _ = N ((dtPrime + dt / (1 + t) ^ 2) - (P - α - β) * (-d / (1 + t) ^ 2 / (l * (1 + t))) +
        c' * (-t / (1 + t)) * ((Q + α) - (P - α - β) * (-t / (1 + t)))) := by
        congr 1
        field_simp
        ring
    _ ≤ _ := by
      refine abs_add_le_of_le2 hN (abs_sub_le_of_le3 hN ?_ ?_) ?_
      · exact e1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hN2)
      · rw [map_mul]
        exact mul_le_mul e2 hQuotBound (N.nonneg _) hN2
      · rw [map_mul, map_mul, hT]
        have h3 : N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ N 2 := by
          refine abs_sub_le_of_le3 hN hValFactor ?_
          rw [map_mul, hT]
          nlinarith [mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) (N.nonneg (P - α - β))]
        calc N c' * N t * N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ 1 * N t * N 2 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hc hNormNonneg12) h3 (N.nonneg _)
              positivity
          _ ≤ _ := by
              rw [one_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) hN2

theorem nonarchimedean_sub_le_max {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x y : F) : N (x - y) ≤ max (N x) (N y) := by
  have h := hN x (-y)
  rwa [← sub_eq_add_neg, N.map_neg] at h

theorem approx_derivation_inv_one_sub {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : ApproximateDerivation N δ) (s : F) (hs : N s < 1) :
    N (1 - s) = 1 ∧ N (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) ≤ N 2 := by
  obtain ⟨hMulBound36, hmul, -⟩ := hδ
  have h1 : N (1 : F) = 1 := N.map_one
  have hr : N (1 - s) = 1 := by
    have := IsNonarchimedean.add_eq_left_of_lt (f := N) (a := -s) (b := 1)
      (fun a => N.map_neg a) (by rw [N.map_neg, h1]; exact hs) hN
    rwa [← sub_eq_add_neg, h1] at this
  refine ⟨hr, ?_⟩
  have hr0 : (1 - s : F) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr; exact zero_ne_one hr
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have hDeltaZero : δ 0 = 0 := by
    have := hMulBound36 0 0
    simp only [add_zero, sub_self, zero_sub, N.map_neg, N.map_zero, max_self, mul_zero] at this
    exact (N.eq_zero).1 (le_antisymm this (N.nonneg _))
  have hDeltaOneLe : N (δ 1) ≤ N 2 := by
    have := hmul 1 1
    simp only [one_mul, mul_one, h1, sub_self, zero_sub, N.map_neg] at this
    exact this
  have hneg : N (δ (-s) + δ s) ≤ N 2 := by
    have := hMulBound36 s (-s)
    rw [add_neg_cancel, hDeltaZero, N.map_neg, max_self] at this
    have e : δ (-s) + δ s = -(0 - δ s - δ (-s)) := by ring
    rw [e, N.map_neg]
    exact this.trans (mul_le_of_le_one_right hN2 hs.le)
  have hsub : N (δ (1 - s) + δ s) ≤ N 2 := by
    have := hMulBound36 1 (-s)
    rw [← sub_eq_add_neg, N.map_neg, h1, max_eq_left hs.le, mul_one] at this
    have e : δ (1 - s) + δ s = (δ (1 - s) - δ 1 - δ (-s)) + δ 1 + (δ (-s) + δ s) := by ring
    rw [e]
    exact (hN _ _).trans (max_le ((hN _ _).trans (max_le this hDeltaOneLe)) hneg)
  have hNormInvOne : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hρr : (1 - s)⁻¹ * (1 - s) = 1 := inv_mul_cancel₀ hr0
  have hMulInv := hmul (1 - s)⁻¹ (1 - s)
  rw [hρr, hNormInvOne, hr, mul_one, mul_one] at hMulInv
  have e : δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s = (1 - s)⁻¹ * (δ 1 -
      (δ 1 - (1 - s)⁻¹ * δ (1 - s) - (1 - s) * δ (1 - s)⁻¹) - (1 - s)⁻¹ * (δ (1 - s) + δ s)) := by
    linear_combination (-δ (1 - s)⁻¹) * hρr
  rw [e, N.map_mul, hNormInvOne, one_mul]
  refine (nonarchimedean_sub_le_max N hN _ _).trans (max_le ((nonarchimedean_sub_le_max N hN _ _).trans
    (max_le hDeltaOneLe hMulInv)) ?_)
  rw [N.map_mul, hNormInvOne, one_mul]; exact hsub

theorem approx_derivation_div_one_sub {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : ApproximateDerivation N δ) (T s : F) (hs : N s < 1) :
    N (δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2) ≤ N 2 * N T := by
  obtain ⟨hr, hρ⟩ := approx_derivation_inv_one_sub N hN δ hδ s hs
  have hNormInvOne : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hm := hδ.2.1 T (1 - s)⁻¹
  rw [hNormInvOne, mul_one] at hm
  have e : δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2 =
      (δ (T * (1 - s)⁻¹) - T * δ (1 - s)⁻¹ - (1 - s)⁻¹ * δ T) +
        T * (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) := by
    rw [div_eq_mul_inv T]
    generalize 1 - s = r
    ring
  rw [e]
  refine (hN _ _).trans (max_le hm ?_)
  rw [N.map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hρ (N.nonneg _)

theorem point_y_matrix_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (c : F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    mixedQuadraticCorrection D δ u c = δ (normalizedLogDerivRatio D u) - δ (u 1 / u 3) / (u 1 / u 3) * (quadraticCorrection2 D u c - normalizedLogDerivRatio D u) +
      c * normalizedLogDerivRatio D u * (δ (u 0 / u 1) / (u 0 / u 1)) := by
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hA : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hL : D (u 1 / u 3) / (u 1 / u 3) ≠ 0 := hl
  have hDerivNeZero11 : D (u 1 / u 3) ≠ 0 := fun h => hL (by rw [h, zero_div])
  have hj : c * normalizedLogDerivRatio D u * 2 * normalizedHalfSymbol D δ u = c * normalizedLogDerivRatio D u * (δ (u 0 / u 1) / (u 0 / u 1)) -
      δ (u 1 / u 3) / (u 1 / u 3) * (c * normalizedLogDerivRatio D u ^ 2) := by
    simp only [normalizedHalfSymbol, halfSymbol, symbol, normalizedLogDerivRatio, lam, logDeriv2]
    field_simp
  simp only [mixedQuadraticCorrection, quadraticCorrection2]
  rw [hj]
  ring

theorem point_y_swap_last_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : ApproximateDerivation N δ)
    (b : Fin 4 → F) (c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0)
    (ht : N (logDeriv2 D (b 2 / b 3) / lam D b) < 1) (hc : N c' ≤ 1) (h2 : (2 : F) ≠ 0) :
    N (mixedQuadraticCorrection D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' - mixedQuadraticCorrection D δ b c' / (1 - logDeriv2 D (b 2 / b 3) / lam D b) -
        normalizedLogDerivRatio D b * logCorrectedDelta D δ (b 1 / b 3) (logDeriv2 D (b 2 / b 3) / lam D b) /
          (1 - logDeriv2 D (b 2 / b 3) / lam D b) ^ 2 -
        logCorrectedDelta D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      N 2 * max (N (normalizedLogDerivRatio D b)) (N (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
  have hB0 := hb 0; have hB1 := hb 1; have hBTwoNeZero := hb 2; have hBThreeNeZero := hb 3
  have s0 : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by simp [Equiv.swap_apply_def]
  have s1 : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by simp [Equiv.swap_apply_def]
  have hSwap23At3 : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
  obtain ⟨hr1, -⟩ := approx_derivation_inv_one_sub N hN δ hδ _ ht
  have hr0 : (1 - logDeriv2 D (b 2 / b 3) / lam D b) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr1; exact zero_ne_one hr1
  obtain ⟨hTermLtOne2, hZ2⟩ := (quadrilateral_permutation_formulas D δ b c' hb hl).2.2.1 hr0
  have hbs : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have hRatioFactor : b 1 / b 3 = b 1 / b 2 * (b 2 / b 3) := by field_simp
  have hLamSwap23 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - logDeriv2 D (b 2 / b 3) / lam D b) := by
    have hDerivNeZero11 : D (b 1 / b 3) = b 1 / b 2 * D (b 2 / b 3) + b 2 / b 3 * D (b 1 / b 2) := by
      rw [hRatioFactor, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [show lam D b * (1 - logDeriv2 D (b 2 / b 3) / lam D b) = lam D b - logDeriv2 D (b 2 / b 3) by
      field_simp]
    simp only [lam, logDeriv2, s1, hSwap23At3]
    rw [hDerivNeZero11, hRatioFactor]
    field_simp
    ring
  have hLamSwap23NeZero : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by
    rw [hLamSwap23]; exact mul_ne_zero hl hr0
  have hMatrixExpansion := point_y_matrix_expansion D δ _ c' hbs hLamSwap23NeZero h2
  rw [s0, s1, hSwap23At3] at hMatrixExpansion
  have hyc := point_y_matrix_expansion D δ b c' hb hl h2
  have hε : N (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
      δ (b 2 / b 3) / (b 2 / b 3)) ≤ N 2 := by
    have hRatio12NeZero : b 1 / b 2 ≠ 0 := div_ne_zero hB1 hBTwoNeZero
    have hWitness : b 2 / b 3 ≠ 0 := div_ne_zero hBTwoNeZero hBThreeNeZero
    have hU : b 1 / b 3 ≠ 0 := div_ne_zero hB1 hBThreeNeZero
    have hm := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
    rw [← hRatioFactor, ← N.map_mul, ← hRatioFactor] at hm
    have e : δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3) = -((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) -
          b 2 / b 3 * δ (b 1 / b 2)) / (b 1 / b 3)) := by
      rw [hRatioFactor]; field_simp; ring
    rw [e, N.map_neg, map_div₀, div_le_iff₀ (N.pos hU)]
    exact hm
  have hE := approx_derivation_div_one_sub N hN δ hδ (normalizedLogDerivRatio D b) _ ht
  have hZT : N (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      normalizedLogDerivRatio D b / (1 - logDeriv2 D (b 2 / b 3) / lam D b)) ≤
      max (N (normalizedLogDerivRatio D b)) (N (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
    refine (nonarchimedean_sub_le_max N hN _ _).trans ?_
    rw [map_div₀, hr1, div_one]; exact le_of_eq (max_comm _ _)
  have hDerivEq40 : D (b 2 / b 3) = logDeriv2 D (b 2 / b 3) / lam D b * lam D b * (b 2 / b 3) := by
    simp only [logDeriv2]; field_simp
  have key : mixedQuadraticCorrection D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      mixedQuadraticCorrection D δ b c' / (1 - logDeriv2 D (b 2 / b 3) / lam D b) -
      normalizedLogDerivRatio D b * logCorrectedDelta D δ (b 1 / b 3) (logDeriv2 D (b 2 / b 3) / lam D b) /
        (1 - logDeriv2 D (b 2 / b 3) / lam D b) ^ 2 -
      logCorrectedDelta D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
        (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) =
      (δ (normalizedLogDerivRatio D b / (1 - logDeriv2 D (b 2 / b 3) / lam D b)) -
        δ (normalizedLogDerivRatio D b) / (1 - logDeriv2 D (b 2 / b 3) / lam D b) -
        normalizedLogDerivRatio D b * δ (logDeriv2 D (b 2 / b 3) / lam D b) / (1 - logDeriv2 D (b 2 / b 3) / lam D b) ^ 2) -
      (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3)) *
        (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - normalizedLogDerivRatio D b / (1 - logDeriv2 D (b 2 / b 3) / lam D b)) := by
    rw [hMatrixExpansion, hyc, hTermLtOne2, hZ2]
    simp only [logCorrectedDelta]
    rw [show logDeriv2 D (b 1 / b 3) = lam D b from rfl, hDerivEq40]
    generalize δ (normalizedLogDerivRatio D b / (1 - logDeriv2 D (b 2 / b 3) / lam D b)) = deltaAdjustedRatio
    generalize δ (logDeriv2 D (b 2 / b 3) / lam D b) = deltaBlockRatio
    generalize D (logDeriv2 D (b 2 / b 3) / lam D b) = derivBlockRatio
    generalize δ (b 1 / b 2) = isIndex_prod_components
    generalize δ (b 1 / b 3) = hNe13
    generalize δ (b 2 / b 3) = hNe23
    generalize δ (b 0 / b 1) = hD01
    generalize δ (normalizedLogDerivRatio D b) = hTDep
    generalize quadraticCorrection2 D b c' = transport2 at *
    generalize normalizedLogDerivRatio D b = T at *
    generalize logDeriv2 D (b 2 / b 3) / lam D b = shift20 at *
    generalize lam D b = L at *
    field_simp
    ring
  rw [key]
  calc _ ≤ max (N _) (N _) := nonarchimedean_sub_le_max N hN _ _
    _ ≤ N 2 * max (N (normalizedLogDerivRatio D b)) (N (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
      rw [N.map_mul]; apply max_le
      · exact hE.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
      · exact mul_le_mul hε hZT (N.nonneg _) (N.nonneg _)

theorem le_contraction_mul_of_pow_seven (x t θ : ℝ) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (h : x ^ 7 ≤ max (t ^ 7 * (θ ^ 2) ^ 4) ((θ ^ 2) ^ 7)) : x ≤ scaleMax t θ * θ := by
  have hr : (θ ^ (1 / 7 : ℝ)) ^ 7 = θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ]; norm_num
  have hr0 : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ _
  have hAckermannLower : t * θ ^ (1 / 7 : ℝ) ≤ scaleMax t θ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hThetaLe2 : θ ≤ scaleMax t θ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hAckermannNonneg : 0 ≤ scaleMax t θ := le_trans hθ hThetaLe2
  refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (mul_nonneg hAckermannNonneg hθ) (le_trans h ?_)
  refine max_le ?_ ?_
  · calc t ^ 7 * (θ ^ 2) ^ 4 = (t * θ ^ (1 / 7 : ℝ) * θ) ^ 7 := by
          rw [mul_pow, mul_pow, hr]; ring
      _ ≤ (scaleMax t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht hr0) hθ)
          (mul_le_mul_of_nonneg_right hAckermannLower hθ) 7
  · calc (θ ^ 2) ^ 7 = (θ * θ) ^ 7 := by ring
      _ ≤ (scaleMax t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg hθ hθ)
          (mul_le_mul_of_nonneg_right hThetaLe2 hθ) 7

theorem weighted_pow_twenty_eight_le (a m T P Q : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hm0 : 0 < m) (hm : m ≤ 1)
    (hT : 0 ≤ T) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : a * T ^ 7 ≤ max (P / m ^ 3) Q) :
    (a * m ^ 2) ^ 7 * T ^ 28 ≤ max P Q ^ 4 := by
  have hMNonneg2 : 0 ≤ m := hm0.le
  have hAT7Nonneg : 0 ≤ a * T ^ 7 := mul_nonneg ha0 (pow_nonneg hT 7)
  have h1 : ∀ k : ℕ, a ^ 3 * m ^ k ≤ 1 := fun k =>
    (mul_le_mul (pow_le_one₀ ha0 ha) (pow_le_one₀ hMNonneg2 hm) (pow_nonneg hMNonneg2 _)
      zero_le_one).trans_eq (one_mul 1)
  rcases le_total (P / m ^ 3) Q with hc | hc
  · rw [max_eq_right hc] at h
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7) ^ 4 * (a ^ 3 * m ^ 14) := by ring
      _ ≤ Q ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ hAT7Nonneg h 4) (h1 14) (by positivity)
          (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hQ (le_max_right _ _) 4
  · rw [max_eq_left hc] at h
    have h' : a * T ^ 7 * m ^ 3 ≤ P := by
      have := mul_le_mul_of_nonneg_right h (pow_nonneg hMNonneg2 3)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 3 hm0.ne')] at this
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7 * m ^ 3) ^ 4 * (a ^ 3 * m ^ 2) := by ring
      _ ≤ P ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) h' 4) (h1 2)
          (by positivity) (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hP (le_max_left _ _) 4

theorem normalized_pair_budget_estimates {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (Θ : Γ) (hb : ∀ i, b i ≠ 0)
    (hb01 : b 0 + b 1 ≠ 0) (hl : lam D b ≠ 0) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (hThetaLtOne4 : Θ < 1)
    (hTwoNeZero10 : (2 : F) ≠ 0) (hs : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = maxCoordValuation w b) (hH : LocalRadiusBounds D w δ b Θ)
    (hOrderZero31 : secondaryOrder Θ = 0) :
    Real.sqrt (dimExp Θ) ^ 2 ≤ dimExp (w (b 1)) / dimExp (w (b 3)) ∧
    dimExp (w ((b 0 + b 1) / b 3)) ≤ scaleMax (dimExp (w 2)) (Real.sqrt (dimExp Θ)) * Real.sqrt (dimExp Θ) ∧
    wt w b * dimExp (w (normalizedLogDerivRatio D b)) ≤ scaleMax (dimExp (w 2)) (Real.sqrt (dimExp Θ)) * Real.sqrt (dimExp Θ) ∧
    dimExp (w (b 0 / b 1)) ^ 2 * dimExp (w (normalizedHalfSymbol D δ b)) ^ 14 ≤ max (dimExp (w 2) ^ 7) (dimExp (w (b 0 / b 1)) ^ 2) ∧
    (dimExp (w (b 0)) = dimExp (w (b 1)) → dimExp (w (normalizedLogDerivRatio D b)) < 1) ∧
    (dimExp (w (b 0 + b 1)) < dimExp (w (b 1)) →
      dimExp (w (logCorrectedDelta D δ (b 1 / b 3) ((b 0 + b 1) / b 3))) =
        dimExp (w 2) * Real.sqrt (dimExp Θ) * Real.sqrt (dimExp (w (b 1)) / dimExp (w (b 3)))) := by
  obtain ⟨hmul, hBudgetOne2, hBudgetDiv, hnn, hz, hmono, hlt, hmax, -, hOrderZero30, -, -, -, hnA, -⟩ := budget_properties
  obtain ⟨H1, H2, hDedekind, hKernelTest, hProjection⟩ := hH h3
  have hw : ∀ x : F, x ≠ 0 → 0 < dimExp (w x) := fun x hx =>
    lt_of_le_of_ne (hnn _) (fun h => ((Valuation.ne_zero_iff w).2 hx) ((hz _).1 h.symm))
  have hBudgetOneEq : dimExp 1 = 1 := by simpa using hBudgetDiv 1 0
  have hBudgetThetaPos2 : 0 < dimExp Θ := lt_of_le_of_ne (hnn _) (fun h => hΘ ((hz _).1 h.symm))
  have hSqrtSq : Real.sqrt (dimExp Θ) ^ 2 = dimExp Θ := Real.sq_sqrt (hnn _)
  have hSqrtNonneg13 : 0 ≤ Real.sqrt (dimExp Θ) := Real.sqrt_nonneg _
  have hNormNonneg12 : 0 ≤ dimExp (w 2) := hnn _
  have hBudgetLeOne : dimExp (w 2) ≤ 1 := hBudgetOneEq ▸ hmono _ _ h2.le
  have hOrderOne2 : secondaryOrder (1 : Γ) = 0 := by simp [secondaryOrder]; rfl
  have hBudgetThetaLtOne : dimExp Θ < 1 := by
    by_contra hc
    have h1 : (1 : Γ) ≤ Θ :=
      hOrderZero30 1 Θ one_ne_zero hΘ (by rw [hOrderZero31, hOrderOne2]) (by rw [hBudgetOneEq]; exact not_lt.1 hc)
    exact absurd (lt_of_le_of_lt h1 hThetaLtOne4) (lt_irrefl _)
  have hA := hw _ (hb 0)
  have hB := hw _ (hb 1)
  have hC := hw _ (hb 3)
  have hAB : dimExp (w (b 0)) ≤ dimExp (w (b 1)) := hmono _ _ hs
  have hBC : dimExp (w (b 1)) ≤ dimExp (w (b 3)) := hmono _ _ (h3 ▸ (hnA F w b).2 1)
  have hm : dimExp (w (b 1 / b 3)) = dimExp (w (b 1)) / dimExp (w (b 3)) := by rw [map_div₀, hBudgetOne2]
  have hThetaLeRatio : dimExp Θ ≤ dimExp (w (b 1)) / dimExp (w (b 3)) := by rw [← hm]; exact hmono _ _ H1
  have hm0 : 0 < dimExp (w (b 1)) / dimExp (w (b 3)) := div_pos hB hC
  have hm1 : dimExp (w (b 1)) / dimExp (w (b 3)) ≤ 1 := (div_le_one hC).2 hBC
  have ha0 : 0 ≤ dimExp (w (b 0)) / dimExp (w (b 1)) := (div_pos hA hB).le
  have hRatio01LeOne : dimExp (w (b 0)) / dimExp (w (b 1)) ≤ 1 := (div_le_one hB).2 hAB
  have hMonoFinal := hmono _ _ hDedekind
  simp only [map_mul, map_div₀, map_pow, hmul, hBudgetOne2, hBudgetDiv, hmax] at hMonoFinal
  have hNonneg78 : 0 ≤ dimExp (w (normalizedLogDerivRatio D b)) := hnn _
  refine ⟨by rw [hSqrtSq]; exact hThetaLeRatio, ?_, ?_, ?_, ?_, ?_⟩
  · have hMonoSecond := hmono _ _ H2
    simp only [hmul, hBudgetDiv, hmax] at hMonoSecond
    rw [← hSqrtSq] at hMonoSecond
    exact le_contraction_mul_of_pow_seven _ _ _ hNormNonneg12 hSqrtNonneg13 hMonoSecond
  · have hWtNonneg : 0 ≤ wt w b :=
      div_nonneg (Real.rpow_nonneg (mul_nonneg (hnn _) (hnn _)) _)
        (Real.rpow_nonneg (hnn _) _)
    have hWeightPowFour : wt w b ^ 4 =
        dimExp (w (b 0)) / dimExp (w (b 1)) * (dimExp (w (b 1)) / dimExp (w (b 3))) ^ 2 := by
      have e1 : ((dimExp (w (b 0)) * dimExp (w (b 1))) ^ (1 / 4 : ℝ)) ^ 4 =
          dimExp (w (b 0)) * dimExp (w (b 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (hnn _) (hnn _))]; norm_num
      have e2 : (dimExp (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2 = dimExp (w (b 3)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn _)]; norm_num
      have hValFactor : (dimExp (w (b 3)) ^ (1 / 2 : ℝ)) ^ 4 = dimExp (w (b 3)) ^ 2 := by
        calc _ = ((dimExp (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
          _ = _ := by rw [e2]
      unfold wt
      rw [← h3, div_pow, e1, hValFactor]
      field_simp
    have key := weighted_pow_twenty_eight_le _ _ _ (dimExp (w 2) ^ 7 * (Real.sqrt (dimExp Θ) ^ 2) ^ 4)
      ((Real.sqrt (dimExp Θ) ^ 2) ^ 7) ha0 hRatio01LeOne hm0 hm1 hNonneg78 (by positivity) (by positivity)
      (by rw [hSqrtSq]; exact hMonoFinal)
    rw [← hWeightPowFour] at key
    apply le_contraction_mul_of_pow_seven _ _ _ hNormNonneg12 hSqrtNonneg13
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (le_trans (by positivity) (le_max_right _ _)) ?_
    calc ((wt w b * dimExp (w (normalizedLogDerivRatio D b))) ^ 7) ^ 4 = (wt w b ^ 4) ^ 7 * dimExp (w (normalizedLogDerivRatio D b)) ^ 28 := by
          ring
      _ ≤ _ := key
  · have hMonoProduct := hmono _ _ hKernelTest
    simp only [map_mul, map_pow, hmul, hBudgetDiv, hmax] at hMonoProduct
    exact hMonoProduct
  · intro hAB'
    rw [hAB', div_self hB.ne', one_mul] at hMonoFinal
    by_contra hc
    have h1 : 1 ≤ dimExp (w (normalizedLogDerivRatio D b)) ^ 7 := one_le_pow₀ (not_lt.1 hc)
    have hThetaCubeLe : dimExp Θ ^ 3 ≤ (dimExp (w (b 1)) / dimExp (w (b 3))) ^ 3 := pow_le_pow_left₀ hBudgetThetaPos2.le hThetaLeRatio 3
    have hP : dimExp (w 2) ^ 7 * dimExp Θ ^ 4 / (dimExp (w (b 1)) / dimExp (w (b 3))) ^ 3 < 1 := by
      calc dimExp (w 2) ^ 7 * dimExp Θ ^ 4 / (dimExp (w (b 1)) / dimExp (w (b 3))) ^ 3
          ≤ dimExp (w 2) ^ 7 * dimExp Θ ^ 4 / dimExp Θ ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hThetaCubeLe
        _ = dimExp (w 2) ^ 7 * dimExp Θ := by field_simp
        _ ≤ 1 * dimExp Θ := mul_le_mul_of_nonneg_right (pow_le_one₀ hNormNonneg12 hBudgetLeOne) hBudgetThetaPos2.le
        _ < 1 := by rw [one_mul]; exact hBudgetThetaLtOne
    have hQ : dimExp Θ ^ 7 < 1 := pow_lt_one₀ hBudgetThetaPos2.le hBudgetThetaLtOne (by norm_num)
    exact absurd (h1.trans hMonoFinal) (not_le.2 (max_lt hP hQ))
  · intro hNormEq45
    have hw01 := hlt _ _ hNormEq45
    simp only [hw01, ↓reduceIte] at hProjection
    have hC' := (quadrilateral_permutation_formulas D δ b 0 hb hl).2.2.2 hb01
    have hMixBound : logCorrectedDelta D δ (b 1 / b 3) ((b 0 + b 1) / b 3) =
        -(2 * (b 1 * scaledPairSumHalfSymbol D δ b / lam D b)) := by
      rw [hC']; field_simp
    have hX : dimExp (w (b 1 * scaledPairSumHalfSymbol D δ b / lam D b)) =
        Real.sqrt (dimExp Θ) * Real.sqrt (dimExp (w (b 1)) / dimExp (w (b 3))) := by
      rw [← Real.sqrt_mul (hnn _), ← hm, ← hmul, ← hProjection, hBudgetDiv, Real.sqrt_sq (hnn _)]
    rw [hMixBound, Valuation.map_neg, map_mul, hmul, hX, mul_assoc]

theorem abs_le_of_sub_le {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N (b - a) ≤ r) : N b ≤ r := by
  have h := hN (b - a) a
  rw [sub_add_cancel] at h
  exact h.trans (max_le hb ha)

theorem abs_add_le_common_bound {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N b ≤ r) : N (a + b) ≤ r :=
  (hN a b).trans (max_le ha hb)

theorem mul_le_one_of_le_one2 (a b : ℝ) (ha : a ≤ 1) (hBNonneg29 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb hBNonneg29 zero_le_one).trans_eq (one_mul 1)

theorem contraction_factor_bounds (t θ : ℝ) (hBudgetLeOne : t < 1) (hθ : 0 < θ) (hThetaLtOne5 : θ < 1) (hNormNonneg12 : 0 ≤ t) :
    0 < scaleMax t θ ∧ scaleMax t θ < 1 ∧ t ^ 2 ≤ scaleMax t θ ∧ θ ≤ scaleMax t θ ∧ θ < 1 ∧ 0 ≤ t := by
  have h7 : θ ^ (1 / 7 : ℝ) ≤ 1 := Real.rpow_le_one hθ.le hThetaLtOne5.le (by norm_num)
  have hThetaRootNonneg : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ.le _
  refine ⟨lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _)), ?_,
    le_trans (by nlinarith) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_left _ _), hThetaLtOne5,
    hNormNonneg12⟩
  unfold scaleMax
  refine max_lt (max_lt ?_ hThetaLtOne5) hBudgetLeOne
  nlinarith [mul_le_mul_of_nonneg_left h7 hNormNonneg12]

theorem twice_symbol_eq_mixed_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * normalizedHalfSymbol D δ b = logCorrectedDelta D δ (b 1 / b 3) (b 0 / b 1) / (b 0 / b 1) := by
  have hU : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hD : D (b 1 / b 3) ≠ 0 := by
    intro h; apply hl; simp [lam, logDeriv2, h]
  unfold normalizedHalfSymbol halfSymbol symbol lam logCorrectedDelta logDeriv2
  generalize b 0 / b 1 = a at *
  generalize b 1 / b 3 = U at *
  field_simp

theorem block_vector_inv4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  unfold logDeriv2
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem exchange_pairs_involutive {F : Type} (b : Fin 4 → F) : swapPairs3 (swapPairs3 b) = b := by
  funext i; fin_cases i <;> rfl

theorem exchange_pairs_coordinates {F : Type} (b : Fin 4 → F) :
    swapPairs3 b 0 = b 2 ∧ swapPairs3 b 1 = b 3 ∧ swapPairs3 b 2 = b 0 ∧ swapPairs3 b 3 = b 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem lam_exchange_pairs2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) : lam D (swapPairs3 b) = -lam D b := by
  have : swapPairs3 b 1 / swapPairs3 b 3 = (b 1 / b 3)⁻¹ := by
    simp only [exchange_pairs_coordinates, inv_div]
  unfold lam
  rw [this, block_vector_inv4 D _ (div_ne_zero (hb 1) (hb 3))]

theorem max_valuation_eq_nested_max {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordValuation w b = max (w (b 0)) (max (w (b 1)) (max (w (b 2)) (w (b 3)))) := by
  rw [maxCoordValuation, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert]

theorem mix_rows_neg_add {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U g : F) : logCorrectedDelta D δ U (-g) + logCorrectedDelta D δ U g = δ (-g) + δ g := by
  unfold logCorrectedDelta; rw [map_neg]; ring

theorem mix_rows_neg_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U : F) : logCorrectedDelta D δ U (-1) = δ (-1) := by
  unfold logCorrectedDelta; simp

theorem weighted_bounds_both_orientations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : ApproximateDerivation N δ)
    (B : Fin 4 → F) (hs : ∑ i, B i = 0) (hB : ∀ i, B i ≠ 0) (hl : lam D B ≠ 0)
    (h2 : (2 : F) ≠ 0) (θ ω : ℝ) (hBudgetLeOne : N 2 < 1) (hθ : 0 < θ) (hSqrtLtOne : θ < 1)
    (hNormEq45 : N (B 0) ≤ N (B 1)) (h13 : N (B 1) ≤ N (B 3)) (h23 : N (B 2) = N (B 3))
    (hOmegaNonneg4 : 0 ≤ ω) (hω : ω ^ 4 = N (B 0) / N (B 3) * (N (B 1) / N (B 3)))
    (g1 : θ ^ 2 ≤ N (B 1) / N (B 3))
    (g2 : N ((B 0 + B 1) / B 3) ≤ scaleMax (N 2) θ * θ)
    (reduce_last_normalized_ratio_eq_one : ω * N (normalizedLogDerivRatio D B) ≤ scaleMax (N 2) θ * θ)
    (hWronskian4 : N (B 0 / B 1) ^ 2 * N (normalizedHalfSymbol D δ B) ^ 14 ≤ max (N 2 ^ 7) (N (B 0 / B 1) ^ 2))
    (hRationalDeriv : N (B 0) = N (B 1) → N (normalizedLogDerivRatio D B) < 1)
    (hz : ω * N (quadraticCorrection2 D B (if N (B 0) < N (B 1) then 1 / 7 else 1)) ≤ scaleMax (N 2) θ * θ) :
    BlockConditions N D δ B ω 1 (N 2) θ (scaleMax (N 2) θ) ∧ BlockConditions N D δ (swapPairs3 B) 1 ω (N 2) θ (scaleMax (N 2) θ) := by
  obtain ⟨hAckermannNonneg, hAckermannLower, hFactorBound12, hkAux5, hThetaLtOne5, hNormNonneg12⟩ := contraction_factor_bounds (N 2) θ hBudgetLeOne hθ hSqrtLtOne (N.nonneg 2)
  set t := N 2 with ht
  set κ := scaleMax t θ with hκ
  obtain ⟨⟨hApproxDelta, hδ1, hNormEstimate3⟩, hmul, hMulBound36, hDerivEst2, hinv, -, -⟩ := mixed_derivation_estimates D N hN δ hδ
  have n0 : 0 < N (B 3) := N.pos (hB 3)
  have hB0 := hB 0
  have hB1 := hB 1
  have hBTwoNeZero := hB 2
  have hBThreeNeZero := hB 3
  have hKappaThetaLtOne : κ * θ < 1 := (mul_lt_mul'' hAckermannLower hThetaLtOne5 hAckermannNonneg.le hθ.le).trans_eq (one_mul 1)
  have hKappaThetaLeOne : κ * θ ≤ 1 := hKappaThetaLtOne.le
  have hKappaThetaNonneg : 0 ≤ κ * θ := by positivity
  set x0 := N (B 0) / N (B 3) with hXZeroDef3
  set x1 := N (B 1) / N (B 3) with hxOneDef
  have hx0 : 0 ≤ x0 := by positivity
  have hX0LeX1 : x0 ≤ x1 := div_le_div_of_nonneg_right hNormEq45 n0.le
  have hx1 : x1 ≤ 1 := (div_le_one n0).2 h13
  have hX0LeOmega : x0 ≤ ω := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hOmegaNonneg4 ?_
    rw [hω]
    have h3 : x0 ^ 3 ≤ x1 := (pow_le_of_le_one hx0 (hX0LeX1.trans hx1) (by norm_num)).trans hX0LeX1
    calc x0 ^ 4 = x0 * x0 ^ 3 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left h3 hx0
  have hXZeroLeOmegaSq : x0 ≤ ω ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (sq_nonneg ω) ?_
    rw [← pow_mul, hω]
    calc x0 ^ 2 = x0 * x0 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left hX0LeX1 hx0
  have hα1 : N (B 0 / B 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hNormEq45 (N.nonneg _)
  have hProdLeOne : N (B 0 / B 1) * N (normalizedHalfSymbol D δ B) ≤ 1 := by
    have hProdPowLe : (N (B 0 / B 1) * N (normalizedHalfSymbol D δ B)) ^ 14 ≤ 1 := by
      rw [mul_pow]
      calc N (B 0 / B 1) ^ 14 * N (normalizedHalfSymbol D δ B) ^ 14
          ≤ N (B 0 / B 1) ^ 2 * N (normalizedHalfSymbol D δ B) ^ 14 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (N.nonneg _) hα1 (by norm_num))
              (by positivity)
        _ ≤ _ := hWronskian4
        _ ≤ 1 := max_le (pow_le_one₀ hNormNonneg12 hBudgetLeOne.le) (pow_le_one₀ (N.nonneg _) hα1)
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 hProdPowLe
  have hU : B 1 / B 3 ≠ 0 := div_ne_zero (hB 1) (hB 3)
  have ha : B 0 / B 1 ≠ 0 := div_ne_zero (hB 0) (hB 1)
  have hWitness : B 2 / B 3 ≠ 0 := div_ne_zero (hB 2) (hB 3)
  have hBlockEqLam : logDeriv2 D (B 1 / B 3) = lam D B := rfl
  have hDerivNeZero11 : D (B 1 / B 3) ≠ 0 := by intro h; apply hl; rw [← hBlockEqLam]; simp [logDeriv2, h]
  have hMixSelfZero : logCorrectedDelta D δ (B 1 / B 3) (B 1 / B 3) = 0 := hDerivEst2 _ hU (by rwa [hBlockEqLam])
  have hMixRatioEq : logCorrectedDelta D δ (B 1 / B 3) (B 0 / B 1) = B 0 / B 1 * (2 * normalizedHalfSymbol D δ B) := by
    rw [twice_symbol_eq_mixed_ratio D δ B hB hl h2]; field_simp
  have hNormRatioOne : N (B 2 / B 3) = 1 := by rw [map_div₀, h23, div_self n0.ne']
  have hNormRatio13 : N (B 1 / B 3) = x1 := map_div₀ _ _ _
  have hNormRatio03 : N (B 0 / B 3) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (hNormEq45.trans h13) n0.le
  have hNormSumRatio : N ((B 0 + B 1) / B 3) ≤ 1 := g2.trans hKappaThetaLeOne
  have hsum : B 0 + B 1 + B 2 + B 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hms : N (logCorrectedDelta D δ (B 1 / B 3) ((B 0 + B 1) / B 3)) ≤ t := by
    have hsU : (B 0 + B 1) / B 3 = B 0 / B 1 * (B 1 / B 3) + B 1 / B 3 := by
      field_simp
    have e1 := hMulBound36 (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) (B 1 / B 3)
    have e2 := hmul (B 1 / B 3) (B 0 / B 1) (B 1 / B 3)
    have key : logCorrectedDelta D δ (B 1 / B 3) ((B 0 + B 1) / B 3) =
        (logCorrectedDelta D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3) + B 1 / B 3) -
          logCorrectedDelta D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) - logCorrectedDelta D δ (B 1 / B 3) (B 1 / B 3)) +
        (logCorrectedDelta D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) -
          B 0 / B 1 * logCorrectedDelta D δ (B 1 / B 3) (B 1 / B 3) -
          B 1 / B 3 * logCorrectedDelta D δ (B 1 / B 3) (B 0 / B 1)) +
        B 1 / B 3 * logCorrectedDelta D δ (B 1 / B 3) (B 0 / B 1) := by
      rw [hsU]; linear_combination (1 + B 0 / B 1) * hMixSelfZero
    rw [key]
    have hProdRatioLe : N (B 0 / B 1) * N (B 1 / B 3) ≤ 1 :=
      mul_le_one_of_le_one2 _ _ hα1 (N.nonneg _) (hNormRatio13 ▸ hx1)
    refine abs_add_le_common_bound N hN _ _ t (abs_add_le_common_bound N hN _ _ t ?_ ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right hNormNonneg12 (max_le ?_ (hNormRatio13 ▸ hx1)))
      rw [map_mul]; exact hProdRatioLe
    · exact e2.trans (mul_le_of_le_one_right hNormNonneg12 hProdRatioLe)
    · rw [hMixRatioEq, map_mul, map_mul, map_mul]
      calc N (B 1 / B 3) * (N (B 0 / B 1) * (N 2 * N (normalizedHalfSymbol D δ B)))
          = t * (N (B 1 / B 3) * (N (B 0 / B 1) * N (normalizedHalfSymbol D δ B))) := by rw [← ht]; ring
        _ ≤ t * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hNormNonneg12
          exact mul_le_one_of_le_one2 _ _ (hNormRatio13 ▸ hx1) (by positivity) hProdLeOne
        _ = t := mul_one t
  have hMixBound2 : N (logCorrectedDelta D δ (B 1 / B 3) (B 2 / B 3)) ≤ t := by
    have hvs : B 2 / B 3 = -1 + -((B 0 + B 1) / B 3) := by
      have : B 2 = -(B 0 + B 1) - B 3 := by linear_combination hsum
      rw [this]; field_simp; ring
    rw [hvs]
    have e1 := hMulBound36 (B 1 / B 3) (-1) (-((B 0 + B 1) / B 3))
    have e2 := hNormEstimate3 ((B 0 + B 1) / B 3)
    have hValFactor := hNormEstimate3 1
    have hm1 : N (δ (-1)) ≤ t := by
      refine abs_le_of_sub_le N hN (δ (-1) + δ 1) _ t ?_ ?_
      · simpa using hValFactor
      · rw [show δ (-1) - (δ (-1) + δ 1) = -δ 1 by ring, AbsoluteValue.map_neg]; exact hδ1
    have key : logCorrectedDelta D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) =
        (logCorrectedDelta D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) - logCorrectedDelta D δ (B 1 / B 3) (-1) -
          logCorrectedDelta D δ (B 1 / B 3) (-((B 0 + B 1) / B 3))) + δ (-1) +
        (δ (-((B 0 + B 1) / B 3)) + δ ((B 0 + B 1) / B 3)) -
        logCorrectedDelta D δ (B 1 / B 3) ((B 0 + B 1) / B 3) := by
      rw [← mix_rows_neg_add D δ (B 1 / B 3), mix_rows_neg_one]; ring
    rw [key, sub_eq_add_neg]
    refine abs_add_le_common_bound N hN _ _ t
      (abs_add_le_common_bound N hN _ _ t (abs_add_le_common_bound N hN _ _ t ?_ hm1) ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right hNormNonneg12 (max_le (by simp) ?_))
      rw [AbsoluteValue.map_neg]; exact hNormSumRatio
    · exact e2.trans (mul_le_of_le_one_right hNormNonneg12 hNormSumRatio)
    · rw [AbsoluteValue.map_neg]; exact hms
  have h3 : N (3 : F) ≤ 1 := by
    have h := hN 1 2
    rw [show (1 : F) + 2 = 3 by norm_num, map_one] at h
    exact h.trans (max_le le_rfl hBudgetLeOne.le)
  have hSixLe : N (6 : F) ≤ t := by
    rw [show (6 : F) = 2 * 3 by norm_num, map_mul]
    exact mul_le_of_le_one_right hNormNonneg12 h3
  have h7 : 1 ≤ N (7 : F) := by
    have h := hN 7 (-6)
    rw [show (7 : F) + -6 = 1 by norm_num, map_one, AbsoluteValue.map_neg] at h
    rcases le_max_iff.1 h with h | h
    · exact h
    · linarith
  have hSixSevenLe : N (6 / 7 : F) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (by linarith) (N.nonneg _)
  obtain ⟨hPermFormula, -, -, -⟩ := quadrilateral_permutation_formulas D δ B 1 hB hl
  obtain ⟨hFirstSpec7, hMatrixNormBound2⟩ := hPermFormula hs
  have hBoundImp : ∀ r, x0 * N (normalizedLogDerivRatio D B) ≤ r → N ((B 0 + B 1) / B 3) ≤ r →
      N (normalizedLogDerivRatio D (swapPairs3 B)) ≤ r := by
    intro r h1 h2'
    rw [hFirstSpec7, add_div]
    refine abs_add_le_common_bound N hN _ _ r ?_ ?_
    · rw [mul_div_right_comm, map_mul, map_div₀, h23]; exact h1
    · calc N ((B 0 + B 1) / B 2) = N ((B 0 + B 1) / B 3) := by rw [map_div₀, map_div₀, h23]
        _ ≤ r := h2'
  have hExchangeNormLe : N (normalizedLogDerivRatio D (swapPairs3 B)) ≤ κ * θ :=
    hBoundImp _ ((mul_le_mul_of_nonneg_right hX0LeOmega (N.nonneg _)).trans reduce_last_normalized_ratio_eq_one) g2
  have hTermLtOne : N (normalizedLogDerivRatio D (swapPairs3 B)) < 1 := lt_of_le_of_lt hExchangeNormLe hKappaThetaLtOne
  have hLamReindexNe2 : lam D (swapPairs3 B) ≠ 0 := by
    rw [lam_exchange_pairs2 D B hB]; exact neg_ne_zero.2 hl
  have hBc : ∀ i, swapPairs3 B i ≠ 0 := by
    intro i; fin_cases i
    exacts [hB 2, hB 3, hB 0, hB 1]
  refine ⟨⟨hl, reduce_last_normalized_ratio_eq_one, hz, ?_, ?_⟩, ⟨hLamReindexNe2, ?_, ?_, ?_, ?_⟩⟩
  · intro heq
    refine ⟨hRationalDeriv heq, ?_⟩
    have hNormRatioOne2 : N (B 0 / B 1) = 1 := by rw [map_div₀, heq, div_self (N.pos hB1).ne']
    rw [hNormRatioOne2, one_mul] at hProdLeOne
    rw [map_mul]; exact mul_le_of_le_one_right hNormNonneg12 hProdLeOne
  · intro _
    refine ⟨?_, ?_⟩
    · rw [map_div₀, hNormRatioOne, div_one]; exact hMixBound2
    · exact reduce_last_normalized_ratio_eq_one.trans (mul_le_mul_of_nonneg_left hThetaLtOne5.le hAckermannNonneg.le)
  · rw [one_mul]; exact hExchangeNormLe
  · have hif : (if N (swapPairs3 B 0) < N (swapPairs3 B 1) then (1 / 7 : F) else 1) = 1 :=
      (ite_eq_right_of_eq_false _ _
        (eq_false (by show ¬ N (B 2) < N (B 3); rw [h23]; exact lt_irrefl _)))
    rw [hif, hMatrixNormBound2, one_mul, map_mul, AbsoluteValue.map_neg, map_div₀, h23]
    by_cases hlt : N (B 0) < N (B 1)
    · rw [(ite_eq_left_of_eq_true _ _ (eq_true hlt))] at hz
      have hSevenNeZero : (7 : F) ≠ 0 := fun h => by rw [h, map_zero] at h7; linarith
      have hSevenSplit : (1 / 7 : F) + 6 / 7 = 1 := by
        rw [← add_div, div_eq_one_iff_eq hSevenNeZero]; norm_num
      have hActionEq6 : quadraticCorrection2 D B 1 = quadraticCorrection2 D B (1 / 7) + 6 / 7 * normalizedLogDerivRatio D B ^ 2 := by
        unfold quadraticCorrection2; linear_combination (-(normalizedLogDerivRatio D B ^ 2)) * hSevenSplit
      rw [hActionEq6]
      calc x0 * N (quadraticCorrection2 D B (1 / 7) + 6 / 7 * normalizedLogDerivRatio D B ^ 2)
          ≤ x0 * max (N (quadraticCorrection2 D B (1 / 7))) (N (6 / 7 * normalizedLogDerivRatio D B ^ 2)) :=
            mul_le_mul_of_nonneg_left (hN _ _) hx0
        _ = max (x0 * N (quadraticCorrection2 D B (1 / 7))) (x0 * N (6 / 7 * normalizedLogDerivRatio D B ^ 2)) :=
            mul_max_of_nonneg _ _ hx0
        _ ≤ κ * θ := by
          refine max_le ((mul_le_mul_of_nonneg_right hX0LeOmega (N.nonneg _)).trans hz) ?_
          rw [map_mul, map_pow]
          calc x0 * (N (6 / 7 : F) * N (normalizedLogDerivRatio D B) ^ 2) ≤ ω ^ 2 * (1 * N (normalizedLogDerivRatio D B) ^ 2) :=
                mul_le_mul hXZeroLeOmegaSq (mul_le_mul_of_nonneg_right hSixSevenLe (by positivity))
                  (by positivity) (by positivity)
            _ = (ω * N (normalizedLogDerivRatio D B)) ^ 2 := by ring
            _ ≤ (κ * θ) ^ 2 := pow_le_pow_left₀ (by positivity) reduce_last_normalized_ratio_eq_one 2
            _ ≤ κ * θ := pow_le_of_le_one hKappaThetaNonneg hKappaThetaLeOne two_ne_zero
    · rw [(ite_eq_right_of_eq_false _ _ (eq_false hlt))] at hz
      exact (mul_le_mul_of_nonneg_right hX0LeOmega (N.nonneg _)).trans hz
  · intro _
    refine ⟨hTermLtOne, ?_⟩
    have hj := twice_symbol_eq_mixed_ratio D δ (swapPairs3 B) hBc hLamReindexNe2 h2
    simp only [exchange_pairs_coordinates] at hj
    rw [hj, map_div₀, hNormRatioOne, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
    have e := hinv (B 1 / B 3) (B 2 / B 3) hU (by rwa [hBlockEqLam])
    have hDerivEq40 : D (B 2 / B 3) / logDeriv2 D (B 1 / B 3) = -(B 2 / B 3 * normalizedLogDerivRatio D (swapPairs3 B)) := by
      simp only [normalizedLogDerivRatio, exchange_pairs_coordinates, lam_exchange_pairs2 D B hB]
      rw [hBlockEqLam]; unfold logDeriv2; field_simp
    rw [hDerivEq40, AbsoluteValue.map_neg, map_mul, hNormRatioOne, one_mul] at e
    exact abs_le_of_sub_le N hN _ _ t hMixBound2 (e.trans (mul_le_of_le_one_right hNormNonneg12 hTermLtOne.le))
  · intro heq
    have heq' : N (B 0) = N (B 1) := heq
    have hNormRatioOne2 : N (B 0 / B 1) = 1 := by rw [map_div₀, heq', div_self (N.pos hB1).ne']
    simp only [exchange_pairs_coordinates]
    refine ⟨?_, ?_⟩
    · rw [map_div₀, hNormRatioOne2, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
      have e := hinv (B 1 / B 3) (B 0 / B 1) hU (by rwa [hBlockEqLam])
      have hDerivRatio4 : D (B 0 / B 1) / logDeriv2 D (B 1 / B 3) = B 0 / B 1 * normalizedLogDerivRatio D B := by
        rw [hBlockEqLam]; simp only [normalizedLogDerivRatio]; unfold logDeriv2; field_simp
      rw [hDerivRatio4, map_mul, hNormRatioOne2, one_mul] at e
      have hm : N (logCorrectedDelta D δ (B 1 / B 3) (B 0 / B 1)) ≤ t := by
        rw [hMixRatioEq, map_mul, map_mul, hNormRatioOne2, one_mul]
        rw [hNormRatioOne2, one_mul] at hProdLeOne
        exact mul_le_of_le_one_right hNormNonneg12 hProdLeOne
      exact abs_le_of_sub_le N hN _ _ t hm (e.trans (mul_le_of_le_one_right hNormNonneg12 (hRationalDeriv heq').le))
    · rw [one_mul]
      have hx : x0 = x1 := by rw [hXZeroDef3, hxOneDef, heq']
      have hOmegaSq : ω ^ 2 = x1 := by
        have h4 : (ω ^ 2) ^ 2 = x1 ^ 2 := by rw [← pow_mul, hω, hx]; ring
        exact (pow_left_inj₀ (sq_nonneg ω) (by positivity) two_ne_zero).1 h4
      have hThetaLeOmega : θ ≤ ω := le_of_pow_le_pow_left₀ two_ne_zero hOmegaNonneg4 (by rw [hOmegaSq]; exact g1)
      refine hBoundImp _ ?_ (g2.trans (mul_le_mul_of_nonneg_left hThetaLeOmega hAckermannNonneg.le))
      calc x0 * N (normalizedLogDerivRatio D B) ≤ ω ^ 2 * N (normalizedLogDerivRatio D B) := mul_le_mul_of_nonneg_right hXZeroLeOmegaSq (N.nonneg _)
        _ = ω * (ω * N (normalizedLogDerivRatio D B)) := by ring
        _ ≤ ω * (κ * θ) := mul_le_mul_of_nonneg_left reduce_last_normalized_ratio_eq_one hOmegaNonneg4
        _ ≤ κ * ω := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hOmegaNonneg4 hThetaLtOne5.le) hAckermannNonneg.le

theorem abs_eq_of_add_lt {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (m : ℝ) (hab : N a ≤ N b) (hs : N (a + b) < m) (hb : N b = m) : N a = N b := by
  by_contra h
  have h' := IsNonarchimedean.add_eq_max_of_ne (fun x => AbsoluteValue.map_neg N x) hN h
  rw [max_eq_right hab, hb] at h'
  linarith

theorem sort_pairs_spec2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ((orderWithinPairs w u 0 = u 0 ∧ orderWithinPairs w u 1 = u 1) ∨ (orderWithinPairs w u 0 = u 1 ∧ orderWithinPairs w u 1 = u 0)) ∧
    ((orderWithinPairs w u 2 = u 2 ∧ orderWithinPairs w u 3 = u 3) ∨ (orderWithinPairs w u 2 = u 3 ∧ orderWithinPairs w u 3 = u 2)) ∧
    w (orderWithinPairs w u 0) ≤ w (orderWithinPairs w u 1) ∧ w (orderWithinPairs w u 2) ≤ w (orderWithinPairs w u 3) := by
  unfold orderWithinPairs
  split_ifs <;> simp [Equiv.swap_apply_def] <;> simp_all [le_of_lt]

theorem weight_fourth_and_exchange {F : Type} [Field F] (w : Valuation F Γ) (N : AbsoluteValue F ℝ)
    (hNormEq44 : ∀ g, N g = dimExp (w g)) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0)
    (hn : dimExp (maxCoordValuation w T) = N (T 3)) (hn' : dimExp (maxCoordValuation w (swapPairs3 T)) = N (T 3))
    (h23 : N (T 2) = N (T 3)) :
    0 ≤ wt w T ∧ wt w T ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3)) ∧
      wt w (swapPairs3 T) = 1 := by
  have n0 : 0 < N (T 3) := N.pos (hT 3)
  unfold wt
  rw [hn, hn']
  simp only [← hNormEq44, exchange_pairs_coordinates, h23]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (N (T 3) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul n0.le]
    norm_num
    field_simp
  · rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul n0.le,
      div_eq_one_iff_eq (Real.rpow_pos_of_pos n0 _).ne']
    norm_num

theorem weighted_matrix_le_of_fourth_pow {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0) (t θ κ ω : ℝ) (hNormNonneg12 : 0 ≤ t)
    (hθ : 0 ≤ θ) (hMaxBound7 : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3)) (c : F)
    (hz : N (T 0 * T 1 * T 3 * quadraticCorrection2 D T c ^ 4 / T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (quadraticCorrection2 D T c) ≤ κ * θ := by
  have n0 : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  have h4 : (ω * N (quadraticCorrection2 D T c)) ^ 4 ≤ (t * θ) ^ 4 := by
    have e : (ω * N (quadraticCorrection2 D T c)) ^ 4 = N (T 0 * T 1 * T 3 * quadraticCorrection2 D T c ^ 4 / T 2 ^ 3) := by
      rw [mul_pow, hω]
      simp only [map_div₀, map_mul, map_pow, h23]
      field_simp
    rw [e]
    calc _ ≤ t ^ 4 * θ ^ 4 := hz
      _ = _ := by ring
  have h := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) h4
  exact h.trans (mul_le_mul_of_nonneg_right hMaxBound7 hθ)

theorem weighted_matrix_le_of_exchange {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (N : AbsoluteValue F ℝ) (T : Fin 4 → F)
    (hT : ∀ i, T i ≠ 0) (hs : ∑ i, T i = 0) (hl : lam D T ≠ 0) (t θ κ ω : ℝ) (hNormNonneg12 : 0 ≤ t)
    (hθ : 0 ≤ θ) (hMaxBound7 : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3))
    (hNormEq43 : N (T 0) = N (T 1))
    (hz : N (swapPairs3 T 0 * swapPairs3 T 1 * swapPairs3 T 3 *
      quadraticCorrection2 D (swapPairs3 T) (if N (swapPairs3 T 0) < N (swapPairs3 T 1) then 1 / 7 else 1) ^ 4 /
        swapPairs3 T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (quadraticCorrection2 D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤ κ * θ := by
  have hNonneg78 : N (T 0) ≠ 0 := (N.pos (hT 0)).ne'
  have hNormT3NeZero : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [hNormEq43]; exact lt_irrefl _)))]
  simp only [exchange_pairs_coordinates] at hz
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [h23]; exact lt_irrefl _)))] at hz
  obtain ⟨hPermFormula, -, -, -⟩ := quadrilateral_permutation_formulas D δ T 1 hT hl
  rw [(hPermFormula hs).2] at hz
  refine weighted_matrix_le_of_fourth_pow D N T hT t θ κ ω hNormNonneg12 hθ hMaxBound7 hω h23 1 (le_of_eq_of_le ?_ hz)
  simp only [map_div₀, map_mul, map_pow, AbsoluteValue.map_neg, h23, ← hNormEq43]
  field_simp

theorem two_ne_zero_of_char_zero_base (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
  rwa [map_ofNat] at h

theorem budget_lt_one_of_order_zero (Θ : Γ) (hΘ : Θ ≠ 0) (hOrderZero31 : secondaryOrder Θ = 0) (h1 : Θ < 1) : dimExp Θ < 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hOrderZero30, -, -, -, -, -⟩ := budget_properties
  have hOrderOne2 : secondaryOrder (1 : Γ) = 0 := by simp [secondaryOrder]; rfl
  by_contra hc
  have hOneLeTheta14 : (1 : Γ) ≤ Θ :=
    hOrderZero30 1 Θ one_ne_zero hΘ (by rw [hOrderZero31, hOrderOne2]) (by rw [budget_one]; exact not_lt.1 hc)
  exact absurd (lt_of_le_of_lt hOneLeTheta14 h1) (lt_irrefl _)

theorem sorted_pair_contraction_bounds (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (L Θ : Γ)
    (hN : ArithmeticCore.QuadrilateralBound.UniformValuationHypotheses u S L Θ) (hDataZ : ArithmeticCore.QuadrilateralBound.UniformFourthPowerBound u S Θ) :
    dimExp (S.projectedUnitValuation 2) < 1 ∧ 0 < Real.sqrt (dimExp Θ) ∧ (Real.sqrt (dimExp Θ) < 1 ∧ 0 < dimExp (S.projectedUnitValuation 2)) ∧
    scaleMax (dimExp (S.projectedUnitValuation 2)) (Real.sqrt (dimExp Θ)) < 1 ∧
    ∀ b ∈ [orderWithinPairs S.projectedUnitValuation u, swapPairs3 (orderWithinPairs S.projectedUnitValuation u)],
      dimExp (S.projectedUnitValuation (b 0)) ≤ dimExp (S.projectedUnitValuation (b 1)) ∧ dimExp (S.projectedUnitValuation (b 2)) ≤ dimExp (S.projectedUnitValuation (b 3)) ∧
      BlockConditions (fun g => dimExp (S.projectedUnitValuation g)) D S.δ0 b (wt S.projectedUnitValuation b) (wt S.projectedUnitValuation (swapPairs3 b)) (dimExp (S.projectedUnitValuation 2))
        (Real.sqrt (dimExp Θ)) (scaleMax (dimExp (S.projectedUnitValuation 2)) (Real.sqrt (dimExp Θ))) := by
  obtain ⟨hBudgetZero, -, hBudgetOne, hBudgetNonneg, hBudgetZeroIff, hmono, -, hBudgetMul, -, hBudgetBound, -, hBudgetPow, hBudgetRoot, hBoundsSpec2, -⟩ :=
    budget_properties
  obtain ⟨N, hNormRatioOne2, hNormEq44⟩ := hBudgetPow F S.projectedUnitValuation
  have hBudgetCompEq : (fun g => dimExp (S.projectedUnitValuation g)) = ⇑N := funext fun g => (hNormEq44 g).symm
  have hδ : ApproximateDerivation N S.δ0 := by have h := hBudgetRoot F S.projectedUnitValuation S.δ0 S.generatorPencil2; rwa [hBudgetCompEq] at h
  have hle : ∀ g h : F, S.projectedUnitValuation g ≤ S.projectedUnitValuation h ↔ N g ≤ N h := by
    intro g h
    refine ⟨fun hgh => by rw [hNormEq44, hNormEq44]; exact hmono _ _ hgh, fun hgh => ?_⟩
    by_cases hg : g = 0
    · rw [hg, map_zero]; simp
    by_cases hh : h = 0
    · rw [hh, map_zero] at hgh; exact absurd (N.pos hg) (not_lt.2 hgh)
    exact hBudgetBound _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.real2, S.real2]) (by rw [← hNormEq44, ← hNormEq44]; exact hgh)
  have hlt : ∀ g h : F, S.projectedUnitValuation g < S.projectedUnitValuation h ↔ N g < N h := by
    intro g h; rw [← not_le, ← not_le, hle]
  have heqv : ∀ g h : F, S.projectedUnitValuation g = S.projectedUnitValuation h ↔ N g = N h := by
    intro g h; rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
  have hTwoSmall : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  obtain ⟨hProdNeZero14, -, hThetaNeZero7, hThetaOrderZero2, hThetaLtOne4, hThetaProp, -⟩ := hN
  obtain ⟨hLamSwap4, hAuxBound19, hDerivBound19, hAuxFinal⟩ := hThetaProp
  have hBudgetLeOne : N 2 < 1 := by
    by_contra h
    have h' := (hle 1 2).2 (by rw [map_one]; exact not_lt.1 h)
    rw [map_one] at h'
    exact absurd hTwoSmall (not_lt.2 h')
  have hBudgetThetaPos : 0 < dimExp Θ := lt_of_le_of_ne (hBudgetNonneg Θ) (fun h => hThetaNeZero7 ((hBudgetZeroIff Θ).1 h.symm))
  have hθ : 0 < Real.sqrt (dimExp Θ) := Real.sqrt_pos.2 hBudgetThetaPos
  have hSqrtBudgetSq : Real.sqrt (dimExp Θ) ^ 2 = dimExp Θ := Real.sq_sqrt (hBudgetNonneg Θ)
  have hSqrtLtOne : Real.sqrt (dimExp Θ) < 1 :=
    (Real.sqrt_lt_sqrt (hBudgetNonneg Θ) (budget_lt_one_of_order_zero Θ hThetaNeZero7 hThetaOrderZero2 hThetaLtOne4)).trans_eq Real.sqrt_one
  set θ := Real.sqrt (dimExp Θ) with hThetaDiff
  obtain ⟨hAckermannNonneg, hAckermannLower, hFactorBound12, hkAux5, hThetaLtOne5, hNormNonneg12⟩ := contraction_factor_bounds (N 2) θ hBudgetLeOne hθ hSqrtLtOne (N.nonneg 2)
  have hMaxBound7 : N 2 ≤ scaleMax (N 2) θ := le_max_right _ _
  have hTwoNeZero : (2 : F) ≠ 0 := two_ne_zero_of_char_zero_base K F
  simp only [← hNormEq44]
  refine ⟨hBudgetLeOne, hθ, ⟨hSqrtLtOne, N.pos hTwoNeZero⟩, hAckermannLower, ?_⟩
  obtain ⟨hSortedPerm, hSortedVals, hSorted01, hSorted23⟩ := sort_pairs_spec2 S.projectedUnitValuation u
  set B := orderWithinPairs S.projectedUnitValuation u with hMixed
  have hSumZero : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hu.eq, Fin.sum_univ_four]
  have hBNeZero : ∀ i, B i ≠ 0 := fun i => hu.ne _
  have hSortedSum01 : B 0 + B 1 = u 0 + u 1 := by
    rcases hSortedPerm with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have hSortedSum23 : B 2 + B 3 = u 2 + u 3 := by
    rcases hSortedVals with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have hBSumZero : ∑ i, B i = 0 := by
    rw [Fin.sum_univ_four]; linear_combination hSortedSum01 + hSortedSum23 + hSumZero
  have hSum01NeZero : B 0 + B 1 ≠ 0 := hSortedSum01 ▸ hu.off 0 1 (by decide)
  have hSum23NeZero : B 2 + B 3 ≠ 0 := hSortedSum23 ▸ hu.off 2 3 (by decide)
  have hSortedSize : maxCoordValuation S.projectedUnitValuation B = maxCoordValuation S.projectedUnitValuation u := by
    rw [max_valuation_eq_nested_max, max_valuation_eq_nested_max]
    rcases hSortedPerm with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hSortedVals with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      rw [h0, h1, h2, h3] <;> ac_rfl
  have hMaxReindex : maxCoordValuation S.projectedUnitValuation (swapPairs3 B) = maxCoordValuation S.projectedUnitValuation B := by
    rw [max_valuation_eq_nested_max, max_valuation_eq_nested_max]; simp only [exchange_pairs_coordinates]; ac_rfl
  obtain ⟨⟨k, hk⟩, -⟩ := hBoundsSpec2 F S.projectedUnitValuation u
  have hBudgetSizeNeZero : dimExp (maxCoordValuation S.projectedUnitValuation u) = N (u k) := by rw [hk, ← hNormEq44]
  have hBLeMax : ∀ j, N (B j) ≤ N (u k) := fun j =>
    (hle _ _).1 (by rw [← hk, ← hSortedSize]; exact (hBoundsSpec2 F S.projectedUnitValuation B).2 j)
  have hSum01Lt : N (B 0 + B 1) < N (u k) := by
    rw [hSortedSum01]; exact (hlt _ _).1 (hk ▸ hAuxBound19)
  have hSum23Lt : N (B 2 + B 3) < N (u k) := by
    rw [hSortedSum23, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hSumZero,
      AbsoluteValue.map_neg, ← hSortedSum01]
    exact hSum01Lt
  have hOrder01 : N (B 0) ≤ N (B 1) := (hle _ _).1 hSorted01
  have hOrder23 : N (B 2) ≤ N (B 3) := (hle _ _).1 hSorted23
  have hLamNeZero : lam D B ≠ 0 := fun h => hProdNeZero14 (by rw [← hLamSwap4, h, map_zero])
  obtain ⟨hFibreBound, -⟩ := hDataZ
  have hTraceBound : dimExp (orderedPairBound D S.projectedUnitValuation u) ≤ N 2 ^ 4 * θ ^ 4 := by
    have h := hmono _ _ hFibreBound
    rw [hBudgetZero, hBudgetOne, hBudgetOne, ← hNormEq44, ← hSqrtBudgetSq] at h
    refine h.trans (le_of_eq ?_)
    ring
  unfold orderedPairBound at hTraceBound
  have hMaxEq : N (u k) = max (N (B 0)) (max (N (B 1)) (max (N (B 2)) (N (B 3)))) := by
    rw [← hBudgetSizeNeZero, ← hSortedSize, max_valuation_eq_nested_max, hBudgetMul, hBudgetMul, hBudgetMul, ← hNormEq44, ← hNormEq44, ← hNormEq44, ← hNormEq44]
  have hLamReindexNe : lam D (swapPairs3 B) ≠ 0 := by
    rw [lam_exchange_pairs2 D B hBNeZero]; exact neg_ne_zero.2 hLamNeZero
  have hExchangeNeZero : ∀ i, swapPairs3 B i ≠ 0 := by
    intro i; fin_cases i
    exacts [hBNeZero 2, hBNeZero 3, hBNeZero 0, hBNeZero 1]
  have hExchangeSumZero : ∑ i, swapPairs3 B i = 0 := by
    rw [Fin.sum_univ_four] at hBSumZero ⊢
    simp only [exchange_pairs_coordinates]
    linear_combination hBSumZero
  have hmem : ∀ b, b ∈ [B, swapPairs3 B] → b = B ∨ b = swapPairs3 B := by
    intro b hb; simpa using hb
  by_cases hc : N (B 3) = N (u k)
  ·
    have h23 : N (B 2) = N (B 3) := abs_eq_of_add_lt N hNormRatioOne2 (B 2) (B 3) _ hOrder23 hSum23Lt hc
    have hVal23Eq : S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 3) := by
      rw [heqv]
      rcases hSortedVals with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [← h2, ← h3]; exact h23
      · rw [← h2, ← h3]; exact h23.symm
    rw [(ite_eq_left_of_eq_true _ _ (eq_true hVal23Eq))] at hTraceBound
    have hn : dimExp (maxCoordValuation S.projectedUnitValuation B) = N (B 3) := by rw [hSortedSize, hBudgetSizeNeZero, hc]
    have hn' : dimExp (maxCoordValuation S.projectedUnitValuation (swapPairs3 B)) = N (B 3) := by rw [hMaxReindex, hn]
    obtain ⟨hOmegaNonneg4, hω, hwc⟩ := weight_fourth_and_exchange S.projectedUnitValuation N hNormEq44 B hBNeZero hn hn' h23
    have hz := weighted_matrix_le_of_fourth_pow D N B hBNeZero (N 2) θ _ _ hNormNonneg12 hθ.le hMaxBound7 hω h23 _
      (by unfold derivativeFourthPowerValue at hTraceBound; simp only [← hNormEq44, hlt] at hTraceBound; exact hTraceBound)
    have h3 : S.projectedUnitValuation (B 3) = maxCoordValuation S.projectedUnitValuation B :=
      le_antisymm ((hBoundsSpec2 F S.projectedUnitValuation B).2 3) (by rw [hSortedSize, hk]; exact (hle _ _).2 hc.ge)
    obtain ⟨g1, g2, reduce_last_normalized_ratio_eq_one, hWronskian4, hRationalDeriv, -⟩ :=
      normalized_pair_budget_estimates D S.projectedUnitValuation S.δ0 B Θ hBNeZero hSum01NeZero hLamNeZero hTwoSmall hThetaNeZero7 hThetaLtOne4 hTwoNeZero hSorted01 h3 hDerivBound19 hThetaOrderZero2
    simp only [← hNormEq44] at g1 g2 reduce_last_normalized_ratio_eq_one hWronskian4 hRationalDeriv
    have hWeighted12 := weighted_bounds_both_orientations D N hNormRatioOne2 S.δ0 hδ B hBSumZero hBNeZero hLamNeZero hTwoNeZero θ (wt S.projectedUnitValuation B) hBudgetLeOne hθ hSqrtLtOne
      hOrder01 (hc ▸ hBLeMax 1) h23 hOmegaNonneg4 hω g1 g2 reduce_last_normalized_ratio_eq_one hWronskian4 hRationalDeriv hz
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨hOrder01, hOrder23, by rw [hwc]; exact hWeighted12.1⟩
    · exact ⟨hOrder23, hOrder01, by rw [exchange_pairs_involutive, hwc]; exact hWeighted12.2⟩
  ·
    have hNormOneEqMax : N (B 1) = N (u k) := by
      have hMaxEq13 : N (u k) = max (N (B 1)) (N (B 3)) := by
        rw [hMaxEq, max_eq_right hOrder23, max_eq_right (le_max_of_le_left hOrder01)]
      rcases max_choice (N (B 1)) (N (B 3)) with h | h
      · rw [hMaxEq13, h]
      · exact absurd (hMaxEq13.trans h).symm hc
    have hNormEq45 : N (B 0) = N (B 1) := abs_eq_of_add_lt N hNormRatioOne2 (B 0) (B 1) _ hOrder01 hSum01Lt hNormOneEqMax
    set T := swapPairs3 B with hStepAux3
    have hNormT23 : N (T 2) = N (T 3) := hNormEq45
    have hn : dimExp (maxCoordValuation S.projectedUnitValuation T) = N (T 3) := by rw [hMaxReindex, hSortedSize, hBudgetSizeNeZero]; exact hNormOneEqMax.symm
    have hn' : dimExp (maxCoordValuation S.projectedUnitValuation (swapPairs3 T)) = N (T 3) := by
      rw [exchange_pairs_involutive, hSortedSize, hBudgetSizeNeZero]; exact hNormOneEqMax.symm
    obtain ⟨hOmegaNonneg4, hω, hwc⟩ := weight_fourth_and_exchange S.projectedUnitValuation N hNormEq44 T hExchangeNeZero hn hn' hNormT23
    rw [exchange_pairs_involutive] at hwc
    have hz : wt S.projectedUnitValuation T * N (quadraticCorrection2 D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤
        scaleMax (N 2) θ * θ := by
      by_cases hVal23Eq : S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 3)
      · rw [(ite_eq_left_of_eq_true _ _ (eq_true hVal23Eq))] at hTraceBound
        have hNormEq43 : N (T 0) = N (T 1) := by
          show N (B 2) = N (B 3)
          rw [heqv] at hVal23Eq
          rcases hSortedVals with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · rw [h2, h3]; exact hVal23Eq
          · rw [h2, h3]; exact hVal23Eq.symm
        have e : orderWithinPairs S.projectedUnitValuation u = swapPairs3 T := (exchange_pairs_involutive B).symm
        rw [e] at hTraceBound
        unfold derivativeFourthPowerValue at hTraceBound
        simp only [← hNormEq44, hlt] at hTraceBound
        exact weighted_matrix_le_of_exchange D S.δ0 N T hExchangeNeZero hExchangeSumZero hLamReindexNe (N 2) θ _ _ hNormNonneg12 hθ.le hMaxBound7 hω
          hNormT23 hNormEq43 hTraceBound
      · rw [(ite_eq_right_of_eq_false _ _ (eq_false hVal23Eq))] at hTraceBound
        unfold derivativeFourthPowerValue at hTraceBound
        simp only [← hNormEq44, hlt] at hTraceBound
        exact weighted_matrix_le_of_fourth_pow D N T hExchangeNeZero (N 2) θ _ _ hNormNonneg12 hθ.le hMaxBound7 hω hNormT23 _ hTraceBound
    have h3 : S.projectedUnitValuation (T 3) = maxCoordValuation S.projectedUnitValuation T :=
      le_antisymm ((hBoundsSpec2 F S.projectedUnitValuation T).2 3)
        (by rw [hMaxReindex, hSortedSize, hk]; exact (hle _ _).2 hNormOneEqMax.ge)
    obtain ⟨g1, g2, reduce_last_normalized_ratio_eq_one, hWronskian4, hRationalDeriv, -⟩ :=
      normalized_pair_budget_estimates D S.projectedUnitValuation S.δ0 T Θ hExchangeNeZero hSum23NeZero hLamReindexNe hTwoSmall hThetaNeZero7 hThetaLtOne4 hTwoNeZero hSorted23 h3 hAuxFinal hThetaOrderZero2
    simp only [← hNormEq44] at g1 g2 reduce_last_normalized_ratio_eq_one hWronskian4 hRationalDeriv
    have hWeighted12 := weighted_bounds_both_orientations D N hNormRatioOne2 S.δ0 hδ T hExchangeSumZero hExchangeNeZero hLamReindexNe hTwoNeZero θ (wt S.projectedUnitValuation T) hBudgetLeOne hθ
      hSqrtLtOne hOrder23 ((hBLeMax 3).trans hNormOneEqMax.ge) hNormT23 hOmegaNonneg4 hω g1 g2 reduce_last_normalized_ratio_eq_one hWronskian4 hRationalDeriv hz
    rw [exchange_pairs_involutive] at hWeighted12
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨hOrder01, hOrder23, by rw [hwc]; exact hWeighted12.2⟩
    · exact ⟨hOrder23, hOrder01, by rw [exchange_pairs_involutive, hwc]; exact hWeighted12.1⟩

theorem valuation_order_mul17 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [secondaryOrder, ← WithZero.coe_mul]
  ring

theorem base_budget_strict_mono {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (x y : F) (h : S.projectedUnitValuation x < S.projectedUnitValuation y) : dimExp (S.projectedUnitValuation x) < dimExp (S.projectedUnitValuation y) := by
  obtain ⟨-, -, -, hnn, hz, -, -, -, -, hle, -⟩ := budget_properties
  have hy : S.projectedUnitValuation y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  by_contra hc
  push Not at hc
  by_cases hx : S.projectedUnitValuation x = 0
  · rw [hx, (hz 0).2 rfl] at hc
    exact hy ((hz _).1 (le_antisymm hc (hnn _)))
  · exact absurd (hle _ _ hy hx (by rw [S.real2, S.real2]) hc) (not_le.2 h)

theorem max_valuation_of_constant {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hb : ∀ i, w (b i) = m) : maxCoordValuation w b = m :=
  le_antisymm (Finset.sup_le fun i _ => (hb i).le)
    ((hb 0).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))

theorem weight_eq_one_of_constant {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hm : m ≠ 0) (hb : ∀ i, w (b i) = m) : wt w b = 1 := by
  obtain ⟨-, -, -, hnn, hz, -⟩ := budget_properties
  have hpos : 0 < dimExp m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  rw [wt, hb, hb, max_valuation_of_constant w b m hb, Real.mul_rpow hpos.le hpos.le, ← Real.rpow_add hpos,
    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
  exact div_self (Real.rpow_pos_of_pos hpos _).ne'

theorem lam_exchange_of_denoms_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (swapPairs3 u) = -lam D u := by
  have h := D.leibniz (u 1 / u 3) (u 3 / u 1)
  rw [show u 1 / u 3 * (u 3 / u 1) = 1 by field_simp, Derivation.map_one_eq_zero, smul_eq_mul,
    smul_eq_mul] at h
  have e1 : swapPairs3 u 1 = u 3 := rfl
  have hValFactor : swapPairs3 u 3 = u 1 := rfl
  simp only [lam, logDeriv2]
  rw [e1, hValFactor]
  rw [div_eq_mul_inv, div_eq_mul_inv (D (u 1 / u 3)), inv_div, inv_div]
  linear_combination -h

theorem all_maximal_of_symmetry_small_sum {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0)
    (hNormEq45 : S.projectedUnitValuation (u 0 + u 1) < maxCoordValuation S.projectedUnitValuation u) (hM : HasNonconstantReduction u S) : ∀ i, S.projectedUnitValuation (u i) = maxCoordValuation S.projectedUnitValuation u := by
  have h23 : S.projectedUnitValuation (u 2 + u 3) < maxCoordValuation S.projectedUnitValuation u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      rw [Fin.sum_univ_four] at hs
      linear_combination hs
    rw [e, Valuation.map_neg]
    exact hNormEq45
  have pair : ∀ a b : F, S.projectedUnitValuation (a + b) < maxCoordValuation S.projectedUnitValuation u → S.projectedUnitValuation a = maxCoordValuation S.projectedUnitValuation u →
      S.projectedUnitValuation b = maxCoordValuation S.projectedUnitValuation u := by
    intro a b hab ha
    have e : b = (a + b) + -a := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, ha]),
      Valuation.map_neg, ha]
  by_contra hNonzero
  push Not at hNonzero
  obtain ⟨k, hk⟩ := hNonzero
  have key : (S.projectedUnitValuation (u 0) = maxCoordValuation S.projectedUnitValuation u ∨ S.projectedUnitValuation (u 1) = maxCoordValuation S.projectedUnitValuation u) →
      (S.projectedUnitValuation (u 2) = maxCoordValuation S.projectedUnitValuation u ∨ S.projectedUnitValuation (u 3) = maxCoordValuation S.projectedUnitValuation u) → False := by
    intro h1 h2
    have a0 : S.projectedUnitValuation (u 0) = maxCoordValuation S.projectedUnitValuation u := h1.elim id (pair _ _ (by rwa [add_comm]))
    have a1 : S.projectedUnitValuation (u 1) = maxCoordValuation S.projectedUnitValuation u := pair _ _ hNormEq45 a0
    have a2 : S.projectedUnitValuation (u 2) = maxCoordValuation S.projectedUnitValuation u := h2.elim id (pair _ _ (by rwa [add_comm]))
    have a3 : S.projectedUnitValuation (u 3) = maxCoordValuation S.projectedUnitValuation u := pair _ _ h23 a2
    fin_cases k
    all_goals first | exact hk a0 | exact hk a1 | exact hk a2 | exact hk a3
  obtain ⟨i, j, hi, hj⟩ := hM
  suffices hc : ∃ c : K, S.projectedUnitValuation (u j / u i - algebraMap K F c) < 1 by
    obtain ⟨c, hc⟩ := hc
    exact hj c hc
  have hNormNeZero8 : maxCoordValuation S.projectedUnitValuation u ≠ 0 := by
    rw [← hi]
    exact (Valuation.ne_zero_iff _).2 (hu i)
  have hlt : ∀ x : F, S.projectedUnitValuation x < maxCoordValuation S.projectedUnitValuation u → S.projectedUnitValuation (x / u i) < 1 := by
    intro x hx
    rw [Valuation.map_div, hi, div_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm hNormNeZero8))]
    exact hx
  by_cases hjn : S.projectedUnitValuation (u j) = maxCoordValuation S.projectedUnitValuation u
  · by_cases hij : j = i
    · subst hij
      refine ⟨1, ?_⟩
      rw [div_self (hu j), map_one, sub_self, Valuation.map_zero]
      exact zero_lt_one
    · refine ⟨-1, ?_⟩
      have hsum : S.projectedUnitValuation (u j + u i) < maxCoordValuation S.projectedUnitValuation u := by
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd rfl hij
          | exact hNormEq45
          | exact h23
          | (rw [add_comm]; exact hNormEq45)
          | (rw [add_comm]; exact h23)
          | exact (key (Or.inl hi) (Or.inl hjn)).elim
          | exact (key (Or.inl hi) (Or.inr hjn)).elim
          | exact (key (Or.inr hi) (Or.inl hjn)).elim
          | exact (key (Or.inr hi) (Or.inr hjn)).elim
          | exact (key (Or.inl hjn) (Or.inl hi)).elim
          | exact (key (Or.inl hjn) (Or.inr hi)).elim
          | exact (key (Or.inr hjn) (Or.inl hi)).elim
          | exact (key (Or.inr hjn) (Or.inr hi)).elim
      have e : u j / u i - algebraMap K F (-1) = (u j + u i) / u i := by
        rw [map_neg, map_one]
        field_simp [hu i]
        ring
      rw [e]
      exact hlt _ hsum
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact hlt _ (lt_of_le_of_ne (Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ j))
      hjn)

theorem point_y_value_of_equal_valuations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (δ : F → F) (b : Fin 4 → F) (m : Γ) (hm : m ≠ 0)
    (hb : ∀ i, S.projectedUnitValuation (b i) = m) :
    secondaryOrder (hTripleLeQuadruple D S.projectedUnitValuation δ b) = 0 ∧ dimExp (hTripleLeQuadruple D S.projectedUnitValuation δ b) = dimExp (S.projectedUnitValuation (mixedQuadraticCorrection D δ b 0)) ^ 4 := by
  obtain ⟨hmul, hBudgetOne2, hBudgetDiv, hnn, hz, -⟩ := budget_properties
  have hpos : 0 < dimExp m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  have hc : ¬ S.projectedUnitValuation (b 0) < S.projectedUnitValuation (b 1) := by rw [hb, hb]; exact lt_irrefl _
  have hnA := max_valuation_of_constant S.projectedUnitValuation b m hb
  refine ⟨?_, ?_⟩
  · unfold hTripleLeQuadruple
    rw [hnA, ← hb 0, ← map_pow, ← Valuation.map_div]
    exact S.real2 _
  · unfold hTripleLeQuadruple
    rw [if_neg hc, hnA, hBudgetOne2, hBudgetDiv, map_mul, map_mul, map_pow, hmul, hmul, hBudgetDiv, hb 0, hb 1]
    field_simp

theorem lower_bound_of_label_symmetry (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (L Θ : Γ)
    (hN : ArithmeticCore.QuadrilateralBound.UniformValuationHypotheses u S L Θ) (hDataZ : ArithmeticCore.QuadrilateralBound.UniformFourthPowerBound u S Θ) :
    HasNonconstantReduction u S → S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ maxSwappedBound D S.projectedUnitValuation S.δ0 u := by
  intro hM
  have hNorm := hN
  obtain ⟨-, -, hThetaNeZero7, hThetaOrderZero2, hThetaLtOne4, ⟨-, hNormEq45, hDerivBound19, -⟩, -⟩ := hNorm
  obtain ⟨hmul, -, hBudgetDiv, hnn, hz, -, -, hmax, -, hle, -, habs, hap, -⟩ := budget_properties
  obtain ⟨hAbsMul, hna, hNormRatioOne⟩ := habs F S.projectedUnitValuation
  have hImportedBound := all_maximal_of_symmetry_small_sum S u hu.eq hu.ne hNormEq45 hM
  have hReindexMax : ∀ i, S.projectedUnitValuation (swapPairs3 u i) = maxCoordValuation S.projectedUnitValuation u := by
    intro i
    fin_cases i <;> simp [swapPairs3, hImportedBound]
  have hRangeAux6 : orderWithinPairs S.projectedUnitValuation u = u := by simp [orderWithinPairs, hImportedBound]
  have hExchangeSorted : orderWithinPairs S.projectedUnitValuation (swapPairs3 u) = swapPairs3 u := by simp [orderWithinPairs, hReindexMax]
  have hNormNeZero8 : maxCoordValuation S.projectedUnitValuation u ≠ 0 := by
    rw [← hImportedBound 0]
    exact (Valuation.ne_zero_iff _).2 (hu.ne 0)
  obtain ⟨hBudgetLeOne, hSqrtNonneg13, hSqrtLtOne, hParamSpec, hb⟩ := sorted_pair_contraction_bounds K F D u hu S L Θ hN hDataZ
  rw [hRangeAux6] at hb hDerivBound19
  obtain ⟨-, -, hEstU⟩ := hb u (by simp)
  obtain ⟨-, -, hEstReindex⟩ := hb (swapPairs3 u) (by simp)
  rw [weight_eq_one_of_constant S.projectedUnitValuation u _ hNormNeZero8 hImportedBound] at hEstU
  rw [weight_eq_one_of_constant S.projectedUnitValuation (swapPairs3 u) _ hNormNeZero8 hReindexMax] at hEstReindex
  obtain ⟨hLamSwap4, htA, -, -, -⟩ := hEstU
  obtain ⟨-, hTermEq15, hActionBound2, -, -⟩ := hEstReindex
  have hc' : ¬ dimExp (S.projectedUnitValuation (swapPairs3 u 0)) < dimExp (S.projectedUnitValuation (swapPairs3 u 1)) := by
    rw [hReindexMax, hReindexMax]
    exact lt_irrefl _
  simp only [one_mul] at htA hTermEq15 hActionBound2
  rw [if_neg hc'] at hActionBound2
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  obtain ⟨-, hsG, -, -, -, hMixBound⟩ := normalized_pair_budget_estimates D S.projectedUnitValuation S.δ0 u Θ hu.ne (hu.off 0 1 (by decide))
    hLamSwap4 h2 hThetaNeZero7 hThetaLtOne4 (two_ne_zero_of_char_zero_base K F) (by rw [hImportedBound, hImportedBound]) (hImportedBound 3) hDerivBound19 hThetaOrderZero2
  have hBudgetSizeNeZero : dimExp (maxCoordValuation S.projectedUnitValuation u) ≠ 0 := fun h => hNormNeZero8 ((hz _).1 h)
  have hSortedEstimate := hMixBound (base_budget_strict_mono S _ _ (by rw [hImportedBound 1]; exact hNormEq45))
  rw [hImportedBound 1, hImportedBound 3, div_self hBudgetSizeNeZero, Real.sqrt_one, mul_one] at hSortedEstimate
  have hWeighted : ApproximateDerivation hAbsMul S.δ0 := by
    have h := hap F S.projectedUnitValuation S.δ0 S.generatorPencil2
    rwa [show (fun g => dimExp (S.projectedUnitValuation g)) = ⇑hAbsMul from funext fun g => (hNormRatioOne g).symm] at h
  have hD := point_y_pair_exchange_error D hAbsMul hna S.δ0 hWeighted u hu.eq hu.ne (fun i => by rw [hNormRatioOne, hNormRatioOne, hImportedBound, hImportedBound])
    hLamSwap4
  simp only [← hNormRatioOne] at htA hTermEq15 hActionBound2 hsG hSortedEstimate hSqrtLtOne hParamSpec hBudgetLeOne
  set θ := Real.sqrt (dimExp Θ) with hThetaDef
  set κ := scaleMax (hAbsMul 2) θ with hKappa4
  have hKappaNonneg13 : 0 ≤ κ := le_trans hSqrtNonneg13.le (le_trans (le_max_right _ _) (le_max_left _ _))
  have hNormNonneg12 : 0 < hAbsMul 2 := hSqrtLtOne.2
  have hThetaLtOne5 : θ < 1 := hSqrtLtOne.1
  have hKappaThetaLt : κ * θ < 1 := by nlinarith
  have hKappaThetaLtTheta : κ * θ < θ := by nlinarith
  have hneg : ∀ x, hAbsMul (-x) = hAbsMul x := fun x => AbsoluteValue.map_neg hAbsMul x
  have hsub : ∀ x y r, hAbsMul x ≤ r → hAbsMul y ≤ r → hAbsMul (x - y) ≤ r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans (max_le hx (by rwa [hneg]))
  have hSubLt : ∀ x y r, hAbsMul x < r → hAbsMul y < r → hAbsMul (x - y) < r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans_lt (max_lt hx (by rwa [hneg]))
  have hDerivBound : hAbsMul (D (normalizedLogDerivRatio D (swapPairs3 u)) / lam D u) ≤ κ * θ := by
    have e : D (normalizedLogDerivRatio D (swapPairs3 u)) / lam D u =
        -(quadraticCorrection2 D (swapPairs3 u) 1 - normalizedLogDerivRatio D (swapPairs3 u) - normalizedLogDerivRatio D (swapPairs3 u) ^ 2) := by
      rw [quadraticCorrection2, lam_exchange_of_denoms_ne_zero D u (hu.ne 1) (hu.ne 3), div_neg]
      ring
    rw [e, hneg]
    refine hsub _ _ _ (hsub _ _ _ hActionBound2 hTermEq15) ?_
    rw [AbsoluteValue.map_pow]
    nlinarith [hAbsMul.nonneg (normalizedLogDerivRatio D (swapPairs3 u))]
  have hU : hAbsMul (u 1 / u 3) = 1 := by
    rw [map_div₀, hNormRatioOne, hNormRatioOne, hImportedBound, hImportedBound, div_self hBudgetSizeNeZero]
  have hc1 : hAbsMul (1 + normalizedLogDerivRatio D u + normalizedLogDerivRatio D (swapPairs3 u)) = 1 := by
    have hTermSumLt : hAbsMul (normalizedLogDerivRatio D u + normalizedLogDerivRatio D (swapPairs3 u)) < hAbsMul 1 := by
      rw [AbsoluteValue.map_one]
      exact lt_of_le_of_lt ((hna _ _).trans (max_le htA hTermEq15)) hKappaThetaLt
    rw [add_assoc, IsNonarchimedean.add_eq_left_of_lt hneg hTermSumLt hna, AbsoluteValue.map_one]
  set Y := mixedQuadraticCorrection D S.δ0 u 0 with hYDef
  set Y' := mixedQuadraticCorrection D S.δ0 (swapPairs3 u) 0 with hYPrimeDef
  set M := logCorrectedDelta D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3) with hMDef
  have hY : hAbsMul 2 * θ ≤ max (hAbsMul Y) (hAbsMul Y') := by
    by_contra hcon
    push Not at hcon
    have hLtLeft := lt_of_le_of_lt (le_max_left _ _) hcon
    have hLtRight := lt_of_le_of_lt (le_max_right _ _) hcon
    have e : (1 + normalizedLogDerivRatio D u + normalizedLogDerivRatio D (swapPairs3 u)) * M =
        u 1 / u 3 * Y - Y' - (u 0 + u 1) / u 3 * (Y + Y') -
          (u 1 / u 3 * Y - Y' - (1 + normalizedLogDerivRatio D u + normalizedLogDerivRatio D (swapPairs3 u)) * M -
            (u 0 + u 1) / u 3 * (Y + Y')) := by ring
    have hlt : hAbsMul ((1 + normalizedLogDerivRatio D u + normalizedLogDerivRatio D (swapPairs3 u)) * M) < hAbsMul 2 * θ := by
      rw [e]
      refine hSubLt _ _ _ (hSubLt _ _ _ (hSubLt _ _ _ ?_ hLtRight) ?_) ?_
      · rw [AbsoluteValue.map_mul, hU, one_mul]
        exact hLtLeft
      · rw [AbsoluteValue.map_mul]
        have h3 : hAbsMul (Y + Y') < hAbsMul 2 * θ := (hna _ _).trans_lt (max_lt hLtLeft hLtRight)
        have hs1 : hAbsMul ((u 0 + u 1) / u 3) ≤ 1 := hsG.trans hKappaThetaLt.le
        calc _ ≤ 1 * hAbsMul (Y + Y') := mul_le_mul_of_nonneg_right hs1 (hAbsMul.nonneg _)
          _ < _ := by rw [one_mul]; exact h3
      · refine hD.trans_lt (mul_lt_mul_of_pos_left ?_ hNormNonneg12)
        exact (max_le (max_le htA hTermEq15) (max_le hsG hDerivBound)).trans_lt hKappaThetaLtTheta
    rw [AbsoluteValue.map_mul, hc1, one_mul, hSortedEstimate] at hlt
    exact lt_irrefl _ hlt
  have hEstAux := point_y_value_of_equal_valuations D S S.δ0 u _ hNormNeZero8 hImportedBound
  have hya := point_y_value_of_equal_valuations D S S.δ0 (swapPairs3 u) _ hNormNeZero8 hReindexMax
  have hMaxEq2 : maxSwappedBound D S.projectedUnitValuation S.δ0 u = max (hTripleLeQuadruple D S.projectedUnitValuation S.δ0 u) (hTripleLeQuadruple D S.projectedUnitValuation S.δ0 (swapPairs3 u)) := by
    simp only [maxSwappedBound, orderedDeltaFourthPowerValue, hRangeAux6, hExchangeSorted]
  have hNonneg78 : 0 ≤ hAbsMul 2 * θ := mul_nonneg hNormNonneg12.le hSqrtNonneg13.le
  have hCoordLower : (hAbsMul 2 * θ) ^ 4 ≤ dimExp (maxSwappedBound D S.projectedUnitValuation S.δ0 u) := by
    rw [hMaxEq2, hmax, hEstAux.2, hya.2, ← hNormRatioOne, ← hNormRatioOne]
    rcases le_max_iff.1 hY with h | h
    · exact (pow_le_pow_left₀ hNonneg78 h 4).trans (le_max_left _ _)
    · exact (pow_le_pow_left₀ hNonneg78 h 4).trans (le_max_right _ _)
  have hBudgetEq : dimExp (S.projectedUnitValuation 2 ^ 4 * Θ ^ 2) = (hAbsMul 2 * θ) ^ 4 := by
    rw [hmul, hBudgetDiv, hBudgetDiv, ← hNormRatioOne, mul_pow, show θ ^ 4 = (θ ^ 2) ^ 2 by ring, hThetaDef,
      Real.sq_sqrt (hnn Θ)]
  have hTwoThetaPowPos : 0 < (hAbsMul 2 * θ) ^ 4 := pow_pos (mul_pos hNormNonneg12 hSqrtNonneg13) 4
  have hProdNeZero14 : S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at hBudgetEq
    linarith
  have hNeZero : maxSwappedBound D S.projectedUnitValuation S.δ0 u ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at hCoordLower
    linarith
  have hZeroEq : secondaryOrder (S.projectedUnitValuation 2 ^ 4 * Θ ^ 2) = 0 := by
    have hTwoNeZero10 : S.projectedUnitValuation 2 ^ 4 ≠ 0 := left_ne_zero_of_mul hProdNeZero14
    rw [valuation_order_mul17 _ _ hTwoNeZero10 (pow_ne_zero _ hThetaNeZero7), ← map_pow, S.real2, pow_two,
      valuation_order_mul17 _ _ hThetaNeZero7 hThetaNeZero7, hThetaOrderZero2]
    rfl
  have hCoordOrdZero : secondaryOrder (maxSwappedBound D S.projectedUnitValuation S.δ0 u) = 0 := by
    rw [hMaxEq2]
    rcases max_choice (hTripleLeQuadruple D S.projectedUnitValuation S.δ0 u) (hTripleLeQuadruple D S.projectedUnitValuation S.δ0 (swapPairs3 u)) with h | h <;> rw [h]
    · exact hEstAux.1
    · exact hya.1
  exact hle _ _ hProdNeZero14 hNeZero (by rw [hZeroEq, hCoordOrdZero]) (hBudgetEq ▸ hCoordLower)

theorem weighted_max_eq_of_unit_error {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x x0 ε : F) (ω M : ℝ) (hω : 0 ≤ ω) (hε : N ε = 1) (h : ω * N (x - ε * x0) ≤ M) :
    max (ω * N x) M = max (ω * N x0) M := by
  have h0 : N (ε * x0) = N x0 := by rw [N.map_mul, hε, one_mul]
  have h1 : N x ≤ max (N (x - ε * x0)) (N x0) := by
    have := hN (x - ε * x0) (ε * x0)
    rwa [sub_add_cancel, h0] at this
  have h2 : N x0 ≤ max (N (x - ε * x0)) (N x) := by
    have := hN (ε * x0 - x) x
    rwa [sub_add_cancel, h0, N.map_sub] at this
  apply le_antisymm
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h1 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h2 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)

theorem abs_seven_eq_one {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N 7 = 1 := by
  have hMulLe33 : N 8 < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ (N.nonneg 2) h2 (by norm_num)
  have ha := hN 7 (-8)
  have hb := hN 8 (-1)
  have e1 : (7 : F) + -8 = -1 := by norm_num
  have e2 : (8 : F) + -1 = 7 := by norm_num
  rw [e1] at ha
  rw [e2] at hb
  simp only [AbsoluteValue.map_neg, AbsoluteValue.map_one] at ha hb
  apply le_antisymm (hb.trans (max_le hMulLe33.le le_rfl))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem abs_one_add_small {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x : F) (hx : N x < 1) : N (1 + x) = 1 := by
  have ha := hN (1 + x) (-x)
  have hb := hN 1 x
  rw [add_neg_cancel_right, N.map_neg, N.map_one] at ha
  rw [N.map_one] at hb
  apply le_antisymm (hb.trans (max_le le_rfl hx.le))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem weighted_error_le_contraction (e X t θ κ ω M : ℝ) (hω : 0 ≤ ω) (ht : 0 ≤ t) (hκ : 0 ≤ κ)
    (he : e ≤ t * X) (hX : ω * X ≤ κ * θ) (hM : t * θ ≤ M) : ω * e ≤ κ * M := by
  calc ω * e ≤ ω * (t * X) := mul_le_mul_of_nonneg_left he hω
    _ = t * (ω * X) := by ring
    _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left hX ht
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM hκ

theorem weighted_abs_add_le {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (ω M : ℝ) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M := by
  rcases le_max_iff.mp (hN a b) with h | h
  · exact (mul_le_mul_of_nonneg_left h hω).trans ha
  · exact (mul_le_mul_of_nonneg_left h hω).trans hb

theorem log_deriv_mul7 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem point_y_max_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : ApproximateDerivation N δ)
    (hApproxDeriv : ApproximateDerivation N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (hNormEq45 : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (hBudgetLeOne : t < 1) (hθ : 0 < θ)
    (hSqrtLtOne : θ < 1 ∧ 0 < t) (hKappaNonneg13 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (hOmegaPrimeNonneg : 0 ≤ ω')
    (hS : BlockConditions N D δ b ω ω' t θ κ) (hS' : BlockConditions N D δ (swapPairs3 b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4)) (hπ : π = 1 ∨ (π = Equiv.swap 0 1 ∧ N (b 0) = N (b 1))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) :
    max (ω * N (mixedQuadraticCorrection D δ' (b ∘ π) c)) (κ * pointHeightMax N D δ b ω ω' t θ) =
      max (ω * N (mixedQuadraticCorrection D δ b (pointYCoefficient N b))) (κ * pointHeightMax N D δ b ω ω' t θ) := by
  obtain ⟨hl, htA, hActionEq5, hSCondition, -⟩ := hS
  obtain ⟨φ, hφ⟩ := hφ
  have hMixed := (mixed_derivation_estimates D N hN δ hδ).2.2.2.2.2.1 δ' φ
  have hNormNonneg12 : 0 ≤ t := by rw [← ht]; exact N.nonneg 2
  have h7 : N 7 = 1 := abs_seven_eq_one N hN (by rw [ht]; exact hBudgetLeOne)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · rw [map_div₀, N.map_one, h7]; norm_num
    · rw [N.map_zero]; norm_num
  have hTThetaLe : t * θ ≤ pointHeightMax N D δ b ω ω' t θ := le_max_left _ _
  have hTransfer70 : ∀ e X : ℝ, e ≤ t * X → ω * X ≤ κ * θ → ω * e ≤ κ * pointHeightMax N D δ b ω ω' t θ :=
    fun e X he hX => weighted_error_le_contraction e X t θ κ ω _ hω hNormNonneg12 hKappaNonneg13 he hX hTThetaLe
  have hmax : ∀ A B : ℝ, ω * A ≤ κ * θ → ω * B ≤ κ * θ → ω * max A B ≤ κ * θ := by
    intro A B hA hB
    rw [mul_max_of_nonneg _ _ hω]
    exact max_le hA hB
  rcases lt_or_eq_of_le hNormEq45 with hlt | heq
  · have hPiOne2 : π = 1 := by
      rcases hπ with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    have hCEq : c = 1 / 7 := by
      rcases hc with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    subst hPiOne2 hCEq
    rw [if_pos hlt] at hActionEq5
    have hPointYEq2 : pointYCoefficient N b = 1 / 7 := by unfold pointYCoefficient; rw [if_pos hlt]
    rw [Equiv.Perm.coe_one, Function.comp_id, hPointYEq2]
    apply weighted_max_eq_of_unit_error N hN _ _ 1 ω _ hω N.map_one
    rw [one_mul]
    have hB := hMixed b (1 / 7) hφ hb hl hc1
    rw [ht] at hB
    exact hTransfer70 _ _ hB (hmax _ _ htA hActionEq5)
  obtain ⟨hTermLtOne, hEqAux⟩ := hSCondition heq
  rw [if_neg (not_lt.mpr heq.ge)] at hActionEq5
  have hPointYEq2 : pointYCoefficient N b = 0 := by unfold pointYCoefficient; rw [if_neg (not_lt.mpr heq.ge)]
  have hNormSqLe6 : N (normalizedLogDerivRatio D b ^ 2) ≤ N (normalizedLogDerivRatio D b) := by
    rw [map_pow]; nlinarith [N.nonneg (normalizedLogDerivRatio D b)]
  have hSubOneLe : ∀ c : F, N c ≤ 1 → N (c - 1) ≤ 1 := by
    intro c hc
    have := hN c (-1)
    rw [← sub_eq_add_neg, N.map_neg, N.map_one] at this
    exact this.trans (max_le hc le_rfl)
  have hMatrixNormBound2 : ∀ c : F, N c ≤ 1 → ω * N (quadraticCorrection2 D b c) ≤ κ * θ := by
    intro c hc
    have e : quadraticCorrection2 D b c = quadraticCorrection2 D b 1 + (c - 1) * normalizedLogDerivRatio D b ^ 2 := by unfold quadraticCorrection2; ring
    rw [e]
    have h1 : N ((c - 1) * normalizedLogDerivRatio D b ^ 2) ≤ N (normalizedLogDerivRatio D b) := by
      rw [N.map_mul]
      calc N (c - 1) * N (normalizedLogDerivRatio D b ^ 2) ≤ 1 * N (normalizedLogDerivRatio D b ^ 2) :=
            mul_le_mul_of_nonneg_right (hSubOneLe c hc) (N.nonneg _)
        _ ≤ N (normalizedLogDerivRatio D b) := by rw [one_mul]; exact hNormSqLe6
    calc ω * N (quadraticCorrection2 D b 1 + (c - 1) * normalizedLogDerivRatio D b ^ 2)
        ≤ ω * max (N (quadraticCorrection2 D b 1)) (N (normalizedLogDerivRatio D b)) :=
          mul_le_mul_of_nonneg_left ((hN _ _).trans (max_le_max le_rfl h1)) hω
      _ ≤ κ * θ := hmax _ _ hActionEq5 htA
  rw [hPointYEq2]
  rcases hπ with hPiOne2 | ⟨hPiSurj, -⟩
  · subst hPiOne2
    rw [Equiv.Perm.coe_one, Function.comp_id]
    apply weighted_max_eq_of_unit_error N hN _ _ 1 ω _ hω N.map_one
    have e : mixedQuadraticCorrection D δ' b c - 1 * mixedQuadraticCorrection D δ b 0 =
        (mixedQuadraticCorrection D δ' b c - mixedQuadraticCorrection D δ b c) + c * normalizedLogDerivRatio D b * (2 * normalizedHalfSymbol D δ b) := by unfold mixedQuadraticCorrection; ring
    rw [e]
    apply weighted_abs_add_le N hN _ _ ω _ hω
    · have hB := hMixed b c hφ hb hl hc1
      rw [ht] at hB
      exact hTransfer70 _ _ hB (hmax _ _ htA (hMatrixNormBound2 c hc1))
    · apply hTransfer70 _ (N (normalizedLogDerivRatio D b)) _ htA
      rw [N.map_mul (c * normalizedLogDerivRatio D b), N.map_mul c]
      have := mul_le_mul (mul_le_mul_of_nonneg_right hc1 (N.nonneg (normalizedLogDerivRatio D b))) hEqAux
        (N.nonneg _) (mul_nonneg zero_le_one (N.nonneg _))
      calc N c * N (normalizedLogDerivRatio D b) * N (2 * normalizedHalfSymbol D δ b) ≤ 1 * N (normalizedLogDerivRatio D b) * t := this
        _ = t * N (normalizedLogDerivRatio D b) := by ring
  · subst hPiSurj
    have hu1 : N (1 + normalizedLogDerivRatio D b) = 1 := abs_one_add_small N hN _ hTermLtOne
    have h1t : 1 + normalizedLogDerivRatio D b ≠ 0 := by
      intro h; rw [h, N.map_zero] at hu1; norm_num at hu1
    obtain ⟨hQuadLeft, hQuadRight⟩ := (quadrilateral_permutation_formulas D δ b c hb hl).2.1 h1t
    have hb' : ∀ i, (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) i ≠ 0 := fun i => hb _
    have hl' : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) ≠ 0 := by
      have e1 : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 1 = b 0 := by simp
      have hValFactor : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 3 = b 3 := by
        simp [Equiv.swap_apply_of_ne_of_ne]
      have hLamSwap4 : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) = logDeriv2 D (b 0 / b 3) := by
        unfold lam; rw [e1, hValFactor]
      have hq : b 0 / b 3 = b 0 / b 1 * (b 1 / b 3) := by
        field_simp [hb 1, hb 3]
      have hBlockEqTerm : logDeriv2 D (b 0 / b 1) = normalizedLogDerivRatio D b * lam D b := by
        unfold normalizedLogDerivRatio; rw [div_mul_cancel₀ _ hl]
      rw [hLamSwap4, hq, log_deriv_mul7 D _ _ (div_ne_zero (hb 0) (hb 1)) (div_ne_zero (hb 1) (hb 3)),
        hBlockEqTerm]
      change normalizedLogDerivRatio D b * lam D b + lam D b ≠ 0
      have e : normalizedLogDerivRatio D b * lam D b + lam D b = lam D b * (1 + normalizedLogDerivRatio D b) := by ring
      rw [e]
      exact mul_ne_zero hl h1t
    have hTermEq15 : ω * N (normalizedLogDerivRatio D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1))) ≤ κ * θ := by
      rw [hQuadLeft, N.map_neg, map_div₀, hu1, div_one]; exact htA
    have hActionBound2 : ω * N (quadraticCorrection2 D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) ≤ κ * θ := by
      rw [hQuadRight]
      have h1 : N (-(quadraticCorrection2 D b 1 / (1 + normalizedLogDerivRatio D b) ^ 3)) = N (quadraticCorrection2 D b 1) := by
        rw [N.map_neg, map_div₀, map_pow, hu1, one_pow, div_one]
      have h2 : N ((c - 1) * (normalizedLogDerivRatio D b / (1 + normalizedLogDerivRatio D b)) ^ 2) ≤ N (normalizedLogDerivRatio D b) := by
        rw [div_pow, N.map_mul, map_div₀, map_pow N (1 + normalizedLogDerivRatio D b) 2, hu1, one_pow, div_one]
        calc N (c - 1) * N (normalizedLogDerivRatio D b ^ 2) ≤ 1 * N (normalizedLogDerivRatio D b ^ 2) :=
              mul_le_mul_of_nonneg_right (hSubOneLe c hc1) (N.nonneg _)
          _ ≤ N (normalizedLogDerivRatio D b) := by rw [one_mul]; exact hNormSqLe6
      calc ω * N (-(quadraticCorrection2 D b 1 / (1 + normalizedLogDerivRatio D b) ^ 3) + (c - 1) * (normalizedLogDerivRatio D b / (1 + normalizedLogDerivRatio D b)) ^ 2)
          ≤ ω * max (N (quadraticCorrection2 D b 1)) (N (normalizedLogDerivRatio D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [h1]; exact max_le_max le_rfl h2)) hω
        _ ≤ κ * θ := hmax _ _ hActionEq5 htA
    have hDerivTermBound2 : ω * N (D (normalizedLogDerivRatio D b) / lam D b) ≤ κ * θ := by
      have e : D (normalizedLogDerivRatio D b) / lam D b = quadraticCorrection2 D b 0 + -normalizedLogDerivRatio D b := by unfold quadraticCorrection2; ring
      rw [e]
      calc ω * N (quadraticCorrection2 D b 0 + -normalizedLogDerivRatio D b) ≤ ω * max (N (quadraticCorrection2 D b 0)) (N (normalizedLogDerivRatio D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [N.map_neg])) hω
        _ ≤ κ * θ := hmax _ _ (hMatrixNormBound2 0 (by rw [N.map_zero]; norm_num)) htA
    have hε : N (-1 / (1 + normalizedLogDerivRatio D b) ^ 2) = 1 := by
      rw [map_div₀, N.map_neg, N.map_one, map_pow, hu1]; norm_num
    have hE := point_y_swap_first_error D N hN δ hδ b 0 c hb hl hTermLtOne hc1 (by nlinarith)
    have hB := hMixed _ c hφ hb' hl' hc1
    rw [ht] at hE hB
    apply weighted_max_eq_of_unit_error N hN _ _ (-1 / (1 + normalizedLogDerivRatio D b) ^ 2) ω _ hω hε
    have e : mixedQuadraticCorrection D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - -1 / (1 + normalizedLogDerivRatio D b) ^ 2 * mixedQuadraticCorrection D δ b 0 =
        (mixedQuadraticCorrection D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - mixedQuadraticCorrection D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) +
        (mixedQuadraticCorrection D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c +
          (mixedQuadraticCorrection D δ b 0 - 2 * normalizedHalfSymbol D δ b * (D (normalizedLogDerivRatio D b) / (lam D b * (1 + normalizedLogDerivRatio D b)) + (0 + c) * normalizedLogDerivRatio D b)) /
            (1 + normalizedLogDerivRatio D b) ^ 2) +
        2 * normalizedHalfSymbol D δ b * (D (normalizedLogDerivRatio D b) / (lam D b * (1 + normalizedLogDerivRatio D b)) + (0 + c) * normalizedLogDerivRatio D b) /
          (1 + normalizedLogDerivRatio D b) ^ 2 := by
      ring
    rw [e]
    apply weighted_abs_add_le N hN _ _ ω _ hω
    apply weighted_abs_add_le N hN _ _ ω _ hω
    · exact hTransfer70 _ _ hB (hmax _ _ hTermEq15 hActionBound2)
    · exact hTransfer70 _ _ hE (hmax _ _ htA hActionBound2)
    · apply hTransfer70 _ (max (N (D (normalizedLogDerivRatio D b) / lam D b)) (N (normalizedLogDerivRatio D b))) _ (hmax _ _ hDerivTermBound2 htA)
      rw [map_div₀, map_pow, hu1, one_pow, div_one, N.map_mul]
      have hX : N (D (normalizedLogDerivRatio D b) / (lam D b * (1 + normalizedLogDerivRatio D b)) + (0 + c) * normalizedLogDerivRatio D b) ≤
          max (N (D (normalizedLogDerivRatio D b) / lam D b)) (N (normalizedLogDerivRatio D b)) := by
        refine (hN _ _).trans (max_le_max ?_ ?_)
        · rw [← div_div, map_div₀, hu1, div_one]
        · rw [zero_add, N.map_mul]
          calc N c * N (normalizedLogDerivRatio D b) ≤ 1 * N (normalizedLogDerivRatio D b) :=
                mul_le_mul_of_nonneg_right hc1 (N.nonneg _)
            _ = N (normalizedLogDerivRatio D b) := one_mul _
      exact mul_le_mul hEqAux hX (N.nonneg _) hNormNonneg12

theorem weighted_max_eq_of_sub_le {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (x y : F) (hω : 0 ≤ ω) (h : ω * N (x - y) ≤ M) :
    max (ω * N x) M = max (ω * N y) M := by
  have h1 : N x ≤ max (N y) (N (x - y)) := by
    have := hN y (x - y); rwa [add_sub_cancel] at this
  have h2 : N y ≤ max (N x) (N (x - y)) := by
    have := hN x (-(x - y)); rwa [neg_sub, add_sub_cancel, AbsoluteValue.map_sub] at this
  have hXLeMax : ω * N x ≤ max (ω * N y) M :=
    (mul_le_mul_of_nonneg_left h1 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  have hYLeMax : ω * N y ≤ max (ω * N x) M :=
    (mul_le_mul_of_nonneg_left h2 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  apply le_antisymm
  · exact max_le hXLeMax (le_max_right _ _)
  · exact max_le hYLeMax (le_max_right _ _)

theorem weighted_add_le {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M :=
  (mul_le_mul_of_nonneg_left (hN a b) hω).trans (by
    rw [mul_max_of_nonneg _ _ hω]; exact max_le ha hb)

theorem weighted_sub_le {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a - b) ≤ M := by
  rw [sub_eq_add_neg]
  exact weighted_add_le N hN ω M a (-b) hω ha (by rwa [AbsoluteValue.map_neg])

theorem abs_one_sub_add_small {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (s : F) (hs : N s < 1) : N (1 - s) = 1 ∧ N (1 + s) = 1 := by
  have key : ∀ r : F, N r < 1 → N (1 + r) = 1 := by
    intro r hr
    have a1 : N (1 + r) ≤ 1 := (hN 1 r).trans (by rw [map_one]; exact max_le le_rfl hr.le)
    have a2 : (1 : ℝ) ≤ max (N (1 + r)) (N r) := by
      have := hN (1 + r) (-r)
      rwa [add_neg_cancel_right, map_one, AbsoluteValue.map_neg] at this
    rcases le_max_iff.mp a2 with h | h
    · exact le_antisymm a1 h
    · exact absurd h (not_le.mpr hr)
  refine ⟨?_, key s hs⟩
  rw [sub_eq_add_neg]; exact key (-s) (by rwa [AbsoluteValue.map_neg])

theorem abs_one_div_seven {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N (1 / 7) = 1 := by
  have hMulLe33 : N (2 * 2 * 2) < 1 := by
    rw [map_mul, map_mul]
    have := N.nonneg 2
    nlinarith [mul_le_mul_of_nonneg_left h2.le this]
  have h7 : N 7 = 1 := by
    have e : (7 : F) = -(1 - 2 * 2 * 2) := by norm_num
    rw [e, AbsoluteValue.map_neg]; exact (abs_one_sub_add_small N hN _ hMulLe33).1
  rw [map_div₀, map_one, h7, div_one]

theorem log_deriv_div5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  have h : D x = x / y * D y + y * D (x / y) := by
    have := D.leibniz (x / y) y
    rwa [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at this
  unfold logDeriv2
  rw [h]
  field_simp
  ring

theorem weighted_product_le_contraction {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω κ θ t M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (hKappaNonneg13 : 0 ≤ κ) (hθ : 0 < θ) (he : ω * N e ≤ κ * θ) (hf : N f ≤ t)
    (hM : t * θ ≤ M) : ω * N (e * f) ≤ κ * M := by
  rw [map_mul, ← mul_assoc]
  have h0 : 0 ≤ ω * N e := mul_nonneg hω (N.nonneg _)
  calc ω * N e * N f ≤ κ * θ * t := mul_le_mul he hf (N.nonneg _) (by positivity)
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM hKappaNonneg13

theorem weighted_product_le_of_le_one {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (he : ω * N e ≤ M) (hf : N f ≤ 1) : ω * N (e * f) ≤ M := by
  rw [map_mul, ← mul_assoc]
  calc ω * N e * N f ≤ ω * N e * 1 :=
        mul_le_mul_of_nonneg_left hf (mul_nonneg hω (N.nonneg _))
    _ = ω * N e := mul_one _
    _ ≤ M := he

theorem swap_last_coordinates {F : Type} (b : Fin 4 → F) :
    (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 ∧
    (b ∘ Equiv.swap (2 : Fin 4) 3) 2 = b 3 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem exchange_pairs_apply {F : Type} (b : Fin 4 → F) :
    swapPairs3 b 0 = b 2 ∧ swapPairs3 b 1 = b 3 ∧ swapPairs3 b 2 = b 0 ∧ swapPairs3 b 3 = b 1 := by
  simp [swapPairs3]

theorem twice_symbol_log_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * normalizedHalfSymbol D δ u = δ (u 0 / u 1) / (u 0 / u 1) - δ (u 1 / u 3) / (u 1 / u 3) * normalizedLogDerivRatio D u := by
  have hl' := hl
  unfold lam logDeriv2 at hl'
  unfold normalizedHalfSymbol halfSymbol symbol normalizedLogDerivRatio lam logDeriv2
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hD : D (u 1 / u 3) ≠ 0 := by
    intro h; apply hl'; rw [h, zero_div]
  field_simp

theorem swap_last_weighted_estimates {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : ApproximateDerivation N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hNormEq45 : N (b 0) ≤ N (b 1)) (t θ κ ω ω' : ℝ)
    (ht : N 2 = t) (hBudgetLeOne : t < 1) (hθ : 0 < θ) (hKappaNonneg13 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω)
    (hOmegaPrimeNonneg : 0 ≤ ω') (hS : BlockConditions N D δ b ω ω' t θ κ) (hS' : BlockConditions N D δ (swapPairs3 b) ω' ω t θ κ)
    (h23 : N (b 2) = N (b 3)) (c : F) (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1)))
    (h2 : (2 : F) ≠ 0) :
    lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = lam D b * (1 - logDeriv2 D (b 2 / b 3) / lam D b) ∧
    N (logDeriv2 D (b 2 / b 3) / lam D b) < 1 ∧
    normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) = normalizedLogDerivRatio D b / (1 - logDeriv2 D (b 2 / b 3) / lam D b) ∧
    (∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ) ∧
    ω * N (mixedQuadraticCorrection D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
      mixedQuadraticCorrection D δ b (pointYCoefficient N b) / (1 - logDeriv2 D (b 2 / b 3) / lam D b)) ≤ κ * pointHeightMax N D δ b ω ω' t θ := by
  obtain ⟨hl, hSt, hSPart3, hSPart4, hSumRelation⟩ := hS
  obtain ⟨-, hMapSpec, hSAux, hEqualNormSpec, -⟩ := hS'
  obtain ⟨hSumFirst2, hSumSecond2⟩ := hSumRelation h23
  have ac := exchange_pairs_apply b
  have hSwapLast := swap_last_coordinates b
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have hExchangeNorm01 : N (swapPairs3 b 0) = N (swapPairs3 b 1) := by rw [ac.1, ac.2.1, h23]
  have hExchangeLtOne := (hEqualNormSpec hExchangeNorm01).1
  have hL' : lam D (swapPairs3 b) = -lam D b := by
    unfold lam
    rw [ac.2.1, ac.2.2.2, log_deriv_div5 D _ _ (hb 3) (hb 1), log_deriv_div5 D _ _ (hb 1) (hb 3)]
    ring
  have hTermEq15 : normalizedLogDerivRatio D (swapPairs3 b) = -(logDeriv2 D (b 2 / b 3) / lam D b) := by
    unfold normalizedLogDerivRatio; rw [hL', ac.1, ac.2.1, div_neg]
  have hDerivQuotEq : D (logDeriv2 D (b 2 / b 3) / lam D b) / lam D b =
      quadraticCorrection2 D (swapPairs3 b) 1 + logDeriv2 D (b 2 / b 3) / lam D b - (logDeriv2 D (b 2 / b 3) / lam D b) ^ 2 := by
    unfold quadraticCorrection2; rw [hTermEq15, hL', map_neg, neg_div_neg_eq]; ring
  have hLamAux5 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - logDeriv2 D (b 2 / b 3) / lam D b) := by
    have e : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = logDeriv2 D (b 1 / b 2) := by
      unfold lam; rw [hSwapLast.2.1, hSwapLast.2.2.2]
    rw [e, mul_sub, mul_one, mul_div_cancel₀ _ hl, log_deriv_div5 D _ _ (hb 1) (hb 2)]
    unfold lam
    rw [log_deriv_div5 D _ _ (hb 1) (hb 3), log_deriv_div5 D _ _ (hb 2) (hb 3)]
    ring
  have hContractLe : t * θ ≤ pointHeightMax N D δ b ω ω' t θ := le_max_left _ _
  have hZero : pointYCoefficient N (swapPairs3 b) = 0 := by
    unfold pointYCoefficient; simp only [hExchangeNorm01, lt_self_iff_false, ↓reduceIte]
  have hPointYBound : ω' * N (mixedQuadraticCorrection D δ (swapPairs3 b) 0) ≤ pointHeightMax N D δ b ω ω' t θ := by
    unfold pointHeightMax; rw [hZero]; exact (le_max_right _ _).trans (le_max_right _ _)
  generalize hL : lam D b = L at *
  generalize hRatioEq21 : logDeriv2 D (b 2 / b 3) / L = shift20 at *
  generalize hT : normalizedLogDerivRatio D b = T at *
  have hAlphaLtOne : N shift20 < 1 := by rw [hTermEq15, AbsoluteValue.map_neg] at hExchangeLtOne; exact hExchangeLtOne
  obtain ⟨hu1, -⟩ := abs_one_sub_add_small N hN shift20 hAlphaLtOne
  have hNonzero : 1 - shift20 ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have hu2 : N ((1 - shift20) ^ 2) = 1 := by rw [map_pow, hu1, one_pow]
  have h7 := abs_one_div_seven N hN (ht ▸ hBudgetLeOne)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have hNormBound : ω' * N shift20 ≤ κ * θ := by
    have := hMapSpec; rwa [hTermEq15, AbsoluteValue.map_neg] at this
  have hAlphaSqBound : ω' * N (shift20 ^ 2) ≤ κ * θ := by
    rw [pow_two]; exact weighted_product_le_of_le_one N _ _ _ _ hOmegaPrimeNonneg hNormBound hAlphaLtOne.le
  have hz' : ω' * N (quadraticCorrection2 D (swapPairs3 b) 1) ≤ κ * θ := by
    have := hSAux; simp only [hExchangeNorm01, lt_self_iff_false, ↓reduceIte] at this; exact this
  have hDerivBound2 : ω' * N (D shift20 / L) ≤ κ * θ := by
    rw [hDerivQuotEq]
    exact weighted_sub_le N hN _ _ _ _ hOmegaPrimeNonneg (weighted_add_le N hN _ _ _ _ hOmegaPrimeNonneg hz' hNormBound) hAlphaSqBound
  have hSwapTerm : ∀ x, normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) = T / (1 - shift20) ∧
      quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) x =
        (quadraticCorrection2 D b x - T * shift20 + T * (D shift20 / L) / (1 - shift20)) / (1 - shift20) ^ 2 := by
    intro x
    have := (quadrilateral_permutation_formulas D δ b x hb (by rw [hL]; exact hl)).2.2.1
    rw [hL, hRatioEq21, hT] at this
    exact this hNonzero
  have hSwap23WeightedLe : ω * N (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
    rw [(hSwapTerm 0).1, map_div₀, hu1, div_one]; exact hSt
  have hzb : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) → ω * N (quadraticCorrection2 D b x) ≤ κ * θ := by
    intro x hx
    by_cases he : N (b 0) = N (b 1)
    · have hx1 : N x ≤ 1 := by
        rcases hx with rfl | ⟨-, h⟩
        · exact hc1
        · exact h
      have hActionEq6 := hSPart3
      simp only [he, lt_self_iff_false, ↓reduceIte] at hActionEq6
      have hTermLeOne2 := (hSPart4 he).1
      have e : quadraticCorrection2 D b x = quadraticCorrection2 D b 1 + T * ((x - 1) * T) := by unfold quadraticCorrection2; rw [hT]; ring
      rw [e]
      refine weighted_add_le N hN _ _ _ _ hω hActionEq6 (weighted_product_le_of_le_one N _ _ _ _ hω hSt ?_)
      rw [map_mul]
      have : N (x - 1) ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hx1 le_rfl)
      nlinarith [N.nonneg (x - 1), N.nonneg T]
    · have hx' : x = c := hx.resolve_right (fun h => he h.1)
      have hc' : c = 1 / 7 := hc.resolve_right (fun h => he h.2)
      have hlt : N (b 0) < N (b 1) := lt_of_le_of_ne hNormEq45 he
      have hActionEq6 := hSPart3
      simp only [hlt, ↓reduceIte] at hActionEq6
      rw [hx', hc']; exact hActionEq6
  have hActionBound3 : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ := by
    intro x hx
    rw [(hSwapTerm x).2, map_div₀, hu2, div_one]
    refine weighted_add_le N hN _ _ _ _ hω (weighted_sub_le N hN _ _ _ _ hω (hzb x hx)
      (weighted_product_le_of_le_one N _ _ _ _ hω hSt hAlphaLtOne.le)) ?_
    rw [mul_div_assoc, map_mul, map_div₀, hu1, div_one, ← mul_assoc]
    calc ω * N T * N (D shift20 / L) ≤ κ * ω' * N (D shift20 / L) :=
          mul_le_mul_of_nonneg_right hSumSecond2 (N.nonneg _)
      _ = κ * (ω' * N (D shift20 / L)) := by ring
      _ ≤ κ * (κ * θ) := mul_le_mul_of_nonneg_left hDerivBound2 hKappaNonneg13
      _ ≤ 1 * (κ * θ) := mul_le_mul_of_nonneg_right hκ.le (mul_nonneg hKappaNonneg13 hθ.le)
      _ = κ * θ := one_mul _
  have hF := point_y_swap_last_error D N hN δ hδ b c hb (by rw [hL]; exact hl) (by rw [hL, hRatioEq21]; exact hAlphaLtOne)
    hc1 h2
  rw [hL, hRatioEq21, hT] at hF
  have hLamSpec := (mixed_derivation_estimates D N hN δ hδ).2.2.2.2.2.2 b hb (by rw [hL]; exact hl)
  rw [hL, hRatioEq21] at hLamSpec
  have hMixBound : ω' * N (logCorrectedDelta D δ (b 1 / b 3) shift20) ≤ pointHeightMax N D δ b ω ω' t θ := by
    have e : logCorrectedDelta D δ (b 1 / b 3) shift20 =
        (logCorrectedDelta D δ (b 1 / b 3) shift20 + mixedQuadraticCorrection D δ (swapPairs3 b) 0) - mixedQuadraticCorrection D δ (swapPairs3 b) 0 := by ring
    rw [e]
    refine weighted_sub_le N hN _ _ _ _ hOmegaPrimeNonneg ?_ hPointYBound
    calc ω' * N (logCorrectedDelta D δ (b 1 / b 3) shift20 + mixedQuadraticCorrection D δ (swapPairs3 b) 0)
        ≤ ω' * (t * max (N shift20) (N (D shift20 / L))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left hLamSpec hOmegaPrimeNonneg
      _ = t * max (ω' * N shift20) (ω' * N (D shift20 / L)) := by
          rw [← mul_max_of_nonneg _ _ hOmegaPrimeNonneg]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le hNormBound hDerivBound2) t0
      _ ≤ t * θ := mul_le_mul_of_nonneg_left (by nlinarith) t0
      _ ≤ _ := hContractLe
  have hReindex13 : ω * N (T * logCorrectedDelta D δ (b 1 / b 3) shift20 / (1 - shift20) ^ 2) ≤
      κ * pointHeightMax N D δ b ω ω' t θ := by
    rw [map_div₀, hu2, div_one, map_mul, ← mul_assoc]
    calc ω * N T * N (logCorrectedDelta D δ (b 1 / b 3) shift20) ≤ κ * ω' * N (logCorrectedDelta D δ (b 1 / b 3) shift20) :=
          mul_le_mul_of_nonneg_right hSumSecond2 (N.nonneg _)
      _ = κ * (ω' * N (logCorrectedDelta D δ (b 1 / b 3) shift20)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMixBound hKappaNonneg13
  have hPointYDiff : ω * N (mixedQuadraticCorrection D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - mixedQuadraticCorrection D δ b c / (1 - shift20) -
        T * logCorrectedDelta D δ (b 1 / b 3) shift20 / (1 - shift20) ^ 2 -
        logCorrectedDelta D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * pointHeightMax N D δ b ω ω' t θ := by
    calc _ ≤ ω * (t * max (N T) (N (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left hF hω
      _ = t * max (ω * N T) (ω * N (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
          rw [← mul_max_of_nonneg _ _ hω]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le hSt (hActionBound3 c (Or.inl rfl))) t0
      _ = κ * (t * θ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hContractLe hKappaNonneg13
  have hlast : ω * N (logCorrectedDelta D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
      (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * pointHeightMax N D δ b ω ω' t θ := by
    rw [mul_comm (logCorrectedDelta D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
    exact weighted_product_le_contraction N ω κ θ t _ _ _ hω hKappaNonneg13 hθ
      (weighted_sub_le N hN _ _ _ _ hω (hActionBound3 c (Or.inl rfl)) hSwap23WeightedLe) hSumFirst2 hContractLe
  have hcc : ω * N ((mixedQuadraticCorrection D δ b c - mixedQuadraticCorrection D δ b (pointYCoefficient N b)) / (1 - shift20)) ≤
      κ * pointHeightMax N D δ b ω ω' t θ := by
    rw [map_div₀, hu1, div_one]
    unfold pointYCoefficient
    by_cases hlt : N (b 0) < N (b 1)
    · have hc' : c = 1 / 7 := hc.resolve_right (fun h => (ne_of_lt hlt) h.2)
      simp only [hlt, ↓reduceIte, hc', sub_self, map_zero, mul_zero]
      exact mul_nonneg hKappaNonneg13 (le_trans (mul_nonneg t0 hθ.le) hContractLe)
    · have he : N (b 0) = N (b 1) := le_antisymm hNormEq45 (not_lt.mp hlt)
      simp only [hlt, ↓reduceIte]
      have e : mixedQuadraticCorrection D δ b c - mixedQuadraticCorrection D δ b 0 = T * (c * (2 * normalizedHalfSymbol D δ b)) := by
        unfold mixedQuadraticCorrection; rw [hT]; ring
      rw [e]
      refine weighted_product_le_contraction N ω κ θ t _ _ _ hω hKappaNonneg13 hθ hSt ?_ hContractLe
      rw [map_mul]
      calc N c * N (2 * normalizedHalfSymbol D δ b) ≤ 1 * t := mul_le_mul hc1 (hSPart4 he).2 (N.nonneg _) zero_le_one
        _ = t := one_mul t
  refine ⟨hLamAux5, hAlphaLtOne, (hSwapTerm 0).1, hActionBound3, ?_⟩
  have e : mixedQuadraticCorrection D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - mixedQuadraticCorrection D δ b (pointYCoefficient N b) / (1 - shift20) =
      (mixedQuadraticCorrection D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - mixedQuadraticCorrection D δ b c / (1 - shift20) -
        T * logCorrectedDelta D δ (b 1 / b 3) shift20 / (1 - shift20) ^ 2 -
        logCorrectedDelta D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
      (mixedQuadraticCorrection D δ b c - mixedQuadraticCorrection D δ b (pointYCoefficient N b)) / (1 - shift20) +
      T * logCorrectedDelta D δ (b 1 / b 3) shift20 / (1 - shift20) ^ 2 +
      logCorrectedDelta D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
              (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c - normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
    ring
  rw [e]
  exact weighted_add_le N hN _ _ _ _ hω (weighted_add_le N hN _ _ _ _ hω
    (weighted_add_le N hN _ _ _ _ hω hPointYDiff hcc) hReindex13) hlast

theorem double_swap_odd_coordinates {F : Type} (b : Fin 4 → F) :
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 ∧
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem twice_symbol_swap_last_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : ApproximateDerivation N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (t : ℝ) (ht : N 2 = t) (hl : lam D b ≠ 0)
    (hLamNeZero5 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0)
    (hT : normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 - logDeriv2 D (b 2 / b 3) / lam D b) = normalizedLogDerivRatio D b)
    (hTermLeOne2 : N (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ 1) (hj : N (2 * normalizedHalfSymbol D δ b) ≤ t)
    (hm : N (logCorrectedDelta D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t) :
    N (2 * normalizedHalfSymbol D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t := by
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  by_cases h2 : (2 : F) = 0
  · rw [h2, zero_mul, map_zero]; exact t0
  have hSwapLast := swap_last_coordinates b
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have e1 := twice_symbol_log_expansion D δ b hb hl h2
  have e2 := twice_symbol_log_expansion D δ _ hb2 hLamNeZero5 h2
  rw [hSwapLast.1, hSwapLast.2.1, hSwapLast.2.2.2] at e2
  have h0 := hb 0; have h1 := hb 1; have h2' := hb 2; have h3 := hb 3
  have hl' := hl
  unfold lam logDeriv2 at hl'
  have hD : D (b 1 / b 3) ≠ 0 := fun h => hl' (by rw [h, zero_div])
  have hMixBound : logCorrectedDelta D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) =
      δ (b 2 / b 3) / (b 2 / b 3) -
        δ (b 1 / b 3) / (b 1 / b 3) * (logDeriv2 D (b 2 / b 3) / lam D b) := by
    unfold logCorrectedDelta lam logDeriv2
    field_simp
    try ring
  have hE : δ (b 1 / b 3) / (b 1 / b 3) - δ (b 1 / b 2) / (b 1 / b 2) -
      δ (b 2 / b 3) / (b 2 / b 3) =
      (δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)) := by
    field_simp
    try ring
  have key : 2 * normalizedHalfSymbol D δ (b ∘ Equiv.swap (2 : Fin 4) 3) = 2 * normalizedHalfSymbol D δ b +
      normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) * (logCorrectedDelta D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) +
      normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) *
        ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
          (b 1 / b 2 * (b 2 / b 3))) := by
    rw [e1, e2, hMixBound, ← hT]
    linear_combination normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) * hE
  have hd := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
  rw [show b 1 / b 2 * (b 2 / b 3) = b 1 / b 3 by field_simp, ht] at hd
  have hDeltaComb : N ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
      (b 1 / b 2 * (b 2 / b 3))) ≤ t := by
    rw [map_div₀, div_le_iff₀ (N.pos (mul_ne_zero (div_ne_zero h1 h2') (div_ne_zero h2' h3))),
      map_mul]
    exact hd
  rw [key]
  refine (hN _ _).trans (max_le ((hN _ _).trans (max_le hj ?_)) ?_)
  · rw [map_mul]
    nlinarith [N.nonneg (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg (logCorrectedDelta D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
  · rw [map_mul]
    nlinarith [N.nonneg (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)))]

theorem point_y_max_invariant_of_two_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : ApproximateDerivation N δ)
    (hApproxDeriv : ApproximateDerivation N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (hNormEq45 : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (hBudgetLeOne : t < 1) (hθ : 0 < θ)
    (hSqrtLtOne : θ < 1 ∧ 0 < t) (hKappaNonneg13 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (hOmegaPrimeNonneg : 0 ≤ ω')
    (hS : BlockConditions N D δ b ω ω' t θ κ) (hS' : BlockConditions N D δ (swapPairs3 b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4))
    (hπ : (π = Equiv.swap 2 3 ∧ N (b 2) = N (b 3)) ∨
      (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ N (b 0) = N (b 1) ∧ N (b 2) = N (b 3))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) (h2 : (2 : F) ≠ 0) :
    max (ω * N (mixedQuadraticCorrection D δ' (b ∘ π) c)) (κ * pointHeightMax N D δ b ω ω' t θ) =
      max (ω * N (mixedQuadraticCorrection D δ b (pointYCoefficient N b))) (κ * pointHeightMax N D δ b ω ω' t θ) := by
  obtain ⟨φ, hφ⟩ := hφ
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have h7 := abs_one_div_seven N hN (ht ▸ hBudgetLeOne)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have hContractLe : t * θ ≤ pointHeightMax N D δ b ω ω' t θ := le_max_left _ _
  have h23 : N (b 2) = N (b 3) := by rcases hπ with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact h
  obtain ⟨hLamAux5, hAlphaLtOne, hAlphaEstimate, hActionBound3, hWeighted12⟩ :=
    swap_last_weighted_estimates D N hN δ hδ b hb hNormEq45 t θ κ ω ω' ht hBudgetLeOne hθ hKappaNonneg13 hκ hω hOmegaPrimeNonneg hS hS' h23 c hc h2
  have hl := hS.1
  obtain ⟨hu1, -⟩ := abs_one_sub_add_small N hN _ hAlphaLtOne
  have hNonzero : 1 - logDeriv2 D (b 2 / b 3) / lam D b ≠ 0 := fun h => by
    rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have hLamNeZero5 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by rw [hLamAux5]; exact mul_ne_zero hl hNonzero
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have hSwap23NormEq : N (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) = N (normalizedLogDerivRatio D b) := by
    rw [hAlphaEstimate, map_div₀, hu1, div_one]
  have hSwap23NormBound : ω * N (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by rw [hSwap23NormEq]; exact hS.2.1
  have hSpec := (mixed_derivation_estimates D N hN δ hδ).2.2.2.2.2.1 δ' φ
  rcases hπ with ⟨rfl, -⟩ | ⟨rfl, hNormEq01, -⟩
  · have hTransfer70 : ω * N (mixedQuadraticCorrection D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
        mixedQuadraticCorrection D δ b (pointYCoefficient N b) / (1 - logDeriv2 D (b 2 / b 3) / lam D b)) ≤ κ * pointHeightMax N D δ b ω ω' t θ := by
      have e : mixedQuadraticCorrection D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
          mixedQuadraticCorrection D δ b (pointYCoefficient N b) / (1 - logDeriv2 D (b 2 / b 3) / lam D b) =
          (mixedQuadraticCorrection D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c - mixedQuadraticCorrection D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c) +
          (mixedQuadraticCorrection D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            mixedQuadraticCorrection D δ b (pointYCoefficient N b) / (1 - logDeriv2 D (b 2 / b 3) / lam D b)) := by ring
      rw [e]
      refine weighted_add_le N hN _ _ _ _ hω ?_ hWeighted12
      calc _ ≤ ω * (t * max (N (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (N (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
            rw [← ht]; exact mul_le_mul_of_nonneg_left (hSpec _ c hφ hb2 hLamNeZero5 hc1) hω
        _ = t * max (ω * N (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (ω * N (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
            rw [← mul_max_of_nonneg _ _ hω]; ring
        _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le hSwap23NormBound (hActionBound3 c (Or.inl rfl))) t0
        _ = κ * (t * θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hContractLe hKappaNonneg13
    rw [weighted_max_eq_of_sub_le N hN ω _ _ _ hω hTransfer70, map_div₀, hu1, div_one]
  · have hcomp : b ∘ ⇑(Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) =
        (b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1 := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    rw [hcomp]
    have hSwapLast := swap_last_coordinates b
    have hSpecB := double_swap_odd_coordinates b
    have hTermLtOne2 : N (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) < 1 := hSwap23NormEq ▸ (hS.2.2.2.1 hNormEq01).1
    obtain ⟨-, hv1⟩ := abs_one_sub_add_small N hN _ hTermLtOne2
    have hne1 : 1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := fun h => by
      rw [h, map_zero] at hv1; exact zero_ne_one hv1
    have hNormSqOne : N ((1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) = 1 := by
      rw [map_pow, hv1, one_pow]
    have hQuad2 := (quadrilateral_permutation_formulas D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c hb2 hLamNeZero5).2.1 hne1
    have hSwap23MatrixOne : ω * N (quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) 1) ≤ κ * θ :=
      hActionBound3 1 (Or.inr ⟨hNormEq01, by simp⟩)
    have hq : ω * N (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ κ * θ := by
      rw [map_div₀, hv1, div_one]; exact hSwap23NormBound
    have hTermRatio : N (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ 1 := by
      rw [map_div₀, hv1, div_one]; exact hTermLtOne2.le
    have hCSubOneLe : N (c - 1) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hc1 le_rfl)
    have hDoubleSwapMatrixBound : ω * N (quadraticCorrection2 D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) ≤
        κ * θ := by
      rw [hQuad2.2]
      refine weighted_add_le N hN _ _ _ _ hω ?_ ?_
      · rw [AbsoluteValue.map_neg, map_div₀, map_pow, hv1, one_pow, div_one]; exact hSwap23MatrixOne
      · rw [show (c - 1) * (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) /
            (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3))) ^ 2 =
            normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) / (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) *
            ((c - 1) * (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)))) by ring]
        refine weighted_product_le_of_le_one N _ _ _ _ hω hq ?_
        rw [map_mul]; nlinarith [N.nonneg (c - 1), N.nonneg (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)))]
    have hDoubleSwapNormBound : ω * N (normalizedLogDerivRatio D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1)) ≤
        κ * θ := by
      rw [hQuad2.1, AbsoluteValue.map_neg]; exact hq
    have hLamDoubleSwap : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
        lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
      have e1 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
          logDeriv2 D (b 0 / b 2) := by unfold lam; rw [hSpecB.1, hSpecB.2]
      have e2 : normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) =
          logDeriv2 D (b 0 / b 1) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
        unfold normalizedLogDerivRatio; rw [hSwapLast.1, hSwapLast.2.1]
      have hValFactor : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = logDeriv2 D (b 1 / b 2) := by
        unfold lam; rw [hSwapLast.2.1, hSwapLast.2.2.2]
      rw [e1, e2, mul_add, mul_one, mul_div_cancel₀ _ hLamNeZero5, hValFactor, log_deriv_div5 D _ _ (hb 0) (hb 2),
        log_deriv_div5 D _ _ (hb 1) (hb 2), log_deriv_div5 D _ _ (hb 0) (hb 1)]
      ring
    have hLamDoubleSwapNe : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
      rw [hLamDoubleSwap]; exact mul_ne_zero hLamNeZero5 hne1
    have hBThreeNeZero2 : ∀ i, ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 :=
      fun i => hb _
    have hj2 : N (2 * normalizedHalfSymbol D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t :=
      twice_symbol_swap_last_le D N hN δ hδ b hb t ht hl hLamNeZero5 (by rw [hAlphaEstimate, div_mul_cancel₀ _ hNonzero])
        hTermLtOne2.le (hS.2.2.2.1 hNormEq01).2 (hS.2.2.2.2 h23).1
    have hE := point_y_swap_first_error D N hN δ hδ (b ∘ Equiv.swap (2 : Fin 4) 3) c c hb2 hLamNeZero5 hTermLtOne2 hc1
      (N.pos h2)
    have hDerivSwapBound : ω * N (D (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
        (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
        (c + c) * normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
      refine weighted_add_le N hN _ _ _ _ hω ?_ ?_
      · rw [← div_div, map_div₀, hv1, div_one]
        have e : D (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
            quadraticCorrection2 D (b ∘ Equiv.swap (2 : Fin 4) 3) 1 - normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) -
              normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) * normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
          unfold quadraticCorrection2; ring
        rw [e]
        exact weighted_sub_le N hN _ _ _ _ hω (weighted_sub_le N hN _ _ _ _ hω hSwap23MatrixOne hSwap23NormBound)
          (weighted_product_le_of_le_one N _ _ _ _ hω hSwap23NormBound hTermLtOne2.le)
      · rw [mul_comm (c + c)]
        refine weighted_product_le_of_le_one N _ _ _ _ hω hSwap23NormBound ((hN _ _).trans (max_le hc1 hc1))
    have hTransfer70 : ω * N (mixedQuadraticCorrection D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
        -(mixedQuadraticCorrection D δ b (pointYCoefficient N b) / (1 - logDeriv2 D (b 2 / b 3) / lam D b)) /
          (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) ≤ κ * pointHeightMax N D δ b ω ω' t θ := by
      have e : mixedQuadraticCorrection D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
          -(mixedQuadraticCorrection D δ b (pointYCoefficient N b) / (1 - logDeriv2 D (b 2 / b 3) / lam D b)) /
            (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 =
          (mixedQuadraticCorrection D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
            mixedQuadraticCorrection D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) +
          (mixedQuadraticCorrection D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c +
            (mixedQuadraticCorrection D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - 2 * normalizedHalfSymbol D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3))) /
              (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) +
          2 * normalizedHalfSymbol D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
              (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 -
          (mixedQuadraticCorrection D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            mixedQuadraticCorrection D δ b (pointYCoefficient N b) / (1 - logDeriv2 D (b 2 / b 3) / lam D b)) /
              (1 + normalizedLogDerivRatio D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 := by ring
      rw [e]
      have hScaleBound : ∀ z a a' : F, N z ≤ N 2 * max (N a) (N a') →
          ω * N a ≤ κ * θ → ω * N a' ≤ κ * θ → ω * N z ≤ κ * pointHeightMax N D δ b ω ω' t θ := by
        intro z a a' h ha ha'
        calc ω * N z ≤ ω * (t * max (N a) (N a')) := by
              rw [← ht]; exact mul_le_mul_of_nonneg_left h hω
          _ = t * max (ω * N a) (ω * N a') := by rw [← mul_max_of_nonneg _ _ hω]; ring
          _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le ha ha') t0
          _ = κ * (t * θ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hContractLe hKappaNonneg13
      refine weighted_sub_le N hN _ _ _ _ hω (weighted_add_le N hN _ _ _ _ hω
        (weighted_add_le N hN _ _ _ _ hω ?_ ?_) ?_) ?_
      · exact hScaleBound _ _ _ (hSpec _ c hφ hBThreeNeZero2 hLamDoubleSwapNe hc1) hDoubleSwapNormBound hDoubleSwapMatrixBound
      · exact hScaleBound _ _ _ hE hSwap23NormBound hDoubleSwapMatrixBound
      · rw [map_div₀, hNormSqOne, div_one, mul_comm (2 * normalizedHalfSymbol D δ (b ∘ Equiv.swap (2 : Fin 4) 3))]
        exact weighted_product_le_contraction N ω κ θ t _ _ _ hω hKappaNonneg13 hθ hDerivSwapBound hj2 hContractLe
      · rw [map_div₀, hNormSqOne, div_one]; exact hWeighted12
    rw [weighted_max_eq_of_sub_le N hN ω _ _ _ hω hTransfer70, map_div₀, hNormSqOne, div_one, AbsoluteValue.map_neg,
      map_div₀, hu1, div_one]


theorem exchange_pairs_twice {F : Type} (b : Fin 4 → F) : swapPairs3 (swapPairs3 b) = b := by
  funext i; fin_cases i <;> rfl

theorem sort_pairs_exchange {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    orderWithinPairs w (swapPairs3 b) = swapPairs3 (orderWithinPairs w b) := by
  funext i
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    fin_cases i <;> simp [orderWithinPairs, swapPairs3, h1, h3, Equiv.swap_apply_def]

theorem sorted_orientations_are_permutations {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    (∃ σ : Perm (Fin 4), orderWithinPairs w v = v ∘ σ) ∧ ∃ σ : Perm (Fin 4), swapPairs3 (orderWithinPairs w v) = v ∘ σ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), orderWithinPairs w v = v ∘ σ := ⟨_ * _, rfl⟩
  refine ⟨⟨σ, hσ⟩, σ * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3), ?_⟩
  have e : swapPairs3 (orderWithinPairs w v) =
      orderWithinPairs w v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4)) := by
    funext i; fin_cases i <;> simp [swapPairs3, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rw [e, hσ]; rfl

theorem valuation_lt_iff_budget_lt {F : Type} [Field F] (w : Valuation F Γ) (hOrderZero30 : ∀ g, secondaryOrder (w g) = 0)
    (a b : F) : w a < w b ↔ dimExp (w a) < dimExp (w b) := by
  obtain ⟨-, -, -, h0, hz, -, hlt, -, -, hBudgetBound, -⟩ := budget_properties
  refine ⟨fun hab => ?_, hlt _ _⟩
  by_contra hc
  push_neg at hc
  have hb : w b ≠ 0 := (lt_of_le_of_lt zero_le hab).ne'
  by_cases ha : w a = 0
  · rw [ha, (hz 0).mpr rfl] at hc
    exact hb ((hz _).mp (le_antisymm hc (h0 _)))
  · exact absurd (hBudgetBound _ _ hb ha (by rw [hOrderZero30, hOrderZero30]) hc) (not_le.mpr hab)

theorem sorted_pair_inequalities {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (orderWithinPairs w b 0) ≤ w (orderWithinPairs w b 1) ∧ w (orderWithinPairs w b 2) ≤ w (orderWithinPairs w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [orderWithinPairs, h1, h3, Equiv.swap_apply_def] <;>
    exact ⟨by first | exact h1.le | exact not_lt.mp h1, by first | exact h3.le | exact not_lt.mp h3⟩

theorem max_fourth_powers (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (a ^ 4) (b ^ 4) = max a b ^ 4 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 4)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 4)]

theorem weight_nonneg {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    0 ≤ wt w b := by
  obtain ⟨-, -, -, h0, -⟩ := budget_properties
  exact div_nonneg (Real.rpow_nonneg (mul_nonneg (h0 _) (h0 _)) _) (Real.rpow_nonneg (h0 _) _)

theorem budget_eq_weighted_point_y_pow_four {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) :
    dimExp (hTripleLeQuadruple D w δ v) =
      (wt w v * dimExp (w (mixedQuadraticCorrection D δ v (if w (v 0) < w (v 1) then 1 / 7 else 0)))) ^ 4 := by
  obtain ⟨hmul, hBudgetOne2, hBudgetDiv, h0, -⟩ := budget_properties
  have hx := mul_nonneg (h0 (w (v 0))) (h0 (w (v 1)))
  have hy := h0 (maxCoordValuation w v)
  have e1 : ((dimExp (w (v 0)) * dimExp (w (v 1))) ^ (1 / 4 : ℝ)) ^ 4 = dimExp (w (v 0)) * dimExp (w (v 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have e2 : (dimExp (maxCoordValuation w v) ^ (1 / 2 : ℝ)) ^ 4 = dimExp (maxCoordValuation w v) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  unfold hTripleLeQuadruple wt
  rw [hBudgetOne2, map_mul, map_mul, map_pow, hmul, hmul, hBudgetDiv, hBudgetDiv, mul_pow, div_pow, e1, e2]
  ring

theorem sort_pairs_eq_up_to_tied_swaps {F : Type} [Field F] (w w' : Valuation F Γ)
    (hBudgetEq4 : ∀ g, dimExp (w' g) = dimExp (w g)) (hOrderZero30 : ∀ g, secondaryOrder (w g) = 0) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), orderWithinPairs w' b = orderWithinPairs w b ∘ π ∧
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ dimExp (w (orderWithinPairs w b 0)) = dimExp (w (orderWithinPairs w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ dimExp (w (orderWithinPairs w b 2)) = dimExp (w (orderWithinPairs w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ dimExp (w (orderWithinPairs w b 0)) = dimExp (w (orderWithinPairs w b 1)) ∧
          dimExp (w (orderWithinPairs w b 2)) = dimExp (w (orderWithinPairs w b 3))))) := by
  obtain ⟨-, -, -, -, -, hmono, hlt, -⟩ := budget_properties
  have hA : ∀ i j, w (b i) < w (b j) → w' (b i) < w' (b j) := fun i j h =>
    hlt _ _ (by rw [hBudgetEq4, hBudgetEq4]; exact (valuation_lt_iff_budget_lt w hOrderZero30 _ _).mp h)
  have hB : ∀ i j, w' (b i) < w' (b j) → ¬ w (b i) < w (b j) →
      dimExp (w (b i)) = dimExp (w (b j)) := fun i j h h' => by
    have e1 := hmono _ _ h.le
    rw [hBudgetEq4, hBudgetEq4] at e1
    exact le_antisymm e1 (hmono _ _ (not_lt.mp h'))
  by_cases h1 : w (b 1) < w (b 0)
  · have hOneLeTheta14 := hA _ _ h1
    by_cases h3 : w (b 3) < w (b 2)
    · have hSwapCase := hA _ _ h3
      exact ⟨1, by funext i; fin_cases i <;> simp [orderWithinPairs, h1, hOneLeTheta14, h3, hSwapCase], Or.inl (Or.inl rfl)⟩
    · by_cases hSwapCase : w' (b 3) < w' (b 2)
      · have e := hB _ _ hSwapCase h3
        exact ⟨Equiv.swap 2 3, by
          funext i; fin_cases i <;> simp [orderWithinPairs, h1, hOneLeTheta14, h3, hSwapCase, Equiv.swap_apply_def],
          Or.inr (Or.inl ⟨rfl, by simp [orderWithinPairs, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
      · exact ⟨1, by funext i; fin_cases i <;> simp [orderWithinPairs, h1, hOneLeTheta14, h3, hSwapCase], Or.inl (Or.inl rfl)⟩
  · by_cases hOneLeTheta14 : w' (b 1) < w' (b 0)
    · have e1 := hB _ _ hOneLeTheta14 h1
      by_cases h3 : w (b 3) < w (b 2)
      · have hSwapCase := hA _ _ h3
        exact ⟨Equiv.swap 0 1, by
          funext i; fin_cases i <;> simp [orderWithinPairs, h1, hOneLeTheta14, h3, hSwapCase, Equiv.swap_apply_def],
          Or.inl (Or.inr ⟨rfl, by simp [orderWithinPairs, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
      · by_cases hSwapCase : w' (b 3) < w' (b 2)
        · have e := hB _ _ hSwapCase h3
          exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [orderWithinPairs, h1, hOneLeTheta14, h3, hSwapCase, Equiv.swap_apply_def],
            Or.inr (Or.inr ⟨rfl, by simp [orderWithinPairs, h1, h3, Equiv.swap_apply_def, e1],
              by simp [orderWithinPairs, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨Equiv.swap 0 1, by
            funext i; fin_cases i <;> simp [orderWithinPairs, h1, hOneLeTheta14, h3, hSwapCase, Equiv.swap_apply_def],
            Or.inl (Or.inr ⟨rfl, by simp [orderWithinPairs, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
    · by_cases h3 : w (b 3) < w (b 2)
      · have hSwapCase := hA _ _ h3
        exact ⟨1, by funext i; fin_cases i <;> simp [orderWithinPairs, h1, hOneLeTheta14, h3, hSwapCase], Or.inl (Or.inl rfl)⟩
      · by_cases hSwapCase : w' (b 3) < w' (b 2)
        · have e := hB _ _ hSwapCase h3
          exact ⟨Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [orderWithinPairs, h1, hOneLeTheta14, h3, hSwapCase, Equiv.swap_apply_def],
            Or.inr (Or.inl ⟨rfl, by simp [orderWithinPairs, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨1, by funext i; fin_cases i <;> simp [orderWithinPairs, h1, hOneLeTheta14, h3, hSwapCase],
            Or.inl (Or.inl rfl)⟩

theorem sorted_budget_eq_permuted_fourth {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hBudgetEq4 : ∀ g, dimExp (w' g) = dimExp (w g)) (hOrderZero30 : ∀ g, secondaryOrder (w g) = 0)
    (δ' : F → F) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), ∃ c : F,
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ dimExp (w (orderWithinPairs w b 0)) = dimExp (w (orderWithinPairs w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ dimExp (w (orderWithinPairs w b 2)) = dimExp (w (orderWithinPairs w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ dimExp (w (orderWithinPairs w b 0)) = dimExp (w (orderWithinPairs w b 1)) ∧
          dimExp (w (orderWithinPairs w b 2)) = dimExp (w (orderWithinPairs w b 3))))) ∧
      (c = 1 / 7 ∨ (c = 0 ∧ dimExp (w (orderWithinPairs w b 0)) = dimExp (w (orderWithinPairs w b 1)))) ∧
      dimExp (hTripleLeQuadruple D w' δ' (orderWithinPairs w' b)) = (wt w (orderWithinPairs w b) * dimExp (w (mixedQuadraticCorrection D δ' (orderWithinPairs w b ∘ π) c))) ^ 4 := by
  obtain ⟨-, -, -, -, -, hmono, -, -, -, -, -, -, -, hnA, -⟩ := budget_properties
  obtain ⟨π, hPermProp, hπ⟩ := sort_pairs_eq_up_to_tied_swaps w w' hBudgetEq4 hOrderZero30 b
  have hs' := (sorted_pair_inequalities w' b).1
  rw [hPermProp] at hs'
  set B := orderWithinPairs w b with hBDef
  have hProdEq : dimExp (w' (B (π 0))) * dimExp (w' (B (π 1))) = dimExp (w (B 0)) * dimExp (w (B 1)) := by
    rw [hBudgetEq4, hBudgetEq4]
    rcases hπ with (rfl | ⟨rfl, -⟩) | (⟨rfl, -⟩ | ⟨rfl, -⟩) <;>
      simp [Equiv.swap_apply_def, mul_comm]
  have hBudgetEq2 : dimExp (maxCoordValuation w' (B ∘ π)) = dimExp (maxCoordValuation w B) := by
    obtain ⟨⟨i, hi⟩, hle⟩ := hnA F w B
    obtain ⟨⟨j, hj⟩, hle'⟩ := hnA F w' (B ∘ π)
    apply le_antisymm
    · rw [hj, hBudgetEq4]; exact hmono _ _ (hle _)
    · rw [hi, show B i = (B ∘ π) (π.symm i) by simp, ← hBudgetEq4]; exact hmono _ _ (hle' _)
  have hwt : wt w' (B ∘ π) = wt w B := by
    unfold wt; rw [hBudgetEq2]; simp only [Function.comp_apply]; rw [hProdEq]
  refine ⟨π, if w' ((B ∘ π) 0) < w' ((B ∘ π) 1) then 1 / 7 else 0, hπ, ?_, ?_⟩
  · by_cases hc : w' ((B ∘ π) 0) < w' ((B ∘ π) 1)
    · left; rw [if_pos hc]
    · right
      refine ⟨by rw [if_neg hc], ?_⟩
      have heq : w' ((B ∘ π) 0) = w' ((B ∘ π) 1) := le_antisymm hs' (not_lt.mp hc)
      have e := congrArg dimExp heq
      rw [hBudgetEq4, hBudgetEq4] at e
      rcases hπ with (rfl | ⟨rfl, h⟩) | (⟨rfl, -⟩ | ⟨rfl, h, -⟩)
      · simpa using e
      · exact h
      · simpa [Equiv.swap_apply_def] using e
      · exact h
  · rw [hPermProp, budget_eq_weighted_point_y_pow_four, hwt, hBudgetEq4]


theorem exists_stable_truncation_threshold (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (L Θ : Γ)
    (hN : ArithmeticCore.QuadrilateralBound.UniformValuationHypotheses u S L Θ) (hDataZ : ArithmeticCore.QuadrilateralBound.UniformFourthPowerBound u S Θ) :
    ∃ Y, Y ≠ 0 ∧ secondaryOrder Y = 0 ∧ Y < max (maxSwappedBound D S.projectedUnitValuation S.δ0 u) (S.projectedUnitValuation 2 ^ 4 * Θ ^ 2) ∧
      ∀ d, ∀ b ∈ [u, swapPairs3 u],
        size2 (max (orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b) Y) = size2 (max (orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b) Y) := by
  obtain ⟨hmul, -, hBudgetDiv, h0, -, -, hlt, hmax, hlg, -, hex, habs, happ, -, hApproxAux⟩ := budget_properties
  obtain ⟨hBudgetLeOne, hθ, hSqrtLtOne, hκ, hH⟩ := sorted_pair_contraction_bounds K F D u hu S L Θ hN hDataZ
  obtain ⟨N, hNBound19, hNormEq44⟩ := habs F S.projectedUnitValuation
  set t := dimExp (S.projectedUnitValuation 2) with htDef
  set θ := Real.sqrt (dimExp Θ) with hwDef2
  set κ := scaleMax t θ with hKappaDef
  have hNormEq : (⇑N : F → ℝ) = fun g => dimExp (S.projectedUnitValuation g) := funext hNormEq44
  have ht : N 2 = t := hNormEq44 2
  have hTPos : 0 < t := hSqrtLtOne.2
  have hKappaPos3 : 0 < κ := lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _))
  have hApproxDelta : ApproximateDerivation N S.δ0 := by rw [hNormEq]; exact happ F S.projectedUnitValuation S.δ0 S.generatorPencil2
  have hDeltaWeighted : ∀ d, ApproximateDerivation N (S.δ d) := fun d => by
    have e : (fun g => dimExp (S.w d g)) = (⇑N : F → ℝ) :=
      funext fun g => (hApproxAux K F D S d g).trans (hNormEq44 g).symm
    rw [← e]; exact happ F (S.w d) (S.δ d) (S.ap d)
  have hDeltaApprox : ∀ d, ∃ φ : F, ∀ g, N (S.δ d g - S.δ0 g - φ * D g) ≤ N 2 * N g := fun d => by
    obtain ⟨φ, hφ⟩ := S.compat d
    refine ⟨φ, fun g => ?_⟩
    have e := budget_properties.2.2.2.2.2.1 _ _ (hφ g)
    rw [hmul] at e
    simpa only [hNormEq44, Nat.cast_ofNat] using e
  have hPointYEq2 : ∀ B : Fin 4 → F,
      pointYCoefficient (⇑N) B = if S.projectedUnitValuation (B 0) < S.projectedUnitValuation (B 1) then (1 / 7 : F) else 0 := fun B => by
    unfold pointYCoefficient; rw [hNormEq44, hNormEq44]; exact if_congr (valuation_lt_iff_budget_lt S.projectedUnitValuation S.real2 _ _).symm rfl rfl
  have hValFormula : ∀ b, dimExp (orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b) = (wt S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation b) *
      N (mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation b) (pointYCoefficient (⇑N) (orderWithinPairs S.projectedUnitValuation b)))) ^ 4 := fun b => by
    rw [hPointYEq2, hNormEq44]; exact budget_eq_weighted_point_y_pow_four D S.projectedUnitValuation S.δ0 (orderWithinPairs S.projectedUnitValuation b)
  simp only [← hNormEq44] at hH
  have hEstSorted := hH (orderWithinPairs S.projectedUnitValuation u) (by simp)
  have hEstSortedReindex := hH (swapPairs3 (orderWithinPairs S.projectedUnitValuation u)) (by simp)
  have hReindex13 := exchange_pairs_twice (orderWithinPairs S.projectedUnitValuation u)
  rw [hReindex13] at hEstSortedReindex
  obtain ⟨contractionBound, hMDef2⟩ : ∃ M, M = pointHeightMax N D S.δ0 (orderWithinPairs S.projectedUnitValuation u) (wt S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation u))
      (wt S.projectedUnitValuation (swapPairs3 (orderWithinPairs S.projectedUnitValuation u))) t θ := ⟨_, rfl⟩
  have hMPos : 0 < contractionBound := by
    rw [hMDef2]; simp only [pointHeightMax]; exact lt_of_lt_of_le (mul_pos hTPos hθ) (le_max_left _ _)
  have hKappaMNonneg : 0 ≤ κ * contractionBound := (mul_pos hKappaPos3 hMPos).le
  have key : ∀ B ∈ [orderWithinPairs S.projectedUnitValuation u, swapPairs3 (orderWithinPairs S.projectedUnitValuation u)], ∀ b, orderWithinPairs S.projectedUnitValuation b = B → ∀ d,
      ∃ X : ℝ, 0 ≤ X ∧ dimExp (orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b) = (wt S.projectedUnitValuation B * X) ^ 4 ∧
        max (wt S.projectedUnitValuation B * X) (κ * contractionBound) =
          max (wt S.projectedUnitValuation B * N (mixedQuadraticCorrection D S.δ0 B (pointYCoefficient (⇑N) B))) (κ * contractionBound) := by
    intro B hB b hbMember d
    obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), B = u ∘ σ := by
      obtain ⟨⟨σ, hσ⟩, ⟨σ', hσ'⟩⟩ := sorted_orientations_are_permutations S.projectedUnitValuation u
      rcases List.mem_pair.mp hB with rfl | rfl
      exacts [⟨σ, hσ⟩, ⟨σ', hσ'⟩]
    have hs : ∑ i, B i = 0 := by
      rw [hσ]; simp only [Function.comp_apply]; rw [Equiv.sum_comp σ u]; exact hu.eq
    have hBNeZero2 : ∀ i, B i ≠ 0 := fun i => by rw [hσ]; exact hu.ne (σ i)
    have hBOrdered : N (B 0) ≤ N (B 1) ∧ N (B 2) ≤ N (B 3) ∧
        BlockConditions N D S.δ0 B (wt S.projectedUnitValuation B) (wt S.projectedUnitValuation (swapPairs3 B)) t θ κ ∧
        BlockConditions N D S.δ0 (swapPairs3 B) (wt S.projectedUnitValuation (swapPairs3 B)) (wt S.projectedUnitValuation B) t θ κ ∧
        pointHeightMax N D S.δ0 B (wt S.projectedUnitValuation B) (wt S.projectedUnitValuation (swapPairs3 B)) t θ = contractionBound := by
      rcases List.mem_pair.mp hB with rfl | rfl
      · exact ⟨hEstSorted.1, hEstSorted.2.1, hEstSorted.2.2, hEstSortedReindex.2.2, hMDef2.symm⟩
      · rw [hReindex13]
        refine ⟨hEstSortedReindex.1, hEstSortedReindex.2.1, hEstSortedReindex.2.2, hEstSorted.2.2, ?_⟩
        rw [hMDef2]; simp only [pointHeightMax, hReindex13]; congr 1; exact max_comm _ _
    obtain ⟨hNormEq45, h23, hS, hS', hContractLe⟩ := hBOrdered
    obtain ⟨π, c, hπ, hc, hy⟩ :=
      sorted_budget_eq_permuted_fourth D S.projectedUnitValuation (S.w d) (hApproxAux K F D S d) S.real2 (S.δ d) b
    rw [hbMember] at hπ hc hy
    refine ⟨N (mixedQuadraticCorrection D (S.δ d) (B ∘ π) c), N.nonneg _, ?_, ?_⟩
    · rw [← hNormEq44] at hy; exact hy
    · rw [← hContractLe]
      simp only [← hNormEq44] at hπ hc
      rcases hπ with hπ | hπ
      · exact point_y_max_invariant D N hNBound19 S.δ0 (S.δ d) hApproxDelta (hDeltaWeighted d) (hDeltaApprox d) B hs hBNeZero2 hNormEq45 h23 t θ κ _ _
          ht hBudgetLeOne hθ hSqrtLtOne hKappaPos3.le hκ
          (weight_nonneg _ _) (weight_nonneg _ _) hS hS' π hπ c hc
      · exact point_y_max_invariant_of_two_ne_zero D N hNBound19 S.δ0 (S.δ d) hApproxDelta (hDeltaWeighted d) (hDeltaApprox d) B hs hBNeZero2 hNormEq45 h23 t θ κ _ _
          ht hBudgetLeOne hθ hSqrtLtOne hKappaPos3.le hκ (weight_nonneg _ _) (weight_nonneg _ _) hS hS' π hπ c hc
          (N.pos_iff.mp (by rw [ht]; exact hTPos))
  obtain ⟨Y, hYSpec1, hYSpec2, hYSpec3⟩ := hex ((κ * contractionBound) ^ 4) (pow_pos (mul_pos hKappaPos3 hMPos) 4)
  have hNonzero : ∀ a : Γ, max a Y ≠ 0 := fun a h => by
    have e := le_max_right a Y
    rw [h] at e
    exact hYSpec1 (le_antisymm e zero_le)
  refine ⟨Y, hYSpec1, hYSpec2, ?_, ?_⟩
  · apply hlt
    have hΘ : dimExp Θ = θ ^ 2 := (Real.sq_sqrt (h0 Θ)).symm
    simp only [maxSwappedBound]
    rw [hYSpec3, hmax, hmax, hValFormula, hValFormula, sort_pairs_exchange,
      hmul, hBudgetDiv, hBudgetDiv, hΘ, max_fourth_powers _ _ (mul_nonneg (weight_nonneg _ _) (N.nonneg _))
        (mul_nonneg (weight_nonneg _ _) (N.nonneg _)),
      show t ^ 4 * (θ ^ 2) ^ 2 = (t * θ) ^ 4 by ring,
      max_fourth_powers _ _ (le_max_of_le_left (mul_nonneg (weight_nonneg _ _) (N.nonneg _)))
        (mul_pos hTPos hθ).le, max_comm (max _ _) (t * θ)]
    have e : max (t * θ) (max (wt S.projectedUnitValuation (orderWithinPairs S.projectedUnitValuation u) *
        N (mixedQuadraticCorrection D S.δ0 (orderWithinPairs S.projectedUnitValuation u) (pointYCoefficient (⇑N) (orderWithinPairs S.projectedUnitValuation u))))
        (wt S.projectedUnitValuation (swapPairs3 (orderWithinPairs S.projectedUnitValuation u)) *
          N (mixedQuadraticCorrection D S.δ0 (swapPairs3 (orderWithinPairs S.projectedUnitValuation u)) (pointYCoefficient (⇑N) (swapPairs3 (orderWithinPairs S.projectedUnitValuation u)))))) = contractionBound := by
      rw [hMDef2]; rfl
    rw [e, mul_pow]
    exact mul_lt_of_lt_one_left (pow_pos hMPos 4) (pow_lt_one₀ hKappaPos3.le hκ (by norm_num))
  · intro d b hb
    apply (hlg _ _ (hNonzero _) (hNonzero _)).mpr
    have hb' : orderWithinPairs S.projectedUnitValuation b ∈ [orderWithinPairs S.projectedUnitValuation u, swapPairs3 (orderWithinPairs S.projectedUnitValuation u)] := by
      rcases List.mem_pair.mp hb with rfl | rfl
      · simp
      · rw [sort_pairs_exchange]; simp
    obtain ⟨X, hXSpec1, hXBound16, hXSpec3⟩ := key _ hb' b rfl d
    rw [hmax, hmax, hYSpec3, hXBound16, hValFormula b,
      max_fourth_powers _ _ (mul_nonneg (weight_nonneg _ _) hXSpec1) hKappaMNonneg,
      max_fourth_powers _ _ (mul_nonneg (weight_nonneg _ _) (N.nonneg _)) hKappaMNonneg, hXSpec3]

end truncated_valuation_stability

theorem truncated_valuation_stability : TruncatedValuationStability := by
  intro K F _ _ _ _ _ D u hu S L Θ hN hDataZ
  exact ⟨ArithmeticCore.QuadrilateralBound.truncated_valuation_stability.lower_bound_of_label_symmetry K F D u hu S L Θ hN hDataZ,
    ArithmeticCore.QuadrilateralBound.truncated_valuation_stability.exists_stable_truncation_threshold K F D u hu S L Θ hN hDataZ⟩

end ArithmeticCore.QuadrilateralBound
