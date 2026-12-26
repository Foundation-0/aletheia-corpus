/- Reading edition
Combines algebraic size estimates and a bounded place Jacobian witness to control local
logarithmic expressions involving canonical equations and ideal generators.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements
public import P.Arithmetic.A.AtlasLocalLogJacobianBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds.AtlasInequalityTransfer
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2 Variety2
open ArithmeticCore.Complete2.AtlasInequalityTransfer MvPolynomial

theorem norm_one4 (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem norm_pow3 (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, norm_one4 hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

private theorem val_eq_map_of_mem2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem val_zero4 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_eq_map_of_mem2 z (zero_mem _)]
  exact map_zero z.φ

private theorem val_pow5 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {c : K} (h : c ∈ z.A) (n : ℕ) :
    z.val (c ^ n) = z.val c ^ n := by
  rw [val_eq_map_of_mem2 z (pow_mem h n), val_eq_map_of_mem2 z h, ← map_pow]
  rfl

private theorem bounded_mul_X_pow_of_add_le {σ : Type} {g a b : ℕ} (i j : σ) (h : a + b ≤ g) :
    Bounded2 g (X i ^ a * X j ^ b : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow]; exact h), ?_⟩
  classical
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton, coeff_monomial, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem alg_of_size_div_mul_pow_mul_pow {G : ℕ → ℕ} (hS : Size2.BoxEstimates G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g d m : ℕ} (hdm : d + m ≤ g) {κ φ h j : K}
    (hκ : AlgOfSize2 g y κ) (hφ : AlgOfSize2 g y φ) (hh : AlgOfSize2 g y h) (hj : AlgOfSize2 g y j)
    (hPhiNe9 : φ ≠ 0) (hj0 : j ≠ 0) :
    AlgOfSize2 (G (2 * g)) y ((κ / (φ * j)) ^ d * h ^ m) := by
  let E : IndependentParameterField := ⟨K, Fin n, y, hy⟩
  have h2 : g ≤ 2 * g := by omega
  refine ((hS.2.1 E (2 * g) (Fin 4)).1 ![κ, φ, h, j] _ (fun l => ?_) ?_ :)
  · fin_cases l
    exacts [alg_of_size_mono2 h2 hκ, alg_of_size_mono2 h2 hφ, alg_of_size_mono2 h2 hh, alg_of_size_mono2 h2 hj]
  · refine ⟨MvPolynomial.X 0 ^ d * MvPolynomial.X 2 ^ m, MvPolynomial.X 1 ^ d * MvPolynomial.X 3 ^ d,
      bounded_mul_X_pow_of_add_le _ _ (by omega),
      bounded_mul_X_pow_of_add_le _ _ (by omega), ?_, ?_⟩
    · simp [hPhiNe9, hj0]
    · simp only [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val, div_pow, mul_pow]
      field_simp

private theorem log_inequality_of_pow_bound {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (hIndexJ : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have hProdPos : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have hJPos : 0 < J := by
    rcases hIndexJ.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at hProdPos
      exact absurd hProdPos (lt_irrefl 0)
  have hHiPowPos : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at hProdPos
      exact absurd hProdPos (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have hLogLe := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' hProdPos.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hHiPowPos.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at hLogLe
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have hHiPos : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at hHiPowPos
          exact absurd hHiPowPos (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hHiPos hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have hDenPos : (0 : ℝ) < den := by linarith
  have hLogBNonneg : 0 ≤ Real.log B := Real.log_nonneg hB
  have hLogBLe : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have hScaledNonneg : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right hDenPos).1 hScaledNonneg
  linarith

variable {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ}

theorem local_atlas_jacobian_inequality (hPL : ProductFormulaProperties) (idealLogJacobian : IdealLogJacobianValuationBound) {G : ℕ → ℕ} (hG : Good G)
    (hS : Size2.BoxEstimates G) (jacobianWitness : BoundedPlaceJacobianWitness G) {g : ℕ} (𝒜 : V.Atlas2 q s) (h𝒜 : 𝒜.Size2 g)
    (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (hDual15 : ∀ a b, shiftDerivation b (𝒜.τ a) = if a = b then 1 else 0) {K : V.Divisor2} {φ κ : V.K} {i : Fin (q + 1)}
    (hK : K.IsDivisorOf2 (φ • wedge2 𝒜.τ)) (hφ : AlgOfSize2 g 𝒜.τ φ) (hκ : 𝒜.IsEquation2 g K i κ)
    (hU : ∃ x, x ∈ (𝒜.U i).1) {Y W : V.X.IdealSheafData} {c : ℚ≥0} {h j : Fin g → V.K}
    (hYW : IsLogCanonicalWithIdeal Y c W) (hc : c.num + c.den ≤ g) (hY : GeneratesIdealOn Y (𝒜.U i) h)
    (hW : GeneratesIdealOn W (𝒜.U i) j) (hCoeffSucc : ∀ l, AlgOfSize2 g 𝒜.τ (h l) ∧ AlgOfSize2 g 𝒜.τ (j l))
    {F : Type} [Field F] [NumberField F] (z : RationalPoint2 V.K F) (hz : ContainsAlgebraicElementsOfSize (G (thirdIterate G g)) 𝒜.τ z)
    (w : IndexSet F) (hb : ∀ l, w.norm (z.val (𝒜.t i l)) ≤ w.bound (factorialPNat (thirdIterate G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, AlgOfSize2 (G (thirdIterate G g)) 𝒜.τ (u l)) ∧
      (atlasPair 𝒜 shiftDerivation).logJacobian2 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) - (c : ℝ) * Real.log (⨆ l, w.norm (z.val (h l))) +
          Real.log (⨆ l, w.norm (z.val (j l))) ≤
        Real.log (w.norm (z.val ((atlasPair 𝒜 shiftDerivation).logJacobian2 u))) +
          Real.log (w.bound (factorialPNat (G (thirdIterate G g)))) := by
  obtain ⟨hm, hNormProp, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have hg1 : g ≤ thirdIterate G g := by have := (growth_aux_bounds hG (fun _ _ => 0) g 0).1; omega
  have hGgLe : G g ≤ G (thirdIterate G g) := hG.1 hg1
  have h2g : G (2 * g) ≤ thirdIterate G g := by
    have h1 : 2 * g ≤ G (g + 1) := by
      have h3 := hG.2 (g + 1)
      have h4 : (g + 1 + 2) * (g + 1 + 2) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
        rw [← sq]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have h2 := succ_le_growth4 hG (G (G (g + 1)))
    have h5 := hG.1 (hG.1 h1)
    show G (2 * g) ≤ G (G (G (g + 1)))
    have hG2Le : G (2 * g) ≤ G (G (g + 1)) := hG.1 h1
    omega
  have hzGood : ContainsAlgebraicElementsOfSize (G g) 𝒜.τ z := containsBoundedElements_anti hGgLe hz
  have hgLeG : g ≤ G g := (Nat.le_succ g).trans (succ_le_growth4 hG g)
  have hPhiNe9 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have hKappaNe : κ ≠ 0 := ne_zero_of_isEquationOn hU hκ.1
  obtain ⟨hKappaLe, -, -, hKappaLast⟩ := val_inv_of_alg_of_size_ne_zero hG hS 𝒜.independent hzGood hκ.2 hKappaNe
  obtain ⟨-, hValPos6, hValBound11, hPhiLast⟩ := val_inv_of_alg_of_size_ne_zero hG hS 𝒜.independent hzGood hφ hPhiNe9
  obtain ⟨⟨i₀, hi₀⟩, ⟨l₀, hl₀⟩, hO⟩ := idealLogJacobian k V (𝒜.U i) s g (𝒜.t i) 𝒜.τ shiftDerivation K φ κ Y W c h j hU
    (𝒜.embedCoordVars i) hDual15 hK hκ.1 hYW hY hW
  have : Nonempty (Fin g) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have hNormPos : 0 < w.norm (z.val (j l₀)) :=
    hpos _ (val_inv_of_alg_of_size_ne_zero hG hS 𝒜.independent hzGood (hCoeffSucc l₀).2 hl₀).2.2.2
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, val_zero4, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  obtain ⟨-, hjPos2, hjBound7, hJlLast⟩ := val_inv_of_alg_of_size_ne_zero hG hS 𝒜.independent hzGood (hCoeffSucc l).2 hjl
  have hSupEq : (⨆ l', w.norm (z.val (j l'))) = w.norm (z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (z.val (j l'))) (Set.finite_range _).bddAbove l)
  set b : Fin g → V.K := fun i' => (κ / (φ * j l)) ^ c.den * h i' ^ c.num with hbDef
  have hbs : ∀ i', AlgOfSize2 (thirdIterate G g) 𝒜.τ (b i') := fun i' =>
    alg_of_size_mono2 h2g (alg_of_size_div_mul_pow_mul_pow hS 𝒜.independent (by omega) hκ.2 hφ (hCoeffSucc i').1 (hCoeffSucc l).2 hPhiNe9 hjl)
  have hbNeZero : b i₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero hKappaNe (mul_ne_zero hPhiNe9 hjl))) (pow_ne_zero _ hi₀)
  obtain ⟨u, i', hu, hIndexJ, hle⟩ := jacobianWitness (thirdIterate G g) (atlasPair 𝒜 shiftDerivation) (atlasCoordinateIndex 𝒜) s g c.den (𝒜.t i) b
    (atlas_pair_bounded h𝒜 (growth_aux_bounds hG (fun _ _ => 0) g 0).1 shiftDerivation) (atlas_pair_admissible 𝒜 shiftDerivation hDual15)
    (by have := h𝒜.1; omega) hg1 (by omega) (fun l' => alg_of_size_mono2 hg1 (h𝒜.2 i l')) hbs ⟨i₀, hbNeZero⟩
    (fun O hOMem hOProp => hO l hjl O hOMem hOProp) F z w hz hb
  refine ⟨u, hu, hIndexJ, ?_⟩
  have hHMem : h i' ∈ z.A := hzGood _ (alg_of_size_mono2 hgLeG (hCoeffSucc i').1)
  have hbEq : b i' = (κ * φ⁻¹ * (j l)⁻¹) ^ c.den * h i' ^ c.num := by
    rw [hbDef, div_eq_mul_inv, mul_inv, ← mul_assoc]
  have hProdMem : κ * φ⁻¹ * (j l)⁻¹ ∈ z.A := mul_mem (mul_mem hKappaLe hValPos6) hjPos2
  have hbv : z.val (b i') = (z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den * z.val (h i') ^ c.num := by
    rw [hbEq, val_mul_of_mem z (pow_mem hProdMem _) (pow_mem hHMem _), val_pow5 z hProdMem, val_pow5 z hHMem,
      val_mul_of_mem z (mul_mem hKappaLe hValPos6) hjPos2, val_mul_of_mem z hKappaLe hValPos6, hValBound11, hjBound7, div_eq_mul_inv]
  have hNormEq : w.norm (z.val (b i')) =
      (w.norm (z.val κ / z.val φ) * (w.norm (z.val (j l)))⁻¹) ^ c.den * w.norm (z.val (h i')) ^ c.num := by
    rw [hbv, (hm w ((z.val κ / z.val φ * (z.val (j l))⁻¹) ^ c.den) (z.val (h i') ^ c.num)).1,
      norm_pow3 hPL, norm_pow3 hPL, (hm w (z.val κ / z.val φ) (z.val (j l))⁻¹).1,
      (hm w (z.val (j l)) (z.val (j l))).2.1]
  have hle' : 1 ≤ w.bound (factorialPNat (G (thirdIterate G g))) *
      (w.norm (z.val (b i')) * w.norm (z.val ((atlasPair 𝒜 shiftDerivation).logJacobian2 u)) ^ c.den) := hle
  rw [hNormEq] at hle'
  have hH : w.norm (z.val (h i')) ≤ ⨆ l', w.norm (z.val (h l')) :=
    le_ciSup (f := fun l' => w.norm (z.val (h l'))) (Set.finite_range _).bddAbove i'
  have key := log_inequality_of_pow_bound (hpos _ (div_ne_zero hKappaLast hPhiLast)) (hpos _ hJlLast) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (hNormProp w _ 1).1 c.den_pos hle'
  rw [hSupEq, NNRat.cast_def]
  exact key

end ArithmeticCore.Complete2.IdealSheafHeightBounds.AtlasInequalityTransfer
