/- Reading edition
Using a positive exponent controlling a displacement function, bounds measures of sublevel
sets under scaling and integrals of kernel powers over large displacement regions,
yielding a local submodule approximation statement.
-/

import P.PureShimura.S.SymmetricSpaceKernelIntegralBounds
import P.PureShimura.P.PlaneNormsAndCayleyDistances
import P.SpecialPoints.L.LocalApproximationCoreStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.Reduction27
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open MeasureTheory Metric

theorem pow_le_exp_sq {a T : ℝ} {j : ℕ} (a0 : 0 ≤ a) (h : a ≤ T.exp) (l : j ≤ T) : a ^ j ≤ (T ^ 2).exp := by
  refine (pow_le_pow_left₀ a0 h j).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, sq]
  exact mul_le_mul_of_nonneg_right l ((Nat.cast_nonneg j).trans l)

theorem digitIndex {R n c P : ℕ} {A A₁ : ℝ} (r : 8192 ≤ R) (l : n ≤ R) (l' : c ≤ R) (hPEq13 : P = (c + 1) * n)
    (eA : A = 2 ^ n * (4 * c * 4 ^ c + 1) ^ n) (hEntropyPairRight : A₁ = 3 ^ P * (8 * c) ^ (P + 1) * (P + 1).factorial) :
    (1 + 2 * (A * A₁)) * Real.exp c ≤ PureShimuraBounds2.TorusRealizesGoodSet.X 2 R ∧ ((4 * (P + 1) + 2 : ℕ) : ℝ) ≤ PureShimuraBounds2.TorusRealizesGoodSet.X 2 R := by
  have r' : (8192 : ℝ) ≤ R := by exact_mod_cast r
  have n1 : (n : ℝ) ≤ R := Nat.cast_le.2 l
  have c1 : (c : ℝ) ≤ R := Nat.cast_le.2 l'
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 * R ^ 2 := ⟨_, rfl⟩
  have t1 : 16 * (R : ℝ) ≤ T := by nlinarith
  have m1 : ((P + 1 : ℕ) : ℝ) ≤ T := by
    rw [hPEq13]; push_cast; nlinarith [mul_le_mul c1 n1 n0 (c0.trans c1)]
  have ex : ∀ {a T : ℝ}, a ≤ T → a ≤ T.exp := fun {a T} h => by linarith [Real.add_one_le_exp T]
  have t2 : T ≤ T ^ 2 := by nlinarith
  have hExpLe : 7 * T ^ 2 ≤ Real.exp R := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp R (by linarith) 5)
    rw [hT, le_div_iff₀ (by positivity), show ((Nat.factorial 5 : ℕ) : ℝ) = 120 by norm_num [Nat.factorial]]
    nlinarith [mul_le_mul_of_nonneg_right r' (show 0 ≤ (R : ℝ) ^ 4 by positivity), show 0 ≤ (R : ℝ) ^ 4 by positivity]
  refine ⟨?_, ex (le_trans (by push_cast at m1 ⊢; linarith) hExpLe)⟩
  have u1 := pow_le_exp_sq (a := 2) (j := n) (T := T) (by norm_num) (ex (by linarith)) (by linarith)
  have hBoundN := pow_le_exp_sq (a := 4 * c * 4 ^ c + 1) (j := n) (T := T) (by positivity) (by
    have a : (4 : ℝ) ^ c ≤ Real.exp (c * 4) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (ex le_rfl) c
    have d : (1 : ℝ) ≤ 4 ^ c := one_le_pow₀ (by norm_num)
    calc _ ≤ (4 * (c : ℝ) + 1) * 4 ^ c := by rw [add_mul, one_mul]; linarith
      _ ≤ Real.exp (4 * c) * Real.exp (c * 4) :=
        mul_le_mul (Real.add_one_le_exp _) a (by positivity) (by positivity)
      _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith) (by linarith)
  have hBoundP := pow_le_exp_sq (a := 3) (j := P) (T := T) (by norm_num) (ex (by linarith)) (by push_cast at m1; linarith)
  have u4 := pow_le_exp_sq (a := 8 * c) (j := P + 1) (T := T) (by positivity) (ex (by linarith)) m1
  have hFactLe : ((P + 1).factorial : ℝ) ≤ (T ^ 2).exp := le_trans (by exact_mod_cast Nat.factorial_le_pow (P + 1))
    (pow_le_exp_sq (a := (P + 1 : ℕ)) (j := P + 1) (by positivity) (ex m1) m1)
  have hExpCLe : Real.exp c ≤ (T ^ 2).exp := Real.exp_le_exp.2 (by linarith)
  have hExpGe : 3 ≤ (T ^ 2).exp := ex (by linarith)
  have hExpPowLe : (T ^ 2).exp ^ 7 ≤ PureShimuraBounds2.TorusRealizesGoodSet.X 2 R := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by exact_mod_cast hExpLe)
  generalize (T ^ 2).exp = U at u1 hBoundN hBoundP u4 hFactLe hExpCLe hExpGe hExpPowLe
  have u0 : 0 ≤ U := by linarith
  have hUPow : 1 ≤ U ^ 5 := one_le_pow₀ (by linarith)
  calc _ ≤ (U ^ 5 + 2 * (U * U * (U * U * U))) * U := by rw [eA, hEntropyPairRight]; gcongr
    _ = 3 * U ^ 6 := by ring
    _ ≤ U * U ^ 6 := by gcongr
    _ ≤ _ := by rw [← pow_succ']; exact hExpPowLe

theorem exists_poly_le_pow_bound (c P : ℕ) (hc : 1 ≤ c) : ∃ A₁ : ℝ, 0 < A₁ ∧ A₁ = 3 ^ P * (8 * c) ^ (P + 1) * (P + 1).factorial ∧
    ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
    (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (c * k)) ^ (k / 2) := by
  set m := P + 1
  refine ⟨3 ^ P * (8 * c) ^ m * m.factorial, by positivity, rfl, fun k hk X hX => ?_⟩
  set N := k / 2
  have hTwoMulMLeN : 2 * m ≤ N := by omega
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hKReal2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  set u := X / (c * k)
  have hu : 0 ≤ u := by positivity
  have hb := binomial_term_le_one_add_pow N m (by omega) hu
  have hN1 : (N : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have : N / 2 ≤ N + 1 - m := by omega
    have h2 : ((N : ℝ) / 2) ≤ ((N / 2 : ℕ) : ℝ) + 1 / 2 := by
      have := Nat.div_add_mod N 2
      have hlt := Nat.mod_lt N (by norm_num : 0 < 2)
      rw [div_le_iff₀ (by norm_num)]
      have : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have hModLe : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N % 2 ≤ 1)
      linarith
    have h3 : ((N / 2 : ℕ) : ℝ) + 1 ≤ ((N + 1 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N / 2 + 1 ≤ N + 1 - m)
    linarith
  have hQuarterKLeN : (k : ℝ) / 4 ≤ N := by
    have := Nat.div_add_mod k 2
    have : (k : ℝ) = 2 * (N : ℝ) + ((k % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
    have hModLe : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    linarith
  have hScaleLe22 : X / (8 * c) ≤ ((N + 1 - m : ℕ) : ℝ) * u := by
    have hCKPos : (0 : ℝ) < c * k := by positivity
    calc X / (8 * c) = ((k : ℝ) / 4 / 2) * (X / (c * k)) := by field_simp; ring
      _ ≤ ((N : ℝ) / 2) * u := by gcongr
      _ ≤ _ := by gcongr
  have hFactorialTermLe : (X / (8 * c)) ^ m / m.factorial ≤ (1 + u) ^ N := by
    refine le_trans ?_ hb
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
  have hXPos6 : 0 < X := by linarith
  calc (1 + 2 * X) ^ P ≤ (3 * X) ^ P := by gcongr; linarith
    _ = 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial) := by
        have e1 : (8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m = X ^ m := by
          rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        symm
        calc 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial)
            = 3 ^ P * ((8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m) * ((m.factorial : ℝ) / m.factorial) / X := by ring
          _ = 3 ^ P * X ^ m / X := by rw [e1, div_self hf, mul_one]
          _ = (3 * X) ^ P := by
            rw [show m = P + 1 from rfl, pow_succ, mul_pow]; field_simp
    _ ≤ _ := by gcongr

section
variable (D : Datum2)
def PositiveExponentBound : Type := {c : ℕ // 0 < c ∧ PureShimuraBounds2.TorusRealizesGoodSet.hDivMul2 c D}
def comparisonExponent (numBounds : PositiveExponentBound D) : ℕ := numBounds.1

theorem comparison_exponent_pos (numBounds : PositiveExponentBound D) : 0 < comparisonExponent D numBounds := numBounds.2.1

theorem rho_pos (numBounds : PositiveExponentBound D) {x y : Vec2 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) : 0 < rho2 D x y :=
  (numBounds.2.2 x hx y hy).1

theorem rho_mul_one_add_div_le_one (numBounds : PositiveExponentBound D) {x y : Vec2 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    rho2 D x y * (1 + domainSeparation D y x / comparisonExponent D numBounds) ≤ 1 :=
  (numBounds.2.2 x hx y hy).2.1

theorem one_le_rho_mul_pow (numBounds : PositiveExponentBound D) {x y : Vec2 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    1 ≤ rho2 D x y * (1 + domainSeparation D y x) ^ comparisonExponent D numBounds :=
  (numBounds.2.2 x hx y hy).2.2.1

theorem hodge_norm_comparison (numBounds : PositiveExponentBound D) {x y : Vec2 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) (v : Vec2 D.n ℝ) :
    hPolar D x v ≤ (1 + √(domainSeparation D y x)) ^ comparisonExponent D numBounds * hPolar D y v :=
  (numBounds.2.2 x hx y hy).2.2.2.1 v

theorem ball_measure_doubling {ν : Measure (hasGraphSizeBound D.n)} (hH : isInvariantGroupMeasure D ν) (modelDim : ModelDimensionFormula) (quadBound2 : QuadraticFieldExtensionBound) (numBounds : PositiveExponentBound D) (hInputAux5 : latticePointPackingBound)
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    ν {g | baseDisplacement D g ≤ s} ≤ (⌊(2 * √s / √(r / (comparisonExponent D numBounds * 2 ^ comparisonExponent D numBounds *
      (1 + √s) ^ comparisonExponent D numBounds)) + 1) ^ D.n⌋₊ : ENNReal) * ν {g | baseDisplacement D g ≤ r} := by
  set c := comparisonExponent D numBounds with hcEq
  have hc : 0 < c := comparison_exponent_pos D numBounds
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK1 : 1 ≤ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (1 + √s) ^ c := one_le_pow₀ (by linarith [Real.sqrt_nonneg s])
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ K := by rw [hK]; gcongr
  have hpos : 0 < r / K := div_pos hr0 (by linarith)
  set δ := √(r / K) with hDeltaDef
  have hδ : 0 < δ := Real.sqrt_pos.2 hpos
  have hδ2 : δ ^ 2 = r / K := Real.sq_sqrt hpos.le
  set B := (2 * √s / δ + 1) ^ D.n with hB
  have hQ : (D.twistedKillingForm D.y₀).PosDef := D.mem.2
  have hy0 := base_mem_X D
  have hnq := hodge_norm_nonneg_of_period D D.mem
  have hPairNeg : ∀ v, hPolar D D.y₀ (-v) = hPolar D D.y₀ v := by intro v; simp [hPolar, Matrix.mulVec_neg]
  let O : Set (Vec2 D.n ℝ) := {x | (∃ h ∈ FrameworkConditions D, x = h *ᵥ D.y₀) ∧ hPolar D D.y₀ (x - D.y₀) ≤ s}
  let Sep : Finset (Vec2 D.n ℝ) → Prop := fun F =>
    (↑F ⊆ O) ∧ ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → δ ^ 2 ≤ hPolar D D.y₀ (x - x')
  have hbound : ∀ F, Sep F → (F.card : ℝ) ≤ B := by
    intro F hF
    have hP := hInputAux5 D.n ((δ ^ 2)⁻¹ • D.twistedKillingForm D.y₀) (√s / δ) (F.image (· - D.y₀))
      (hQ.smul (by positivity)) (by positivity) ?_
    · rw [Finset.card_image_of_injective _ (sub_left_injective)] at hP
      rw [hB, mul_div_assoc]; exact hP
    · intro v hvMem
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hvMem
      refine ⟨?_, ?_⟩
      · have h1 : hPolar D D.y₀ (x - D.y₀) ≤ s := (hF.1 hx).2
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, div_pow, Real.sq_sqrt hs]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · intro w hw hvw
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw
        have hxx : x ≠ x' := fun h => hvw (by rw [h])
        have h1 := hF.2 x hx x' hx' hxx
        rw [sub_sub_sub_cancel_right, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
          le_div_iff₀ (by positivity), one_mul]
        exact h1
  have hex : ∃ F, Sep F ∧ ∀ F', Sep F' → F'.card ≤ F.card := by
    let S : Set ℕ := {k | ∃ F, Sep F ∧ F.card = k}
    have hbdd : BddAbove S := ⟨⌊B⌋₊, fun k ⟨F, hF, hk⟩ => hk ▸ Nat.le_floor (hbound F hF)⟩
    have hNonzero : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F, hF, hk⟩ := Nat.sSup_mem hNonzero hbdd
    exact ⟨F, hF, fun F' hF' => hk ▸ le_csSup hbdd ⟨F', hF', rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := hex
  have hFiniteApprox : ∀ x ∈ O, ∃ x' ∈ F, hPolar D D.y₀ (x - x') < δ ^ 2 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := fun h => by
      have := hcon x h
      simp [hPolar] at this
      linarith [pow_pos hδ 2]
    have hsep : Sep (insert x F) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact hx
        · exact hF.1 h
      · intro z hz z' hz' hNonzero
        rcases Finset.mem_insert.1 hz with h | h <;> rcases Finset.mem_insert.1 hz' with h' | h'
        · exact absurd (h.trans h'.symm) hNonzero
        · rw [h]; exact hcon z' h'
        · rw [h', ← hPairNeg, neg_sub]; exact hcon z h
        · exact hF.2 z h z' h' hNonzero
    have := hmax _ hsep
    rw [Finset.card_insert_of_notMem hxF] at this
    omega
  have hOrbitRep : ∀ x' ∈ F, ∃ h ∈ FrameworkConditions D, x' = h *ᵥ D.y₀ := fun x' hx' => (hF.1 hx').1
  choose! hh hMemOrbit hhx using hOrbitRep
  have hsub : {g : hasGraphSizeBound D.n | baseDisplacement D g ≤ s} ⊆ (FrameworkConditions D : Set (hasGraphSizeBound D.n))ᶜ ∪
      ⋃ x' ∈ F, {g : hasGraphSizeBound D.n | baseDisplacement D (of ((hh x')⁻¹ * of g)) ≤ r} := by
    intro g hg
    by_cases hGMem13 : g ∈ (FrameworkConditions D : Set (hasGraphSizeBound D.n))
    · right
      set x := of g *ᵥ D.y₀ with hxDef
      have hXMemO : x ∈ O := ⟨⟨of g, hGMem13, rfl⟩, hg⟩
      obtain ⟨x', hXPrimeMemF, hlt⟩ := hFiniteApprox x hXMemO
      refine Set.mem_iUnion₂.2 ⟨x', hXPrimeMemF, ?_⟩
      set h := hh x' with hDef2
      have hHMem : h ∈ FrameworkConditions D := hMemOrbit x' hXPrimeMemF
      have hXPrimeEq : x' = h *ᵥ D.y₀ := hhx x' hXPrimeMemF
      have hHAction := framework_condition_of_mem D hHMem
      have hInvMem : h⁻¹ ∈ FrameworkConditions D := ((quadBound2 D).2.2.1 h hHMem).2.1
      have hInvAction := framework_condition_of_mem D hInvMem
      have hXMem : x ∈ D.X := (framework_condition_of_mem D hGMem13).2 D.y₀ hy0
      have hpX : x' ∈ D.X := hXPrimeEq ▸ hHAction.2 D.y₀ hy0
      have hix : h⁻¹ *ᵥ x ∈ D.X := hInvAction.2 x hXMem
      have hip : h⁻¹ *ᵥ x' = D.y₀ := by
        rw [hXPrimeEq, mulVec_mulVec, nonsing_inv_mul _ hHAction.1.1, one_mulVec]
      show domainSeparation D D.y₀ (of ((hh x')⁻¹ * of g) *ᵥ D.y₀) ≤ r
      have hInvActionEq : of ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x := by
        show ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x
        rw [← mulVec_mulVec]
      rw [hInvActionEq]
      have ha : domainSeparation D x' x ≤ (1 + √s) ^ c * δ ^ 2 := by
        have h4 := hodge_norm_comparison D numBounds hpX hy0 (x - x')
        have hs' : domainSeparation D D.y₀ x' ≤ s := (hF.1 hXPrimeMemF).2
        calc domainSeparation D x' x = hPolar D x' (x - x') := rfl
          _ ≤ (1 + √(domainSeparation D D.y₀ x')) ^ c * hPolar D D.y₀ (x - x') := h4
          _ ≤ (1 + √s) ^ c * δ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) c) hlt.le (hnq _) (by positivity)
      have hDeltaSqEq : (1 + √s) ^ c * δ ^ 2 = r / (c * 2 ^ c) := by
        rw [hδ2, hK]; field_simp
      have hDiffNonneg : 0 ≤ domainSeparation D x' x := hodge_norm_nonneg_of_period D (mem_period_points_of_mem_X D hpX) _
      have hDiffLeDiv : domainSeparation D x' x ≤ r / (c * 2 ^ c) := ha.trans hDeltaSqEq.le
      have hOneLeDenom : (1 : ℝ) ≤ c * 2 ^ c := by
        have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
        nlinarith
      have hDiffLeOne : domainSeparation D x' x ≤ 1 := hDiffLeDiv.trans ((div_le_one (by linarith)).2 (hr1.trans hOneLeDenom))
      have hb1 := rho_mul_one_add_div_le_one D numBounds hix hy0
      rw [← hip, rho_invariant_under_action D modelDim (GrowthHypothesis.discriminant_estimates_le_bound modelDim) hInvAction hXMem hpX] at hb1
      rw [hip] at hb1
      have hb2 := one_le_rho_mul_pow D numBounds hXMem hpX
      have hDiffComparison := rho_pos D numBounds hXMem hpX
      have hle : 1 + domainSeparation D D.y₀ (h⁻¹ *ᵥ x) / c ≤ (1 + domainSeparation D x' x) ^ c :=
        le_of_mul_le_mul_left (hb1.trans hb2) hDiffComparison
      have hbe := one_add_pow_le_linear c hDiffNonneg hDiffLeOne
      have hScaledDiffLe : (2 : ℝ) ^ c * domainSeparation D x' x ≤ r / c := by
        calc (2 : ℝ) ^ c * domainSeparation D x' x ≤ 2 ^ c * (r / (c * 2 ^ c)) := by gcongr
          _ = r / c := by field_simp
      have hfin : domainSeparation D D.y₀ (h⁻¹ *ᵥ x) / c ≤ r / c := by linarith
      have hcpos : (0 : ℝ) < c := by linarith
      exact (div_le_div_iff_of_pos_right hcpos).1 hfin
    · left; exact hGMem13
  have hqm : Measurable (baseDisplacement D) := (continuous_base_displacement D).measurable
  have hU : ∀ x' ∈ F, ν {g : hasGraphSizeBound D.n | baseDisplacement D (of ((hh x')⁻¹ * of g)) ≤ r} = ν {g | baseDisplacement D g ≤ r} := by
    intro x' hx'
    have hinv := ((quadBound2 D).2.2.1 _ (hMemOrbit x' hx')).2.1
    have hm : @Measure.map (hasGraphSizeBound D.n) (hasGraphSizeBound D.n) _ _ (fun g : hasGraphSizeBound D.n => ((hh x')⁻¹ * of g : SquareMatrix D.n ℝ)) ν = ν :=
      hH.2.1 _ hinv
    have hL : @Measurable (hasGraphSizeBound D.n) (hasGraphSizeBound D.n) _ _ fun g : hasGraphSizeBound D.n => ((hh x')⁻¹ * of g : SquareMatrix D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := hasGraphSizeBound D.n))).measurable
    have hMeas10 : MeasurableSet {g : hasGraphSizeBound D.n | baseDisplacement D g ≤ r} := measurableSet_le hqm measurable_const
    calc ν {g : hasGraphSizeBound D.n | baseDisplacement D (of ((hh x')⁻¹ * of g)) ≤ r}
        = (@Measure.map (hasGraphSizeBound D.n) (hasGraphSizeBound D.n) _ _ (fun g : hasGraphSizeBound D.n => ((hh x')⁻¹ * of g : SquareMatrix D.n ℝ)) ν)
          {g | baseDisplacement D g ≤ r} := (Measure.map_apply hL hMeas10).symm
      _ = ν {g | baseDisplacement D g ≤ r} := by rw [hm]
  have hComplNull : ν (FrameworkConditions D : Set (hasGraphSizeBound D.n))ᶜ = 0 := hH.1
  calc ν {g | baseDisplacement D g ≤ s}
      ≤ ν ((FrameworkConditions D : Set (hasGraphSizeBound D.n))ᶜ ∪ ⋃ x' ∈ F, {g : hasGraphSizeBound D.n | baseDisplacement D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_mono hsub
    _ ≤ ν (FrameworkConditions D : Set (hasGraphSizeBound D.n))ᶜ + ν (⋃ x' ∈ F, {g : hasGraphSizeBound D.n | baseDisplacement D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ x' ∈ F, ν {g : hasGraphSizeBound D.n | baseDisplacement D (of ((hh x')⁻¹ * of g)) ≤ r} :=
        add_le_add (le_of_eq hComplNull) (measure_biUnion_finset_le _ _)
    _ = F.card * ν {g | baseDisplacement D g ≤ r} := by
        rw [zero_add, Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (⌊B⌋₊ : ENNReal) * ν {g | baseDisplacement D g ≤ r} := by
        gcongr
        exact_mod_cast Nat.le_floor (hbound F hF)

theorem ball_measure_polynomial_growth {ν : Measure (hasGraphSizeBound D.n)} (hH : isInvariantGroupMeasure D ν) (modelDim : ModelDimensionFormula) (quadBound2 : QuadraticFieldExtensionBound) (numBounds : PositiveExponentBound D) (hInputAux5 : latticePointPackingBound) :
    ∃ A : ℝ, 0 < A ∧ ∃ P : ℕ, (A = 2 ^ D.n * (4 * comparisonExponent D numBounds * 4 ^ comparisonExponent D numBounds + 1) ^ D.n ∧
      P = (comparisonExponent D numBounds + 1) * D.n) ∧ ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | baseDisplacement D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | baseDisplacement D g ≤ 1 / k} := by
  set c := comparisonExponent D numBounds
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast comparison_exponent_pos D numBounds
  refine ⟨2 ^ D.n * (4 * c * 4 ^ c + 1) ^ D.n, by positivity, (c + 1) * D.n, ⟨rfl, rfl⟩, fun k hk s hs => ?_⟩
  have hKReal2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < 1 / k := by positivity
  have hr1 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by linarith)]; exact hKReal2
  refine (ball_measure_doubling D hH modelDim quadBound2 numBounds hInputAux5 hr0 hr1 hs).trans ?_
  gcongr
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK0 : 0 < K := by positivity
  set Z := 2 * √s / √(1 / k / K) with hDataZ
  have hZNonneg : 0 ≤ Z := by positivity
  have hZ2 : Z ^ 2 = 4 * (k * s) * K := by
    rw [hDataZ, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsq : √s ≤ 1 + k * s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (√s - 1)]
  have h1s : 1 + √s ≤ 2 * (1 + k * s) := by nlinarith
  have hKBound : K ≤ c * 4 ^ c * (1 + k * s) ^ c := by
    have h2 : (1 + √s) ^ c ≤ 2 ^ c * (1 + k * s) ^ c := by
      rw [← mul_pow]; gcongr
    calc K = c * 2 ^ c * (1 + √s) ^ c := hK
      _ ≤ c * 2 ^ c * (2 ^ c * (1 + k * s) ^ c) := by gcongr
      _ = c * 4 ^ c * (1 + k * s) ^ c := by
        rw [show (4 : ℝ) ^ c = 2 ^ c * 2 ^ c by rw [← mul_pow]; norm_num]; ring
  have hKSNonneg : 0 ≤ k * s := by positivity
  have hZSqAddOneLe : Z ^ 2 + 1 ≤ (4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1) := by
    have h1 : (1 : ℝ) ≤ (1 + k * s) ^ (c + 1) := one_le_pow₀ (by linarith)
    have h2 : k * s * (1 + k * s) ^ c ≤ (1 + k * s) ^ (c + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + k * s) c]
    rw [hZ2]
    calc 4 * (k * s) * K + 1 ≤ 4 * (k * s) * (c * 4 ^ c * (1 + k * s) ^ c) + 1 := by gcongr
      _ = 4 * c * 4 ^ c * (k * s * (1 + k * s) ^ c) + 1 := by ring
      _ ≤ 4 * c * 4 ^ c * (1 + k * s) ^ (c + 1) + (1 + k * s) ^ (c + 1) := by gcongr
      _ = _ := by ring
  have hZAddOneLe : Z + 1 ≤ 2 * (Z ^ 2 + 1) := by nlinarith
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (by positivity)).trans ?_)
  calc (Z + 1) ^ D.n ≤ (2 * (Z ^ 2 + 1)) ^ D.n := by gcongr
    _ ≤ (2 * ((4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1))) ^ D.n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

theorem norm_bounds_along_orbit (numBounds : PositiveExponentBound D) {g : hasGraphSizeBound D.n} (hg : g ∈ (FrameworkConditions D : Set (hasGraphSizeBound D.n))) :
    0 < blockMinGram D (of g *ᵥ D.y₀) ∧ blockMinGram D (of g *ᵥ D.y₀) * (1 + baseDisplacement D g / comparisonExponent D numBounds) ≤ 1 ∧
      1 ≤ blockMinGram D (of g *ᵥ D.y₀) * (1 + baseDisplacement D g) ^ comparisonExponent D numBounds ∧ 0 ≤ baseDisplacement D g := by
  have hy0 := base_mem_X D
  have hx : of g *ᵥ D.y₀ ∈ D.X := (framework_condition_of_mem D hg).2 D.y₀ hy0
  have hr := rho_to_base_eq_norm D (mem_period_points_of_mem_X D hx)
  refine ⟨?_, ?_, ?_, hodge_norm_nonneg_of_period D D.mem _⟩
  · rw [← hr]; exact rho_pos D numBounds hx hy0
  · rw [← hr]; exact rho_mul_one_add_div_le_one D numBounds hx hy0
  · rw [← hr]; exact one_le_rho_mul_pow D numBounds hx hy0

theorem tail_integral_bound {ν : Measure (hasGraphSizeBound D.n)} (hH : isInvariantGroupMeasure D ν) (numBounds : PositiveExponentBound D) {A A₁ : ℝ} (hA : 0 < A) (hA₁ : 0 < A₁)
    {P : ℕ} (hMeasBound2 : ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | baseDisplacement D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | baseDisplacement D g ≤ 1 / k})
    (hScaleLe22 : ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
      (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (comparisonExponent D numBounds * k)) ^ (k / 2))
    {k : ℕ} (hk : 4 * (P + 1) + 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ g in {g | R ≤ k * baseDisplacement D g}, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      2 * ENNReal.ofReal (A * A₁ / R) * ν {g | baseDisplacement D g ≤ 1 / k} := by
  set c := comparisonExponent D numBounds
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast comparison_exponent_pos D numBounds
  have hOneLeK16 : 1 ≤ k := by omega
  have hKReal2 : (1 : ℝ) ≤ k := by exact_mod_cast hOneLeK16
  have hkReal : (0 : ℝ) < k := by linarith
  set ρ := R / k with hρ
  have hRhoPos : 0 < ρ := by positivity
  have hqm : Measurable (baseDisplacement D) := (continuous_base_displacement D).measurable
  set S : ℕ → Set (hasGraphSizeBound D.n) := fun j => {g | ρ * 2 ^ j ≤ baseDisplacement D g ∧ baseDisplacement D g ≤ ρ * 2 ^ (j + 1)}
  set m := ν {g | baseDisplacement D g ≤ 1 / k}
  have hsub : {g : hasGraphSizeBound D.n | R ≤ k * baseDisplacement D g} ⊆ ⋃ j, S j := by
    intro g hg
    have hRhoLe : ρ ≤ baseDisplacement D g := by
      rw [hρ, div_le_iff₀ hkReal, mul_comm]; exact hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (baseDisplacement D g / ρ) (by norm_num : (1 : ℝ) < 2)
    have hex : ∃ j, baseDisplacement D g ≤ ρ * 2 ^ (j + 1) := by
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ hRhoPos] at hn
      have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact hRhoLe
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at h
      exact (not_le.1 h).le
  have hG := ae_mem_framework D hH
  have hShellIntegralLe : ∀ j, ∫⁻ g in S j, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
    intro j
    set X := R * 2 ^ j with hX
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have hXPos6 : 0 < X := by linarith
    set F := ((1 + ρ * 2 ^ j / c) ^ (k / 2))⁻¹ with hF
    have hScaledRhoEq : 1 + ρ * 2 ^ j / c = 1 + X / (c * k) := by rw [hρ, hX]; field_simp
    have hbase : 0 < 1 + ρ * 2 ^ j / c := by positivity
    have hShellMeasurable : MeasurableSet (S j) :=
      (measurableSet_le measurable_const hqm).inter (measurableSet_le hqm measurable_const)
    have hae : ∀ᵐ g ∂(ν.restrict (S j)), ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ≤ ENNReal.ofReal F := by
      filter_upwards [ae_restrict_mem hShellMeasurable, ae_restrict_of_ae hG] with g hMemS4 hGMem13
      obtain ⟨h0, h1, -, hFourth9⟩ := norm_bounds_along_orbit D numBounds hGMem13
      refine ENNReal.ofReal_le_ofReal ?_
      have hOneLeBase : 1 ≤ 1 + baseDisplacement D g / c := le_add_of_nonneg_right (by positivity)
      have hGramLeOne : blockMinGram D (of g *ᵥ D.y₀) ≤ 1 := by nlinarith
      have hgi : blockMinGram D (of g *ᵥ D.y₀) ≤ (1 + baseDisplacement D g / c)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; exact h1
      calc √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ≤ blockMinGram D (of g *ᵥ D.y₀) ^ (k / 2) := sqrt_pow_le_pow_half h0.le hGramLeOne k
        _ ≤ ((1 + baseDisplacement D g / c)⁻¹) ^ (k / 2) := by gcongr
        _ = ((1 + baseDisplacement D g / c) ^ (k / 2))⁻¹ := inv_pow _ _
        _ ≤ F := by
          rw [hF]
          apply inv_anti₀ (by positivity)
          gcongr
          exact hMemS4.1
    calc ∫⁻ g in S j, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν
        ≤ ∫⁻ _ in S j, ENNReal.ofReal F ∂ν := lintegral_mono_ae hae
      _ = ENNReal.ofReal F * ν (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal F * ν {g | baseDisplacement D g ≤ ρ * 2 ^ (j + 1)} := by
          gcongr; exact fun g hg => hg.2
      _ ≤ ENNReal.ofReal F * (ENNReal.ofReal (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P) * m) := by
          gcongr; exact hMeasBound2 k hOneLeK16 _ (by positivity)
      _ = ENNReal.ofReal (F * (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P)) * m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
          gcongr ENNReal.ofReal ?_ * m
          have hNextScaleEq : k * (ρ * 2 ^ (j + 1)) = 2 * X := by rw [hρ, hX, pow_succ]; field_simp
          rw [hNextScaleEq]
          have hk' := hScaleLe22 k hk X hX1
          have hpos : 0 < (1 + X / (c * k)) ^ (k / 2) := by positivity
          calc F * (A * (1 + 2 * X) ^ P) ≤ F * (A * (A₁ / X * (1 + X / (c * k)) ^ (k / 2))) := by
                gcongr
            _ = A * A₁ / X := by
                rw [hF, hScaledRhoEq]; field_simp
            _ = A * A₁ / R * (2⁻¹) ^ j := by rw [hX, inv_pow]; field_simp
  have hGeometricSum : ∑' j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = 2 * ENNReal.ofReal (A * A₁ / R) := by
    have e : ∀ j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = ENNReal.ofReal (A * A₁ / R) * (2⁻¹) ^ j := by
      intro j
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  calc ∫⁻ g in {g | R ≤ k * baseDisplacement D g}, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν
      ≤ ∫⁻ g in ⋃ j, S j, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ g in S j, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := ENNReal.tsum_le_tsum hShellIntegralLe
    _ = 2 * ENNReal.ofReal (A * A₁ / R) * m := by rw [ENNReal.tsum_mul_right, hGeometricSum]
end

theorem nsmul_eq_zero_of_mem_kernel (modelDim : ModelDimensionFormula) (quadBound2 : QuadraticFieldExtensionBound) (hInputAux5 : latticePointPackingBound) : PureShimuraBounds2.TorusRealizesGoodSet.TwistedTorsionFiberOfHeightBounds := by
  intro D ν R₀ hH ⟨hData, r1, c₀, r2, _, _, c1, c2⟩ k hk'
  obtain ⟨numBounds, hRLe⟩ : ∃ h : PositiveExponentBound D, comparisonExponent D h ≤ R₀ := ⟨⟨c₀, c1, (c2 D le_rfl).1⟩, r2⟩
  obtain ⟨A, hA, P, ⟨eA, hPEq13⟩, hMeasBound2⟩ := ball_measure_polynomial_growth D hH modelDim quadBound2 numBounds hInputAux5
  obtain ⟨A₁, hA₁, hEntropyPairRight, hScaleLe22⟩ := exists_poly_le_pow_bound (comparisonExponent D numBounds) P (comparison_exponent_pos D numBounds)
  obtain ⟨hScaledLe, hTagCapacity⟩ := digitIndex hData r1 hRLe hPEq13 eA hEntropyPairRight
  have hk : 4 * (P + 1) + 2 ≤ k := by exact_mod_cast hTagCapacity.trans hk'
  clear eA hPEq13 hEntropyPairRight hTagCapacity hk'
  generalize PureShimuraBounds2.TorusRealizesGoodSet.X 2 (R₀ : ℝ) = Y at hScaledLe ⊢
  set c := comparisonExponent D numBounds with hcEq
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast comparison_exponent_pos D numBounds
  set E := Real.exp c with hE
  have hEPos : 0 < E := Real.exp_pos _
  dsimp only
  have hOneLeK16 : 1 ≤ k := by omega
  have hKReal2 : (1 : ℝ) ≤ k := by exact_mod_cast hOneLeK16
  have hkReal : (0 : ℝ) < k := by linarith
  set m := ν {g | baseDisplacement D g ≤ 1 / k} with hmDef
  have hm : 0 < m ∧ m < ⊤ := hH.2.2 (1 / k) (by positivity)
  have hG := ae_mem_framework D hH
  have hqm : Measurable (baseDisplacement D) := (continuous_base_displacement D).measurable
  have hcont : Continuous fun g : hasGraphSizeBound D.n => of g *ᵥ D.y₀ :=
    (continuous_id (X := hasGraphSizeBound D.n)).matrix_mulVec continuous_const
  have hgm : Measurable fun g : hasGraphSizeBound D.n => blockMinGram D (of g *ᵥ D.y₀) := (measurable_gram_norm D).comp hcont.measurable
  have hGramPowMeasurable : Measurable fun g : hasGraphSizeBound D.n => blockMinGram D (of g *ᵥ D.y₀) ^ k := hgm.pow_const k
  have hSqrtGramPowMeasurable : Measurable fun g : hasGraphSizeBound D.n => √(blockMinGram D (of g *ᵥ D.y₀) ^ k) := hGramPowMeasurable.sqrt
  have hPowLeExpOne : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k := by
          gcongr; linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  have hAeGramBounds : ∀ᵐ g ∂ν, 0 ≤ blockMinGram D (of g *ᵥ D.y₀) ^ k ∧
      blockMinGram D (of g *ᵥ D.y₀) ^ k ≤ √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∧ √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ≤ 1 ∧
        (baseDisplacement D g ≤ 1 / k → E⁻¹ ≤ blockMinGram D (of g *ᵥ D.y₀) ^ k) := by
    filter_upwards [hG] with g hg
    obtain ⟨h0, h1, h2, hFourth9⟩ := norm_bounds_along_orbit D numBounds hg
    set a := blockMinGram D (of g *ᵥ D.y₀)
    have hALeOne : a ≤ 1 := by
      have : 1 ≤ 1 + baseDisplacement D g / c := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hak : a ^ k ≤ 1 := pow_le_one₀ h0.le hALeOne
    have hAPowNonneg : 0 ≤ a ^ k := by positivity
    refine ⟨hAPowNonneg, ?_, ?_, ?_⟩
    · calc a ^ k = √((a ^ k) ^ 2) := (Real.sqrt_sq hAPowNonneg).symm
        _ ≤ √(a ^ k) := Real.sqrt_le_sqrt (by nlinarith)
    · calc √(a ^ k) ≤ √1 := Real.sqrt_le_sqrt hak
        _ = 1 := Real.sqrt_one
    · intro hq
      have hb : ((1 + baseDisplacement D g) ^ c)⁻¹ ≤ a := by
        rw [inv_le_comm₀ (by positivity) h0, ← one_div, div_le_iff₀ h0]; linarith [mul_comm a ((1 + baseDisplacement D g) ^ c)]
      have hb2 : ((1 + baseDisplacement D g) ^ c) ^ k ≤ E := by
        calc ((1 + baseDisplacement D g) ^ c) ^ k ≤ ((1 + 1 / (k : ℝ)) ^ c) ^ k := by gcongr
          _ = ((1 + 1 / (k : ℝ)) ^ k) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (Real.exp 1) ^ c := by gcongr
          _ = E := by rw [hE, ← Real.exp_nat_mul, mul_one]
      calc E⁻¹ ≤ (((1 + baseDisplacement D g) ^ c) ^ k)⁻¹ := inv_anti₀ (by positivity) hb2
        _ = (((1 + baseDisplacement D g) ^ c)⁻¹) ^ k := (inv_pow _ _).symm
        _ ≤ a ^ k := by gcongr
  have hS : MeasurableSet {g : hasGraphSizeBound D.n | 1 ≤ k * baseDisplacement D g} :=
    measurableSet_le measurable_const (measurable_const.mul hqm)
  have hMeas10 : MeasurableSet {g : hasGraphSizeBound D.n | baseDisplacement D g ≤ 1 / k} := measurableSet_le hqm measurable_const
  have hTailAtOne := tail_integral_bound D hH numBounds hA hA₁ hMeasBound2 hScaleLe22 hk (le_refl (1 : ℝ))
  have hIs : ∫⁻ g, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
    rw [← lintegral_add_compl _ hS]
    have hInnerIntegralLe : ∫⁻ g in {g : hasGraphSizeBound D.n | 1 ≤ k * baseDisplacement D g}ᶜ, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ m := by
      calc _ ≤ ∫⁻ _ in {g : hasGraphSizeBound D.n | 1 ≤ k * baseDisplacement D g}ᶜ, 1 ∂ν :=
            lintegral_mono_ae (ae_restrict_of_ae (hAeGramBounds.mono fun g h => ENNReal.ofReal_le_one.2 h.2.2.1))
        _ = ν {g : hasGraphSizeBound D.n | 1 ≤ k * baseDisplacement D g}ᶜ := by rw [setLIntegral_const, one_mul]
        _ ≤ m := by
          refine measure_mono fun g hg => ?_
          have h : k * baseDisplacement D g < 1 := not_le.1 hg
          show baseDisplacement D g ≤ 1 / k
          rw [le_div_iff₀ hkReal]; linarith [mul_comm (baseDisplacement D g) (k : ℝ)]
    calc _ ≤ 2 * ENNReal.ofReal (A * A₁ / 1) * m + m := add_le_add hTailAtOne hInnerIntegralLe
      _ = ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
        have e : ENNReal.ofReal (1 + 2 * (A * A₁)) = 1 + 2 * ENNReal.ofReal (A * A₁) := by
          rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two (mul_pos hA hA₁).le), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [div_one, e]
        ring
  have hSqrtIntegralFinite : ∫⁻ g, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν < ⊤ :=
    hIs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)
  have hint : Integrable (fun g : hasGraphSizeBound D.n => √(blockMinGram D (of g *ᵥ D.y₀) ^ k)) ν :=
    ⟨hSqrtGramPowMeasurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => Real.sqrt_nonneg _)).2 hSqrtIntegralFinite⟩
  have hPowIntegralLe : ∫⁻ g, ENNReal.ofReal (blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ∫⁻ g, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν :=
    lintegral_mono_ae (hAeGramBounds.mono fun g h => ENNReal.ofReal_le_ofReal h.2.1)
  have hPowIntegralLower : ENNReal.ofReal E⁻¹ * m ≤ ∫⁻ g, ENNReal.ofReal (blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν := by
    calc ENNReal.ofReal E⁻¹ * m = ∫⁻ _ in {g : hasGraphSizeBound D.n | baseDisplacement D g ≤ 1 / k}, ENNReal.ofReal E⁻¹ ∂ν :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in {g : hasGraphSizeBound D.n | baseDisplacement D g ≤ 1 / k}, ENNReal.ofReal (blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hMeas10, ae_restrict_of_ae hAeGramBounds] with g hg h
          exact ENNReal.ofReal_le_ofReal (h.2.2.2 hg)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hW : ∫ g, blockMinGram D (of g *ᵥ D.y₀) ^ k ∂ν = (∫⁻ g, ENNReal.ofReal (blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (hAeGramBounds.mono fun g h => h.1) hGramPowMeasurable.aestronglyMeasurable
  have hSqrtIntegralEq : ∫ g, √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν = (∫⁻ g, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) hSqrtGramPowMeasurable.aestronglyMeasurable
  have hPowIntegralFinite := hPowIntegralLe.trans_lt hSqrtIntegralFinite
  have hMassToRealPos : 0 < m.toReal := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have hRealIntegralLower : E⁻¹ * m.toReal ≤ ∫ g, blockMinGram D (of g *ᵥ D.y₀) ^ k ∂ν := by
    rw [hW]
    have := ENNReal.toReal_mono hPowIntegralFinite.ne hPowIntegralLower
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨hint, lt_of_lt_of_le (by positivity) hRealIntegralLower, ?_, ?_⟩
  · rw [hSqrtIntegralEq]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2).ne hIs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    calc _ ≤ (1 + 2 * (A * A₁)) * m.toReal := h1
      _ = (1 + 2 * (A * A₁)) * E * (E⁻¹ * m.toReal) := by field_simp
      _ ≤ (1 + 2 * (A * A₁)) * E * ∫ g, blockMinGram D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hScaledLe (le_trans (by positivity) hRealIntegralLower)
  · intro R hR1
    have hRPos : 0 < R := by linarith
    obtain ⟨ε, hEps⟩ : ∃ ε, ε = Y / R := ⟨_, rfl⟩
    have hε : 0 < ε := hEps ▸ div_pos (lt_of_lt_of_le (by positivity) hScaledLe) hRPos
    rw [← hEps]
    have ht := tail_integral_bound D hH numBounds hA hA₁ hMeasBound2 hScaleLe22 hk hR1
    have hT : MeasurableSet {g : hasGraphSizeBound D.n | R ≤ k * baseDisplacement D g} :=
      measurableSet_le measurable_const (measurable_const.mul hqm)
    have hTailIntegralEq : ∫ g in {g : hasGraphSizeBound D.n | R ≤ k * baseDisplacement D g}, √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν =
        (∫⁻ g in {g : hasGraphSizeBound D.n | R ≤ k * baseDisplacement D g}, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) hSqrtGramPowMeasurable.aestronglyMeasurable
    show ∫ g in {g : hasGraphSizeBound D.n | R ≤ k * baseDisplacement D g}, √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ε * ∫ g, blockMinGram D (of g *ᵥ D.y₀) ^ k ∂ν
    rw [hTailIntegralEq]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) hm.2).ne ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h1
    have hLeEps : 2 * (A * A₁ / R) ≤ ε * E⁻¹ := by
      rw [le_mul_inv_iff₀ hEPos, hEps, ← mul_div_assoc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hRPos.le
    calc _ ≤ 2 * (A * A₁ / R) * m.toReal := h1
      _ ≤ ε * E⁻¹ * m.toReal := by gcongr
      _ = ε * (E⁻¹ * m.toReal) := by ring
      _ ≤ ε * ∫ g, blockMinGram D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr

end PureShimura2.SubdataAndModularForms.Reduction27
