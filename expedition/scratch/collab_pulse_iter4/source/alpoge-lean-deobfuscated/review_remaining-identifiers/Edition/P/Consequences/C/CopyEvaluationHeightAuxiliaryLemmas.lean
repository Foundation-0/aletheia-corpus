/- Reading edition
Supplies auxiliary facts for independent curve copies, including nonvanishing
determinants, residue values of homogeneous polynomial evaluations, absolute value bounds,
height inequalities, and degree compatibility of simple functions.
-/

module
public import P.Consequences.N.NonarchimedeanEvaluationBounds
import P.Consequences.I.IntegerPolynomialDegreeAndNormBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData Finset

namespace CopyEvaluationBounds
variable {F : Type} [Field F]
lemma weight_test_cost_bound (hGrowthClosure : GrowthClosureProperties) {G G' : ℕ → ℕ} (hLift2 : Lift G G') (g k c : ℕ) (hc : c ≤ g) :
    let k' := 2 ^ c * (k + 1) - 1
    let D₀ := G (g + k')
    let D₁ := G (g + D₀)
    let g'' := D₁.factorial ^ 2 + (g + 1) * (D₁ + 1) + 2 * g +
      D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g)
    let bound37 := G g''
    2 ^ bound37 * (4 * D₁).factorial ^ bound37 ≤ 2 ^ G' (g + k) ∧
      (3 * g + 3) * ((G g + 2 * g + 2) * (4 * D₁ + 2) + (D₁ ^ 2 + 1) ^ g) + g ^ 2 + 2 ≤ G' (g + k) ∧
      arithmeticBound^[4] (G g + 1) * (4 * D₁ + 1) * (G g + 4 * D₁ + 2) ≤ G' (g + k) ∧
      G (g + D₁) + 2 * g + 1 ≤ G' (g + k) ∧
      D₁.factorial ^ 2 * (1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g) + g * (g + 1) + 2 ≤ G' (g + k) ∧
      G g ≤ G' g := by
  intro k' D₀ D₁ g'' bound37
  obtain ⟨hlt, -, -, hmono, hBounded, hGrowth, -⟩ := hGrowthClosure G hLift2.1
  set b := g + k
  have up : ∀ {x i j}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b := fun hx hy => (hBounded _ b _ _ hx hy).1
  have mul' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x * y ≤ G^[i + 1] b := fun hx hy => (hBounded _ b _ _ hx hy).2.1
  have pow' : ∀ {x y i}, x ≤ G^[i] b → y ≤ G^[i] b → x ^ y ≤ G^[i + 1] b :=
    fun hx hy => (hBounded _ b _ _ hx hy).2.2.1
  have hTwoPow : ∀ {x i}, x ≤ G^[i] b → 2 ^ x ≤ G^[i + 1] b := fun hx => (hBounded _ b _ _ hx hx).2.2.2.1
  have hFactorialStep : ∀ {x i}, x ≤ G^[i] b → x.factorial ≤ G^[i + 1] b := fun hx => (hBounded _ b _ _ hx hx).2.2.2.2.1
  have app' : ∀ {x i}, x ≤ G^[i] b → G x ≤ G^[i + 1] b := fun hx => (hBounded _ b _ _ hx hx).2.2.2.2.2
  have hG' : ∀ i ≤ 99, ∀ x ≤ G^[i] b, x ≤ G' b := fun i hi x hx => (up hx hi).trans (hLift2.2 b)
  have hg : g ≤ G^[0] b := by simp [b]
  have hSmallLe : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (hGrowth b)
  have hg3 : g ≤ G^[3] b := up hg (by norm_num)
  have hc0 : c ≤ G^[0] b := hc.trans hg
  have hKSucc : k + 1 ≤ G^[1] b := by simp only [Function.iterate_one]; have := hlt b; omega
  have hk' : k' ≤ G^[2] b := (Nat.sub_le _ _).trans (mul' (hTwoPow hc0) hKSucc)
  have hGAddK : g + k' ≤ G^[3] b := add' (up hg (by norm_num)) hk'
  have hD0Le : D₀ ≤ G^[4] b := app' hGAddK
  have hgAddDZero : g + D₀ ≤ G^[5] b := add' (up hg (by norm_num)) hD0Le
  have hDBound : D₁ ≤ G^[6] b := app' hgAddDZero
  have hSmallLe6 : ∀ n ≤ 10 ^ 9, n ≤ G^[6] b := fun n hn => up (hSmallLe n hn) (by norm_num)
  have hGLe6 : g ≤ G^[6] b := up hg (by norm_num)
  have hL : 4 * D₁ ≤ G^[7] b := mul' (hSmallLe6 4 (by norm_num)) hDBound
  have hL2 : 4 * D₁ + 2 ≤ G^[8] b := add' hL (up (hSmallLe6 2 (by norm_num)) (by norm_num))
  have hFourD1Succ : 4 * D₁ + 1 ≤ G^[8] b := add' hL (up (hSmallLe6 1 (by norm_num)) (by norm_num))
  have hFactFourD1 : (4 * D₁).factorial ≤ G^[8] b := hFactorialStep hL
  have hDOneFactorial : D₁.factorial ≤ G^[7] b := hFactorialStep hDBound
  have hDOneFactorialSq : D₁.factorial ^ 2 ≤ G^[8] b := pow' hDOneFactorial (up (hSmallLe6 2 (by norm_num)) (by norm_num))
  have hGAddDOne : G (g + D₁) ≤ G^[8] b := app' (add' hGLe6 hDBound)
  have hDOneSq : D₁ ^ 2 ≤ G^[7] b := pow' hDBound (hSmallLe6 2 (by norm_num))
  have hDOneSqAddOne : D₁ ^ 2 + 1 ≤ G^[8] b := add' hDOneSq (up (hSmallLe6 1 (by norm_num)) (by norm_num))
  have hFactProdBound : D₁.factorial ^ 2 * (G (g + D₁) + (D₁ ^ 2 + 1) * g) ≤ G^[11] b :=
    mul' (up hDOneFactorialSq (by norm_num)) (add' (up hGAddDOne (by norm_num)) (mul' hDOneSqAddOne (up hg (by norm_num))))
  have hcard : (g + 1) * (D₁ + 1) ≤ G^[8] b :=
    mul' (add' hGLe6 (hSmallLe6 1 (by norm_num))) (add' hDBound (hSmallLe6 1 (by norm_num)))
  have h2g : 2 * g ≤ G^[4] b := mul' (hSmallLe 2 (by norm_num)) hg3
  have hGppLe : g'' ≤ G^[14] b :=
    add' (add' (add' (up hDOneFactorialSq (by norm_num)) (up hcard (by norm_num))) (up h2g (by norm_num))) (up hFactProdBound (by norm_num))
  have hLambdaLe : bound37 ≤ G^[15] b := app' hGppLe
  have hN : 2 ^ bound37 * (4 * D₁).factorial ^ bound37 ≤ G^[17] b := mul' (up (hTwoPow hLambdaLe) le_rfl) (pow' (up hFactFourD1 (by norm_num)) hLambdaLe)
  have hGgLe : G g ≤ G^[1] b := app' hg
  refine ⟨?_, hG' 13 (by norm_num) _ ?_, hG' 21 (by norm_num) _ ?_, hG' 10 (by norm_num) _ ?_,
    hG' 13 (by norm_num) _ ?_, ?_⟩
  · calc _ ≤ G^[17] b := hN
      _ ≤ 2 ^ G^[17] b := (Nat.lt_two_pow_self).le
      _ ≤ 2 ^ G' b := Nat.pow_le_pow_right (by norm_num) (hG' 17 (by norm_num) _ le_rfl)
  · have h3g : 3 * g + 3 ≤ G^[5] b := add' (mul' (hSmallLe 3 (by norm_num)) hg3) (up (hSmallLe 3 (by norm_num)) (by norm_num))
    have hA : G g + 2 * g + 2 ≤ G^[6] b :=
      add' (add' (up hGgLe (by norm_num)) h2g) (up (hSmallLe 2 (by norm_num)) (by norm_num))
    have hB : (G g + 2 * g + 2) * (4 * D₁ + 2) ≤ G^[9] b := mul' (up hA (by norm_num)) hL2
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' hDOneSqAddOne (up hg (by norm_num))
    have hGSq : g ^ 2 ≤ G^[4] b := pow' hg3 (hSmallLe 2 (by norm_num))
    exact add' (add' (mul' (up h3g (by norm_num)) (add' hB hC)) (up hGSq (by norm_num)))
      (up (hSmallLe 2 (by norm_num)) (by norm_num))
  · have hrs : ∀ {x i}, 3 ≤ i → x ≤ G^[i] b → arithmeticBound x ≤ G^[i + 3] b := by
      intro x i hi hx
      unfold arithmeticBound
      have h1 : x + 1 ≤ G^[i + 1] b := add' hx (up (hSmallLe 1 (by norm_num)) hi)
      have h4 : 4 * (x + 1) ≤ G^[i + 2] b := mul' (up (hSmallLe 4 (by norm_num)) (by omega)) h1
      exact pow' h4 (up (hSmallLe 4 (by norm_num)) (by omega))
    have hx0 : G g + 1 ≤ G^[4] b := add' (up hGgLe (by norm_num)) (hSmallLe 1 (by norm_num))
    have r1 : arithmeticBound (G g + 1) ≤ G^[7] b := hrs (by norm_num) hx0
    have r2 : arithmeticBound (arithmeticBound (G g + 1)) ≤ G^[10] b := hrs (by norm_num) r1
    have hArithThree : arithmeticBound (arithmeticBound (arithmeticBound (G g + 1))) ≤ G^[13] b := hrs (by norm_num) r2
    have hArithFour : arithmeticBound (arithmeticBound (arithmeticBound (arithmeticBound (G g + 1)))) ≤ G^[16] b :=
      hrs (by norm_num) hArithThree
    have hR : arithmeticBound^[4] (G g + 1) ≤ G^[16] b := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
      exact hArithFour
    have hE : G g + 4 * D₁ + 2 ≤ G^[16] b := up
      (add' (add' (up hGgLe (by norm_num)) (up hL (by norm_num))) (up (hSmallLe 2 (by norm_num)) (by norm_num)) :
        G g + 4 * D₁ + 2 ≤ G^[9] b) (by norm_num)
    have hFourD1SuccLe : 4 * D₁ + 1 ≤ G^[16] b := up hFourD1Succ (by norm_num)
    have hP1 : arithmeticBound^[4] (G g + 1) * (4 * D₁ + 1) ≤ G^[17] b := mul' hR hFourD1SuccLe
    exact up (mul' hP1 (up hE (by norm_num) : G g + 4 * D₁ + 2 ≤ G^[17] b)) (by norm_num)
  · exact add' (add' (up hGAddDOne (by norm_num)) (up h2g (by norm_num))) (up (hSmallLe 1 (by norm_num)) (by norm_num))
  · have hGD1Sq : g * D₁ ^ 2 ≤ G^[8] b := mul' (up hg (by norm_num)) hDOneSq
    have hC : (D₁ ^ 2 + 1) ^ g ≤ G^[9] b := pow' hDOneSqAddOne (up hg (by norm_num))
    have hSumPowBound : 1 + g * D₁ ^ 2 + (D₁ ^ 2 + 1) ^ g ≤ G^[10] b :=
      add' (add' (up (hSmallLe 1 (by norm_num)) (by norm_num)) hGD1Sq) hC
    have hgg : g * (g + 1) ≤ G^[5] b := mul' (up hg3 (by norm_num)) (add' hg3 (hSmallLe 1 (by norm_num)))
    exact add' (add' (mul' (up hDOneFactorialSq (by norm_num)) hSumPowBound) (up hgg (by norm_num)))
      (up (hSmallLe 2 (by norm_num)) (by norm_num))
  · have h1 : G g ≤ G^[99] g := by
      have := hmono 1 99 g g (by norm_num) le_rfl
      simpa using this
    exact h1.trans (hLift2.2 g)

lemma copies_param_sub_ne_zero {k K ι : Type} [Field k] [Field K] [Algebra k K] (hIndepDet : IndependentEvaluationDetNonzero) (𝓑 : IntegralBasisData k K)
    [DecidableEq ι] (P : IndependentCurveCopies 𝓑.D ι) {i l : ι} (hIL : i ≠ l) : P.x i 𝓑.t - P.x l 𝓑.t ≠ 0 := by
  have hli : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s c h
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, add_zero, Algebra.smul_def, mul_one, map_eq_zero_iff _ (algebraMap k K).injective] at h
      exact ⟨h, rfl⟩
    · exfalso
      apply 𝓑.transcendental
      have ht : 𝓑.t = algebraMap k K (-s / c) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
        rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero (algebraMap k K)).2 hc)]
        linear_combination h
      rw [ht]
      exact isAlgebraic_algebraMap _
  let e : Fin 2 ↪ ι := ⟨![i, l], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  have hDet27 := hIndepDet k K 𝓑.D ι (Fin 2) P e ![1, 𝓑.t] hli
  rw [Matrix.det_fin_two] at hDet27
  change P.x i 1 * P.x l 𝓑.t - P.x i 𝓑.t * P.x l 1 ≠ 0 at hDet27
  rw [map_one, map_one, one_mul, mul_one] at hDet27
  intro h
  apply hDet27
  linear_combination -h

lemma copy_basis_det_ne_zero {k K M : Type} [Field k] [Field K] [Algebra k K] (hIndepDet : IndependentEvaluationDetNonzero) (hDiffBasis4 : DifferentialBasisProperties)
    [CharZero k] (𝓑 : IntegralBasisData k K) [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M) :
    (Matrix.of fun b c => P.x (.inr (j c)) (𝓑.s b)).det ≠ 0 := by
  have h := hIndepDet k K 𝓑.D (𝓑.Index2 ⊕ M) 𝓑.Index2 P (j.trans ⟨Sum.inr, Sum.inr_injective⟩) 𝓑.s
    (hDiffBasis4 k K 𝓑).1
  rw [← Matrix.det_transpose]
  exact h

lemma card_evaluation_set_le {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K}
    (action4 : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ Empty)) (point12 : RationalPoint2 action4.L F) (D₀ D₁ g : ℕ) (hg : Fintype.card 𝓑.Index2 ≤ g) :
    (hankelPowerFamily action4 point12 D₀ D₁).card ≤ (g + 1) * (D₁ + 1) := by
  classical
  unfold hankelPowerFamily
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
  exact Nat.mul_le_mul (by omega) (by omega)

omit [Field F] in
lemma card_support_le_of_homogeneous {R A : Type} [CommSemiring R] [Fintype A] {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) : H.support.card ≤ (d + 1) ^ Fintype.card A := by
  classical
  have hle : ∀ β ∈ H.support, ∀ a, β a ≤ d := by
    intro β hβ a
    have hIndexWeightEq : ∑ i ∈ β.support, β i = d := by
      have := hH (MvPolynomial.mem_support_iff.1 hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    by_cases ha : a ∈ β.support
    · rw [← hIndexWeightEq]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
    · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
  let f : (A →₀ ℕ) → A → Fin (d + 1) := fun β a => ⟨min (β a) d, by omega⟩
  have hinj : Set.InjOn f H.support := by
    intro β hβ β' hβ' he
    ext a
    have := congr_arg (fun g => (g a : ℕ)) he
    simp only [f] at this
    rwa [min_eq_left (hle β hβ a), min_eq_left (hle β' hβ' a)] at this
  calc H.support.card ≤ (Finset.univ : Finset (A → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (d + 1) ^ Fintype.card A := by simp

lemma quotOfSize_pow_aeval_homogeneous (hPolyBounds3 : PolynomialBoundProperties) {K L A τ : Type} [Field K] [Algebra F K] [Field L] [Algebra F L]
    [Fintype A] (x : K →ₐ[F] L) (s : A → K) (homogPoly2 : MvPolynomial A F) {d : ℕ} (hH : homogPoly2.IsHomogeneous d)
    (W : τ → L) (varIndex : A → τ) (monomialVar : (A →₀ ℕ) → τ) (hs : ∀ a, W (varIndex a) = x (s a))
    (hc : ∀ β ∈ homogPoly2.support, W (monomialVar β) = x (algebraMap F K (homogPoly2.coeff β))) (p : ℕ) :
    QuotOfSize2 (p * (1 + Fintype.card A * d + (d + 1) ^ Fintype.card A)) W (x (MvPolynomial.aeval s homogPoly2) ^ p) := by
  classical
  set g₀ := 1 + Fintype.card A * d + (d + 1) ^ Fintype.card A
  let term : (A →₀ ℕ) → MvPolynomial τ ℤ := fun β =>
    MvPolynomial.X (monomialVar β) * ∏ a ∈ β.support, MvPolynomial.X (varIndex a) ^ β a
  let P0 : MvPolynomial τ ℤ := ∑ β ∈ homogPoly2.support, term β
  have hmono : ∀ {g g' : ℕ} {Q : MvPolynomial τ ℤ}, g ≤ g' → Bounded2 g Q → Bounded2 g' Q :=
    fun hg hQ => (hPolyBounds3 τ τ _ _ _ 0).1 hg hQ
  have hX : ∀ i, Bounded2 1 (MvPolynomial.X i : MvPolynomial τ ℤ) := (hPolyBounds3 τ τ 0 0 0 0).2.2.1
  have hTermBounded : ∀ β ∈ homogPoly2.support, Bounded2 (1 + Fintype.card A * d) (term β) := by
    intro β hβ
    have hExpLe : ∀ a, β a ≤ d := by
      intro a
      have hIndexWeightEq : ∑ i ∈ β.support, β i = d := by
        have := hH (MvPolynomial.mem_support_iff.1 hβ)
        simpa [Finsupp.weight_apply, Finsupp.sum] using this
      by_cases ha : a ∈ β.support
      · rw [← hIndexWeightEq]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) ha
      · rw [Finsupp.notMem_support_iff.1 ha]; exact Nat.zero_le _
    have hMonomBounded : ∀ a ∈ β.support, Bounded2 d (MvPolynomial.X (varIndex a) ^ β a : MvPolynomial τ ℤ) := by
      intro a _
      have := (hPolyBounds3 τ τ 1 0 (MvPolynomial.X (varIndex a)) 0).2.2.2.2.2.2.2.1 (hX _) (β a)
      exact hmono (by simpa using hExpLe a) this
    have hProdBounded := ((hPolyBounds3 τ A d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 β.support
      (fun a => MvPolynomial.X (varIndex a) ^ β a) hMonomBounded).2
    have hcard : β.support.card * d ≤ Fintype.card A * d := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    exact (hPolyBounds3 τ τ 1 (Fintype.card A * d) (MvPolynomial.X (monomialVar β)) _).2.2.2.2.2.2.1 (hX _) (hmono hcard hProdBounded)
  have hP0 : Bounded2 g₀ P0 := by
    have h := ((hPolyBounds3 τ (A →₀ ℕ) (1 + Fintype.card A * d) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 homogPoly2.support term
      hTermBounded).1
    exact hmono (by have := card_support_le_of_homogeneous hH; omega) h
  refine ⟨P0 ^ p, 1, (hPolyBounds3 τ τ g₀ 0 P0 0).2.2.2.2.2.2.2.1 hP0 p, ?_, by simp, ?_⟩
  · have := (hPolyBounds3 τ τ (p * g₀) 0 0 0).2.2.2.1 1 (by
      have : 1 ≤ 2 ^ (p * g₀) := Nat.one_le_two_pow
      simpa using this)
    simpa using this
  · rw [map_one, one_mul, map_pow]
    congr 1
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
    simp only [P0, term, map_sum, map_mul, map_prod, map_pow, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [hc β hβ]
    simp only [hs]


lemma mv_aeval_mem_and_point_eval (hV : PlaceResidueProperties) {K : Type} [NumberField F] [Field K] [Algebra F K] (O : points2 F K)
    {A : Type} (v : A → K) (hWitness : ∀ a, v a ∈ O.1) (H : MvPolynomial A F) :
    MvPolynomial.aeval v H ∈ O.1 ∧
      residueValue O (MvPolynomial.aeval v H) = MvPolynomial.aeval (fun a => residueValue O (v a)) H := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact ⟨O.2.1 c, by simpa using hc c⟩
  | add p r hp hr =>
    have e := hφ (⟨_, hp.1⟩ + ⟨_, hr.1⟩)
    rw [map_add, hφ, hφ] at e
    refine ⟨by rw [map_add]; exact add_mem hp.1 hr.1, ?_⟩
    rw [map_add, map_add, ← hp.2, ← hr.2, e]; rfl
  | mul_X p a hp =>
    have e := hφ (⟨_, hp.1⟩ * ⟨_, hWitness a⟩)
    rw [map_mul, hφ, hφ] at e
    refine ⟨by rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp.1 (hWitness a), ?_⟩
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← hp.2, e]; rfl

lemma val_pow2 {L : Type} [Field L] (z : RationalPoint2 L F) {a : L} (ha : a ∈ z.A) (n : ℕ) :
    z.val (a ^ n) = z.val a ^ n := by
  have han : a ^ n ∈ z.A := z.A.pow_mem ha n
  simp only [RationalPoint2.val, ha, han, ↓reduceDIte]
  rw [← map_pow]; rfl

lemma segmentPoint_unit_eq {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    segmentPoint (fun _ : Unit => v) H = MvPolynomial.C (MvPolynomial.aeval v H) * MvPolynomial.X () ^ d := by
  unfold segmentPoint
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  conv_lhs => rw [MvPolynomial.as_sum H]
  conv_rhs => rw [MvPolynomial.as_sum H]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hd : ∑ i ∈ β.support, β i = d := by
    have := hH (MvPolynomial.mem_support_iff.1 hβ)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd, MvPolynomial.algebraMap_eq,
    ← map_pow, ← map_prod]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, map_mul]
  ring

lemma coeff_segmentPoint_unit {R A : Type} [CommRing R] (v : A → R) {H : MvPolynomial A R} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    (segmentPoint (fun _ : Unit => v) H).coeff (Finsupp.single () d) = MvPolynomial.aeval v H := by
  rw [segmentPoint_unit_eq v hH, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial]
  simp


lemma val_pow_aeval_copy (hV : PlaceResidueProperties) {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K}
    {q : 𝓑.Index2 → points2 F K} {M : Type} [DecidableEq M] {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)} {z : RationalPoint2 P.L F}
    {x : M → points2 F K} (hz : CompatibleSpecialization P z (Sum.elim q x)) (i : M) (hs : ∀ a, 𝓑.s a ∈ (x i).1)
    (homogPoly2 : MvPolynomial 𝓑.Index2 F) (p : ℕ) :
    z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s homogPoly2) ^ p) =
      MvPolynomial.aeval (fun a => z.val (coordinateValue P (.inr i) a)) homogPoly2 ^ p := by
  obtain ⟨hmem, hValBound⟩ := mv_aeval_mem_and_point_eval hV (x i) 𝓑.s hs homogPoly2
  have h1 := hz.mem (.inr i) _ hmem
  have hWitness : ∀ a, z.val (coordinateValue P (.inr i) a) = residueValue (x i) (𝓑.s a) := fun a => (hz.mem (.inr i) _ (hs a)).2
  rw [val_pow2 z h1.1, h1.2]
  simp only [Sum.elim_inr] at hValBound ⊢
  rw [hValBound]
  simp_rw [hWitness]

lemma abs_val_pow_aeval_le (hV : PlaceResidueProperties) {K : Type} [NumberField F] [Field K] [Algebra F K]
    {𝓑 : IntegralBasisData F K} {q : 𝓑.Index2 → points2 F K} {M : Type} [DecidableEq M] {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)}
    {z : RationalPoint2 P.L F} {x : M → points2 F K} (hz : CompatibleSpecialization P z (Sum.elim q x)) (i : M)
    (hs : ∀ a, 𝓑.s a ∈ (x i).1) (w : AbsoluteValue F ℝ) (hna : IsNonarchimedean w)
    {homogPoly2 : MvPolynomial 𝓑.Index2 F} {d : ℕ} (hH : homogPoly2.IsHomogeneous d) (hc : ∀ β, w (homogPoly2.coeff β) ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (hWitness : ∀ a, w (z.val (coordinateValue P (.inr i) a)) ≤ μ) (p : ℕ) :
    w (z.val (P.x (.inr i) (MvPolynomial.aeval 𝓑.s homogPoly2) ^ p)) ≤ μ ^ (d * p) := by
  rw [val_pow_aeval_copy hV hz i hs homogPoly2 p, map_pow, pow_mul]
  exact pow_le_pow_left₀ (w.nonneg _) (abs_aeval_le_pow_of_homogeneous w hna hH hc hμ hWitness) p

lemma abs_aeval_pow_le_of_restriction [CharZero F] {L : ℕ} {A : Type} (w : AbsoluteValue F ℝ) (S : LeveledWeightedFiltration F Unit L)
    (μ ν θ : ℝ) (hS : ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ ^ α i) * ν ^ ρ)
    {homogPoly2 : MvPolynomial A F} {d p : ℕ} (hH : homogPoly2.IsHomogeneous d) (v : A → F) {ρ : ℝ} {l : ℕ}
    (hCoeffMem69 : ∀ β : Unit →₀ ℕ, (segmentPoint (fun _ : Unit => v) (homogPoly2 ^ p)).coeff β ∈
      S.V (β.sum fun i k => k • Pi.single i 1) ρ l) :
    w (MvPolynomial.aeval v homogPoly2 ^ p) ≤ θ ^ l * μ ^ (d * p) * ν ^ ρ := by
  have hHp : (homogPoly2 ^ p).IsHomogeneous (d * p) := by
    simpa [mul_comm] using hH.pow p
  have h := (hS _ _ _ _).1 (hCoeffMem69 (Finsupp.single () (d * p)))
  rw [coeff_segmentPoint_unit v hHp, map_pow] at h
  have hw : ((Finsupp.single () (d * p)).sum fun i k => k • (Pi.single i 1 : Unit → ℤ)) =
      fun _ => ((d * p : ℕ) : ℤ) := by
    rw [Finsupp.sum_single_index (by simp)]; ext u; simp
  rw [hw] at h
  simpa only [Finset.univ_unique, Finset.prod_singleton, zpow_natCast] using h

lemma ht_nonneg5 [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

lemma ht_zero2 [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

lemma degreeCompatible_aeval_param {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (p : F[X]) (hp : p.natDegree ≤ g) (hph : ∀ j, ht (p.coeff j) ≤ H) :
    DegreeCompatible F t y g H (Polynomial.aeval t p) := by
  refine ⟨Polynomial.C p, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hp
    · simp
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hph j
    · simpa [ht_zero2] using hH
  · rw [Polynomial.coeff_one]; split_ifs
    · simpa [ht, Height.logHeight₁_one] using hH
    · simpa [ht_zero2] using hH
  · simp

lemma degreeCompatible_param_pow_mul {K : Type} [NumberField F] [Field K] [Algebra F K] {t y f : K} {g : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (hf : DegreeCompatible F t y g H f) (j : ℕ) : DegreeCompatible F t y (g + j) H (t ^ j * f) := by
  obtain ⟨A, B, hB, hA, hBAux, hAH, hB3, he⟩ := hf
  refine ⟨A * Polynomial.C (Polynomial.X ^ j), B, hB, ⟨?_, fun i => ?_⟩, hBAux.trans (Nat.le_add_right _ _),
    fun i n => ?_, hB3, ?_⟩
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (hA.1.trans (Nat.le_add_right _ _))
  · rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_le).trans (add_le_add (hA.2 i) (by simp))
  · rw [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact hAH i _
    · simpa [ht_zero2] using hH
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
    ring

lemma quotOfSize_of_bounded {τ L : Type} [CommRing L] [Nontrivial L] {g : ℕ} (w : τ → L)
    (Q : MvPolynomial τ ℤ) (hQ : Bounded2 g Q) : QuotOfSize2 g w (MvPolynomial.aeval w Q) := by
  refine ⟨Q, 1, hQ, ⟨by simp, ?_⟩, by simp, by simp⟩
  have h1 : (1 : MvPolynomial τ ℤ).support = {0} := by simp
  simp [h1, Nat.one_le_two_pow]

lemma det_mem_and_val_det3 {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (z : RationalPoint2 L F) (mat4 : Matrix ι ι L)
    (h : ∀ b c, mat4 b c ∈ z.A) : mat4.det ∈ z.A ∧ z.val mat4.det = (mat4.map z.val).det := by
  set liftedMatrix : Matrix ι ι z.A := fun b c => ⟨mat4 b c, h b c⟩ with hMz
  have h1 : mat4 = liftedMatrix.map z.A.subtype := by ext b c; rfl
  have h2 : mat4.map z.val = liftedMatrix.map z.φ := by
    ext b c
    simp only [Matrix.map_apply, RationalPoint2.val, h b c, ↓reduceDIte, hMz]
    rfl
  have hDet27 : mat4.det = z.A.subtype liftedMatrix.det := by
    rw [RingHom.map_det]; exact congrArg Matrix.det h1
  refine ⟨by rw [hDet27]; exact (liftedMatrix.det).2, ?_⟩
  rw [h2, ← (show z.φ liftedMatrix.det = (liftedMatrix.map z.φ).det from RingHom.map_det z.φ liftedMatrix), hDet27]
  have hm : z.A.subtype liftedMatrix.det ∈ z.A := (liftedMatrix.det).2
  simp only [RationalPoint2.val, hm, ↓reduceDIte]
  rfl

lemma val_sub6 {L : Type} [Field L] (z : RationalPoint2 L F) {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  have hab : a - b ∈ z.A := z.A.sub_mem ha hb
  simp only [RationalPoint2.val, ha, hb, hab, ↓reduceDIte]
  rw [← map_sub]; rfl

lemma ht_add_le3 [NumberField F] (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hTotalWeight : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [hTotalWeight] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

lemma ht_natCast_le [NumberField F] (c : ℕ) : ht (c : F) ≤ c := by
  induction c with
  | zero => simp [ht, Height.logHeight₁_zero]
  | succ c ih =>
    have h1 : ht (1 : F) = 0 := by simp [ht, Height.logHeight₁_one]
    have h := ht_add_le3 (c : F) 1
    have hl : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    push_cast
    linarith

lemma ht_neg3 [NumberField F] (x : F) : ht (-x) = ht x := by
  simp [ht, Height.logHeight₁_neg]

lemma degreeCompatible_param_sub_const {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : DegreeCompatible F t y 1 Hc (t - algebraMap F K c) := by
  have hHcNonneg3 : 0 ≤ Hc := (ht_nonneg5 c).trans hc
  have he : t - algebraMap F K c = Polynomial.aeval t (Polynomial.X - Polynomial.C c) := by simp
  rw [he]
  refine degreeCompatible_aeval_param t y hHcNonneg3 _ (Polynomial.natDegree_X_sub_C_le c) fun j => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs with h1 h2
  · omega
  · simpa [ht, Height.logHeight₁_one] using hHcNonneg3
  · simpa [ht_neg3] using hc
  · simpa [ht_zero2] using hHcNonneg3

lemma represents_const {K : Type} [NumberField F] [Field K] [Algebra F K] (t y : K) {Hc : ℝ} (c : F)
    (hc : ht c ≤ Hc) : DegreeCompatible F t y 0 Hc (algebraMap F K c) := by
  have hHcNonneg3 : 0 ≤ Hc := (ht_nonneg5 c).trans hc
  have he : algebraMap F K c = Polynomial.aeval t (Polynomial.C c) := by simp
  rw [he]
  refine degreeCompatible_aeval_param t y hHcNonneg3 _ (by simp) fun j => ?_
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · simpa [ht_zero2] using hHcNonneg3

lemma le_mul_one_add_of_le2 {a H c : ℝ} (ha : a ≤ H) (hH : 0 ≤ H) (hc : 1 ≤ c) : a ≤ c * (1 + H) := by
  nlinarith

lemma le_mul_one_add_of_le {a H c : ℝ} (ha : a ≤ c) (h0 : 0 ≤ a) (hH : 0 ≤ H) : a ≤ c * (1 + H) := by
  nlinarith

lemma weighted_log_bound_le {R m D₁ Gg G'' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hm' : m + 1 ≤ 4 * D₁ + 1)
    (hRBound25 : R * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'') :
    (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1)) ≤ G'' * (1 + H) := by
  have hLogLe : Real.log ((m : ℝ) + 1) ≤ m := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
  have hMSuccLe : ((m : ℝ) + 1) ≤ 4 * D₁ + 1 := by exact_mod_cast hm'
  have hRBound2 : (R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2) ≤ G'' := by exact_mod_cast hRBound25
  have hRNonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hGNonneg : (0 : ℝ) ≤ Gg := Nat.cast_nonneg _
  have hinner : 1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1) ≤ (Gg + 4 * D₁ + 2) * (1 + H) := by
    have : (m : ℝ) ≤ 4 * D₁ := by linarith
    nlinarith
  calc (R : ℝ) * ((m : ℝ) + 1) * (1 + Gg * (1 + H) + Real.log ((m : ℝ) + 1))
      ≤ ((R : ℝ) * (4 * D₁ + 1)) * ((Gg + 4 * D₁ + 2) * (1 + H)) := by
        push_cast
        apply mul_le_mul (mul_le_mul_of_nonneg_left hMSuccLe hRNonneg) hinner
        · have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ m + 1); positivity
        · positivity
    _ = ((R : ℝ) * (4 * D₁ + 1) * (Gg + 4 * D₁ + 2)) * (1 + H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hRBound2 (by linarith)

lemma quotOfSize_mono2 {τ L : Type} [CommRing L] {g g' : ℕ} {W : τ → L} {u : L} (hu : QuotOfSize2 g W u)
    (hg : g ≤ g') : QuotOfSize2 g' W u := by
  obtain ⟨a, b, ha, hb, hRel, he⟩ := hu
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans (Nat.pow_le_pow_right two_pos hg)⟩,
    ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, hRel, he⟩

lemma val_logDerivative_copy {K : Type} [NumberField F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K}
    {q : 𝓑.Index2 → points2 F K} {M : Type} [DecidableEq M] {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)} {z : RationalPoint2 P.L F}
    {x : M → points2 F K} (hz : CompatibleSpecialization P z (Sum.elim q x)) (i : M) {f : K} (hf : f ∈ (x i).1)
    (hDf : 𝓑.D f ∈ (x i).1) (hNonzero : residueValue (x i) f ≠ 0) :
    z.val (P.pd (.inr i) (P.x (.inr i) f) / P.x (.inr i) f) = residueValue (x i) (𝓑.D f) / residueValue (x i) f := by
  have h1 := hz.mem (.inr i) f hf
  have h2 := hz.mem (.inr i) _ hDf
  simp only [Sum.elim_inr] at h1 h2
  simp only [P.pdOnVars, ↓reduceIte]
  have hinv := hz.inv _ h1.1 (by rw [h1.2]; exact hNonzero)
  have hmul : z.val (P.x (.inr i) (𝓑.D f) * (P.x (.inr i) f)⁻¹) =
      z.val (P.x (.inr i) (𝓑.D f)) * z.val (P.x (.inr i) f)⁻¹ := by
    have hab := z.A.mul_mem h2.1 hinv
    simp only [RationalPoint2.val, h2.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  have hMulInv : z.val (P.x (.inr i) f) * z.val (P.x (.inr i) f)⁻¹ = 1 := by
    have hab := z.A.mul_mem h1.1 hinv
    have hx0 : P.x (.inr i) f ≠ 0 := by
      intro h0; apply hNonzero; rw [← h1.2, h0]; simp only [RationalPoint2.val, z.A.zero_mem, ↓reduceDIte]; exact map_zero z.φ
    have : z.val (P.x (.inr i) f * (P.x (.inr i) f)⁻¹) = 1 := by
      rw [mul_inv_cancel₀ hx0]; simp only [RationalPoint2.val, z.A.one_mem, ↓reduceDIte]; exact map_one z.φ
    rw [← this]
    simp only [RationalPoint2.val, h1.1, hinv, hab, ↓reduceDIte]
    rw [← map_mul]; rfl
  rw [div_eq_mul_inv, hmul, h2.2, div_eq_mul_inv, eq_inv_of_mul_eq_one_right hMulInv, h1.2]

lemma copy_mem_sub_self {K : Type} [Field K] [Algebra F K] {D : Derivation F K K} {ι : Type} [DecidableEq ι]
    (P : IndependentCurveCopies D ι) (i : ι) (f : K) : P.x i f ∈ P.sub2 {i} :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨i, rfl, f, rfl⟩)

end CopyEvaluationBounds
end ArithmeticResults.Curves2
