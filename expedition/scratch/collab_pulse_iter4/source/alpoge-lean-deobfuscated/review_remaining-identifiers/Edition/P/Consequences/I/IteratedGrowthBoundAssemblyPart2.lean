/- Reading edition
Defines explicit factorial and power constants, proves sums, products, powers and
factorials stay below successive growth iterates, and combines these to bound a
determinant constant by the ninety‑ninth iterate.
-/

module
public import P.Consequences.E.ExpressionComplexityAndPointHeights

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData Finset ArithmeticResults.Curves2.PointExpressionBounds

section GrowthSection2
variable {G : ℕ → ℕ}

private def factorialConst (g : ℕ) : ℕ := 3 * (g.factorial * (g * (g + 3) + 3) + 1)

private def quadraticConst (g : ℕ) : ℕ := g * (g + 5) + 4

private def quarticThreshold (g : ℕ) : ℕ := (g + 1) ^ 2 * (factorialConst g + 6)

private def hankelSizeBound (g D : ℕ) : ℕ :=
  2 * ((2 * D).factorial + 1) + (quarticThreshold g * quadraticConst g) ^ (4 ^ (2 * D))

private def determinantSizeBound (g D : ℕ) : ℕ :=
  D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (hankelSizeBound g D + 3)) ^ D + 1) + 1

private lemma le_pow_four_of_threshold_le (g X : ℕ) (hX : quarticThreshold g ≤ X) (h1 : 1 ≤ X) :
    (g + 1) * ((g + 1) * (factorialConst g + 2 * X ^ 3 + 1) + 1 + 1) + 1 ≤ X ^ 4 := by
  have hY : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ h1
  unfold quarticThreshold at hX
  generalize hS : factorialConst g = S at hX ⊢
  have ha : 1 ≤ g + 1 := by omega
  generalize g + 1 = a at ha hX ⊢
  generalize hY' : X ^ 3 = Y at hY
  have hXPowFourEq : X ^ 4 = X * Y := by rw [← hY']; ring
  rw [hXPowFourEq]
  have e1 : S + 2 * Y + 4 ≤ (S + 6) * Y := by nlinarith
  have e2 : a * (a * (S + 2 * Y + 1) + 1 + 1) + 1 ≤ a ^ 2 * (S + 2 * Y + 4) := by nlinarith
  have hScaledSumLe : a ^ 2 * (S + 2 * Y + 4) ≤ a ^ 2 * ((S + 6) * Y) := Nat.mul_le_mul_left _ e1
  have hScaledProductLe : a ^ 2 * ((S + 6) * Y) ≤ X * Y := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hX
  omega

private lemma le_growth (hG : Good G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private lemma iterate_monotone (hG : Good G) (b : ℕ) : Monotone fun i => G^[i] b :=
  monotone_nat_of_le_succ fun i => by
    simp only [Function.iterate_succ_apply']
    exact le_growth hG _

private lemma le_iterate_of_le2 (hG : Good G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (iterate_monotone hG b hij)

private lemma pow_le_growth3 (hG : Good G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x ^ y ≤ G B :=
  calc x ^ y ≤ (B + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma mul_le_growth2 (hG : Good G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x * y ≤ G B :=
  calc x * y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma add_le_growth (hG : Good G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x + y ≤ G B :=
  calc x + y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma add_le_iterate_succ2 (hG : Good G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact add_le_growth hG hx hy

private lemma mul_le_iterate_succ2 (hG : Good G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact mul_le_growth2 hG hx hy

private lemma pow_le_iterate_succ3 (hG : Good G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact pow_le_growth3 hG hx hy

private lemma factorial_le_iterate_succ3 (hG : Good G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.factorial_le_pow x).trans (pow_le_growth3 hG hx hx)

private lemma small_le_iterate_succ (hG : Good G) {c : ℕ} (hc : c ≤ 4) (i b : ℕ) :
    c ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h : 2 ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := hG.2 (G^[i] b)
  omega

private lemma det_bound_le_iterate_ninety_nine (hG : Good G) (g D : ℕ) :
    determinantSizeBound g D * (G (g + 2 * D) + (2 * D).factorial + 1) ≤ G^[99] (g + D) := by
  set b := g + D
  have hg : g ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have hD : D ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] b := small_le_iterate_succ hG (by norm_num) 0 b
  have h2 : 2 ≤ G^[1] b := small_le_iterate_succ hG (by norm_num) 0 b
  have h3 : 3 ≤ G^[1] b := small_le_iterate_succ hG (by norm_num) 0 b
  have h4 : 4 ≤ G^[1] b := small_le_iterate_succ hG (by norm_num) 0 b
  have h5 : 5 ≤ G^[2] b := by simpa using add_le_iterate_succ2 hG h4 h1
  have hSixLeIterate : 6 ≤ G^[2] b := by simpa using add_le_iterate_succ2 hG h3 h3
  have hg1 : g + 1 ≤ G^[2] b := add_le_iterate_succ2 hG (le_iterate_of_le2 hG hg (by norm_num)) h1
  have hg3 : g + 3 ≤ G^[2] b := add_le_iterate_succ2 hG (le_iterate_of_le2 hG hg (by norm_num)) h3
  have hgMulThree : g * (g + 3) ≤ G^[3] b := mul_le_iterate_succ2 hG (le_iterate_of_le2 hG hg (by norm_num)) hg3
  have hA : g * (g + 3) + 3 ≤ G^[4] b := add_le_iterate_succ2 hG hgMulThree (le_iterate_of_le2 hG h3 (by norm_num))
  have hf : g.factorial ≤ G^[1] b := factorial_le_iterate_succ3 hG hg
  have hB : g.factorial * (g * (g + 3) + 3) ≤ G^[5] b :=
      mul_le_iterate_succ2 hG (le_iterate_of_le2 hG hf (by norm_num)) hA
  have hC : g.factorial * (g * (g + 3) + 3) + 1 ≤ G^[6] b :=
    add_le_iterate_succ2 hG hB (le_iterate_of_le2 hG h1 (by norm_num))
  have hInv : factorialConst g ≤ G^[7] b := mul_le_iterate_succ2 hG (le_iterate_of_le2 hG h3 (by norm_num)) hC
  have hFactorialAddSix : factorialConst g + 6 ≤ G^[8] b := add_le_iterate_succ2 hG hInv (le_iterate_of_le2 hG hSixLeIterate (by norm_num))
  have hsq : (g + 1) ^ 2 ≤ G^[3] b := pow_le_iterate_succ3 hG hg1 (le_iterate_of_le2 hG h2 (by norm_num))
  have hMonomialFactorLe : quarticThreshold g ≤ G^[9] b := mul_le_iterate_succ2 hG (le_iterate_of_le2 hG hsq (by norm_num)) hFactorialAddSix
  have hGAddFiveLe : g + 5 ≤ G^[3] b := add_le_iterate_succ2 hG (le_iterate_of_le2 hG hg (by norm_num)) h5
  have hgMulFive : g * (g + 5) ≤ G^[4] b := mul_le_iterate_succ2 hG (le_iterate_of_le2 hG hg (by norm_num)) hGAddFiveLe
  have hQuadraticConstLe : quadraticConst g ≤ G^[5] b := add_le_iterate_succ2 hG hgMulFive (le_iterate_of_le2 hG h4 (by norm_num))
  have hFactorMulConstLe : quarticThreshold g * quadraticConst g ≤ G^[10] b :=
      mul_le_iterate_succ2 hG hMonomialFactorLe (le_iterate_of_le2 hG hQuadraticConstLe (by norm_num))
  have h2D : 2 * D ≤ G^[1] b := by rw [two_mul]; exact add_le_iterate_succ2 hG hD hD
  have hFourPow : 4 ^ (2 * D) ≤ G^[2] b := pow_le_iterate_succ3 hG h4 h2D
  have hX : (quarticThreshold g * quadraticConst g) ^ (4 ^ (2 * D)) ≤ G^[11] b :=
    pow_le_iterate_succ3 hG hFactorMulConstLe (le_iterate_of_le2 hG hFourPow (by norm_num))
  have hTwoDFactorialLe : (2 * D).factorial ≤ G^[2] b := factorial_le_iterate_succ3 hG h2D
  have hFactorialSucc : (2 * D).factorial + 1 ≤ G^[3] b := add_le_iterate_succ2 hG hTwoDFactorialLe (le_iterate_of_le2 hG h1 (by norm_num))
  have h2f : 2 * ((2 * D).factorial + 1) ≤ G^[4] b :=
      mul_le_iterate_succ2 hG (le_iterate_of_le2 hG h2 (by norm_num)) hFactorialSucc
  have hE : hankelSizeBound g D ≤ G^[12] b := add_le_iterate_succ2 hG (le_iterate_of_le2 hG h2f (by norm_num)) hX
  have hS : (g + 1) ^ (2 * D) ≤ G^[3] b := pow_le_iterate_succ3 hG hg1 (le_iterate_of_le2 hG h2D (by norm_num))
  have hS1 : (g + 1) ^ (2 * D) + 1 ≤ G^[4] b := add_le_iterate_succ2 hG hS (le_iterate_of_le2 hG h1 (by norm_num))
  have hHankelAddThreeLe : hankelSizeBound g D + 3 ≤ G^[13] b := add_le_iterate_succ2 hG hE (le_iterate_of_le2 hG h3 (by norm_num))
  have hM : ((g + 1) ^ (2 * D) + 1) * (hankelSizeBound g D + 3) ≤ G^[14] b :=
    mul_le_iterate_succ2 hG (le_iterate_of_le2 hG hS1 (by norm_num)) hHankelAddThreeLe
  have hHankelProductPowLe : (((g + 1) ^ (2 * D) + 1) * (hankelSizeBound g D + 3)) ^ D ≤ G^[15] b :=
    pow_le_iterate_succ3 hG hM (le_iterate_of_le2 hG hD (by norm_num))
  have hTwiceHankelProductPowLe : 2 * (((g + 1) ^ (2 * D) + 1) * (hankelSizeBound g D + 3)) ^ D ≤ G^[16] b :=
    mul_le_iterate_succ2 hG (le_iterate_of_le2 hG h2 (by norm_num)) hHankelProductPowLe
  have hExprIterate : 2 * (((g + 1) ^ (2 * D) + 1) * (hankelSizeBound g D + 3)) ^ D + 1 ≤ G^[17] b :=
    add_le_iterate_succ2 hG hTwiceHankelProductPowLe (le_iterate_of_le2 hG h1 (by norm_num))
  have hDf : D.factorial ≤ G^[1] b := factorial_le_iterate_succ3 hG hD
  have hH : D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (hankelSizeBound g D + 3)) ^ D + 1) ≤
      G^[18] b := mul_le_iterate_succ2 hG (le_iterate_of_le2 hG hDf (by norm_num)) hExprIterate
  have hDeterminantSizeLe : determinantSizeBound g D ≤ G^[19] b := add_le_iterate_succ2 hG hH (le_iterate_of_le2 hG h1 (by norm_num))
  have hGAddTwoDLe : g + 2 * D ≤ G^[2] b := add_le_iterate_succ2 hG (le_iterate_of_le2 hG hg (by norm_num)) h2D
  have hGrowthGAddTwoDLe : G (g + 2 * D) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply']; exact hG.1 hGAddTwoDLe
  have hGrowthAddFactorialLe : G (g + 2 * D) + (2 * D).factorial ≤ G^[4] b :=
    add_le_iterate_succ2 hG hGrowthGAddTwoDLe (le_iterate_of_le2 hG hTwoDFactorialLe (by norm_num))
  have hT : G (g + 2 * D) + (2 * D).factorial + 1 ≤ G^[5] b :=
    add_le_iterate_succ2 hG hGrowthAddFactorialLe (le_iterate_of_le2 hG h1 (by norm_num))
  exact le_iterate_of_le2 hG (mul_le_iterate_succ2 hG hDeterminantSizeLe (le_iterate_of_le2 hG hT (by norm_num))) (by norm_num)

end GrowthSection2

section Main
variable {F L : Type} [Field F] [Field L]

private lemma val_det (z : RationalPoint2 L F) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L)
    (h : ∀ i j, A i j ∈ z.A) : z.val A.det = (A.map z.val).det := by
  let A' : Matrix ι ι z.A := fun i j => ⟨A i j, h i j⟩
  have hA : A = A'.map z.A.subtype := by ext i j; rfl
  have hDetSubtypeEq : A.det = z.A.subtype A'.det := by rw [hA, RingHom.map_det]; rfl
  rw [hDetSubtypeEq]
  change z.val ((A'.det : z.A) : L) = _
  rw [val_eq_hom_of_mem3 (A'.det).2, Subtype.coe_eta, RingHom.map_det]
  congr 1
  ext i j
  change z.φ (A' i j) = z.val (A i j)
  rw [val_eq_hom_of_mem3 (h i j)]



end Main

public theorem auxiliary_bound_of_pole_bound : SpecializedFormHeightReduction := by
  intro _ G G' hL _ hT F K _ _ _ _ 𝓑 P₀ y g H q P z hS hq hN hE e he D β
  classical
  have hG : Good G := hL.1
  have hcard : Fintype.card 𝓑.Index2 ≤ g := hS.card_le
  have hH : 0 ≤ H := (ht_nonneg4 _).trans (hS.table 0 0 0 0)
  have hDualIterateMem : ∀ j l r, 𝓑.D^[r] (𝓑.dual l) ∈ (q j).1 := by
    intro j l r
    induction r with
    | zero => exact ((hq j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact (hq j).1 _ ih
  have hTMem : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hq j).2.2 _ (Or.inl rfl)).1
  have hSMem : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => by
    unfold IntegralBasisData.s
    exact mul_mem (pow_mem (hTMem j) _) (hDualIterateMem j b.1 0)
  have hmem : ∀ j f, f ∈ (q j).1 →
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = residueValue (q j) f :=
    fun j f hf => hE.mem (.inl j) f hf
  let gen : ℕ → Set P.L := fun k => {a | ∃ j, a = P.x (.inl j) 𝓑.t} ∪
    {a | ∃ j l r, r ≤ k ∧ a = P.x (.inl j) (𝓑.D^[r] (𝓑.dual l))}
  let c : ℝ := G (g + 2 * D) * (1 + H) + (2 * D).factorial + 1
  have hOneLeGrowth : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 b)
  have hc : 1 ≤ c := by
    have : 0 ≤ (G (g + 2 * D) : ℝ) * (1 + H) := by positivity
    simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
  have hGenMemAndHeight : ∀ k ≤ 2 * D, ∀ a ∈ gen k, a ∈ z.A ∧ ht (z.val a) ≤ c := by
    intro k hk a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · obtain ⟨h1, h2⟩ := hmem j _ (hTMem j)
      refine ⟨h1, ?_⟩
      rw [h2]
      have hWitness := ((hq j).2.2 _ (Or.inl rfl)).2
      have : H ≤ G (g + 2 * D) * (1 + H) := by
        have : (1 : ℝ) ≤ G (g + 2 * D) := by exact_mod_cast hOneLeGrowth _
        nlinarith
      simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
    · obtain ⟨h1, h2⟩ := hmem j _ (hDualIterateMem j l r)
      refine ⟨h1, ?_⟩
      rw [h2]
      set v := residueValue (q j) (𝓑.D^[r] (𝓑.dual l))
      have hT' := hT F K 𝓑 P₀ y g H (q j) hS (hq j) l r
      have hfac : (r.factorial : F) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
      have hWitness : v = v / r.factorial * r.factorial := by field_simp
      have h3 : ht v ≤ G (g + r) * (1 + H) + r.factorial := by
        rw [hWitness]
        exact (ht_mul_le2 _ _).trans (add_le_add hT' (ht_nat_cast_le9 _))
      have hGrowthAddRLe : (G (g + r) : ℝ) ≤ G (g + 2 * D) := by
        exact_mod_cast hG.1 (by omega)
      have hfm : (r.factorial : ℝ) ≤ (2 * D).factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      have : (G (g + r) : ℝ) * (1 + H) ≤ G (g + 2 * D) * (1 + H) :=
        mul_le_mul_of_nonneg_right hGrowthAddRLe (by linarith)
      simp only [c]; linarith
  have hd : ∀ j' k, ∀ a ∈ gen k, ExpressionBound z gen (k + 1) 2 (P.pd (.inl j') a) := by
    intro j' k a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · rw [P.pdOnVars]
      split_ifs
      · rw [𝓑.hTrans4, map_one]; exact expression_bound_one le_rfl
      · exact expression_bound_zero (by omega)
    · rw [P.pdOnVars]
      split_ifs with hj
      · have : P.x (.inl j') (𝓑.D (𝓑.D^[r] (𝓑.dual l))) ∈ gen (k + 1) := by
          refine Or.inr ⟨j', l, r + 1, by omega, ?_⟩
          rw [Function.iterate_succ_apply']
        exact (ExpressionBound.gen this).mono le_rfl (by omega)
      · exact expression_bound_zero (by omega)
  let M : Matrix 𝓑.Index2 𝓑.Index2 P.L := Matrix.of fun j b => coordinateValue P (.inl j) b
  have hEntryEq : ∀ j b, M j b = P.x (.inl j) 𝓑.t ^ (b.2 : ℕ) * P.x (.inl j) (𝓑.dual b.1) := by
    intro j b
    simp [M, coordinateValue, IntegralBasisData.s, map_mul, map_pow]
  have hExprT : ∀ j, ExpressionBound z gen 0 1 (P.x (.inl j) 𝓑.t) :=
    fun j => ExpressionBound.gen (Or.inl ⟨j, rfl⟩)
  have hExprDual : ∀ j l, ExpressionBound z gen 0 1 (P.x (.inl j) (𝓑.dual l)) :=
    fun j l => ExpressionBound.gen (Or.inr ⟨j, l, 0, le_rfl, rfl⟩)
  have hb2 : ∀ b : 𝓑.Index2, (b.2 : ℕ) ≤ g := fun b => by
    have := b.2.2
    have := hS.hSuccDegreeLePow b.1
    omega
  have hEntryExprBound : ∀ j b, ExpressionBound z gen 0 (g + 3) (M j b) := by
    intro j b
    rw [hEntryEq]
    exact (ExpressionBound.mul (expression_bound_pow (hExprT j) (hb2 b)) (hExprDual j b.1)).mono le_rfl (by omega)
  have hDetExprBound : ExpressionBound z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) M.det := expression_bound_det M hEntryExprBound hcard
  have hEntryMem : ∀ j b, M j b ∈ z.A := fun j b => (hmem j _ (hSMem j b)).1
  have hDetValNeZero : z.val M.det ≠ 0 := by
    rw [val_det z M hEntryMem]
    have : M.map z.val = Matrix.of fun j b => residueValue (q j) (𝓑.s b) := by
      ext j b
      exact (hmem j _ (hSMem j b)).2
    rw [this]
    exact hN.2.2
  have hAdjugateExprBound : ∀ a j, ExpressionBound z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) (M.adjugate a j) := by
    intro a j
    rw [Matrix.adjugate_apply]
    refine expression_bound_det _ (fun i b => ?_) hcard
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact expression_bound_one (by omega)
      · exact expression_bound_zero (by omega)
    · exact hEntryExprBound i b
  have hInverseExprBound : ∀ a j, ExpressionBound z gen 0 (factorialConst g) (M⁻¹ a j) := by
    intro a j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (ExpressionBound.mul (ExpressionBound.inv hDetExprBound hDetValNeZero) (hAdjugateExprBound a j)).mono le_rfl
      (le_of_eq (by unfold factorialConst; ring))
  have hOneLeFactorialConst : 1 ≤ factorialConst g := by unfold factorialConst; omega
  have hExprBoundStep : ∀ a k n x, ExpressionBound z gen k n x →
      ExpressionBound z gen (k + 1) ((g + 1) * (factorialConst g + 2 * n ^ 3 + 1) + 1) (coordinateDerivation P a x) := by
    intro a k n x hx
    have happ : coordinateDerivation P a x = ∑ j, M⁻¹ a j * P.pd (.inl j) x := by
      simp [coordinateDerivation, M]
    rw [happ]
    refine expression_bound_finset_sum _ _ (fun j _ => ?_) (by rw [Finset.card_univ]; omega)
    exact ExpressionBound.mul ((hInverseExprBound a j).mono (by omega) le_rfl) (ExpressionBound.derivation (P.pd (.inl j)) (hd j) hx)
  have hPolynomialExprStep : ∀ k n s (p : MvPolynomial 𝓑.Index2 P.L), PolynomialExpressionBound z gen k n s p →
      PolynomialExpressionBound z gen (k + 1) ((g + 1) * ((g + 1) * (factorialConst g + 2 * n ^ 3 + 1) + 1 + 1) + 1)
        ((g + 1) * s) (directionalDerivation P p) := by
    intro k n s p hp
    unfold directionalDerivation
    refine poly_expression_bound_finset_sum _ _ (fun a _ => ?_) (by rw [Finset.card_univ]; omega)
    exact (hp.map_coeffs (coordinateDerivation P a) (map_zero _) (fun x hx => hExprBoundStep a k n x hx)).X_mul a
  let f := shiftedParameterProduct P e / shiftedParameterProduct P 0
  have hxv : ∀ j, z.val (P.x (.inl j) 𝓑.t) ≠ 0 := fun j => by
    rw [(hmem j _ (hTMem j)).2]
    have := hN.2.1 j 0 (Nat.zero_le _)
    simpa using this
  have hfB : ExpressionBound z gen 0 (quadraticConst g) f := by
    have h1 : shiftedParameterProduct P e = ∏ j, ((e : P.L) + -P.x (.inl j) 𝓑.t) := by
      simp [shiftedParameterProduct, sub_eq_add_neg]
    have h2 : (shiftedParameterProduct P 0)⁻¹ = ∏ j, -(P.x (.inl j) 𝓑.t)⁻¹ := by
      rw [shiftedParameterProduct]
      simp only [Nat.cast_zero, zero_sub, ← Finset.prod_inv_distrib, inv_neg]
    have hA := expression_bound_finset_prod (N := g) Finset.univ _ (fun j _ =>
      (ExpressionBound.add (ExpressionBound.nat 0 e) (ExpressionBound.neg (hExprT j))).mono le_rfl
        (show e + 1 + 1 + 1 ≤ g + 3 by omega)) (by rw [Finset.card_univ]; exact hcard)
    have hB := expression_bound_finset_prod (N := g) Finset.univ _ (fun j _ =>
      ExpressionBound.neg (ExpressionBound.inv (hExprT j) (hxv j))) (by rw [Finset.card_univ]; exact hcard)
    have := ExpressionBound.mul hA hB
    change ExpressionBound z gen 0 (quadraticConst g) (shiftedParameterProduct P e / shiftedParameterProduct P 0)
    rw [div_eq_mul_inv, h1, h2]
    exact this.mono le_rfl (le_of_eq (by unfold quadraticConst; ring))
  have hΛ : 0 < quarticThreshold g * quadraticConst g := by unfold quarticThreshold quadraticConst; positivity
  have hMonomialLeProduct : quarticThreshold g ≤ quarticThreshold g * quadraticConst g :=
    Nat.le_mul_of_pos_right _ (by unfold quadraticConst; omega)
  have hTm : ∀ m, PolynomialExpressionBound z gen m ((quarticThreshold g * quadraticConst g) ^ (4 ^ m)) ((g + 1) ^ m)
      ((directionalDerivation P)^[m] (MvPolynomial.C f)) := by
    intro m
    induction m with
    | zero =>
      change PolynomialExpressionBound z gen 0 ((quarticThreshold g * quadraticConst g) ^ (4 ^ 0)) ((g + 1) ^ 0)
        (MvPolynomial.C f)
      rw [pow_zero, pow_one, pow_zero]
      exact (polynomial_expression_bound_C hfB).mono le_rfl
        (Nat.le_mul_of_pos_left _ (by unfold quarticThreshold; positivity)) le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hX : quarticThreshold g ≤ (quarticThreshold g * quadraticConst g) ^ (4 ^ m) :=
        hMonomialLeProduct.trans (Nat.le_self_pow (by positivity) _)
      have hX1 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero (4 ^ m) hΛ.ne')
      refine (hPolynomialExprStep _ _ _ _ ih).mono le_rfl ((le_pow_four_of_threshold_le g _ hX hX1).trans
        (le_of_eq (by rw [← pow_mul, ← pow_succ]))) (le_of_eq (by ring))
  have hFactorialValNe : ∀ m : ℕ, z.val ((m.factorial : ℕ) : P.L) ≠ 0 := by
    intro m
    have h := hE.const (m.factorial : F)
    rw [map_natCast] at h
    rw [h.2]
    exact_mod_cast m.factorial_ne_zero
  have hHankelExprBound : ∀ m ≤ 2 * D, PolynomialExpressionBound z gen (2 * D) (hankelSizeBound g D) ((g + 1) ^ (2 * D))
      (taylorCoeff P f m) := by
    intro m hm
    unfold taylorCoeff
    have := PolynomialExpressionBound.smul (ExpressionBound.inv (ExpressionBound.nat m m.factorial) (hFactorialValNe m)) (hTm m)
    refine this.mono hm ?_ (Nat.pow_le_pow_right (by omega) hm)
    unfold hankelSizeBound
    have h1 : m.factorial ≤ (2 * D).factorial := Nat.factorial_le hm
    have h2 : (quarticThreshold g * quadraticConst g) ^ (4 ^ m) ≤
        (quarticThreshold g * quadraticConst g) ^ (4 ^ (2 * D)) :=
      Nat.pow_le_pow_right hΛ (Nat.pow_le_pow_right (by omega) hm)
    omega
  have hDetPolynomialExprBound : PolynomialExpressionBound z gen (2 * D) (determinantSizeBound g D)
      (D.factorial * ((g + 1) ^ (2 * D) + 1) ^ D) (taylorHankelDet P e D) := by
    unfold taylorHankelDet shiftedHankelDet
    refine poly_expression_bound_det _ (fun i j => hHankelExprBound _ ?_) (by unfold hankelSizeBound; omega) (by simp)
    have := i.isLt
    have := j.isLt
    omega
  rw [coeff_projective_form]
  have hc0 := (hDetPolynomialExprBound.2 β).height2 hGenMemAndHeight hE.inv hc le_rfl
  refine hc0.2.trans ?_
  have hcast : ((determinantSizeBound g D : ℕ) : ℝ) * (G (g + 2 * D) + (2 * D).factorial + 1) ≤
      G' (g + D) := by
    exact_mod_cast (det_bound_le_iterate_ninety_nine hG g D).trans (hL.2 _)
  have hTwoDFactorialNonneg : (0 : ℝ) ≤ (2 * D).factorial := Nat.cast_nonneg _
  calc (determinantSizeBound g D : ℝ) * c
      ≤ (determinantSizeBound g D : ℝ) * ((G (g + 2 * D) + (2 * D).factorial + 1) * (1 + H)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        simp only [c]
        nlinarith
    _ ≤ G' (g + D) * (1 + H) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcast (by linarith)

end ArithmeticResults.Curves2
