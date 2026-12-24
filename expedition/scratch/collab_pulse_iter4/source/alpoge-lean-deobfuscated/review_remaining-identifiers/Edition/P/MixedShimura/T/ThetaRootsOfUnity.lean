/- Reading edition
Proves valuation bounds for roots of unity and sums, algebraicity via common ratios,
exponential character identities, and that theta values at shifted points differ by roots
of unity, yielding a dyadic dependence result.
-/

import P.MixedShimura.T.ThetaArithmeticStatementInterfaces

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ThetaRootsOfUnity
open Matrix Complex NumberField MixedShimura2.Special2 MixedShimura2.MixedArithmeticBounds
open ThetaMatrixArithmetic (logDeriv2 normSq2 augmentedCoords survives twistedTranslate thetaChar ArithmeticCompatibleForms Std riemannQuarticRelation cellsFromWires IsRat queryKey realMatrix IntLatticeEnd Small2)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma one_le_pow_of_one_le3 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h : 1 ≤ a) (k : ℕ) : 1 ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; simpa using mul_le_mul' ih h

lemma valuation_root_of_unity_le_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) {ζ : ℂ} {n : ℕ} (hn : 0 < n)
    (h : ζ ^ n = 1) : ν ζ ≤ 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h2 : ν ζ ≤ ν ζ ^ (k + 1) := by
    rw [pow_succ]; simpa using mul_le_mul' (one_le_pow_of_one_le3 hc.le k) (le_refl (ν ζ))
  have h3 : ν ζ ^ (k + 1) = 1 := by rw [← map_pow, h, map_one]
  exact absurd (hc.trans_le (h2.trans h3.le)) (lt_irrefl _)

lemma valuation_sum_le3 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) (ht : RulePiece ν t) {β : Type}
    [DecidableEq β] (s : Finset β) (f : β → ℂ) (B : Γ) (hB : ∀ b ∈ s, ν (f b) ≤ B) :
    ν (∑ b ∈ s, f b) ≤ t ^ s.card * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hc : (insert a s).card = s.card + 1 := by simp [ha]
    rw [hc]
    have h3 := ih (fun b hb => hB b (Finset.mem_insert_of_mem hb))
    have h2 : ν (f a) ≤ t ^ s.card * B :=
      (hB a (Finset.mem_insert_self a s)).trans (by simpa using mul_le_mul' (one_le_pow_of_one_le3 ht.1 s.card) (le_refl B))
    calc ν (f a + ∑ b ∈ s, f b) ≤ t * max (ν (f a)) (ν (∑ b ∈ s, f b)) := ht.2 _ _
      _ ≤ t * (t ^ s.card * B) := mul_le_mul' (le_refl t) (max_le h2 h3)
      _ = t ^ (s.card + 1) * B := by rw [pow_succ, mul_assoc]; exact mul_left_comm _ _ _

lemma exists_common_ratio (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (h : firstRadius k v) :
    ∃ R : ℂ, ∀ i, ∃ c ∈ k, v i = c * R := by
  by_cases h0 : ∃ i0, v i0 ≠ 0
  · obtain ⟨i0, hPivotNe⟩ := h0
    exact ⟨v i0, fun i => ⟨v i / v i0, h i i0, (div_mul_cancel₀ _ hPivotNe).symm⟩⟩
  · push_neg at h0
    exact ⟨0, fun i => ⟨0, zero_mem k, by simp [h0 i]⟩⟩

lemma isAlgebraic_of_common_ratio (k : IntermediateField ℚ ℂ) {κ : Type} (v : κ → ℂ) (R : ℂ) (h : ∀ i, ∃ c ∈ k, v i = c * R) :
    firstRadius k v := by
  intro i j
  obtain ⟨ci, hci, hi⟩ := h i
  obtain ⟨jWitness, hcj, hj⟩ := h j
  rw [hi, hj]
  by_cases hR : R = 0
  · simp [hR, zero_mem]
  · rw [mul_div_mul_right _ _ hR]; exact div_mem hci hcj

lemma expTwoPiI_add2 (a b : ℝ) : ThetaMatrixArithmetic.hIdem4 (a + b) = ThetaMatrixArithmetic.hIdem4 a * ThetaMatrixArithmetic.hIdem4 b := by
  unfold ThetaMatrixArithmetic.hIdem4; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma expTwoPiI_pow2 (a : ℝ) (n : ℕ) : ThetaMatrixArithmetic.hIdem4 a ^ n = ThetaMatrixArithmetic.hIdem4 (n * a) := by
  unfold ThetaMatrixArithmetic.hIdem4; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma expTwoPiI_int (z : ℤ) : ThetaMatrixArithmetic.hIdem4 z = 1 := by
  unfold ThetaMatrixArithmetic.hIdem4
  rw [← Complex.exp_int_mul_two_pi_mul_I z]; congr 1; push_cast; ring

lemma expTwoPiI_ne_zero3 (a : ℝ) : ThetaMatrixArithmetic.hIdem4 a ≠ 0 := Complex.exp_ne_zero _

lemma blockVector_add_left (E : Matrix ι ι ℤ) (x x' y : ι → ℝ) : logDeriv2 E (x + x') y = logDeriv2 E x y + logDeriv2 E x' y := by
  unfold ThetaMatrixArithmetic.logDeriv2; rw [add_dotProduct]

lemma blockVector_add_right (E : Matrix ι ι ℤ) (x y y' : ι → ℝ) : logDeriv2 E x (y + y') = logDeriv2 E x y + logDeriv2 E x y' := by
  unfold ThetaMatrixArithmetic.logDeriv2; rw [mulVec_add, dotProduct_add]

lemma exists_root_unity_shift (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) (hTheta28 : thetaChar E J θ) (N : ℕ) (hN : 0 < N)
    (x : ι → ℤ) : ∃ (r : ι → Fin N) (u : ℂ), u ^ (2 * N) = 1 ∧ ∀ P, twistedTranslate E (survives N x) θ P = u * valClosure E θ N P r := by
  have hNIntNe : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNIntPos : (0 : ℤ) < N := by exact_mod_cast hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let r : ι → Fin N := fun i => ⟨(x i % N).toNat, by
      have h1 := Int.emod_nonneg (x i) hNIntNe
      have h2 := Int.emod_lt_of_pos (x i) hNIntPos
      omega⟩
  let t : ι → ℤ := fun i => x i / N
  have hR : ∀ i, (((r i : ℕ)) : ℤ) = x i % N := fun i => Int.toNat_of_nonneg (Int.emod_nonneg _ hNIntNe)
  have hx : survives N x = survives N (fun i => ((r i : ℕ) : ℤ)) + augmentedCoords t := by
    funext i
    show (x i : ℝ) / N = ((((r i : ℕ)) : ℤ) : ℝ) / N + ((x i / N : ℤ) : ℝ)
    rw [hR]
    have hxi : (x i : ℝ) = ((x i % N : ℤ) : ℝ) + N * ((x i / N : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv (x i) N).symm
    rw [hxi]
    field_simp
  obtain ⟨ε, hε2, hper⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ Q, ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (augmentedCoords t) Q / 2) * θ (Q + augmentedCoords t) = ε * θ Q := by
    rcases hTheta28.remaining_condition t with hp | hp
    · exact ⟨1, by norm_num, fun Q => by simpa [ThetaMatrixArithmetic.twistedTranslate] using congrFun hp Q⟩
    · exact ⟨-1, by norm_num, fun Q => by simpa [ThetaMatrixArithmetic.twistedTranslate] using congrFun hp Q⟩
  set R : ι → ℤ := fun i => ((r i : ℕ) : ℤ) with hRDef
  refine ⟨r, ε * ThetaMatrixArithmetic.hIdem4 (-(logDeriv2 E (augmentedCoords t) (survives N R)) / 2), ?_, ?_⟩
  · obtain ⟨z0, hZ0Eq⟩ : ∃ z0 : ℤ, logDeriv2 E (augmentedCoords t) (survives N R) * N = z0 := by
      refine ⟨t ⬝ᵥ E *ᵥ R, ?_⟩
      simp only [ThetaMatrixArithmetic.logDeriv2, ThetaMatrixArithmetic.survives, ThetaMatrixArithmetic.augmentedCoords, dotProduct, mulVec, Matrix.map_apply]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [mul_pow, pow_mul, hε2, one_pow, one_mul, expTwoPiI_pow2]
    have : ((2 * N : ℕ) : ℝ) * (-(logDeriv2 E (augmentedCoords t) (survives N R)) / 2) = ((-z0 : ℤ) : ℝ) := by
      push_cast; rw [← hZ0Eq]; ring
    rw [this, expTwoPiI_int]
  · intro P
    have hPeriodic := hper (P + survives N R)
    show ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (survives N x) P / 2) * θ (P + survives N x) = _ * (ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (survives N R) P / 2) * θ (P + survives N R))
    rw [hx, ← add_assoc]
    have key : ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (survives N R + augmentedCoords t) P / 2) =
        ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (augmentedCoords t) (P + survives N R) / 2) * ThetaMatrixArithmetic.hIdem4 ((logDeriv2 E (survives N R) P - logDeriv2 E (augmentedCoords t) (survives N R)) / 2) := by
      rw [← expTwoPiI_add2, blockVector_add_left, blockVector_add_right]; congr 1; ring
    have hExpProd : ThetaMatrixArithmetic.hIdem4 (-(logDeriv2 E (augmentedCoords t) (survives N R)) / 2) * ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (survives N R) P / 2) =
        ThetaMatrixArithmetic.hIdem4 ((logDeriv2 E (survives N R) P - logDeriv2 E (augmentedCoords t) (survives N R)) / 2) := by
      rw [← expTwoPiI_add2]; congr 1; ring
    rw [key, mul_comm (ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (augmentedCoords t) (P + survives N R) / 2)), mul_assoc, hPeriodic, ← hExpProd]
    ring

lemma survives_scaled_bits (matrixMap : ℕ) (hScalePos17 : 0 < matrixMap) (c : ι → Fin 2) :
    survives (2 * matrixMap) (fun i => (matrixMap : ℤ) * ((c i : ℕ) : ℤ)) = cellsFromWires c := by
  funext i
  have : (matrixMap : ℝ) ≠ 0 := by exact_mod_cast hScalePos17.ne'
  simp only [ThetaMatrixArithmetic.survives, ThetaMatrixArithmetic.cellsFromWires]
  push_cast
  field_simp

theorem dyadic_theta_proof (hAux57 : HeightAxioms) : MixedArithmeticStatement := by
  intro ι _ _ E J θ A D M p k hTheta28 hNAux hScaleBound hSat hMBound hM2
  obtain ⟨matrixMap, rfl⟩ := hM2
  intro N p'
  have hScalePos17 : 0 < matrixMap := by omega
  have hD : 0 < D := hSat.1
  have hN : 0 < N := by positivity
  obtain ⟨s, hs0, hsK⟩ := hScaleBound (Fin 2) A D hSat
  obtain ⟨y, hy⟩ : ∃ y : ι × Fin 2 → ℝ, ∀ i, y (i, 0) = 0 ∧ y (i, 1) = p i :=
    ⟨fun q => if q.2 = 1 then p q.1 else 0, fun i => by simp⟩
  have hp' : (fun i => ((D : ℝ)⁻¹ • realMatrix (queryKey A) *ᵥ y) (i, 0)) = p' := by
    funext i
    simp only [p', Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hy, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, ThetaMatrixArithmetic.realMatrix, ThetaMatrixArithmetic.queryKey, MixedShimura2.realMatrix, upperRightBlock, Matrix.map_apply, Matrix.of_apply, mul_zero,
      zero_add, Finset.mul_sum]
  obtain ⟨cc, hcc⟩ := hNAux (fun i => ((D : ℝ)⁻¹ • realMatrix (queryKey A) *ᵥ y) (i, 1))
  let c1 : ι → ℤ := fun i => (matrixMap : ℤ) * ((cc i : ℕ) : ℤ)
  set F := twistedTranslate E (survives (2 * matrixMap) c1) θ (fun i => ((D : ℝ)⁻¹ • realMatrix (queryKey A) *ᵥ y) (i, 1)) with hFDef
  have hF : F ≠ 0 := by
    rw [hFDef, survives_scaled_bits matrixMap hScalePos17 cc]
    exact mul_ne_zero (expTwoPiI_ne_zero3 _) hcc
  have hsF : s * F ≠ 0 := mul_ne_zero hs0 hF
  obtain ⟨cc', hcc2⟩ := hNAux p'
  let blockIndex : ι → Fin (2 * matrixMap) := fun i => ⟨matrixMap * (cc' i : ℕ), by
    have h1 : (cc' i : ℕ) < 2 := (cc' i).2
    have h2 : matrixMap * (cc' i : ℕ) ≤ matrixMap * 1 := Nat.mul_le_mul_left _ (by omega)
    omega⟩
  have hValNe : valClosure E θ (2 * matrixMap) p' blockIndex ≠ 0 := by
    have : survives (2 * matrixMap) (fun i => ((blockIndex i : ℕ) : ℤ)) = cellsFromWires cc' := by
      rw [← survives_scaled_bits matrixMap hScalePos17 cc']
      funext i
      simp [blockIndex]
    show twistedTranslate E (survives (2 * matrixMap) (fun i => ((blockIndex i : ℕ) : ℤ))) θ p' ≠ 0
    rw [this]
    exact mul_ne_zero (expTwoPiI_ne_zero3 _) hcc2
  obtain ⟨liftFun, hca⟩ : ∃ f : (ι → Fin (2 * matrixMap)) → ι × Fin 2 → ℤ, ∀ a i, f a (i, 0) = ((a i : ℕ) : ℤ) ∧ f a (i, 1) = c1 i :=
    ⟨fun a q => if q.2 = 1 then c1 q.1 else ((a q.1 : ℕ) : ℤ), fun a i => by simp⟩
  choose ζ X hζ hX using fun a => hsK (2 * matrixMap) hMBound (liftFun a)
  have hScaledExpand : ∀ a, s * (valClosure E θ (2 * matrixMap) p' a * F) = ∑ m, ζ a m *
      (twistedTranslate E (survives N (fun i => X a m (i, 0))) θ 0 * twistedTranslate E (survives N (fun i => X a m (i, 1))) θ p) := by
    intro a
    have h := hX a y
    simp only [Fin.prod_univ_two] at h
    have e0 : (fun i => liftFun a (i, 0)) = fun i => ((a i : ℕ) : ℤ) := funext fun i => (hca a i).1
    have e1 : (fun i => liftFun a (i, 1)) = c1 := funext fun i => (hca a i).2
    have hYFirstZero : (fun i => y (i, 0)) = 0 := funext fun i => (hy i).1
    have hYSecondEq : (fun i => y (i, 1)) = p := funext fun i => (hy i).2
    rw [e0, e1, hp'] at h
    simp only [hYFirstZero, hYSecondEq] at h
    exact h
  let w : (ι → Fin N) × (ι → Fin N) → ℂ := fun q => valClosure E θ N p q.1 * valClosure E θ N 0 q.2
  have hRootRepr : ∀ a m, ∃ (ρ : ℂ) (q : (ι → Fin N) × (ι → Fin N)), ρ ^ (2 * N ^ 2) = 1 ∧
      ζ a m * (twistedTranslate E (survives N (fun i => X a m (i, 0))) θ 0 * twistedTranslate E (survives N (fun i => X a m (i, 1))) θ p) = ρ * w q := by
    intro a m
    obtain ⟨rootVal, u0, hu0, h0⟩ := exists_root_unity_shift E J θ hTheta28 N hN (fun i => X a m (i, 0))
    obtain ⟨r1, u1, hu1, h1⟩ := exists_root_unity_shift E J θ hTheta28 N hN (fun i => X a m (i, 1))
    have hz : ζ a m ^ (2 * N ^ 2) = 1 := hζ a m
    have sq : ∀ u : ℂ, u ^ (2 * N) = 1 → u ^ (2 * N ^ 2) = 1 := by
      intro u hu; rw [show 2 * N ^ 2 = 2 * N * N by ring, pow_mul, hu, one_pow]
    refine ⟨ζ a m * u0 * u1, (r1, rootVal), ?_, ?_⟩
    · rw [mul_pow, mul_pow, hz, sq u0 hu0, sq u1 hu1]; simp
    · rw [h0, h1]; simp only [w]; ring
  choose ρ q hρ hq using hRootRepr
  have hSmulExpand : ∀ a, ((s * F) • valClosure E θ (2 * matrixMap) p') a = ∑ m, ρ a m * w (q a m) := by
    intro a
    rw [Pi.smul_apply, smul_eq_mul, show s * F * valClosure E θ (2 * matrixMap) p' a = s * (valClosure E θ (2 * matrixMap) p' a * F) by ring,
      hScaledExpand a]
    exact Finset.sum_congr rfl fun m _ => hq a m
  have hcard : Fintype.card (ι × Fin 2 → Fin (2 * D)) = (2 * D) ^ (2 * Fintype.card ι) := by
    simp [Fintype.card_fun, Fintype.card_prod, mul_comm]
  have hLe : Le ((2 * D) ^ (2 * Fintype.card ι)) ((s * F) • valClosure E θ (2 * matrixMap) p') w := by
    intro Γ _ ν t ht
    apply Finset.sup_le
    intro a _
    rw [hSmulExpand a, ← hcard, ← Finset.card_univ]
    refine valuation_sum_le3 ν t ht _ _ _ fun m _ => ?_
    rw [map_mul]
    calc ν (ρ a m) * ν (w (q a m)) ≤ 1 * supCoordinateValuation ν w :=
          mul_le_mul' (valuation_root_of_unity_le_one ν (by positivity) (hρ a m))
            (Finset.le_sup (f := fun i => ν (w i)) (Finset.mem_univ (q a m)))
      _ = supCoordinateValuation ν w := one_mul _
  constructor
  · intro hAMem hNonneg
    obtain ⟨hUpper, hAux⟩ := hAux57.2.2 _ _ (valClosure E θ N p) (valClosure E θ N 0) hAMem hNonneg
    have hx0 : (s * F) • valClosure E θ (2 * matrixMap) p' ≠ 0 := by
      intro h
      have := congrFun h blockIndex
      rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact mul_ne_zero hsF hValNe this
    obtain ⟨hAx, hpx⟩ := (hAux57.1 _ _ ((s * F) • valClosure E θ (2 * matrixMap) p') w _ hLe).2 hUpper hx0
    obtain ⟨hInvFirst, hInvSecond⟩ := (hAux57.2.1 _ _ hAx).1 (s * F)⁻¹ (inv_ne_zero hsF)
    rw [inv_smul_smul₀ hsF] at hInvFirst hInvSecond
    refine ⟨hInvFirst, ?_⟩
    rw [hInvSecond]
    have hSumSplit : projectiveHeight w = projectiveHeight (valClosure E θ N p) + projectiveHeight (valClosure E θ N 0) := hAux
    rw [hSumSplit] at hpx
    push_cast at hpx ⊢
    linarith
  · intro hex hRootsMem hRBound
    have hprim : IsPrimitiveRoot (Siegel2.ex (1 / ((2 * N ^ 2 : ℕ) : ℂ))) (2 * N ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)
      convert this using 1
      unfold Siegel2.ex
      congr 1
      ring
    haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
    have hRhoMem : ∀ a m, ρ a m ∈ k := by
      intro a m
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (hρ a m)
      rw [← hi]
      exact pow_mem hex i
    obtain ⟨rootsWitness, hR1⟩ := exists_common_ratio k _ hRootsMem
    obtain ⟨rWitness, hRSecond⟩ := exists_common_ratio k _ hRBound
    choose leftCoeff hRMem8 hLeftEq using hR1
    choose rightCoeff hRightMem hRightEq using hRSecond
    have hInK : firstRadius k ((s * F) • valClosure E θ (2 * matrixMap) p') := by
      apply isAlgebraic_of_common_ratio k _ (rootsWitness * rWitness)
      intro a
      refine ⟨∑ m, ρ a m * (leftCoeff (q a m).1 * rightCoeff (q a m).2), ?_, ?_⟩
      · exact sum_mem fun m _ => mul_mem (hRhoMem a m) (mul_mem (hRMem8 _) (hRightMem _))
      · rw [hSmulExpand a, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [w]
        rw [hLeftEq, hRightEq]
        ring
    intro a a'
    have := hInK a a'
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hsF] at this
    exact this

end MixedShimura2.ThetaRootsOfUnity
