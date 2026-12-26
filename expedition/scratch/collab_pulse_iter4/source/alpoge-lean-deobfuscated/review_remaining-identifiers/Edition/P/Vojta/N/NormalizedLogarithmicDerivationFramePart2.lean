/- Reading edition
Combines specialization of matrix products with bounds on quadratic polynomials to
construct normalized logarithmic derivations that commute when their span is bracket
closed.
-/

module
public import P.Vojta.G.GermSizeAndExtensionStatements
public import P.Arithmetic.S.SmallPolynomialClosureEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial Matrix ArithmeticCore.V ArithmeticCore.V.AbcCriteria
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open Fintype (card)

namespace DualFrameReduction

theorem endpoint_cut_weight_mono_right2 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : endpointCutWeight a k ≤ endpointCutWeight a k' :=
  Nat.pow_le_pow_right (by positivity) h

theorem endpoint_cut_weight_three_bound (a : ℕ) : 2 * endpointCutWeight a 2 + 2 * endpointCutWeight a 1 ≤ endpointCutWeight a 3 := by
  unfold endpointCutWeight
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h
  have h1 : 2 * c ≤ c ^ 2 := by nlinarith
  have h2 : 2 * c ^ 2 ≤ c ^ 3 := by nlinarith [pow_pos (show 0 < c by omega) 2]
  nlinarith

theorem size_mono7 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem two_le_size_and_le_size (L : ℕ) : 2 ≤ size L ∧ L ≤ size L := by
  unfold size
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : L < 2 ^ L := Nat.lt_two_pow_self
  have h3 : 2 ^ L < 2 ^ 2 ^ L := Nat.lt_two_pow_self
  have h4 : 2 ^ 1 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos h1
  omega

theorem two_mul_le_two_pow2 (a : ℕ) : 2 * a ≤ 2 ^ a := by
  rcases a with _ | a
  · simp
  · have : a < 2 ^ a := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem poly_bound_mono2 {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : Small2 X b P) :
    Small2 X b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right hX h)⟩

theorem small_of_degree_le_two {σ : Type} {X N : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (hd : P.totalDegree ≤ 2)
    (hl : coeffNatAbsSum5 P ≤ N) : Small2 X (size N) P := by
  obtain ⟨h2, hN⟩ := two_le_size_and_le_size N
  refine ⟨hd.trans h2, hl.trans (hN.trans ?_)⟩
  calc size N ≤ 2 ^ size N := Nat.lt_two_pow_self.le
    _ ≤ X ^ size N := Nat.pow_le_pow_left hX _

theorem degree_and_norm_var_mul_var {σ : Type} (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 ∧ coeffNatAbsSum5 (X i * X j : MvPolynomial σ ℤ) ≤ 1 := by
  constructor
  · calc (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ (X i : MvPolynomial σ ℤ).totalDegree + (X j).totalDegree :=
          totalDegree_mul _ _
      _ = 2 := by simp [totalDegree_X]
  · calc coeffNatAbsSum5 (X i * X j : MvPolynomial σ ℤ) ≤ coeffNatAbsSum5 (X i : MvPolynomial σ ℤ) * coeffNatAbsSum5 (X j : MvPolynomial σ ℤ) :=
          ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_mul_le _ _
      _ = 1 := by simp [X, ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_monomial]

section
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem locally_realizable_of_weighted_level_le2 {a X L k L' k' : ℕ} (h : 𝒢.Admissible4 a X L k) (ha : a ≤ L') (hL : L' + endpointCutWeight a k' ≤ L + endpointCutWeight a k) :
    𝒢.Admissible4 a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  exact ⟨hs, ha, hX, fun H hHProp hS => hH H hHProp (poly_bound_mono2 (by omega) (size_mono7 hL) hS)⟩

end

section
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

theorem val_coe (x : z.A) : z.val x = z.φ x := by
  simp [RationalPoint2.val]

theorem val_zero2 : z.val 0 = 0 := by
  simpa using val_coe z 0

theorem val_one2 : z.val 1 = 1 := by
  simpa using val_coe z 1

theorem mem_and_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := val_coe z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul] at this
  simpa [val_coe z ⟨x, hx⟩, val_coe z ⟨y, hy⟩] using this

theorem val_inv_of_ne_zero2 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := mem_and_val_mul z hx hx'
  rw [mul_inv_cancel₀ h0, val_one2] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

theorem val_matrix_mul_of_mem {μ ν ρ : Type} [Fintype ν] (M : Matrix μ ν K) (N : Matrix ν ρ K) (hM : ∀ i j, M i j ∈ z.A)
    (hN : ∀ i j, N i j ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  let M' : Matrix μ ν z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  let N' : Matrix ν ρ z.A := Matrix.of fun i j => ⟨N i j, hN i j⟩
  have hM' : M = M'.map z.A.subtype := by ext; rfl
  have hN' : N = N'.map z.A.subtype := by ext; rfl
  have hMapSubtype : ∀ (α β : Type) (Q : Matrix α β z.A), (Q.map z.A.subtype).map z.val = Q.map z.φ := by
    intro α β Q; ext i j; exact val_coe z (Q i j)
  rw [hM', hN', ← Matrix.map_mul, hMapSubtype, hMapSubtype, hMapSubtype, Matrix.map_mul]

end

theorem sum_smul_derivation_apply {K κ : Type} [Field K] [CharZero K] [Fintype κ] (c : κ → K) (v : κ → Derivation ℚ K K)
    (x : K) : (∑ b, c b • v b) x = ∑ b, c b * v b x := by
  simp

end DualFrameReduction

open DualFrameReduction in
theorem normalized_log_frame_assembly : DualFrameReduction := by
  intro hR hHoms F _ _ 𝒢 a X L κ _ _ t v hBezout hU hGridBoundary hBound
  obtain ⟨hs, haCond, hX, -⟩ := id hBezout
  obtain ⟨hcard, ht⟩ := hU
  have hX1 : 1 ≤ X := by omega
  have hc := endpoint_cut_weight_three_bound a
  have hWeightTwoLe := endpoint_cut_weight_mono_right2 a (show 2 ≤ 3 by omega)
  have hWeightAux8 := endpoint_cut_weight_mono_right2 a (show 0 ≤ 3 by omega)
  have hOneLeCut : 1 ≤ endpointCutWeight a 2 := Nat.one_le_pow _ _ (by positivity)
  have hLocalRealization : 𝒢.Admissible4 a X L 2 := locally_realizable_of_weighted_level_le2 𝒢 hBezout haCond (by omega)
  have hGAux : 𝒢.Admissible4 a X L 0 := locally_realizable_of_weighted_level_le2 𝒢 hBezout haCond (by omega)
  have mono : ∀ {L₀ L₀' : ℕ} {f : 𝒢.K}, L₀ ≤ L₀' → 𝒢.weightedSimplex X L₀ f → 𝒢.weightedSimplex X L₀' f :=
    fun {L₀ L₀' f} h hf => (hR F 𝒢 a X L₀).1 X L₀' f hX1 le_rfl h hf
  have htNeZero : ∀ k, t k ≠ 0 := fun k h => (ht k).2 (by rw [h, val_zero2])
  have hInvMem : ∀ k, 𝒢.weightedSimplex X (L + 1) (t k)⁻¹ := fun k => ((hR F 𝒢 a X L).2.2.2.2.1 (t k) hGAux (ht k).1).2
  have hvt : ∀ b k, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) (v b (t k)) := fun b k =>
    (hR F 𝒢 a X L).2.2.2.2.2.1 (t k) (v b) hLocalRealization (ht k).1 (fun i => hGridBoundary.2 b i)
  set M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (t k) / t k with hMDef
  have hMMem : ∀ b k, 𝒢.weightedSimplex X (L + endpointCutWeight a 2 + endpointCutWeight a 1) (M b k) := by
    intro b k
    have hOneLeA : 1 ≤ a := le_trans (Fintype.card_pos_iff.mpr ⟨b⟩) hcard
    have h := (hR F 𝒢 a X (L + endpointCutWeight a 2)).2.2.2.1 (Fin 2) ![v b (t k), (t k)⁻¹] (MvPolynomial.X 0 * MvPolynomial.X 1) hs (by omega) hX
      (by rw [Fintype.card_fin]; exact (Nat.pow_le_pow_right two_pos hOneLeA : 2 ^ 1 ≤ 2 ^ a))
      (by intro l; fin_cases l; exacts [hvt b k, mono (by omega) (hInvMem k)])
      (small_of_degree_le_two hX (degree_and_norm_var_mul_var 0 1).1 ((degree_and_norm_var_mul_var 0 1).2.trans (by omega)))
    simpa [M, div_eq_mul_inv] using h
  have hExtendedRealization : 𝒢.Admissible4 a X (L + endpointCutWeight a 2 + endpointCutWeight a 1) 2 := locally_realizable_of_weighted_level_le2 𝒢 hBezout (by omega) (by omega)
  obtain ⟨-, hMProp, hMDet⟩ := (hHoms F 𝒢 a X _ hExtendedRealization).2.1 κ M hcard hMMem
  have hDetUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr hBound
  have hMapEq : M.map 𝒢.z.val = ratioMinorMatrix (𝒢.z.val ∘ t) (𝒢.derivationEvalMatrix v t) id := by
    ext b k
    simp only [Matrix.map_apply, M, Matrix.of_apply, ratioMinorMatrix, Germ.derivationEvalMatrix, Function.comp, id, div_eq_mul_inv]
    rw [mem_and_val_mul _ (hvt b k).1 (hInvMem k).1, val_inv_of_ne_zero2 _ (ht k).1.1 (hInvMem k).1 (htNeZero k)]
  have hMulInv : M.map 𝒢.z.val * M⁻¹.map 𝒢.z.val = 1 := by
    rw [← val_matrix_mul_of_mem _ _ _ (fun i j => (hMMem i j).1) (fun i j => (hMProp i j).1), Matrix.mul_nonsing_inv _ hDetUnit]
    exact Matrix.map_one _ (val_zero2 _) (val_one2 _)
  have hDetNe : (M.map 𝒢.z.val).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hMulInv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  refine ⟨M⁻¹, ?_⟩
  intro v'
  have hv' : ∀ i, v' i = ∑ b, M⁻¹ i b • v b := fun i => rfl
  have hVDiag : ∀ i k, v' i (t k) = if i = k then t k else 0 := by
    intro i k
    have hVEval : ∀ b, v b (t k) = M b k * t k := fun b => by simp [M, div_mul_cancel₀ _ (htNeZero k)]
    rw [hv', sum_smul_derivation_apply]
    calc ∑ b, M⁻¹ i b * v b (t k) = (M⁻¹ * M) i k * t k := by
          rw [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by rw [hVEval b, mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hDetUnit, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨fun i b => mono (by omega) (hMProp i b), by rw [hMDet, hMapEq], by rwa [← hMapEq], ⟨?_, fun i j => ?_⟩,
    hVDiag, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h := congrArg (fun d : Derivation ℚ 𝒢.K 𝒢.K => d (t k)) hg
    simp only [sum_smul_derivation_apply, hVDiag, Derivation.zero_apply] at h
    simpa [htNeZero k] using h
  · let y : κ ⊕ κ → 𝒢.K := Sum.elim (M⁻¹ i) fun b => v b (𝒢.T j)
    let Q : MvPolynomial (κ ⊕ κ) ℤ := ∑ b, MvPolynomial.X (Sum.inl b) * MvPolynomial.X (Sum.inr b)
    have hQ : Small2 X (size (L + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 2)) Q := by
      refine small_of_degree_le_two hX ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => (degree_and_norm_var_mul_var _ _).1))
        ((ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun b _ => (degree_and_norm_var_mul_var _ _).2).trans ?_))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      omega
    have h := (hR F 𝒢 a X (L + endpointCutWeight a 2 + endpointCutWeight a 1 + endpointCutWeight a 2)).2.2.2.1 (κ ⊕ κ) y Q hs (by omega) hX
      (by rw [Fintype.card_sum]; have := two_mul_le_two_pow2 a; omega)
      (by rintro (b | b); exacts [hMProp i b, mono (by omega) (hGridBoundary.2 b j)]) hQ
    have he : aeval y Q = v' i (𝒢.T j) := by simp [Q, y, hv']
    rw [← he]
    exact mono (by omega) h
  · intro hI i k
    have hmem : ∀ i, v' i ∈ Submodule.span 𝒢.K (Set.range v) := fun i =>
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (hI _ (hmem i) _ (hmem k))
    have hBracketZero : ∀ j, ⁅v' i, v' k⁆ (t j) = 0 := by
      intro j
      rw [Derivation.commutator_apply, hVDiag k j, hVDiag i j]
      by_cases hkj : k = j <;> by_cases hij : i = j <;> simp [hkj, hij, hVDiag]
    have hcM : Matrix.vecMul c M = 0 := by
      funext j
      have h1 := hBracketZero j
      rw [← hc, sum_smul_derivation_apply] at h1
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply, ← mul_div_assoc]
      rw [← Finset.sum_div, h1, zero_div]
    have hc0 : c = 0 := by
      have h := congrArg (fun w => Matrix.vecMul w M⁻¹) hcM
      simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hDetUnit, Matrix.vecMul_one,
        Matrix.zero_vecMul] using h
    rw [← hc, hc0]
    simp

end ArithmeticCore.V.AtlasAssembly
