import ZilberPink.Siegel.HeightBound.Endomorphisms.TensorBounds
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open SiegelZilberPink.SiegelHeightBound.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section ob
variable {R : Type} [NormedCommRing R] [NormOneClass R]
def EntrywiseOperatorBound (K : ℝ) (E : Module.End R (MatrixTensorSquare₂ g R)) : Prop := ∀ μ y, Bd μ y → Bd (K * μ) (E y)
omit [NormOneClass R] in
theorem EntrywiseOperatorBound.mono {K K' : ℝ} {E : Module.End R (MatrixTensorSquare₂ g R)} (h : EntrywiseOperatorBound K E) (hK : K ≤ K') : EntrywiseOperatorBound K' E :=
  fun μ y hy p q => (h μ y hy p q).trans (mul_le_mul_of_nonneg_right hK ((norm_nonneg _).trans (hy p q)))
omit [NormOneClass R] in
theorem EntrywiseOperatorBound.mul {K K' : ℝ} {E E' : Module.End R (MatrixTensorSquare₂ g R)} (h : EntrywiseOperatorBound K E) (h' : EntrywiseOperatorBound K' E') : EntrywiseOperatorBound (K * K') (E * E') :=
  fun μ y hy => by rw [mul_assoc]; exact h _ _ (h' μ y hy)
omit [NormOneClass R] in
theorem EntrywiseOperatorBound.add {K K' : ℝ} {E E' : Module.End R (MatrixTensorSquare₂ g R)} (h : EntrywiseOperatorBound K E) (h' : EntrywiseOperatorBound K' E') : EntrywiseOperatorBound (K + K') (E + E') :=
  fun μ y hy => by rw [add_mul]; exact bd_add (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem EntrywiseOperatorBound.sub {K K' : ℝ} {E E' : Module.End R (MatrixTensorSquare₂ g R)} (h : EntrywiseOperatorBound K E) (h' : EntrywiseOperatorBound K' E') : EntrywiseOperatorBound (K + K') (E - E') :=
  fun μ y hy => by rw [add_mul]; exact bd_sub (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem EntrywiseOperatorBound.smul {K : ℝ} {E : Module.End R (MatrixTensorSquare₂ g R)} (h : EntrywiseOperatorBound K E) (r : R) : EntrywiseOperatorBound (‖r‖ * K) (r • E) :=
  fun μ y hy p q => by
    rw [mul_assoc]
    exact (norm_mul_le r (E y p q)).trans (mul_le_mul_of_nonneg_left (h μ y hy p q) (norm_nonneg _))
omit [NormOneClass R] in
theorem entrywiseOperatorBound_one : EntrywiseOperatorBound 1 (1 : Module.End R (MatrixTensorSquare₂ g R)) := fun μ y hy => by rwa [one_mul]
theorem Ob_Dd_of_Bd {a : ℝ} {x : Mat g R} (h : Bd a x) : EntrywiseOperatorBound (4 * Fintype.card (SymplecticIndex g × SymplecticIndex g) * a) (AdTensorDifference x x) :=
  fun μ y hy => bd_mono (bd_sub (bd_mul (entryBound_adTensor h) hy) (bd_mul hy (entryBound_adTensor h))) (le_of_eq (by ring))
end ob

theorem entrywiseOperatorBound_cubic {K : ℝ} {E : Module.End ℂ (MatrixTensorSquare₂ g ℂ)} (h : EntrywiseOperatorBound K E) : EntrywiseOperatorBound ((K + 4) ^ 3) (pl3 E) := by
  have h0 : EntrywiseOperatorBound (K + 4) E := h.mono (by linarith)
  have h1 : EntrywiseOperatorBound (K + 4) (E - (2 * I) • 1) := (h.sub (entrywiseOperatorBound_one.smul _)).mono (by simp; norm_num)
  have h2 : EntrywiseOperatorBound (K + 4) (E - (4 * I) • 1) := (h.sub (entrywiseOperatorBound_one.smul _)).mono (by simp)
  exact ((h0.mul h1).mul h2).mono (le_of_eq (by ring))

theorem Dd_commutator {R : Type} [CommRing R] (a b : Mat g R) :
    AdTensorDifference a a * AdTensorDifference b b - AdTensorDifference b b * AdTensorDifference a a = AdTensorDifference (a * b - b * a) (a * b - b * a) := by
  ext1 y
  simp only [LinearMap.sub_apply, Module.End.mul_apply, adTensorDifference_apply, adTensor_commutator]
  noncomm_ring
theorem Dd_smul_smul {R : Type} [CommRing R] (r : R) (a : Mat g R) : AdTensorDifference (r • a) (r • a) = r • AdTensorDifference a a := by
  ext1 y
  simp only [LinearMap.smul_apply, adTensorDifference_apply, adTensor_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
theorem Dd_map_ofReal (a : Mat g ℝ) (y : MatrixTensorSquare₂ g ℝ) : AdTensorDifference (toC a) (toC a) (y.map ofReal) = (AdTensorDifference a a y).map ofReal := by
  have h : (adT a).map ofReal = adT (toC a) := adTensor_map ofRealHom a
  have m : ∀ u v : MatrixTensorSquare₂ g ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal :=
    fun u v => Matrix.map_mul (f := ofRealHom)
  rw [adTensorDifference_apply, adTensorDifference_apply, ← h, ← m, ← m]
  ext p q
  simp

def HolomorphicComplexStructure (τ : Pt g) : Mat g ℂ := fromBlocks ((-I) • 1) ((2 * I) • τ) 0 (I • 1)

theorem Jh_mul_self (τ : Pt g) : HolomorphicComplexStructure τ * HolomorphicComplexStructure τ = -1 := by
  rw [HolomorphicComplexStructure, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    smul_zero, add_zero, zero_add, smul_smul, ← add_smul, neg_zero]
  congr 1
  · rw [neg_mul_neg, I_mul_I, neg_one_smul]
  · rw [show 2 * I * -I + I * (2 * I) = 0 by ring, zero_smul]
  · rw [I_mul_I, neg_one_smul]

theorem isSymplecticLie_Jh {τ : Pt g} (h : τ.IsSymm) : IsSymplecticLie (HolomorphicComplexStructure τ) := by
  rw [IsSymplecticLie, HolomorphicComplexStructure, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  simp [h.eq]

theorem Jh_commutator_complexStructure (l1 : L1) {τ : Pt g} (hτ : τ ∈ siegel g) :
    HolomorphicComplexStructure τ * toC (cx τ) - toC (cx τ) * HolomorphicComplexStructure τ = (2 * I) • (toC (cx τ) - HolomorphicComplexStructure τ) := by
  obtain ⟨-, hsp, -, -, hc⟩ := (l1 g).1 τ hτ
  have h1 : toC (cx τ) * fromRows τ (1 : Pt g) = I • fromRows τ (1 : Pt g) := (hc _).2 rfl
  have h2 : HolomorphicComplexStructure τ + I • 1 = fromRows τ (1 : Pt g) * fromCols (0 : Pt g) ((2 * I) • (1 : Pt g)) := by
    rw [fromRows_mul_fromCols, HolomorphicComplexStructure, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp [two_mul, add_smul, Matrix.mul_add]
  have h3 : toC (cx τ) * (HolomorphicComplexStructure τ + I • 1) = I • (HolomorphicComplexStructure τ + I • 1) := by
    rw [h2, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  have hJ : (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite]
  have h4 : (toC (cx τ))ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * toC (cx τ) = 0 := by
    have := congrArg ofRealHom.mapMatrix (show (cx τ)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * cx τ = 0 from hsp)
    rw [map_add, map_mul, map_mul, map_zero] at this
    rw [← hJ]
    exact this
  have h5 : (HolomorphicComplexStructure τ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * HolomorphicComplexStructure τ = 0 := isSymplecticLie_Jh hτ.1
  have hJJ : J (Fin g) ℂ * J (Fin g) ℂ = -1 := J_squared _ _
  generalize toC (cx τ) = a at *
  generalize HolomorphicComplexStructure τ = b at *
  generalize J (Fin g) ℂ = w at *
  have h6 : a * b = I • (b - a) - 1 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, I_mul_I, neg_one_smul] at h3
    rw [smul_sub, eq_sub_of_add_eq h3]
    abel
  have h7 : bᵀ * aᵀ * w = I • (bᵀ * w - aᵀ * w) - w := by
    rw [← transpose_mul, h6, transpose_sub, transpose_smul, transpose_sub, transpose_one, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h4, Matrix.mul_neg, ← Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_left h5] at h7
  have h8 : b * a = I • (a - b) - 1 := by
    have h9 := congrArg (fun z => -(w * z)) h7
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, hJJ,
      Matrix.one_mul] at h9
    rw [h9]
    module
  rw [h6, h8]
  module

def HasEntireEntries {m n : Type} (M : SymmetricCoordinateSpace g → Matrix m n ℂ) : Prop := ∀ p q, Differentiable ℂ fun w => M w p q
theorem HasEntireEntries.mul {m n k : Type} [Fintype n] {M : SymmetricCoordinateSpace g → Matrix m n ℂ} {N : SymmetricCoordinateSpace g → Matrix n k ℂ} (h : HasEntireEntries M) (h' : HasEntireEntries N) :
    HasEntireEntries fun w => M w * N w := fun p q => by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun i _ => (h p i).mul (h' i q)
theorem df_sym : HasEntireEntries (sym : SymmetricCoordinateSpace g → Pt g) := fun i j => by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dif_pos h]; exact differentiable_apply _
  · simp only [sym, of_apply, dif_neg h]; exact differentiable_apply _
theorem df_ad : HasEntireEntries fun w : SymmetricCoordinateSpace g => adT (HolomorphicComplexStructure (sym w)) := by
  have h : HasEntireEntries fun w : SymmetricCoordinateSpace g => HolomorphicComplexStructure (sym w) := by
    rintro (i | i) (j | j)
    · exact differentiable_const _
    · exact (df_sym i j).const_mul (2 * I)
    · exact differentiable_const _
    · exact differentiable_const _
  exact fun p q => ((h p.1 q.1).mul_const _).sub ((h q.2 p.2).const_mul _)
theorem HasEntireEntries.step {y : SymmetricCoordinateSpace g → MatrixTensorSquare₂ g ℂ} (h : HasEntireEntries y) (r : ℂ) :
    HasEntireEntries fun w => (AdTensorDifference (HolomorphicComplexStructure (sym w)) (HolomorphicComplexStructure (sym w)) - r • 1 : Module.End ℂ (MatrixTensorSquare₂ g ℂ)) (y w) :=
  fun p q => ((df_ad.mul h p q).sub (h.mul df_ad p q)).sub ((h p q).const_mul r)

theorem holomorphicHodgeEquationOfParts_holds : HolomorphicHodgeEquationOfParts := by
  intro l1 eq1 _ ⟨r₀, r₁, ops⟩ g
  obtain ⟨C, hC, hE⟩ := eq1 g
  set m : ℝ := (Fintype.card (SymplecticIndex g × SymplecticIndex g) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := exists_mul_pow_le_pow_of_two_le ((8 * m * C + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖)) 8
  refine ⟨c, fun y => ⟨fun w => pl3 (AdTensorDifference (HolomorphicComplexStructure (sym w)) (HolomorphicComplexStructure (sym w))) (y.map ofReal), ?_, fun w hw => ?_⟩⟩
  · have h0 : HasEntireEntries fun _ : SymmetricCoordinateSpace g => y.map ofReal := fun _ _ => differentiable_const _
    have h1 := (h0.step (4 * I)).step (2 * I)
    exact fun p q => (df_ad.mul h1 p q).sub (h1.mul df_ad p q)
  change (AdTensorDifference (cx (sym w)) (cx (sym w)) y = 0 → _) ∧ ∀ B μ : ℝ, 2 ≤ B → Bd B (cx (sym w)) →
    _ ∧ (_ → Bd _ ((AdTensorDifference (cx (sym w)) (cx (sym w)) ^ 2) y))
  have hτ : sym w ∈ siegel g := hw
  beta_reduce
  generalize sym w = τ at hτ
  have hsq : toC (cx τ) * toC (cx τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ hτ).1
    rw [map_mul, map_neg, map_one] at this
    exact this
  have hb := Dd_commutator (HolomorphicComplexStructure τ) (toC (cx τ))
  rw [Jh_commutator_complexStructure l1 hτ, Dd_smul_smul, Dd_sub_sub] at hb
  have hr := Dd_map_ofReal (cx τ)
  have o1 : ∀ B, Bd B (cx τ) → EntrywiseOperatorBound (4 * m * B) (AdTensorDifference (toC (cx τ)) (toC (cx τ))) := fun B h => Ob_Dd_of_Bd (bd_ofReal.2 h)
  have q1 := Dd_poly_eq_zero_of_mul_self_eq_neg_one _ hsq
  have q2 := Dd_poly_eq_zero_of_mul_self_eq_neg_one _ (Jh_mul_self τ)
  have o2 : ∀ B, Bd B (HolomorphicComplexStructure τ) → EntrywiseOperatorBound (4 * m * B) (AdTensorDifference (HolomorphicComplexStructure τ) (HolomorphicComplexStructure τ)) := fun B h => Ob_Dd_of_Bd h
  generalize AdTensorDifference (toC (cx τ)) (toC (cx τ)) = D at *
  generalize AdTensorDifference (HolomorphicComplexStructure τ) (HolomorphicComplexStructure τ) = E at *
  generalize AdTensorDifference (cx τ) (cx τ) = D₀ at *
  have k1 := ops _ E D q1 (by rw [← neg_sub D E, smul_neg, ← hb]; noncomm_ring)
  have k2 := ops _ D E q2 (by rw [← hb]; noncomm_ring)
  have k3 : pl3 D (y.map ofReal) = (D₀ (D₀ (D₀ y))).map ofReal - (6 * I) • (D₀ (D₀ y)).map ofReal -
      (8 : ℂ) • (D₀ y).map ofReal := by
    simp only [pl3, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
      map_smul, hr, smul_sub, smul_smul]
    rw [show (8 : ℂ) = -(4 * I * (2 * I)) by linear_combination 8 * I_sq]
    module
  refine ⟨fun h => ?_, fun B μ hB hJ => ?_⟩
  · have z : (0 : MatrixTensorSquare₂ g ℝ).map ofReal = 0 := Matrix.map_zero _ ofReal_zero
    rw [k1, Module.End.mul_apply, k3, h, map_zero, map_zero, z, smul_zero, smul_zero, sub_zero, sub_zero, map_zero]
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hCB : 1 ≤ C * B ^ 2 := by nlinarith
  have hτB := (hE τ hτ).2.1 B (by linarith) hJ
  have hJh : Bd (2 * (C * B ^ 2)) (HolomorphicComplexStructure τ) := by
    have e : ∀ (r : ℂ) (i j : Fin g), ‖r‖ = 1 → ‖(r • (1 : Pt g)) i j‖ ≤ 2 * (C * B ^ 2) := fun r i j hr => by
      rw [Matrix.smul_apply, norm_smul, hr, one_mul]
      exact (bd_one i j).trans (by linarith)
    rintro (i | i) (j | j)
    · exact e _ i j (by simp)
    · change ‖2 * I * τ i j‖ ≤ _
      rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
      linarith [hτB i j]
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; linarith
    · exact e _ i j (by simp)
  set K : ℝ := 4 * m * (2 * (C * B ^ 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  have oE : EntrywiseOperatorBound K E := o2 _ hJh
  have oD : EntrywiseOperatorBound K D := o1 _ (bd_mono hJ (by nlinarith))
  have hK1 : (K + 4) ^ 4 * (1 + ‖r₀‖ + ‖r₁‖) ≤ B ^ c := by
    refine le_trans ?_ (hc B hB)
    have h1 : K + 4 ≤ (8 * m * C + 4) * B ^ 2 := by rw [hK]; nlinarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 4
    rw [mul_pow, ← pow_mul] at h2
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have n0 := norm_nonneg r₀
  have n1 := norm_nonneg r₁
  have hK3 : 0 ≤ (K + 4) ^ 3 := by positivity
  refine ⟨fun hy => ((entrywiseOperatorBound_cubic oE).mono (le_trans ?_ hK1)) μ _ (bd_ofReal.2 hy), fun hF p q => ?_⟩
  · rw [pow_succ (K + 4) 3, mul_assoc]
    exact le_mul_of_one_le_right hK3 (by nlinarith)
  · have o3 := ((entrywiseOperatorBound_cubic oD).mul ((entrywiseOperatorBound_one.smul r₀).add (oE.smul r₁))).mono (K' := B ^ c) (le_trans (by
      rw [pow_succ (K + 4) 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hK3) hK1)
    have h1 := o3 μ _ hF p q
    rw [← Module.End.mul_apply, ← k2, k3] at h1
    refine le_trans ?_ ((abs_im_le_norm _).trans h1)
    rw [pow_two, Module.End.mul_apply]
    simp [abs_mul]
    linarith [abs_nonneg (D₀ (D₀ y) p q)]

end SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
