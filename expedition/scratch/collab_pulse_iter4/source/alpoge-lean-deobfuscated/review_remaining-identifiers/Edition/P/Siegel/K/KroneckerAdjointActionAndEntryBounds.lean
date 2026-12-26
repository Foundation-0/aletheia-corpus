/- Reading edition
Studies the action of Kronecker matrices on flattened matrices, the adjoint matrix and its
conjugation equivariance under the symplectic group, congruence divisibility lemmas, and
entrywise norm bounds for products and Kronecker products.
-/

import P.Siegel.R.ReductionDependencyStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.G
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section ring
variable {R : Type} [CommRing R]
def flattenMatrix (A : MatrixFamily g R) : SymplecticIndex g × SymplecticIndex g → R := fun p => A p.1 p.2
def modular_uniform_below_budget (x : SymplecticIndex g × SymplecticIndex g → R) : MatrixFamily g R := Matrix.of fun i j => x (i, j)
theorem flatten_act_eq_mulVec (v : TensorMatrix g R) (A : MatrixFamily g R) : flattenMatrix (map_mem2 v A) = v *ᵥ flattenMatrix A := rfl
theorem act_mul6 (v w : TensorMatrix g R) (Y : MatrixFamily g R) : map_mem2 (v * w) Y = map_mem2 v (map_mem2 w Y) :=
  congrArg modular_uniform_below_budget (Matrix.mulVec_mulVec (flattenMatrix Y) v w).symm
theorem act_one7 (Y : MatrixFamily g R) : map_mem2 (1 : TensorMatrix g R) Y = Y := congrArg modular_uniform_below_budget (Matrix.one_mulVec (flattenMatrix Y))
theorem act_sub (v w : TensorMatrix g R) (Y : MatrixFamily g R) : map_mem2 (v - w) Y = map_mem2 v Y - map_mem2 w Y :=
  congrArg modular_uniform_below_budget (Matrix.sub_mulVec v w (flattenMatrix Y))
theorem add_left3 (v w : TensorMatrix g R) (Y : MatrixFamily g R) : map_mem2 (v + w) Y = map_mem2 v Y + map_mem2 w Y :=
  congrArg modular_uniform_below_budget (Matrix.add_mulVec v w (flattenMatrix Y))
theorem smul_left3 (a : R) (v : TensorMatrix g R) (Y : MatrixFamily g R) : map_mem2 (a • v) Y = a • map_mem2 v Y :=
  congrArg modular_uniform_below_budget (Matrix.smul_mulVec a v (flattenMatrix Y))
theorem apply_zero3 (Y : MatrixFamily g R) : map_mem2 (0 : TensorMatrix g R) Y = 0 := congrArg modular_uniform_below_budget (Matrix.zero_mulVec (flattenMatrix Y))
theorem eq_of_act_eq {v w : TensorMatrix g R} (h : ∀ Y, map_mem2 v Y = map_mem2 w Y) : v = w := by
  refine Matrix.ext_iff_mulVec.2 fun x => ?_
  exact congrArg flattenMatrix (h (modular_uniform_below_budget x))
theorem act_kronecker_eq (a b Y : MatrixFamily g R) : map_mem2 (a ⊗ₖ b) Y = a * Y * bᵀ := by
  ext i j
  simp only [map_mem2, of_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem apply_adTensor (x A : MatrixFamily g R) : map_mem2 (adTensor x) A = x * A - A * x := by
  rw [adTensor, act_sub, act_kronecker_eq, act_kronecker_eq]; simp
theorem mapCompat {S : Type} [CommRing S] (f : R →+* S) (v : TensorMatrix g R) (Y : MatrixFamily g R) :
    (map_mem2 v Y).map f = map_mem2 (v.map f) (Y.map f) := by
  ext i j; simp [map_mem2]
theorem adMatrix_map_ringHom {S : Type} [CommRing S] (f : R →+* S) (x : MatrixFamily g R) : (adTensor x).map f = adTensor (x.map f) := by
  ext p q
  simp [adTensor, kroneckerMap_apply, one_apply, apply_ite f]
def adLinear (R : Type) [CommRing R] : MatrixFamily g R →ₗ[R] TensorMatrix g R where
  toFun := adTensor
  map_add' x y := eq_of_act_eq fun A => by simp only [add_left3, apply_adTensor]; noncomm_ring
  map_smul' a x := eq_of_act_eq fun A => by simp [smul_left3, apply_adTensor, smul_sub]
theorem adMatrix_sub (x y : MatrixFamily g R) : adTensor (x - y) = adTensor x - adTensor y := (adLinear R).map_sub x y
theorem adMatrix_add (x y : MatrixFamily g R) : adTensor (x + y) = adTensor x + adTensor y := (adLinear R).map_add x y
theorem adMatrix_smul (a : R) (x : MatrixFamily g R) : adTensor (a • x) = a • adTensor x := (adLinear R).map_smul a x
theorem adMatrix_commutator (x y : MatrixFamily g R) : adTensor (x * y - y * x) = adTensor x * adTensor y - adTensor y * adTensor x :=
  eq_of_act_eq fun A => by simp only [act_sub, act_mul6, apply_adTensor]; noncomm_ring
theorem pairAd_apply (a b : MatrixFamily g R) (y : TensorMatrix g R) : DomainSizeBound a b y = adTensor a * y - y * adTensor b := rfl
theorem pairAd_sub (a b a' b' : MatrixFamily g R) : DomainSizeBound (a - a') (b - b') = DomainSizeBound a b - DomainSizeBound a' b' := by
  ext1 y; simp only [LinearMap.sub_apply, pairAd_apply, adMatrix_sub]; noncomm_ring
theorem adMatrix_cube_add_four_eq_zero (a : MatrixFamily g R) (h : a * a = -1) : adTensor a * adTensor a * adTensor a + 4 • adTensor a = 0 :=
  eq_of_act_eq fun A => by
    have : (4 • adTensor a : TensorMatrix g R) = adTensor a + adTensor a + adTensor a + adTensor a := by abel
    simp only [this, add_left3, act_mul6, apply_adTensor, apply_zero3]
    linear_combination (norm := noncomm_ring) h * a * A - 3 * h * A * a + 3 * a * A * h - A * a * h
theorem pairAd_annihilating_poly (a : MatrixFamily g R) (h : a * a = -1) : DomainSizeBound a a * (DomainSizeBound a a ^ 2 + 4) * (DomainSizeBound a a ^ 2 + 16) = 0 := by
  have k := adMatrix_cube_add_four_eq_zero a h
  ext1 y
  simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, pairAd_apply, Module.End.ofNat_apply,
    LinearMap.zero_apply]
  generalize adTensor a = E at k
  linear_combination (norm := noncomm_ring) (E * E + 16) * k * y - 5 * E * k * y * E + 10 * k * y * E * E
    - y * (E * E + 16) * k + 5 * E * y * E * k - 10 * E * E * y * k
theorem castMatrix_mul7 (γ δ : SubFamily g) : repMatrix R (γ * δ) = repMatrix R γ * repMatrix R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem castMatrix_one2 : repMatrix R (1 : SubFamily g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem castMatrix_mul_inv (γ : SubFamily g) : repMatrix R γ * repMatrix R γ⁻¹ = 1 := by rw [← castMatrix_mul7, mul_inv_cancel, castMatrix_one2]
theorem castMatrix_inv_mul2 (γ : SubFamily g) : repMatrix R γ⁻¹ * repMatrix R γ = 1 := by rw [← castMatrix_mul7, inv_mul_cancel, castMatrix_one2]
theorem castMatrix_inv_eq (γ : SubFamily g) : (repMatrix R γ)⁻¹ = repMatrix R γ⁻¹ := Matrix.inv_eq_right_inv (castMatrix_mul_inv γ)
theorem conjAct_mul (γ δ : SubFamily g) (x : MatrixFamily g R) : conjAction3 R (γ * δ) x = conjAction3 R γ (conjAction3 R δ x) := by
  simp only [conjAction3, _root_.mul_inv_rev, castMatrix_mul7, mul_assoc]
theorem conjAct_one (x : MatrixFamily g R) : conjAction3 R (1 : SubFamily g) x = x := by simp [conjAction3, castMatrix_one2]
theorem conjAct_mul_apply (γ : SubFamily g) (x y : MatrixFamily g R) : conjAction3 R γ (x * y) = conjAction3 R γ x * conjAction3 R γ y := by
  have := castMatrix_inv_mul2 (R := R) γ
  simp only [conjAction3]
  linear_combination (norm := noncomm_ring) -(repMatrix R γ * x * this * y * repMatrix R γ⁻¹)
theorem conjAct_sub (γ : SubFamily g) (x y : MatrixFamily g R) : conjAction3 R γ (x - y) = conjAction3 R γ x - conjAction3 R γ y := by
  simp only [conjAction3]; noncomm_ring
theorem conjAct_conjAct_inv (γ : SubFamily g) (x : MatrixFamily g R) : conjAction3 R γ (conjAction3 R γ⁻¹ x) = x := by rw [← conjAct_mul, mul_inv_cancel, conjAct_one]
theorem conjAct_inv_conjAct (γ : SubFamily g) (x : MatrixFamily g R) : conjAction3 R γ⁻¹ (conjAction3 R γ x) = x := by rw [← conjAct_mul, inv_mul_cancel, conjAct_one]
theorem act_kroneckerConj_eq_conjAct (γ : SubFamily g) (A : MatrixFamily g R) : map_mem2 ((adjointKron γ).map (Int.cast : ℤ → R)) A = conjAction3 R γ A := by
  have : (adjointKron γ).map (Int.cast : ℤ → R) = repMatrix R γ ⊗ₖ (repMatrix R γ⁻¹)ᵀ := by
    ext p q; simp [adjointKron, repMatrix, kroneckerMap_apply]
  rw [this, act_kronecker_eq, transpose_transpose]; rfl
theorem kroneckerConj_mul_adMatrix (γ : SubFamily g) (A : MatrixFamily g R) :
    (adjointKron γ).map (Int.cast : ℤ → R) * adTensor A = adTensor (conjAction3 R γ A) * (adjointKron γ).map (Int.cast : ℤ → R) :=
  eq_of_act_eq fun Y => by simp only [act_mul6, apply_adTensor, act_kroneckerConj_eq_conjAct, conjAct_sub, conjAct_mul_apply]
theorem cast_transpose_mul_J_mul (γ : SubFamily g) : (repMatrix R γ)ᵀ * J (Fin g) R * repMatrix R γ = J (Fin g) R := by
  have h := congrArg (fun M : MatrixFamily g ℤ => M.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have hMapJ : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [hMapJ] at h; exact h
theorem conjAct_infSymplectic (γ : SubFamily g) (x : MatrixFamily g R) (h : IsInfinitesimallySymplectic x) : IsInfinitesimallySymplectic (conjAction3 R γ x) := by
  have h1 := cast_transpose_mul_J_mul (R := R) γ
  have h2 := castMatrix_mul_inv (R := R) γ
  have h3 := congrArg transpose h2
  rw [transpose_mul, transpose_one] at h3
  simp only [IsInfinitesimallySymplectic, conjAction3, transpose_mul] at h ⊢
  generalize repMatrix R γ⁻¹ = b at *
  generalize repMatrix R γ = a at *
  linear_combination (norm := noncomm_ring) bᵀ * h * b + bᵀ * xᵀ * h1 * b + bᵀ * h1 * x * b
    - bᵀ * xᵀ * aᵀ * J (Fin g) R * h2 - h3 * J (Fin g) R * a * x * b
theorem infSymplectic_sub {x y : MatrixFamily g R} (h : IsInfinitesimallySymplectic x) (k : IsInfinitesimallySymplectic y) : IsInfinitesimallySymplectic (x - y) := by
  simp only [IsInfinitesimallySymplectic, transpose_sub] at h k ⊢
  linear_combination (norm := noncomm_ring) h - k
end ring

theorem kroneckerConj_mul (γ δ : SubFamily g) : adjointKron (γ * δ) = adjointKron γ * adjointKron δ := by
  simp only [adjointKron, ← mul_kronecker_mul, _root_.mul_inv_rev, Submonoid.coe_mul, transpose_mul]
theorem kroneckerConj_one : adjointKron (1 : SubFamily g) = 1 := by simp [adjointKron]
theorem kroneckerConj_mul_inv (γ : SubFamily g) : adjointKron γ * adjointKron γ⁻¹ = 1 := by rw [← kroneckerConj_mul, mul_inv_cancel, kroneckerConj_one]
theorem kroneckerConj_inv_mul (γ : SubFamily g) : adjointKron γ⁻¹ * adjointKron γ = 1 := by rw [← kroneckerConj_mul, inv_mul_cancel, kroneckerConj_one]
theorem act_kroneckerConj_int (γ : SubFamily g) (A : MatrixFamily g ℤ) : map_mem2 (adjointKron γ) A = γ.1 * A * (γ⁻¹).1 := by
  rw [adjointKron, act_kronecker_eq, transpose_transpose]
theorem coe_mul_coe_inv2 (γ : SubFamily g) : γ.1 * (γ⁻¹).1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
theorem coe_inv_mul_coe2 (γ : SubFamily g) : (γ⁻¹).1 * γ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
theorem kroneckerConj_conj_adMatrix (γ : SubFamily g) (x : MatrixFamily g ℤ) : adjointKron γ * adTensor x * adjointKron γ⁻¹ = adTensor (γ.1 * x * (γ⁻¹).1) :=
  eq_of_act_eq fun A => by
    have h := coe_mul_coe_inv2 γ
    simp only [act_mul6, apply_adTensor, act_kroneckerConj_int, inv_inv]
    linear_combination (norm := noncomm_ring) γ.1 * x * (γ⁻¹).1 * A * h - h * A * γ.1 * x * (γ⁻¹).1
section coordWeight
variable {m n k : Type} {l : ℕ}
theorem dvdEntries_mul_left [Fintype n] (x : Matrix m n ℤ) {y : Matrix n k ℤ} (h : placeDividesInt l y) : placeDividesInt l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h c b).mul_left _
theorem dvdEntries_mul_right [Fintype n] {x : Matrix m n ℤ} (h : placeDividesInt l x) (y : Matrix n k ℤ) : placeDividesInt l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h a c).mul_right _
theorem entrywiseDvd_add {x y : Matrix m n ℤ} (h : placeDividesInt l x) (h' : placeDividesInt l y) : placeDividesInt l (x + y) := fun a b => (h a b).add (h' a b)
theorem coordWeight_sub {x y : Matrix m n ℤ} (h : placeDividesInt l x) (h' : placeDividesInt l y) : placeDividesInt l (x - y) := fun a b => (h a b).sub (h' a b)
theorem entrywiseDvd_neg {x : Matrix m n ℤ} (h : placeDividesInt l x) : placeDividesInt l (-x) := fun a b => (h a b).neg_right
end coordWeight
theorem congr_inv_of_congr {N : ℕ} (γ : SubFamily g) (h : CongruentMod N γ.1 1) : CongruentMod N (γ⁻¹).1 1 := by
  have : (γ⁻¹).1 - 1 = -((γ⁻¹).1 * (γ.1 - 1)) := by rw [mul_sub, coe_inv_mul_coe2]; simp
  have h2 : placeDividesInt N ((γ⁻¹).1 - 1) := this ▸ entrywiseDvd_neg (dvdEntries_mul_left _ h)
  exact h2
theorem kroneckerConj_congr_one_mod_four (γ : SubFamily g) (h : CongruentMod 4 γ.1 1) : placeDividesInt 4 (adjointKron γ - 1) := by
  intro p q
  have e : (adjointKron γ - 1) p q = (γ.1 - 1) p.1 q.1 * (γ⁻¹).1 q.2 p.2 + (1 : MatrixFamily g ℤ) p.1 q.1 * ((γ⁻¹).1 - 1) q.2 p.2 := by
    rw [← one_kronecker_one]
    simp only [adjointKron, Matrix.sub_apply, kroneckerMap_apply, transpose_apply, one_apply, eq_comm (a := q.2)]
    ring
  rw [e]
  exact ((h _ _).mul_right _).add ((congr_inv_of_congr γ h _ _).mul_left _)
theorem castReal_mul (x y : TensorMatrix g ℤ) : toReal2 (x * y) = toReal2 x * toReal2 y := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem castReal_sub (x y : TensorMatrix g ℤ) : toReal2 (x - y) = toReal2 x - toReal2 y := by ext; simp [toReal2]
theorem castReal_one : toReal2 (1 : TensorMatrix g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem toR_castRat_eq_map (x : MatrixFamily g ℤ) : toR (intToRat x) = x.map (Int.cast : ℤ → ℝ) := by ext; simp [toR, intToRat]
theorem castReal_adMatrix (x : MatrixFamily g ℤ) : toReal2 (adTensor x) = adTensor (x.map (Int.cast : ℤ → ℝ)) := adMatrix_map_ringHom (Int.castRingHom ℝ) x
theorem castReal_kroneckerConj_adMatrix (γ : SubFamily g) (A : MatrixFamily g ℝ) : toReal2 (adjointKron γ) * adTensor A = adTensor (conjAction3 ℝ γ A) * toReal2 (adjointKron γ) := kroneckerConj_mul_adMatrix γ A
theorem castReal_kroneckerConj_mul_inv (γ : SubFamily g) : toReal2 (adjointKron γ) * toReal2 (adjointKron γ⁻¹) = 1 := by rw [← castReal_mul, kroneckerConj_mul_inv, castReal_one]
theorem castReal_kroneckerConj_inv_mul (γ : SubFamily g) : toReal2 (adjointKron γ⁻¹) * toReal2 (adjointKron γ) = 1 := by rw [← castReal_mul, kroneckerConj_inv_mul, castReal_one]
theorem pairAd_conj_equivariant (γ δ : SubFamily g) (a b : MatrixFamily g ℝ) (y : TensorMatrix g ℝ) : DomainSizeBound (conjAction3 ℝ γ a) (conjAction3 ℝ δ b) (toReal2 (adjointKron γ) * y * toReal2 (adjointKron δ⁻¹)) =
    toReal2 (adjointKron γ) * DomainSizeBound a b y * toReal2 (adjointKron δ⁻¹) := by
  have h1 := castReal_kroneckerConj_adMatrix γ a
  have h2 := castReal_kroneckerConj_adMatrix δ⁻¹ (conjAction3 ℝ δ b)
  rw [conjAct_inv_conjAct] at h2
  simp only [pairAd_apply]
  linear_combination (norm := noncomm_ring) -(h1 * y * toReal2 (adjointKron δ⁻¹)) - toReal2 (adjointKron γ) * y * h2
theorem siegel_action_mem_and_equivariant (routing_lower_bound : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) :
    act2 γ.1 τ ∈ siegelProof g ∧ hcLe2 (act2 γ.1 τ) = conjAction3 ℝ γ (hcLe2 τ) := by
  obtain ⟨a1, a2, -, hTauAction⟩ := routing_lower_bound g
  obtain ⟨hTauSpec, hTauBound, -⟩ := (hTauAction _ (a2 γ).1).2 τ h
  rw [a1, hTauBound, toR_castRat_eq_map]
  exact ⟨hTauSpec, congrArg (fun z => repMatrix ℝ γ * hcLe2 τ * z) (castMatrix_inv_eq γ)⟩

theorem stabilizer_centralizer_inputs_hold : StabilizerFixesCentralizerModLevel := fun _ => ⟨kroneckerConj_mul, kroneckerConj_one, kroneckerConj_congr_one_mod_four, fun x => by rw [castReal_adMatrix, toR_castRat_eq_map],
  fun x => adMatrix_map_ringHom ofRealHom x, fun R _ => ⟨act_mul6, fun _ _ => eq_of_act_eq, apply_adTensor,
    fun γ A => ⟨act_kroneckerConj_eq_conjAct γ A, kroneckerConj_mul_adMatrix γ A⟩, ⟨adLinear R, fun _ => rfl⟩, adMatrix_commutator, pairAd_annihilating_poly⟩⟩

section rowSchedule
variable {m n k R : Type} [SeminormedRing R] {a b : ℝ}
theorem bound_mono8 {x : Matrix m n R} (h : Control a x) (hab : a ≤ b) : Control b x := fun i j => (h i j).trans hab
theorem coeff_degree_bound_mul [Fintype n] {x : Matrix m n R} {y : Matrix n k R} (h : Control a x) (h' : Control b y) :
    Control (Fintype.card n * (a * b)) (x * y) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun c _ => ?_).trans (by simp))
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i c)))
theorem isLinearApproach_add {x y : Matrix m n R} (h : Control a x) (h' : Control b y) : Control (a + b) (x + y) :=
  fun i j => (norm_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem isLinearApproach_sub {x y : Matrix m n R} (h : Control a x) (h' : Control b y) : Control (a + b) (x - y) :=
  fun i j => (norm_sub_le _ _).trans (add_le_add (h i j) (h' i j))
theorem isLinearApproach_neg {x : Matrix m n R} (h : Control a x) : Control a (-x) := fun i j => by simpa using h i j
theorem entryBound_transpose {x : Matrix m n R} (h : Control a x) : Control a xᵀ := fun i j => h j i
theorem isLinearApproach_one [DecidableEq n] [NormOneClass R] : Control 1 (1 : Matrix n n R) := fun i j => by
  rw [one_apply]; split_ifs <;> simp
theorem entryBound_kronecker {x : Matrix m m R} {y : Matrix n n R} (h : Control a x) (h' : Control b y) : Control (a * b) (x ⊗ₖ y) :=
  fun p q => (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h p.1 q.1)))
theorem entryBound_intCast_iff {x : Matrix m n ℤ} : Control a (x.map (Int.cast : ℤ → ℝ)) ↔ Control a x := by
  simp only [Control, map_apply, Int.norm_cast_real]
theorem entryBound_ofReal_iff {x : Matrix m n ℝ} : Control a (x.map ofReal) ↔ Control a x := by
  simp only [Control, map_apply, Complex.norm_real]
end rowSchedule
theorem adMatrix_entryBound_two_mul {R : Type} [SeminormedCommRing R] [NormOneClass R] {a : ℝ} {x : MatrixFamily g R} (h : Control a x) :
    Control (2 * a) (adTensor x) := bound_mono8 (isLinearApproach_sub (entryBound_kronecker h isLinearApproach_one) (entryBound_kronecker isLinearApproach_one (entryBound_transpose h))) (by linarith)
theorem exists_pow_bound_const_mul (C : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + k, fun B hB => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_left₀ (by norm_num) hB n)) (by positivity)

end Siegel2.uniformHeightOrSubspace.G
