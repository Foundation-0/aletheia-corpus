import ZilberPink.Siegel.HeightBound.AdmissibleAlgebraStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section ring
variable {R : Type} [CommRing R]
def vc (A : Mat g R) : SymplecticIndex g × SymplecticIndex g → R := fun p => A p.1 p.2
def un (x : SymplecticIndex g × SymplecticIndex g → R) : Mat g R := Matrix.of fun i j => x (i, j)
theorem vc_app (v : MatrixTensorSquare₂ g R) (A : Mat g R) : vc (app v A) = v *ᵥ vc A := rfl
theorem app_mul (v w : MatrixTensorSquare₂ g R) (Y : Mat g R) : app (v * w) Y = app v (app w Y) :=
  congrArg un (Matrix.mulVec_mulVec (vc Y) v w).symm
theorem app_one (Y : Mat g R) : app (1 : MatrixTensorSquare₂ g R) Y = Y := congrArg un (Matrix.one_mulVec (vc Y))
theorem app_sub (v w : MatrixTensorSquare₂ g R) (Y : Mat g R) : app (v - w) Y = app v Y - app w Y :=
  congrArg un (Matrix.sub_mulVec v w (vc Y))
theorem app_add (v w : MatrixTensorSquare₂ g R) (Y : Mat g R) : app (v + w) Y = app v Y + app w Y :=
  congrArg un (Matrix.add_mulVec v w (vc Y))
theorem app_smul (a : R) (v : MatrixTensorSquare₂ g R) (Y : Mat g R) : app (a • v) Y = a • app v Y :=
  congrArg un (Matrix.smul_mulVec a v (vc Y))
theorem app_zero (Y : Mat g R) : app (0 : MatrixTensorSquare₂ g R) Y = 0 := congrArg un (Matrix.zero_mulVec (vc Y))
theorem app_ext {v w : MatrixTensorSquare₂ g R} (h : ∀ Y, app v Y = app w Y) : v = w := by
  refine Matrix.ext_iff_mulVec.2 fun x => ?_
  exact congrArg vc (h (un x))
theorem app_kron (a b Y : Mat g R) : app (a ⊗ₖ b) Y = a * Y * bᵀ := by
  ext i j
  simp only [app, of_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem app_adTensor (x A : Mat g R) : app (adT x) A = x * A - A * x := by
  rw [adT, app_sub, app_kron, app_kron]; simp
theorem app_map {S : Type} [CommRing S] (f : R →+* S) (v : MatrixTensorSquare₂ g R) (Y : Mat g R) :
    (app v Y).map f = app (v.map f) (Y.map f) := by
  ext i j; simp [app]
theorem adTensor_map {S : Type} [CommRing S] (f : R →+* S) (x : Mat g R) : (adT x).map f = adT (x.map f) := by
  ext p q
  simp [adT, kroneckerMap_apply, one_apply, apply_ite f]
def adL (R : Type) [CommRing R] : Mat g R →ₗ[R] MatrixTensorSquare₂ g R where
  toFun := adT
  map_add' x y := app_ext fun A => by simp only [app_add, app_adTensor]; noncomm_ring
  map_smul' a x := app_ext fun A => by simp [app_smul, app_adTensor, smul_sub]
theorem adTensor_sub (x y : Mat g R) : adT (x - y) = adT x - adT y := (adL R).map_sub x y
theorem adTensor_add (x y : Mat g R) : adT (x + y) = adT x + adT y := (adL R).map_add x y
theorem adTensor_smul (a : R) (x : Mat g R) : adT (a • x) = a • adT x := (adL R).map_smul a x
theorem adTensor_commutator (x y : Mat g R) : adT (x * y - y * x) = adT x * adT y - adT y * adT x :=
  app_ext fun A => by simp only [app_sub, app_mul, app_adTensor]; noncomm_ring
theorem adTensorDifference_apply (a b : Mat g R) (y : MatrixTensorSquare₂ g R) : AdTensorDifference a b y = adT a * y - y * adT b := rfl
theorem Dd_sub_sub (a b a' b' : Mat g R) : AdTensorDifference (a - a') (b - b') = AdTensorDifference a b - AdTensorDifference a' b' := by
  ext1 y; simp only [LinearMap.sub_apply, adTensorDifference_apply, adTensor_sub]; noncomm_ring
theorem adTensor_cube_add_four_smul (a : Mat g R) (h : a * a = -1) : adT a * adT a * adT a + 4 • adT a = 0 :=
  app_ext fun A => by
    have : (4 • adT a : MatrixTensorSquare₂ g R) = adT a + adT a + adT a + adT a := by abel
    simp only [this, app_add, app_mul, app_adTensor, app_zero]
    linear_combination (norm := noncomm_ring) h * a * A - 3 * h * A * a + 3 * a * A * h - A * a * h
theorem Dd_poly_eq_zero_of_mul_self_eq_neg_one (a : Mat g R) (h : a * a = -1) : AdTensorDifference a a * (AdTensorDifference a a ^ 2 + 4) * (AdTensorDifference a a ^ 2 + 16) = 0 := by
  have k := adTensor_cube_add_four_smul a h
  ext1 y
  simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, adTensorDifference_apply, Module.End.ofNat_apply,
    LinearMap.zero_apply]
  generalize adT a = E at k
  linear_combination (norm := noncomm_ring) (E * E + 16) * k * y - 5 * E * k * y * E + 10 * k * y * E * E
    - y * (E * E + 16) * k + 5 * E * y * E * k - 10 * E * E * y * k
theorem symplecticCast_mul (γ δ : Sp g) : spR R (γ * δ) = spR R γ * spR R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem symplecticCast_one : spR R (1 : Sp g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem symplecticCast_mul_inv (γ : Sp g) : spR R γ * spR R γ⁻¹ = 1 := by rw [← symplecticCast_mul, mul_inv_cancel, symplecticCast_one]
theorem symplecticCast_inv_mul (γ : Sp g) : spR R γ⁻¹ * spR R γ = 1 := by rw [← symplecticCast_mul, inv_mul_cancel, symplecticCast_one]
theorem symplecticCast_inv (γ : Sp g) : (spR R γ)⁻¹ = spR R γ⁻¹ := Matrix.inv_eq_right_inv (symplecticCast_mul_inv γ)
theorem adjointAction_mul (γ δ : Sp g) (x : Mat g R) : AdR R (γ * δ) x = AdR R γ (AdR R δ x) := by
  simp only [AdR, _root_.mul_inv_rev, symplecticCast_mul, mul_assoc]
theorem adjointAction_one (x : Mat g R) : AdR R (1 : Sp g) x = x := by simp [AdR, symplecticCast_one]
theorem adjointAction_map_mul (γ : Sp g) (x y : Mat g R) : AdR R γ (x * y) = AdR R γ x * AdR R γ y := by
  have := symplecticCast_inv_mul (R := R) γ
  simp only [AdR]
  linear_combination (norm := noncomm_ring) -(spR R γ * x * this * y * spR R γ⁻¹)
theorem adjointAction_map_sub (γ : Sp g) (x y : Mat g R) : AdR R γ (x - y) = AdR R γ x - AdR R γ y := by
  simp only [AdR]; noncomm_ring
theorem adjointAction_adjointAction_inv (γ : Sp g) (x : Mat g R) : AdR R γ (AdR R γ⁻¹ x) = x := by rw [← adjointAction_mul, mul_inv_cancel, adjointAction_one]
theorem adjointAction_inv_adjointAction (γ : Sp g) (x : Mat g R) : AdR R γ⁻¹ (AdR R γ x) = x := by rw [← adjointAction_mul, inv_mul_cancel, adjointAction_one]
theorem app_adjointTensor_map (γ : Sp g) (A : Mat g R) : app ((AdjointTensor γ).map (Int.cast : ℤ → R)) A = AdR R γ A := by
  have : (AdjointTensor γ).map (Int.cast : ℤ → R) = spR R γ ⊗ₖ (spR R γ⁻¹)ᵀ := by
    ext p q; simp [AdjointTensor, spR, kroneckerMap_apply]
  rw [this, app_kron, transpose_transpose]; rfl
theorem adjointTensor_map_mul_adTensor (γ : Sp g) (A : Mat g R) :
    (AdjointTensor γ).map (Int.cast : ℤ → R) * adT A = adT (AdR R γ A) * (AdjointTensor γ).map (Int.cast : ℤ → R) :=
  app_ext fun Y => by simp only [app_mul, app_adTensor, app_adjointTensor_map, adjointAction_map_sub, adjointAction_map_mul]
theorem transpose_symplecticCast_mul_J_mul (γ : Sp g) : (spR R γ)ᵀ * J (Fin g) R * spR R γ = J (Fin g) R := by
  have h := congrArg (fun M : Mat g ℤ => M.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have hJ : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [hJ] at h; exact h
theorem isSymplecticLie_AdR (γ : Sp g) (x : Mat g R) (h : IsSymplecticLie x) : IsSymplecticLie (AdR R γ x) := by
  have h1 := transpose_symplecticCast_mul_J_mul (R := R) γ
  have h2 := symplecticCast_mul_inv (R := R) γ
  have h3 := congrArg transpose h2
  rw [transpose_mul, transpose_one] at h3
  simp only [IsSymplecticLie, AdR, transpose_mul] at h ⊢
  generalize spR R γ⁻¹ = b at *
  generalize spR R γ = a at *
  linear_combination (norm := noncomm_ring) bᵀ * h * b + bᵀ * xᵀ * h1 * b + bᵀ * h1 * x * b
    - bᵀ * xᵀ * aᵀ * J (Fin g) R * h2 - h3 * J (Fin g) R * a * x * b
theorem isSymplecticLie_sub₂ {x y : Mat g R} (h : IsSymplecticLie x) (k : IsSymplecticLie y) : IsSymplecticLie (x - y) := by
  simp only [IsSymplecticLie, transpose_sub] at h k ⊢
  linear_combination (norm := noncomm_ring) h - k
end ring

theorem adjointTensor_mul (γ δ : Sp g) : AdjointTensor (γ * δ) = AdjointTensor γ * AdjointTensor δ := by
  simp only [AdjointTensor, ← mul_kronecker_mul, _root_.mul_inv_rev, Submonoid.coe_mul, transpose_mul]
theorem adjointTensor_one : AdjointTensor (1 : Sp g) = 1 := by simp [AdjointTensor]
theorem adjointTensor_mul_inv (γ : Sp g) : AdjointTensor γ * AdjointTensor γ⁻¹ = 1 := by rw [← adjointTensor_mul, mul_inv_cancel, adjointTensor_one]
theorem adjointTensor_inv_mul (γ : Sp g) : AdjointTensor γ⁻¹ * AdjointTensor γ = 1 := by rw [← adjointTensor_mul, inv_mul_cancel, adjointTensor_one]
theorem app_adjointTensor (γ : Sp g) (A : Mat g ℤ) : app (AdjointTensor γ) A = γ.1 * A * (γ⁻¹).1 := by
  rw [AdjointTensor, app_kron, transpose_transpose]
theorem symplectic_val_mul_inv (γ : Sp g) : γ.1 * (γ⁻¹).1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
theorem symplectic_val_inv_mul (γ : Sp g) : (γ⁻¹).1 * γ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
theorem adjointTensor_conj_adTensor (γ : Sp g) (x : Mat g ℤ) : AdjointTensor γ * adT x * AdjointTensor γ⁻¹ = adT (γ.1 * x * (γ⁻¹).1) :=
  app_ext fun A => by
    have h := symplectic_val_mul_inv γ
    simp only [app_mul, app_adTensor, app_adjointTensor, inv_inv]
    linear_combination (norm := noncomm_ring) γ.1 * x * (γ⁻¹).1 * A * h - h * A * γ.1 * x * (γ⁻¹).1
section dv
variable {m n k : Type} {l : ℕ}
theorem dvdEntries_mul_left [Fintype n] (x : Matrix m n ℤ) {y : Matrix n k ℤ} (h : DvdEntries l y) : DvdEntries l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h c b).mul_left _
theorem dvdEntries_mul_right [Fintype n] {x : Matrix m n ℤ} (h : DvdEntries l x) (y : Matrix n k ℤ) : DvdEntries l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h a c).mul_right _
theorem dvdEntries_add {x y : Matrix m n ℤ} (h : DvdEntries l x) (h' : DvdEntries l y) : DvdEntries l (x + y) := fun a b => (h a b).add (h' a b)
theorem dvdEntries_sub {x y : Matrix m n ℤ} (h : DvdEntries l x) (h' : DvdEntries l y) : DvdEntries l (x - y) := fun a b => (h a b).sub (h' a b)
theorem dvdEntries_neg {x : Matrix m n ℤ} (h : DvdEntries l x) : DvdEntries l (-x) := fun a b => (h a b).neg_right
end dv
theorem cong_inv {N : ℕ} (γ : Sp g) (h : Cong N γ.1 1) : Cong N (γ⁻¹).1 1 := by
  have : (γ⁻¹).1 - 1 = -((γ⁻¹).1 * (γ.1 - 1)) := by rw [mul_sub, symplectic_val_inv_mul]; simp
  have h2 : DvdEntries N ((γ⁻¹).1 - 1) := this ▸ dvdEntries_neg (dvdEntries_mul_left _ h)
  exact h2
theorem dvdEntries_four_adjointTensor_sub_one (γ : Sp g) (h : Cong 4 γ.1 1) : DvdEntries 4 (AdjointTensor γ - 1) := by
  intro p q
  have e : (AdjointTensor γ - 1) p q = (γ.1 - 1) p.1 q.1 * (γ⁻¹).1 q.2 p.2 + (1 : Mat g ℤ) p.1 q.1 * ((γ⁻¹).1 - 1) q.2 p.2 := by
    rw [← one_kronecker_one]
    simp only [AdjointTensor, Matrix.sub_apply, kroneckerMap_apply, transpose_apply, one_apply, eq_comm (a := q.2)]
    ring
  rw [e]
  exact ((h _ _).mul_right _).add ((cong_inv γ h _ _).mul_left _)
theorem tR_mul (x y : MatrixTensorSquare₂ g ℤ) : tR (x * y) = tR x * tR y := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem tR_sub (x y : MatrixTensorSquare₂ g ℤ) : tR (x - y) = tR x - tR y := by ext; simp [tR]
theorem tR_one : tR (1 : MatrixTensorSquare₂ g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem toR_toQ_eq_map_intCast (x : Mat g ℤ) : toR (toQ x) = x.map (Int.cast : ℤ → ℝ) := by ext; simp [toR, toQ]
theorem tensorToReal_adTensor (x : Mat g ℤ) : tR (adT x) = adT (x.map (Int.cast : ℤ → ℝ)) := adTensor_map (Int.castRingHom ℝ) x
theorem tR_Ad (γ : Sp g) (A : Mat g ℝ) : tR (AdjointTensor γ) * adT A = adT (AdR ℝ γ A) * tR (AdjointTensor γ) := adjointTensor_map_mul_adTensor γ A
theorem tensorToReal_adjointTensor_mul_inv (γ : Sp g) : tR (AdjointTensor γ) * tR (AdjointTensor γ⁻¹) = 1 := by rw [← tR_mul, adjointTensor_mul_inv, tR_one]
theorem tR_im (γ : Sp g) : tR (AdjointTensor γ⁻¹) * tR (AdjointTensor γ) = 1 := by rw [← tR_mul, adjointTensor_inv_mul, tR_one]
theorem Dd_AdR_conj (γ δ : Sp g) (a b : Mat g ℝ) (y : MatrixTensorSquare₂ g ℝ) : AdTensorDifference (AdR ℝ γ a) (AdR ℝ δ b) (tR (AdjointTensor γ) * y * tR (AdjointTensor δ⁻¹)) =
    tR (AdjointTensor γ) * AdTensorDifference a b y * tR (AdjointTensor δ⁻¹) := by
  have h1 := tR_Ad γ a
  have h2 := tR_Ad δ⁻¹ (AdR ℝ δ b)
  rw [adjointAction_inv_adjointAction] at h2
  simp only [adTensorDifference_apply]
  linear_combination (norm := noncomm_ring) -(h1 * y * tR (AdjointTensor δ⁻¹)) - tR (AdjointTensor γ) * y * h2
theorem act_mem_siegel_and_complexStructure_act (l2 : L2) (γ : Sp g) {τ : Pt g} (h : τ ∈ siegel g) :
    act γ.1 τ ∈ siegel g ∧ cx (act γ.1 τ) = AdR ℝ γ (cx τ) := by
  obtain ⟨a1, a2, -, a4⟩ := l2 g
  obtain ⟨b1, b2, -⟩ := (a4 _ (a2 γ).1).2 τ h
  rw [a1, b2, toR_toQ_eq_map_intCast]
  exact ⟨b1, congrArg (fun z => spR ℝ γ * cx τ * z) (symplecticCast_inv γ)⟩

theorem adjointTensorIdentities_holds : AdjointTensorIdentities := fun _ => ⟨adjointTensor_mul, adjointTensor_one, dvdEntries_four_adjointTensor_sub_one, fun x => by rw [tensorToReal_adTensor, toR_toQ_eq_map_intCast],
  fun x => adTensor_map ofRealHom x, fun R _ => ⟨app_mul, fun _ _ => app_ext, app_adTensor,
    fun γ A => ⟨app_adjointTensor_map γ A, adjointTensor_map_mul_adTensor γ A⟩, ⟨adL R, fun _ => rfl⟩, adTensor_commutator, Dd_poly_eq_zero_of_mul_self_eq_neg_one⟩⟩

section bd
variable {m n k R : Type} [SeminormedRing R] {a b : ℝ}
theorem bd_mono {x : Matrix m n R} (h : Bd a x) (hab : a ≤ b) : Bd b x := fun i j => (h i j).trans hab
theorem bd_mul [Fintype n] {x : Matrix m n R} {y : Matrix n k R} (h : Bd a x) (h' : Bd b y) :
    Bd (Fintype.card n * (a * b)) (x * y) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun c _ => ?_).trans (by simp))
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i c)))
theorem bd_add {x y : Matrix m n R} (h : Bd a x) (h' : Bd b y) : Bd (a + b) (x + y) :=
  fun i j => (norm_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem bd_sub {x y : Matrix m n R} (h : Bd a x) (h' : Bd b y) : Bd (a + b) (x - y) :=
  fun i j => (norm_sub_le _ _).trans (add_le_add (h i j) (h' i j))
theorem bd_neg {x : Matrix m n R} (h : Bd a x) : Bd a (-x) := fun i j => by simpa using h i j
theorem bd_tr {x : Matrix m n R} (h : Bd a x) : Bd a xᵀ := fun i j => h j i
theorem bd_one [DecidableEq n] [NormOneClass R] : Bd 1 (1 : Matrix n n R) := fun i j => by
  rw [one_apply]; split_ifs <;> simp
theorem bd_kron {x : Matrix m m R} {y : Matrix n n R} (h : Bd a x) (h' : Bd b y) : Bd (a * b) (x ⊗ₖ y) :=
  fun p q => (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h p.1 q.1)))
theorem bd_cast {x : Matrix m n ℤ} : Bd a (x.map (Int.cast : ℤ → ℝ)) ↔ Bd a x := by
  simp only [Bd, map_apply, Int.norm_cast_real]
theorem bd_ofReal {x : Matrix m n ℝ} : Bd a (x.map ofReal) ↔ Bd a x := by
  simp only [Bd, map_apply, Complex.norm_real]
end bd
theorem entryBound_adTensor {R : Type} [SeminormedCommRing R] [NormOneClass R] {a : ℝ} {x : Mat g R} (h : Bd a x) :
    Bd (2 * a) (adT x) := bd_mono (bd_sub (bd_kron h bd_one) (bd_kron bd_one (bd_tr h))) (by linarith)
theorem exists_mul_pow_le_pow_of_two_le (C : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + k, fun B hB => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_left₀ (by norm_num) hB n)) (by positivity)

end SiegelZilberPink.SiegelHeightBound.G
