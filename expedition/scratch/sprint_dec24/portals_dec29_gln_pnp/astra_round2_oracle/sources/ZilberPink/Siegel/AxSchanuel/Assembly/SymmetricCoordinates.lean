import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.ThetaModel
import ZilberPink.Siegel.AxSchanuel.Assembly.MatrixDerivative
import ZilberPink.Siegel.AxSchanuel.LocalAnalysis.Differentiability
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

def idx (i j : Fin g) : UpperTriangleIndex g := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem sym_apply (v : SymmetricCoordinateSpace g) (i j : Fin g) : sym v i j = v (idx i j) := by
  unfold sym idx
  rw [of_apply]
  split_ifs <;> rfl
theorem idx_comm (i j : Fin g) : idx i j = idx j i := by
  unfold idx
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem sym_transpose (v : SymmetricCoordinateSpace g) : (sym v)ᵀ = sym v := by
  ext i j
  rw [transpose_apply, sym_apply, sym_apply, idx_comm]
theorem crd_sym (v : SymmetricCoordinateSpace g) : upperTriangleCoords (sym v) = v := by
  funext p
  unfold upperTriangleCoords
  rw [sym_apply, idx, dif_pos p.2]
theorem sym_crd {A : Pt g} (h : Aᵀ = A) : sym (upperTriangleCoords A) = A := by
  ext i j
  unfold sym upperTriangleCoords
  rw [of_apply]
  split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem sym_inj {v w : SymmetricCoordinateSpace g} (h : sym v = sym w) : v = w := by rw [← crd_sym v, h, crd_sym]
def symL : SymmetricCoordinateSpace g →ₗ[ℂ] Pt g where
  toFun := sym
  map_add' := fun v w => by ext i j; simp only [sym_apply, Pi.add_apply, Matrix.add_apply]
  map_smul' := fun c v => by ext i j; simp only [sym_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
def symmetricCoordsLinearMap : Pt g →ₗ[ℂ] SymmetricCoordinateSpace g where
  toFun := upperTriangleCoords
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
theorem sym_single_diag (a : Fin g) : sym (Pi.single (⟨(a, a), le_rfl⟩ : UpperTriangleIndex g) (1 : ℂ)) = single a a 1 := by
  rw [← sym_crd (A := single a a 1) (transpose_single a a 1)]
  congr 1
  funext p
  simp only [upperTriangleCoords, single, of_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]

theorem symplectic_transpose_mul_J_mul (R : Type) [CommRing R] (γ : Sp g) : (spR R γ)ᵀ * Matrix.J (Fin g) R * spR R γ = Matrix.J (Fin g) R := by
  have hJ : (Matrix.J (Fin g) ℤ).map (Int.castRingHom R) = Matrix.J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply]
  have := congrArg (fun A => A.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map, hJ] at this
  exact this

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem analyticAt_sym_entry {φ : E → SymmetricCoordinateSpace g} {x : E} (h : AnalyticAt ℂ φ x) (i j : Fin g) :
    AnalyticAt ℂ (fun y => sym (φ y) i j) x := by
  simp only [sym_apply]
  exact analyticAt_pi_iff.1 h _
theorem matrixDeriv_sym_comp {φ : E → SymmetricCoordinateSpace g} {x : E} (h : DifferentiableAt ℂ φ x) (z : E) :
    entrywiseDirectionalDeriv ℂ (fun y => sym (φ y)) x z = sym (fderiv ℂ φ x z) := by
  ext i j
  simp only [entrywiseDirectionalDeriv, of_apply, sym_apply]
  rw [(hasFDerivAt_pi'.1 h.hasFDerivAt (idx i j)).fderiv]
  rfl
theorem matrixDeriv_const {m n : Type} (A : Matrix m n ℂ) (x z : E) : entrywiseDirectionalDeriv ℂ (fun _ => A) x z = 0 := by
  ext i j
  simp [entrywiseDirectionalDeriv]
theorem matrixDeriv_fromRows {m m' n : Type} (f : E → Matrix m n ℂ) (f' : E → Matrix m' n ℂ) (x z : E) :
    entrywiseDirectionalDeriv ℂ (fun y => fromRows (f y) (f' y)) x z = fromRows (entrywiseDirectionalDeriv ℂ f x z) (entrywiseDirectionalDeriv ℂ f' x z) := by
  ext (i | i) j <;> rfl
theorem analyticAt_fromRows_entry {m m' n : Type} {f : E → Matrix m n ℂ} {f' : E → Matrix m' n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (h' : ∀ i j, AnalyticAt ℂ (fun y => f' y i j) x) :
    ∀ i j, AnalyticAt ℂ (fun y => fromRows (f y) (f' y) i j) x := by
  rintro (i | i) j
  exacts [h i j, h' i j]
theorem matrixDeriv_const_mul {l m n : Type} [Fintype m] (A : Matrix l m ℂ) {f : E → Matrix m n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (z : E) : entrywiseDirectionalDeriv ℂ (fun y => A * f y) x z = A * entrywiseDirectionalDeriv ℂ f x z := by
  rw [dM_mul₂ (f := fun _ => A) (fun _ _ => analyticAt_const) h, matrixDeriv_const, Matrix.zero_mul, zero_add]
theorem matrixDeriv_sum_smul {m n κ : Type} [Fintype κ] (f : E → Matrix m n ℂ) (x : E) (t : κ → ℂ) (z : κ → E) :
    entrywiseDirectionalDeriv ℂ f x (∑ p, t p • z p) = ∑ p, t p • entrywiseDirectionalDeriv ℂ f x (z p) := by
  ext i j
  simp only [entrywiseDirectionalDeriv, of_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
end

theorem matrixDeriv_sym (v z : SymmetricCoordinateSpace g) : entrywiseDirectionalDeriv ℂ (fun y => sym y) v z = sym z := by
  have h1 := matrixDeriv_sym_comp (g := g) (differentiableAt_id (x := v)) z
  rw [fderiv_id] at h1
  exact h1

theorem analyticAt_automorphy_factor_entry (γ : Sp g) (v : SymmetricCoordinateSpace g) (i j : Fin g) : AnalyticAt ℂ (fun y => den γ.1 (sym y) i j) v :=
  (U1_mulAt (f := fun _ => (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) (fun _ _ => analyticAt_const)
    (analyticAt_sym_entry analyticAt_id) i j).add analyticAt_const

theorem fromRows_one_transpose_mul_J_mul_fromRows (τ a b : Pt g) : (fromRows τ (1 : Pt g))ᵀ * Matrix.J (Fin g) ℂ * fromRows a b = a - τᵀ * b := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]

theorem M6a_of_holds : M6a_of := by
  intro _ j2g g γ v z hd
  have hev : ∀ᶠ y in 𝓝 v, (den γ.1 (sym y)).det ≠ 0 := (U1_detAt (analyticAt_automorphy_factor_entry γ v)).continuousAt.eventually_ne hd
  obtain ⟨han, -, hP, -⟩ := (j2g g v).2 γ hd
  have h1 := matrixDeriv_congr (𝕜 := ℂ) (hev.mono fun y hy => ((j2g g y).2 γ hy).2.2.1) z
  rw [matrixDeriv_const_mul (f := fun y => fromRows (sym y) (1 : Pt g)) _
      (analyticAt_fromRows_entry (f' := fun _ => 1) (analyticAt_sym_entry analyticAt_id) fun _ _ => analyticAt_const),
    dM_mul₂ (f := fun y => fromRows (sym (actV γ y)) (1 : Pt g))
      (analyticAt_fromRows_entry (f' := fun _ => 1) (analyticAt_sym_entry han) fun _ _ => analyticAt_const) (analyticAt_automorphy_factor_entry γ v),
    matrixDeriv_fromRows, matrixDeriv_fromRows, matrixDeriv_const, matrixDeriv_sym_comp han.differentiableAt, matrixDeriv_sym] at h1
  have h2 := congrArg (fun A => (spR ℂ γ * fromRows (sym v) (1 : Pt g))ᵀ * Matrix.J (Fin g) ℂ * A) h1
  conv_rhs at h2 => rw [hP]
  have h3 : ∀ A : Matrix (NN g) (Fin g) ℂ, (spR ℂ γ * fromRows (sym v) (1 : Pt g))ᵀ * Matrix.J (Fin g) ℂ *
      (spR ℂ γ * A) = (fromRows (sym v) (1 : Pt g))ᵀ * Matrix.J (Fin g) ℂ * A := fun A => by
    conv_rhs => rw [← symplectic_transpose_mul_J_mul ℂ γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  have h4 : ∀ (P A : Matrix (NN g) (Fin g) ℂ) (j k : Pt g), (P * j)ᵀ * Matrix.J (Fin g) ℂ * (A * k) =
      jᵀ * (Pᵀ * Matrix.J (Fin g) ℂ * A) * k := fun P A j k => by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [h3, Matrix.mul_add, h4, h4, fromRows_one_transpose_mul_J_mul_fromRows, fromRows_one_transpose_mul_J_mul_fromRows, fromRows_one_transpose_mul_J_mul_fromRows, sym_transpose, sym_transpose] at h2
  simpa using h2.symm

section
variable {X : Type} (𝓜 : Subalgebra ℂ (X → ℂ))
def HasEntryFunctionsIn {m n : Type} (f : X → Matrix m n ℂ) : Prop := ∀ i j, (fun v => f v i j) ∈ 𝓜
variable {𝓜}
theorem fun_finsetSum_mem {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∑ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.sum_mem (t := s) fun k _ => h k
  rwa [Finset.sum_fn] at this
theorem mem_fprod {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∏ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.prod_mem (t := s) fun k _ => h k
  rwa [Finset.prod_fn] at this
theorem fun_const_mem (c : ℂ) : (fun _ => c) ∈ 𝓜 := 𝓜.algebraMap_mem c
theorem HasEntryFunctionsIn.const {m n : Type} (A : Matrix m n ℂ) : HasEntryFunctionsIn 𝓜 fun _ => A := fun _ _ => fun_const_mem _
theorem HasEntryFunctionsIn.mul {l m n : Type} [Fintype m] {f : X → Matrix l m ℂ} {f' : X → Matrix m n ℂ} (h : HasEntryFunctionsIn 𝓜 f)
    (h' : HasEntryFunctionsIn 𝓜 f') : HasEntryFunctionsIn 𝓜 fun v => f v * f' v := fun i j =>
  fun_finsetSum_mem Finset.univ fun k => 𝓜.mul_mem (h i k) (h' k j)
theorem HasEntryFunctionsIn.tr {m n : Type} {f : X → Matrix m n ℂ} (h : HasEntryFunctionsIn 𝓜 f) : HasEntryFunctionsIn 𝓜 fun v => (f v)ᵀ := fun i j => h j i
theorem HasEntryFunctionsIn.smul {m n : Type} {f : X → Matrix m n ℂ} {c : X → ℂ} (hc : c ∈ 𝓜) (h : HasEntryFunctionsIn 𝓜 f) :
    HasEntryFunctionsIn 𝓜 fun v => c v • f v := fun i j => 𝓜.mul_mem hc (h i j)
theorem HasEntryFunctionsIn.det {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : HasEntryFunctionsIn 𝓜 f) :
    (fun v => (f v).det) ∈ 𝓜 := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact fun_finsetSum_mem _ fun σ => 𝓜.mul_mem (fun_const_mem _) (mem_fprod _ fun i => h (σ i) i)
theorem HasEntryFunctionsIn.adj {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : HasEntryFunctionsIn 𝓜 f) :
    HasEntryFunctionsIn 𝓜 fun v => (f v).adjugate := fun i j => by
  simp only [Matrix.adjugate_apply]
  refine HasEntryFunctionsIn.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_
  by_cases hh : a = j
  · subst hh
    simp only [Matrix.updateRow_self]
    exact fun_const_mem _
  · simp only [Matrix.updateRow_ne hh]
    exact h a b
theorem HasEntryFunctionsIn.inv {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : HasEntryFunctionsIn 𝓜 f)
    (hd : (fun v => (f v).det⁻¹) ∈ 𝓜) : HasEntryFunctionsIn 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.adj.smul hd
end

end SiegelZilberPink.AxSchanuelOnArc
