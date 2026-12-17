/- Reading edition
Relates upper-triangular coordinates to symmetric matrices, proves symmetry, injectivity
and linearity of the symmetrization, gives entrywise derivative rules for matrix-valued
maps, and shows entrywise membership in a subalgebra survives products, transposes,
determinants and inverses.
-/

import Mathlib
import P.Siegel.T.ThetaUniformizationAssembly
import P.Siegel.M.MatrixDerivativeFunctionals
import P.Siegel.A.AnalyticMatrixCalculus
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

def stepIndex (i j : Fin g) : archimedeanSum g := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem sym_apply_eq_coord (v : Point3 g) (i j : Fin g) : sym v i j = v (stepIndex i j) := by
  unfold sym stepIndex
  rw [of_apply]
  split_ifs <;> rfl
theorem stepIndex_comm (i j : Fin g) : stepIndex i j = stepIndex j i := by
  unfold stepIndex
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem sym_transpose2 (v : Point3 g) : (sym v)ᵀ = sym v := by
  ext i j
  rw [transpose_apply, sym_apply_eq_coord, sym_apply_eq_coord, stepIndex_comm]
theorem unsym_sym (v : Point3 g) : upperTriangularCoords (sym v) = v := by
  funext p
  unfold upperTriangularCoords
  rw [sym_apply_eq_coord, stepIndex, dif_pos p.2]
theorem sym_unsym_of_transpose_eq {A : CoordinateFamily g} (h : Aᵀ = A) : sym (upperTriangularCoords A) = A := by
  ext i j
  unfold sym upperTriangularCoords
  rw [of_apply]
  split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem sym_injective {v w : Point3 g} (h : sym v = sym w) : v = w := by rw [← unsym_sym v, h, unsym_sym]
def symLinear : Point3 g →ₗ[ℂ] CoordinateFamily g where
  toFun := sym
  map_add' := fun v w => by ext i j; simp only [sym_apply_eq_coord, Pi.add_apply, Matrix.add_apply]
  map_smul' := fun c v => by ext i j; simp only [sym_apply_eq_coord, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
def unsymLinear : CoordinateFamily g →ₗ[ℂ] Point3 g where
  toFun := upperTriangularCoords
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
theorem sym_single_diag (a : Fin g) : sym (Pi.single (⟨(a, a), le_rfl⟩ : archimedeanSum g) (1 : ℂ)) = single a a 1 := by
  rw [← sym_unsym_of_transpose_eq (A := single a a 1) (transpose_single a a 1)]
  congr 1
  funext p
  simp only [upperTriangularCoords, single, of_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]

theorem symplectic_transpose_mul_J_mul (R : Type) [CommRing R] (γ : SubFamily g) : (repMatrix R γ)ᵀ * Matrix.J (Fin g) R * repMatrix R γ = Matrix.J (Fin g) R := by
  have hJMap : (Matrix.J (Fin g) ℤ).map (Int.castRingHom R) = Matrix.J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply]
  have := congrArg (fun A => A.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map, hJMap] at this
  exact this

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem analyticAt_sym_apply {φ : E → Point3 g} {x : E} (h : AnalyticAt ℂ φ x) (i j : Fin g) :
    AnalyticAt ℂ (fun y => sym (φ y) i j) x := by
  simp only [sym_apply_eq_coord]
  exact analyticAt_pi_iff.1 h _
theorem matrixDeriv_sym {φ : E → Point3 g} {x : E} (h : DifferentiableAt ℂ φ x) (z : E) :
    hNoPrimeFactor ℂ (fun y => sym (φ y)) x z = sym (fderiv ℂ φ x z) := by
  ext i j
  simp only [hNoPrimeFactor, of_apply, sym_apply_eq_coord]
  rw [(hasFDerivAt_pi'.1 h.hasFDerivAt (stepIndex i j)).fderiv]
  rfl
theorem matrixDeriv_const {m n : Type} (A : Matrix m n ℂ) (x z : E) : hNoPrimeFactor ℂ (fun _ => A) x z = 0 := by
  ext i j
  simp [hNoPrimeFactor]
theorem matrixDeriv_fromRows {m m' n : Type} (f : E → Matrix m n ℂ) (f' : E → Matrix m' n ℂ) (x z : E) :
    hNoPrimeFactor ℂ (fun y => fromRows (f y) (f' y)) x z = fromRows (hNoPrimeFactor ℂ f x z) (hNoPrimeFactor ℂ f' x z) := by
  ext (i | i) j <;> rfl
theorem analyticAt_fromRows_apply {m m' n : Type} {f : E → Matrix m n ℂ} {f' : E → Matrix m' n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (h' : ∀ i j, AnalyticAt ℂ (fun y => f' y i j) x) :
    ∀ i j, AnalyticAt ℂ (fun y => fromRows (f y) (f' y) i j) x := by
  rintro (i | i) j
  exacts [h i j, h' i j]
theorem matrixDeriv_const_mul {l m n : Type} [Fintype m] (A : Matrix l m ℂ) {f : E → Matrix m n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (z : E) : hNoPrimeFactor ℂ (fun y => A * f y) x z = A * hNoPrimeFactor ℂ f x z := by
  rw [matrixDeriv_mul (f := fun _ => A) (fun _ _ => analyticAt_const) h, matrixDeriv_const, Matrix.zero_mul, zero_add]
theorem matrixDeriv_sum_smul {m n κ : Type} [Fintype κ] (f : E → Matrix m n ℂ) (x : E) (t : κ → ℂ) (z : κ → E) :
    hNoPrimeFactor ℂ f x (∑ p, t p • z p) = ∑ p, t p • hNoPrimeFactor ℂ f x (z p) := by
  ext i j
  simp only [hNoPrimeFactor, of_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
end

theorem matrixDeriv_sym_id (v z : Point3 g) : hNoPrimeFactor ℂ (fun y => sym y) v z = sym z := by
  have h1 := matrixDeriv_sym (g := g) (differentiableAt_id (x := v)) z
  rw [fderiv_id] at h1
  exact h1

theorem analyticAt_den_apply (γ : SubFamily g) (v : Point3 g) (i j : Fin g) : AnalyticAt ℂ (fun y => den γ.1 (sym y) i j) v :=
  (analyticAt_matrix_mul_entry (f := fun _ => (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) (fun _ _ => analyticAt_const)
    (analyticAt_sym_apply analyticAt_id) i j).add analyticAt_const

theorem fromRows_transpose_J_fromRows (τ a b : CoordinateFamily g) : (fromRows τ (1 : CoordinateFamily g))ᵀ * Matrix.J (Fin g) ℂ * fromRows a b = a - τᵀ * b := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]

theorem action_derivative_from_inputs : ActionDerivativeFromInputs := by
  intro _ hInput g γ v z hd
  have hDetEventually : ∀ᶠ y in 𝓝 v, (den γ.1 (sym y)).det ≠ 0 := (analyticAt_det4 (analyticAt_den_apply γ v)).continuousAt.eventually_ne hd
  obtain ⟨han, -, hP, -⟩ := (hInput g v).2 γ hd
  have h1 := matrixDeriv_congr_eventually (𝕜 := ℂ) (hDetEventually.mono fun y hy => ((hInput g y).2 γ hy).2.2.1) z
  rw [matrixDeriv_const_mul (f := fun y => fromRows (sym y) (1 : CoordinateFamily g)) _
      (analyticAt_fromRows_apply (f' := fun _ => 1) (analyticAt_sym_apply analyticAt_id) fun _ _ => analyticAt_const),
    matrixDeriv_mul (f := fun y => fromRows (sym (act5 γ y)) (1 : CoordinateFamily g))
      (analyticAt_fromRows_apply (f' := fun _ => 1) (analyticAt_sym_apply han) fun _ _ => analyticAt_const) (analyticAt_den_apply γ v),
    matrixDeriv_fromRows, matrixDeriv_fromRows, matrixDeriv_const, matrixDeriv_sym han.differentiableAt, matrixDeriv_sym_id] at h1
  have h2 := congrArg (fun A => (repMatrix ℂ γ * fromRows (sym v) (1 : CoordinateFamily g))ᵀ * Matrix.J (Fin g) ℂ * A) h1
  conv_rhs at h2 => rw [hP]
  have h3 : ∀ A : Matrix (hNLeMul3 g) (Fin g) ℂ, (repMatrix ℂ γ * fromRows (sym v) (1 : CoordinateFamily g))ᵀ * Matrix.J (Fin g) ℂ *
      (repMatrix ℂ γ * A) = (fromRows (sym v) (1 : CoordinateFamily g))ᵀ * Matrix.J (Fin g) ℂ * A := fun A => by
    conv_rhs => rw [← symplectic_transpose_mul_J_mul ℂ γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  have h4 : ∀ (P A : Matrix (hNLeMul3 g) (Fin g) ℂ) (j k : CoordinateFamily g), (P * j)ᵀ * Matrix.J (Fin g) ℂ * (A * k) =
      jᵀ * (Pᵀ * Matrix.J (Fin g) ℂ * A) * k := fun P A j k => by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [h3, Matrix.mul_add, h4, h4, fromRows_transpose_J_fromRows, fromRows_transpose_J_fromRows, fromRows_transpose_J_fromRows, sym_transpose2, sym_transpose2] at h2
  simpa using h2.symm

section
variable {X : Type} (𝓜 : Subalgebra ℂ (X → ℂ))
def EntrywiseMem {m n : Type} (f : X → Matrix m n ℂ) : Prop := ∀ i j, (fun v => f v i j) ∈ 𝓜
variable {𝓜}
theorem finset_sum_mem {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∑ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.sum_mem (t := s) fun k _ => h k
  rwa [Finset.sum_fn] at this
theorem finset_prod_mem {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∏ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.prod_mem (t := s) fun k _ => h k
  rwa [Finset.prod_fn] at this
theorem const_mem4 (c : ℂ) : (fun _ => c) ∈ 𝓜 := 𝓜.algebraMap_mem c
theorem EntrywiseMem.const {m n : Type} (A : Matrix m n ℂ) : EntrywiseMem 𝓜 fun _ => A := fun _ _ => const_mem4 _
theorem EntrywiseMem.mul {l m n : Type} [Fintype m] {f : X → Matrix l m ℂ} {f' : X → Matrix m n ℂ} (h : EntrywiseMem 𝓜 f)
    (h' : EntrywiseMem 𝓜 f') : EntrywiseMem 𝓜 fun v => f v * f' v := fun i j =>
  finset_sum_mem Finset.univ fun k => 𝓜.mul_mem (h i k) (h' k j)
theorem EntrywiseMem.translateWitt {m n : Type} {f : X → Matrix m n ℂ} (h : EntrywiseMem 𝓜 f) : EntrywiseMem 𝓜 fun v => (f v)ᵀ := fun i j => h j i
theorem EntrywiseMem.smul {m n : Type} {f : X → Matrix m n ℂ} {c : X → ℂ} (hc : c ∈ 𝓜) (h : EntrywiseMem 𝓜 f) :
    EntrywiseMem 𝓜 fun v => c v • f v := fun i j => 𝓜.mul_mem hc (h i j)
theorem EntrywiseMem.det {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : EntrywiseMem 𝓜 f) :
    (fun v => (f v).det) ∈ 𝓜 := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact finset_sum_mem _ fun σ => 𝓜.mul_mem (const_mem4 _) (finset_prod_mem _ fun i => h (σ i) i)
theorem EntrywiseMem.adjoin_eq_ev {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : EntrywiseMem 𝓜 f) :
    EntrywiseMem 𝓜 fun v => (f v).adjugate := fun i j => by
  simp only [Matrix.adjugate_apply]
  refine EntrywiseMem.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_
  by_cases hh : a = j
  · subst hh
    simp only [Matrix.updateRow_self]
    exact const_mem4 _
  · simp only [Matrix.updateRow_ne hh]
    exact h a b
theorem EntrywiseMem.inv2 {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : EntrywiseMem 𝓜 f)
    (hd : (fun v => (f v).det⁻¹) ∈ 𝓜) : EntrywiseMem 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.adjoin_eq_ev.smul hd
end

end Siegel2.AnalyticUniformization
