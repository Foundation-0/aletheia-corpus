/- Reading edition
Relates homomorphisms between uniformized group varieties to complex linear maps on
tangent spaces and integer matrices commuting with the complex structures, in both
directions.
-/

import P.AdditionalResults.A.AnalyticFrameRealizationStatements

set_option autoImplicit false
noncomputable section

namespace TorsionPoints2.P.UniformizationHoms
open Matrix AbelianVarietyGalois diagonalEqualizer.stepFiber CategoryTheory PeriodLatticeRealization

theorem ofReal_mulVec {κ ι : Type} [Fintype κ] (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (M.map Complex.ofReal *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem map_ofReal_mul {α β γ : Type} [Fintype β] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i k
  simp [Matrix.mul_apply, Complex.ofReal_sum]

theorem commutes_iff_exists_period_lift {κ ι : Type} [Fintype κ] [Fintype ι] {n n' : ℕ} {P : Matrix (Fin n) κ ℂ}
    {P' : Matrix (Fin n') ι ℂ} {j : Matrix κ κ ℝ} {j' : Matrix ι ι ℝ} (p : IsComplexStructure P j) (p' : IsComplexStructure P' j')
    {a : Matrix ι κ ℤ} :
    a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) ↔
      ∃ T : Matrix (Fin n') (Fin n) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  rw [cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have split : ∀ {m : ℕ} (Q : Matrix (Fin m) κ ℂ), Q * j.map Complex.ofReal = Complex.I • Q → ∀ x : κ → ℂ,
        Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q x => by
      have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
          (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
        rw [ofReal_mulVec]
        funext i
        simp
      rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
      congr 1
      funext i
      simp [mul_comm Complex.I]
    have e1 : c.map Complex.ofReal * j.map Complex.ofReal = j'.map Complex.ofReal * c.map Complex.ofReal :=
      (map_ofReal_mul c j).symm.trans ((congrArg (Matrix.map · Complex.ofReal) h).trans (map_ofReal_mul j' c))
    have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      rw [split (P' * c.map Complex.ofReal)
          (by rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]) x,
        p.2.1 (a₂ := 0) (((split P p.1 x).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin n => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ),
      Matrix.ext_iff_mulVec.2 fun x => sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · have L2 : P' *ᵥ ((c * j).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [map_ofReal_mul, mulVec_mulVec, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul, smul_mulVec]
    have hMulVecEq : P' *ᵥ ((j' * c).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [map_ofReal_mul, mulVec_mulVec, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul, ← h, smul_mulVec]
    exact ((congrArg (P' *ᵥ ·) (ofReal_mulVec (c * j) x)).symm.trans L2).trans
      ((congrArg (P' *ᵥ ·) (ofReal_mulVec (j' * c) x)).symm.trans hMulVecEq).symm

variable {K : ComplexSubfield} {A B : AbelianVarietyGalois.AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g g' : ℕ}

theorem exists_linear_lift_of_hom (F : PeriodLatticeRealization.UniformizationData A e g) (F' : PeriodLatticeRealization.UniformizationData B e g') {φ : AbelianVarietyGalois.GeometricPoint2 A →+ AbelianVarietyGalois.GeometricPoint2 B}
    (h : PeriodLatticeRealization.IsGeometricHom φ) : ∃ T : Matrix (Fin g') (Fin g) ℂ, ∀ P z, AbelianVarietyGalois.CoordinateFamily.map A e rfl P = F.exp z →
      AbelianVarietyGalois.CoordinateFamily.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := PeriodLatticeRealization.exists_linear_lift_of_geometric_hom (A := model5 A) (B := model5 B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩
    ⟨F'.uniformization2.1, F'.uniformization2.2, F'.uniformization2.3, F'.uniformization2.4⟩
  exact ⟨T, fun P z p => (Hypotheses.GeometricBaseChange.ext_map_eq_map h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

theorem exists_hom_of_kernel_preserving [NumberField K] (F : PeriodLatticeRealization.UniformizationData A e g) (F' : PeriodLatticeRealization.UniformizationData B e g')
    {T : Matrix (Fin g') (Fin g) ℂ} (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ φ : AbelianVarietyGalois.GeometricPoint2 A →+ AbelianVarietyGalois.GeometricPoint2 B, PeriodLatticeRealization.IsGeometricHom φ ∧
      ∀ P z, AbelianVarietyGalois.CoordinateFamily.map A e rfl P = F.exp z → AbelianVarietyGalois.CoordinateFamily.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact PeriodLatticeRealization.exists_geometric_hom_of_kernel_map (A := model5 A) (B := model5 B) (u := F.exp) (u' := F'.exp)
    ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩ ⟨F'.uniformization2.1, F'.uniformization2.2, F'.uniformization2.3, F'.uniformization2.4⟩ k

theorem hom_on_period_coordinates {F : PeriodLatticeRealization.UniformizationData A e g} {F' : PeriodLatticeRealization.UniformizationData B e g'} {φ : AbelianVarietyGalois.GeometricPoint2 A →+ AbelianVarietyGalois.GeometricPoint2 B}
    {T : Matrix (Fin g') (Fin g) ℂ} {a : Matrix (PeriodLatticeRealization.symplecticIndex g') (PeriodLatticeRealization.symplecticIndex g) ℤ}
    (hT : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, AbelianVarietyGalois.CoordinateFamily.map A e rfl P = F.exp z → AbelianVarietyGalois.CoordinateFamily.map B e rfl (φ P) = F'.exp (T *ᵥ z)) (P : AbelianVarietyGalois.GeometricPoint2 A)
    (x : PeriodLatticeRealization.symplecticIndex g → ℝ) (hx : AbelianVarietyGalois.CoordinateFamily.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ))) :
    AbelianVarietyGalois.CoordinateFamily.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  rw [k P _ hx, mulVec_mulVec, hT, ← mulVec_mulVec]
  refine congrArg (fun v => F'.exp (F'.period *ᵥ v)) ?_
  funext i
  simp [mulVec, dotProduct, Complex.ofReal_sum]

theorem exists_hom_of_commuting_matrix [NumberField K] (F : PeriodLatticeRealization.UniformizationData A e g) (F' : PeriodLatticeRealization.UniformizationData B e g')
    {a : Matrix (PeriodLatticeRealization.symplecticIndex g') (PeriodLatticeRealization.symplecticIndex g) ℤ} (h : a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ)) :
    ∃ φ : AbelianVarietyGalois.GeometricPoint2 A →+ AbelianVarietyGalois.GeometricPoint2 B, PeriodLatticeRealization.IsGeometricHom φ ∧
      ∀ P (x : PeriodLatticeRealization.symplecticIndex g → ℝ), AbelianVarietyGalois.CoordinateFamily.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        AbelianVarietyGalois.CoordinateFamily.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, hT⟩ := (commutes_iff_exists_period_lift F.periodLattice4 F'.periodLattice4).1 h
  obtain ⟨φ, p, k⟩ := exists_hom_of_kernel_preserving F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, hom_on_period_coordinates hT k⟩

theorem exists_matrix_of_hom (F : PeriodLatticeRealization.UniformizationData A e g) (F' : PeriodLatticeRealization.UniformizationData B e g') {φ : AbelianVarietyGalois.GeometricPoint2 A →+ AbelianVarietyGalois.GeometricPoint2 B}
    (h : PeriodLatticeRealization.IsGeometricHom φ) :
    ∃ a : Matrix (PeriodLatticeRealization.symplecticIndex g') (PeriodLatticeRealization.symplecticIndex g) ℤ, a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ) ∧
      ∀ P (x : PeriodLatticeRealization.symplecticIndex g → ℝ), AbelianVarietyGalois.CoordinateFamily.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        AbelianVarietyGalois.CoordinateFamily.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, k⟩ := exists_linear_lift_of_hom F F' h
  choose c hc using fun l : PeriodLatticeRealization.symplecticIndex g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (commutes_iff_exists_period_lift F.periodLattice4 F'.periodLattice4).2 ⟨T, hT⟩, hom_on_period_coordinates hT k⟩

end TorsionPoints2.P.UniformizationHoms

theorem TorsionPoints2.P.uniformized_hom_matrix_correspondence : TorsionPoints2.UniformizedHomMatrixCorrespondence := by
  unfold TorsionPoints2.UniformizedHomMatrixCorrespondence TorsionPoints2.ForAllAbelianVarietyPairs
  intro K _ A B e g g' F F'
  exact ⟨fun a h => UniformizationHoms.exists_hom_of_commuting_matrix F F' h, fun φ h => UniformizationHoms.exists_matrix_of_hom F F' h⟩
