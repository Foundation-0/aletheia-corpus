/- Reading edition
Relates geometric homomorphisms to complex linear maps between normalized exponentials,
proves uniqueness from torsion values and characterizes integral intertwiners through
period matrices.
-/

import P.Periods.A.AdelicGaloisPolarizationStatements
import P.AdditionalResults.S.StandalonePairImportBundle

namespace PeriodLatticeRealization

open Matrix diagonalEqualizer.stepFiber CategoryTheory

section
open AbelianVarietyArithmetic Hypotheses Transcendence.K AlgebraicGeometry

variable {K : ComplexSubfield} {A B : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {U : A.X.left.Opens} {U' : B.X.left.Opens}
  {t : Fin (dim A) → Γ(A.X.left, U)} {t' : Fin (dim B) → Γ(B.X.left, U')}
  {u : (Fin (dim A) → ℂ) →+ KernelTestBounds A e} {u' : (Fin (dim B) → ℂ) →+ KernelTestBounds B e}

theorem exists_linear_lift_of_geometric_hom {φ : GeometricPoint2 A →+ GeometricPoint2 B} (h : IsAlgebraicPointMap φ) (x : IsNormalizedExponential (U := U) t u)
    (x' : IsNormalizedExponential (U := U') t' u') : ∃ T : Matrix _ _ ℂ, ∀ z, GeometricBaseChange.ext h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := diagonalEqualizer.FixingAutomorphisms.exists_algebraic_matrix_of_point_map h ⟨U, t, fun σ => exponential_transfer_across_embeddings _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => exponential_transfer_across_embeddings _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem exists_exponential_transition_matrix {V} {s : Fin (dim A) → _} {v : _ →+ KernelTestBounds A e} (x : IsNormalizedExponential (U := U) t u)
    (y : IsNormalizedExponential (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (exists_linear_lift_of_geometric_hom (isAlgebraicPointMap_id A) x y).imp fun T h z => Eq.trans (CoordinateFamily.ext ?_) (h z)
  have : GeometricBaseChange.pointMapMorphism (isAlgebraicPointMap_id A) = Limits.pullback.fst _ _ := GeometricBaseChange.ext_of_points
    ((GeometricBaseChange.morphism_comp_structure _).trans Limits.pullback.condition.symm) fun P => (GeometricBaseChange.basePoint_comp_morphism _ P).trans (GeometricBaseChange.point_lift_fst _ _ _).symm
  change _ = GeometricBaseChange.pointToPullback e rfl (u z) ≫ GeometricBaseChange.pointMapMorphism (isAlgebraicPointMap_id A)
  rw [this, GeometricBaseChange.point_lift_fst]

theorem exists_geometric_hom_of_kernel_map [NumberField K] (x : IsNormalizedExponential (U := U) t u) (x' : IsNormalizedExponential (U := U') t' u')
    {T : Matrix (Fin (dim B)) (Fin (dim A)) ℂ} (k : ∀ z, u z = 0 → u' (T *ᵥ z) = 0) : ∃ φ : GeometricPoint2 A →+ GeometricPoint2 B,
      IsAlgebraicPointMap φ ∧ ∀ P z, CoordinateFamily.map A e rfl P = u z → CoordinateFamily.map B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨_, _, X, _, b⟩ := exists_ab_presentation A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := exists_ab_presentation B hε rfl
  obtain ⟨j, r, -⟩ := b.hAnalytic2
  obtain ⟨j', r', -⟩ := b'.hAnalytic2
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, hJSpec⟩ := exists_exponential_transition_matrix y x
  obtain ⟨J', hJ'⟩ := exists_exponential_transition_matrix x' y'
  obtain ⟨f, hf⟩ : ∃ f : KernelTestBounds A e →+ KernelTestBounds B e, ∀ z, f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ := exists_hom_of_galois_equivariant f fun σ s => r.torsion_eq_iff_mod_eq r' Y.hFinMod (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, hJSpec, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem geometric_hom_ext_on_torsion {φ ψ : GeometricPoint2 A →+ GeometricPoint2 B} (h : IsAlgebraicPointMap φ) (k : IsAlgebraicPointMap ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (eq_zero_of_torsion_eq_zero (h.add k.neg2) fun P p => add_neg_eq_zero.2 (z P p))

end

open AbelianVarietyGalois

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem ofReal_matrix_mulVec (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem intertwiner_iff_period_matrix_map (p : IsComplexStructure P j) (p' : IsComplexStructure P' j') {a : Matrix κ κ ℤ} :
    IntertwinesComplex j j' a ↔ ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ → ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [IntertwinesComplex, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [ofReal_matrix_mulVec]
          funext i
          simp
        rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
        congr 1
        funext i
        simp [mul_comm Complex.I]
      rw [split _ (by rw [Matrix.mul_assoc, ← mul, h, mul, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]),
        p.2.1 (a₂ := 0) (((split P p.1).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin g => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ), Matrix.ext_iff_mulVec.2 fun x => sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · simp only [← ofReal_matrix_mulVec, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end PeriodLatticeRealization
