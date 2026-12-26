/- Reading edition
Identifies the action of an integral matrix on torsion coordinates with its reduction
modulo n and detects matrix equality through all modular vector actions.
-/

import P.AdditionalResults.A.AnalyticFrameRealizationStatements

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.TorsionMatrixCompatibility
open NumberFieldHeights4 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open PeriodLatticeRealization (UniformizationData symplecticIndex IsGeometricHom)

section
variable {α β κ : Type}

theorem reduceMod_mul5 [Fintype β] (n : ℕ+) (x : Matrix α β ProfiniteIntegers) (y : Matrix β κ ProfiniteIntegers) : reduceMod4 n (x * y) = reduceMod4 n x * reduceMod4 n y :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp ProfiniteIntegers.subtype)

theorem reduceMod_intCast (n : ℕ+) (a : Matrix α β ℤ) : reduceMod4 n (intMatrixCast4 ProfiniteIntegers a) = intMatrixCast4 (ZMod n) a := by
  ext i j
  exact map_intCast ((Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp ProfiniteIntegers.subtype) _

theorem matrix_ext_of_reduced_mul_vec [Fintype β] [DecidableEq β] {x y : Matrix α β ProfiniteIntegers} (h : ∀ n p, reduceMod4 n x *ᵥ p = reduceMod4 n y *ᵥ p) : x = y := by
  ext i j n
  exact congrFun (congrFun (Matrix.ext_iff_mulVec.2 (h n)) i) j

theorem int_cast_matrix_mul_vec (R : Type) [Ring R] [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) :
    (intMatrixCast4 R a *ᵥ fun i => (m i : R)) = fun i => ((a *ᵥ m) i : R) := by
  funext i
  simp [mulVec, dotProduct]

theorem complex_cast_mul_vec_div [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((intMatrixCast4 ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : Ground2} {A B : AbelianVariety2 K} {g g' : ℕ} {e : Algebraic2 →+* ℂ}

def ad (P : GeometricPoint2 A) : AbelianVarietyGalois.GeometricPoint2 (mollify A) := Additive.ofMul P

theorem inj : Function.Injective (AbelianVarietyGalois.CoordinateFamily.map (mollify A) e rfl : AbelianVarietyGalois.GeometricPoint2 (mollify A) →+ _) :=
  Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 (mollify A)) e rfl

variable {Φ : LevelStructure3 A g} {Φ' : LevelStructure3 B g'} {F : UniformizationData (mollify A) e g} {F' : UniformizationData (mollify B) e g'}
  {φ : AbelianVarietyGalois.GeometricPoint2 (mollify A) →+ AbelianVarietyGalois.GeometricPoint2 (mollify B)} {a : Matrix (symplecticIndex g') (symplecticIndex g) ℤ}

theorem map_torsion_eq_reduced_mul_vec (h : IsUniformizedHom F F' φ a)
    (t : ∀ (n : ℕ+) (m : symplecticIndex g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : symplecticIndex g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom)
    (n : ℕ+) (p : symplecticIndex g → ZMod n) :
    φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (intMatrixCast4 (ZMod n) a *ᵥ p))) := by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, complex_cast_mul_vec_div])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (int_cast_matrix_mul_vec (ZMod n) a m)).trans (t' n _))).symm)

theorem extendedGroupLaw (Φ : LevelStructure3 A g) (s : absoluteGaloisGroup K) (n : ℕ+) (p) :
    toAbelianVarietyGaloisGroup s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (reduceMod4 n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

end TorsionPoints2.P.TorsionMatrixCompatibility

open TorsionPoints2.P.TorsionMatrixCompatibility Matrix Multiplicative in
theorem TorsionPoints2.P.left_combined_of_linear_input (_ : TorsionPoints2.ProfiniteIntegerLaws) (lin : TorsionPoints2.UniformizedHomMatrixCorrespondence) : TorsionPoints2.TorsionCompatibilityOfRealizations := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩ s a ha
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
  obtain ⟨a', c, r'⟩ := l₂ _ (Hypotheses.GaloisDescent2.isAlgebraic_galois_conjugate p (toAbelianVarietyGaloisGroup s))
  refine ⟨a', ⟨by rw [j, j']; exact c, fun x hx => ?_⟩, matrix_ext_of_reduced_mul_vec fun n q => ?_⟩
  · obtain rfl := Subgroup.mem_bot.1 hx
    simp
  · have h1 := map_torsion_eq_reduced_mul_vec r' t t' n (reduceMod4 n (Φ.L.ρ s) *ᵥ q)
    rw [← extendedGroupLaw Φ s n q] at h1
    change toAbelianVarietyGaloisGroup s • φ ((toAbelianVarietyGaloisGroup s)⁻¹ • toAbelianVarietyGaloisGroup s • ad (Φ.t n (ofAdd q))) = _ at h1
    rw [inv_smul_smul, map_torsion_eq_reduced_mul_vec r t t', extendedGroupLaw] at h1
    have k := (Φ'.tEmbedding n).1 h1
    rw [reduceMod_mul5, reduceMod_mul5, reduceMod_intCast, reduceMod_intCast, ← mulVec_mulVec, ← mulVec_mulVec]
    exact k
