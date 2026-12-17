/- Reading edition
Identifies lattice points with integral shifts, constructs the standard product basis, and
shows that bilinear forms are determined by their values on a nonzero multiple of that
basis.
-/

import P.AdditionalResults.R.RestrictionOfComplexAutomorphisms
import P.AdditionalResults.T.ThetaDataAndBihomogeneousAddition
import P.AdditionalResults.L.LevelTwoThetaNondegeneracy

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic Transcendence.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ Hypotheses.CoordinateFamily B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
namespace IntegralBilinearForms

open Transcendence.K.PiIExponential
variable {τ : RingAut ℂ} {a a' a'' b b' : V (Fin g)} {n : ℕ}

theorem mem_lattice_iff_exists_shift : a ∈ standardLattice2 g ↔ ∃ l, localShiftPoint l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' localShiftPoint fun _ _ => latticePoint_add _ _).range.closure_eq a :)

noncomputable def standardProductBasis (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem standard_product_basis_mem_lattice (i) : standardProductBasis g i ∈ standardLattice2 g := by
  rcases i with i | i
  · exact mem_lattice_iff_exists_shift.2 ⟨(Pi.single i 1, 0), by rw [latticePoint_single_fst]; ext j <;> simp [standardProductBasis]⟩
  · exact mem_lattice_iff_exists_shift.2 ⟨(0, Pi.single i 1), by rw [latticePoint_single_snd]; ext j <;> simp [standardProductBasis]⟩

theorem lattice_le_of_basis_mem2 {G : AddSubgroup (V (Fin g))} (h : ∀ i, standardProductBasis g i ∈ G) : standardLattice2 g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := mem_lattice_iff_exists_shift.1 ha
  rw [← (standardProductBasis g).sum_repr (localShiftPoint l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [standardProductBasis, localShiftPoint, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [standardProductBasis, localShiftPoint, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem conjugate_iff_map_point_eq (hσ : ∀ z ∈ M, σ (e z) = e z) :
    GaloisMapsTo j σ a a' ↔ Hypotheses.CoordinateFamily.map B _ (comp_embedding_eq_of_fixes hσ) (j a) = j a' :=
  ⟨fun k => Hypotheses.CoordinateFamily.ext k, fun k => congrArg Hypotheses.CoordinateFamily.schemeHom k⟩

variable (j) in
def Int (A : LinearMap.BilinForm ℝ (V (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n

noncomputable def hbStep (g : ℕ) : LinearMap.BilinForm ℝ (V (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * sym a b) (fun _ _ _ => by rw [sym_add_left, mul_add])
    (fun _ _ _ => by rw [sym_smul_left, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [sym_add_right, mul_add])
    fun _ _ _ => by rw [sym_smul_right, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (V (Fin g))}

theorem bilin_eq_of_nsmul_basis_eq {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • standardProductBasis g i) (m • standardProductBasis g i') = A' (m • standardProductBasis g i) (m • standardProductBasis g i')) : A = A' :=
  LinearMap.ext_basis (standardProductBasis g) (standardProductBasis g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end IntegralBilinearForms

end ThetaArithmetic.T
