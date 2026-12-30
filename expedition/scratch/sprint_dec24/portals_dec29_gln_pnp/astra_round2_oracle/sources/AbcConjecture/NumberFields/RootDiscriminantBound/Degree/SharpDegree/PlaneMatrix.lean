import AbcConjecture.NumberFields.RootDiscriminantBound.Degree
import AbcConjecture.NumberFields.AllDegrees.FieldExtension.Degree

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

namespace SharpDegreeProof

abbrev Plane (F : Type) [Field F] [NumberField F] : Type := Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)

variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (Plane F) ℤ (𝓞 F × 𝓞 F))

open Classical in
def planeChange (ι : Type) : Matrix (ι × Plane F) ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) ℤ :=
  Matrix.of fun k x =>
    Sum.elim (fun j => if k.1 = j.1 then e.repr (ω j.2, 0) k.2 else 0)
      (fun j => if k.1 = j.1 then e.repr (0, ω j.2) k.2 else 0) x

open Classical in
def planeChangeInv (ι : Type) : Matrix ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) (ι × Plane F) ℤ :=
  Matrix.of fun x k =>
    Sum.elim (fun j => if j.1 = k.1 then ω.repr (e k.2).1 j.2 else 0)
      (fun j => if j.1 = k.1 then ω.repr (e k.2).2 j.2 else 0) x

def planeMatrix {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix (κ × Plane F) (ι × Plane F) ℤ :=
  Matrix.of fun k i => e.repr (t k.1 i.1 • e i.2) k.2

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem sum_repr_fst (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).1 q * e.repr v p = ω.repr v.1 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.fst_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_fst, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_repr_snd (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).2 q * e.repr v p = ω.repr v.2 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.snd_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_snd, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_repr_inl (x : 𝓞 F) (p : Plane F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr x r = e.repr (x, 0) p := by
  have hx : ((x, 0) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((ω r, 0) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_repr_inr (x : 𝓞 F) (p : Plane F) :
    ∑ r, e.repr (0, ω r) p * ω.repr x r = e.repr (0, x) p := by
  have hx : ((0, x) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((0, ω r) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem sum_repr_plane (v : 𝓞 F × 𝓞 F) (p : Plane F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr v.1 r + ∑ r, e.repr (0, ω r) p * ω.repr v.2 r = e.repr v p := by
  rw [sum_repr_inl, sum_repr_inr, ← Finsupp.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem sum_repr_smul (c : 𝓞 F) (v : 𝓞 F × 𝓞 F) (p : Plane F) :
    ∑ p', e.repr (c • e p') p * e.repr v p' = e.repr (c • v) p := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [smul_comm c (e.repr v p') (e p'), map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem planeChangeInv_mul [DecidableEq ι] : planeChangeInv ω e ι * planeChange ω e ι = 1 := by
  ext (⟨i, q⟩ | ⟨i, q⟩) (⟨j, r⟩ | ⟨j, r⟩) <;>
    simp [Matrix.mul_apply, planeChange, planeChangeInv, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
      sum_repr_fst, sum_repr_snd, Finsupp.single_apply, ite_and, @eq_comm _ q r, -Fintype.sum_sum_type]

theorem planeChange_mul_planeChangeInv [DecidableEq ι] : planeChange ω e ι * planeChangeInv ω e ι = 1 := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [planeChange, planeChangeInv, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, ite_add_ite,
    sum_repr_plane, Finsupp.single_apply, ite_and, @eq_comm _ p' p, -Fintype.sum_sum_type]

theorem planeChange_mul_fromBlocks (t : Matrix κ ι (𝓞 F)) :
    planeChange ω e κ * Matrix.fromBlocks (regular ω t) 0 0 (regular ω t) = planeMatrix e t * planeChange ω e ι := by
  classical
  ext ⟨k, p⟩ (⟨i, q⟩ | ⟨i, q⟩) <;> rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simp [planeChange, planeMatrix, regular, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul,
      ite_mul, mul_ite, sum_repr_inl, sum_repr_inr, sum_repr_smul, -Fintype.sum_sum_type]

omit [Fintype ι] [Fintype κ] in
theorem regular_castMatrix_eq_amplify (t : Matrix κ ι ℤ) : regular ω (intCastMatrix₂ (𝓞 F) t) = amplify (Fin (finrank ℚ F)) t := by
  ext k i
  simp only [regular, intCastMatrix₂, amplify, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← zsmul_eq_mul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

omit [Fintype ι] [Fintype κ] in
theorem planeMatrix_castMatrix_eq_amplify (t : Matrix κ ι ℤ) : planeMatrix e (intCastMatrix₂ (𝓞 F) t) = amplify (Plane F) t := by
  ext k i
  simp only [planeMatrix, intCastMatrix₂, amplify, Matrix.of_apply, Matrix.map_apply]
  rw [Int.cast_smul_eq_zsmul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

theorem planeMatrix_injective {g : Matrix κ ι (𝓞 F)} (hg : Function.Injective g.mulVec) :
    Function.Injective (planeMatrix e g).mulVec := by
  classical
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have hfac : planeMatrix e g = planeChange ω e κ * Matrix.fromBlocks (regular ω g) 0 0 (regular ω g) *
      planeChangeInv ω e ι := by
    rw [planeChange_mul_fromBlocks, Matrix.mul_assoc, planeChange_mul_planeChangeInv, Matrix.mul_one]
  have hR : Function.Injective (regular ω g).mulVec := DegreeOverProof.regularInt_injective ω hg
  have hB : Function.Injective (Matrix.fromBlocks (regular ω g) 0 0 (regular ω g)).mulVec := by
    intro v w h
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
    have h₁ := hR (by simpa using congrArg (· ∘ Sum.inl) h)
    have h₂ := hR (by simpa using congrArg (· ∘ Sum.inr) h)
    funext x
    rcases x with x | x
    · exact congrFun h₁ x
    · exact congrFun h₂ x
  have hC : Function.Injective (planeChange ω e κ).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, planeChangeInv_mul] using congrArg (planeChangeInv ω e κ).mulVec h
  have hC' : Function.Injective (planeChangeInv ω e ι).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, planeChange_mul_planeChangeInv] using congrArg (planeChange ω e ι).mulVec h
  intro v w h
  rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hC' (hB (hC h))

omit [Fintype ι] [Fintype κ] in
theorem abs_planeMatrix_le (he : IsPlaneBasis e) (t : Matrix κ ι (𝓞 F)) (k : κ × Plane F) (i : ι × Plane F) :
    |(planeMatrix e t k i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (t k.1 i.1 : F) :=
  he _ _ _

end SharpDegreeProof

end AbcNumberFields.DegreeFree
