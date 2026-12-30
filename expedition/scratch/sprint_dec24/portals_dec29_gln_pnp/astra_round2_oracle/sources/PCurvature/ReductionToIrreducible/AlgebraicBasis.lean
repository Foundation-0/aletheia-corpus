import PCurvature.ReductionToIrreducible.Derivations
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section

namespace PCurvatureTheory
open Polynomial Matrix Reduce
open scoped PowerSeries

variable {K L ι : Type} [Field K] [Field L] [Fintype ι] [DecidableEq ι]

def AlgebraicBasis (q : K[X]) (A : Matrix ι ι K[X]) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Algebra (RatFunc K) F) (_ : FiniteDimensional (RatFunc K) F) (D : Derivation ℤ F F) (Y : Matrix ι ι F),
    let j : K[X] →+* F := (algebraMap (RatFunc K) F).comp (algebraMap K[X] (RatFunc K))
    (∀ f, D (j f) = j (derivative f)) ∧ Y.det ≠ 0 ∧ j q • Y.map D = A.map j * Y

def Reduce.expansion (φ : K →+* L) (a : L) : K[X] →+* L[X] := (taylorAlgHom a).toRingHom.comp (mapRingHom φ)

theorem Reduce.expansion_apply (φ : K →+* L) (a : L) (f : K[X]) : expansion φ a f = taylor a (f.map φ) := rfl

theorem Reduce.expansion_injective (φ : K →+* L) (a : L) : Function.Injective (expansion φ a) :=
  (taylor_injective a).comp (map_injective φ φ.injective)

theorem Reduce.exists_embedding (φ : K →+* L) (a : L) {Ω : Type} [Field Ω] [Algebra L⟦X⟧ Ω] [FaithfulSMul L⟦X⟧ Ω] {E : Ω →+ Ω}
    (hE : ∀ y, E (algebraMap L⟦X⟧ Ω y) = algebraMap L⟦X⟧ Ω (PowerSeries.derivative y)) : ∃ _ : Algebra (RatFunc K) Ω,
    (∀ f, algebraMap (RatFunc K) Ω (algebraMap K[X] _ f) = algebraMap L⟦X⟧ Ω (taylor a (f.map φ) : L[X])) ∧
    ∀ f, E (algebraMap (RatFunc K) Ω (algebraMap K[X] _ f)) = algebraMap (RatFunc K) Ω (algebraMap K[X] _ (derivative f)) := by
  have h : Function.Injective ((algebraMap L⟦X⟧ Ω).comp (coeToPowerSeries.ringHom.comp (expansion φ a))) :=
    (FaithfulSMul.algebraMap_injective L⟦X⟧ Ω).comp ((Polynomial.coe_injective L).comp (expansion_injective φ a))
  let i := (IsFractionRing.lift (K := RatFunc K) h).toAlgebra
  have (f : K[X]) : algebraMap (RatFunc K) Ω (algebraMap K[X] _ f) = algebraMap L⟦X⟧ Ω (taylor a (f.map φ) : L[X]) := IsFractionRing.lift_algebraMap h f
  refine ⟨i, this, fun f => ?_⟩
  rw [this, this, hE, PowerSeries.derivative_coe]
  simp [taylor_apply, derivative_comp]

variable [CharZero K] {q : K[X]} {A : Matrix ι ι K[X]}

theorem Reduce.exists_algebra (K F : Type) [Field K] [Field F] [Algebra (RatFunc K) F] [FiniteDimensional (RatFunc K) F] :
    ∃ (_ : Algebra K[X] F) (_ : FaithfulSMul K[X] F) (_ : Algebra.IsAlgebraic K[X] F),
      ∀ f, algebraMap K[X] F f = algebraMap (RatFunc K) F (algebraMap K[X] _ f) := by
  let i := ((algebraMap (RatFunc K) F).comp (algebraMap K[X] (RatFunc K))).toAlgebra
  have : IsScalarTower K[X] (RatFunc K) F := .of_algebraMap_eq' rfl
  have := IsLocalization.isAlgebraic (RatFunc K) (nonZeroDivisors K[X])
  exact ⟨i, .trans _ (RatFunc K) _, .trans _ (RatFunc K) _, fun _ => rfl⟩

theorem algebraicBasis_of_series (a : K) {Y : Matrix ι ι K⟦X⟧} (hd : Y.det ≠ 0) (ha : ∀ i j, IsAlgebraic K[X] (Y i j))
    (hY : ∀ i k, (taylor a q : K[X]) * PowerSeries.derivative (Y i k) = ∑ j, (taylor a (A i j) : K[X]) * Y j k) : AlgebraicBasis q A := by
  obtain ⟨Ω, _, _, _, _, _, E, lE, hE⟩ := exists_closure K
  obtain ⟨_, hj, dj⟩ := exists_embedding (.id K) a hE
  obtain ⟨F, _, _, _, ψ, Z, hZ⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra (RatFunc K) F) (_ : FiniteDimensional (RatFunc K) F)
      (ψ : F →ₐ[RatFunc K] Ω) (Z : Matrix ι ι F), ∀ i j, ψ (Z i j) = algebraMap _ Ω (Y i j) := by
    let F := IntermediateField.adjoin (RatFunc K) (Set.range fun ij : ι × ι => algebraMap _ Ω (Y ij.1 ij.2))
    refine ⟨F, inferInstance, inferInstance, IntermediateField.finiteDimensional_adjoin ?_, F.val,
      fun i j => ⟨_, IntermediateField.subset_adjoin _ _ ⟨(i, j), rfl⟩⟩, fun _ _ => rfl⟩
    rintro _ ⟨ij, rfl⟩
    refine ((ha ij.1 ij.2).ringHom_of_comp_eq ((algebraMap K[X] (RatFunc K)).comp (expansion (.id K) (-a))) (algebraMap K⟦X⟧ Ω)
      ((IsFractionRing.injective K[X] (RatFunc K)).comp (expansion_injective _ _)) (RingHom.ext fun f => ?_)).isIntegral
    simp [hj, expansion_apply, taylor_taylor, PowerSeries.algebraMap_apply']
  obtain ⟨_, _, _, hF⟩ := exists_algebra K F
  obtain ⟨D, lD, hD⟩ := Leibniz.extend F (d := (derivative (R := K)).toAddMonoidHom) (derivative' (R := K)).leibniz
  simp only [hF, LinearMap.toAddMonoidHom_coe] at hD
  have hψ : ∀ z, E (ψ z) = ψ (D z) := lD.unique (R := K[X]) lE ψ fun f => by simp only [hF, hD, RingHom.coe_coe, ψ.commutes, dj]
  refine ⟨F, _, _, ‹_›, .mk' D.toIntLinearMap lD, Z, hD, fun h => hd (FaithfulSMul.algebraMap_injective _ Ω ?_), Matrix.ext fun i k => ψ.injective ?_⟩
  · rw [map_zero, ← map_zero ψ, ← h, RingHom.map_det, AlgHom.map_det]
    exact congrArg det (Matrix.ext hZ).symm
  · change ψ (_ * D (Z i k)) = _
    simpa [mul_apply, ← hψ, hZ, hj, hE] using congrArg (algebraMap _ Ω) (hY i k)

theorem AlgebraicBasis.isAlgebraic (h : AlgebraicBasis q A) (φ : K →+* L) (a : L) {y : ι → L⟦X⟧}
    (hy : ∀ i, (taylor a (q.map φ) : L[X]) * PowerSeries.derivative (y i) = ∑ j, (taylor a ((A i j).map φ) : L[X]) * y j) (hq : q ≠ 0) (i : ι) :
    IsAlgebraic L[X] (y i) := by
  have : CharZero L := φ.charZero_iff φ.injective |>.1 ‹_›
  obtain ⟨Ω, _, _, _, _, _, E, lE, hE⟩ := exists_closure L
  obtain ⟨_, hj, dj⟩ := exists_embedding φ a hE
  obtain ⟨F, _, _, _, D, Y, hD, hd, hY⟩ := h
  obtain ⟨ψ⟩ : Nonempty (F →ₐ[RatFunc K] Ω) := ⟨IsAlgClosed.lift⟩
  obtain ⟨_, _, _, hF⟩ := exists_algebra K F
  simp only [RingHom.comp_apply] at hD
  have hψ : ∀ z, E (ψ z) = ψ (D z) := Leibniz.unique (R := K[X]) (D := D.toLinearMap.toAddMonoidHom) D.leibniz lE ψ fun f => by
    simp only [hF, LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe, hD, RingHom.coe_coe, ψ.commutes, dj]
  have hu : IsUnit (Y.map ψ) := ((isUnit_iff_isUnit_det Y).2 hd.isUnit).map ψ.mapMatrix
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.2 hu fun i => algebraMap _ Ω (y i)
  replace hc (i) : algebraMap _ Ω (y i) = ∑ k, ψ (Y i k) * c k := (congrFun hc i).symm
  have h0 : (fun k => algebraMap (RatFunc K) Ω (algebraMap K[X] _ q) * E (c k)) = 0 := by
    refine mulVec_injective_of_isUnit hu (funext fun i => ?_)
    have e (k) : algebraMap (RatFunc K) Ω (algebraMap K[X] _ q) * E (ψ (Y i k)) = ∑ j, algebraMap (RatFunc K) Ω (algebraMap K[X] _ (A i j)) * ψ (Y j k) := by
      simpa [mul_apply, hψ] using congrArg ψ (congrFun₂ hY i k)
    have := congrArg (algebraMap _ Ω) (hy i)
    simp only [map_mul, map_sum, ← hj, ← hE, hc, Finset.mul_sum, lE _ _] at this
    rw [Finset.sum_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    rw [mulVec_zero]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans this
    simp only [← mul_assoc, ← Finset.sum_mul, ← e, map_apply]
    ring
  let _ := ((algebraMap L⟦X⟧ Ω).comp (algebraMap L[X] L⟦X⟧)).toAlgebra
  have : IsScalarTower L[X] L⟦X⟧ Ω := .of_algebraMap_eq' rfl
  have hL (f : L[X]) : algebraMap L[X] Ω f = algebraMap L⟦X⟧ Ω f := by
    simp [IsScalarTower.algebraMap_apply L[X] L⟦X⟧ Ω, PowerSeries.algebraMap_apply']
  rw [← isAlgebraic_algebraMap_iff (FaithfulSMul.algebraMap_injective L⟦X⟧ Ω), hc]
  refine (Subalgebra.algebraicClosure L[X] Ω).sum_mem fun k _ => mul_mem ?_ ?_
  · exact (Algebra.IsAlgebraic.isAlgebraic (R := K[X]) (Y i k)).ringHom_of_comp_eq (expansion φ a) ψ.toRingHom (expansion_injective φ a)
      (RingHom.ext fun f => by simp [hL, hF, hj, expansion_apply])
  · obtain ⟨p, p0, hp⟩ := lE.constant hE (Algebra.IsAlgebraic.isAlgebraic (c k)) (by simpa [hq] using congrFun h0 k)
    refine ⟨p.map C, by simpa using p0, ?_⟩
    rw [← hp, aeval_def, aeval_def, eval₂_map, eval₂_map]
    congr 1
    exact RingHom.ext fun t => by simp only [RingHom.comp_apply, hL, coe_C]

end PCurvatureTheory
