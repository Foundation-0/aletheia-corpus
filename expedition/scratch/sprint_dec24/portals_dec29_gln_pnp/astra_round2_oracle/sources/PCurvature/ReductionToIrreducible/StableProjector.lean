import PCurvature.ReductionToIrreducible.Burnside
import PCurvature.Basic.ZeroCurvature
import PCurvature.AbelianIntegrals.Main
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Algebraic.Integral

noncomputable section

namespace PCurvatureTheory.Reduce
open Polynomial Matrix
open scoped PowerSeries

variable {ι κ μ : Type*}

theorem leibniz {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] [Fintype κ] (D : Derivation R B B) (M : Matrix ι κ B)
    (N : Matrix κ μ B) : (M * N).map D = M.map D * N + M * N.map D := by
  ext i j
  simp [mul_apply, Finset.sum_add_distrib, add_comm, mul_comm]

theorem derivative_mul {R : Type*} [CommRing R] [Fintype κ] (M : Matrix ι κ R[X]) (N : Matrix κ μ R[X]) :
    (M * N).map derivative = M.map derivative * N + M * N.map derivative := leibniz derivative' M N

def Over {B : Type*} [Ring B] (R : Subring B) (M : Matrix ι κ B) : Prop := ∀ i j, M i j ∈ R

theorem Over.mul {B : Type*} [Ring B] {R : Subring B} [Fintype κ] {M : Matrix ι κ B} {N : Matrix κ μ B} (hM : Over R M) (hN : Over R N) :
    Over R (M * N) := fun i j => R.sum_mem fun k _ => mul_mem (hM i k) (hN k j)

theorem Over.add {B : Type*} [Ring B] {R : Subring B} {M N : Matrix ι κ B} (hM : Over R M) (hN : Over R N) : Over R (M + N) :=
  fun i j => R.add_mem (hM i j) (hN i j)

variable {K : Type} [Field K]

instance instFaithfulSMulPolynomialPowerSeries : FaithfulSMul K[X] K⟦X⟧ := (faithfulSMul_iff_algebraMap_injective _ _).2 fun f g => by simp [algebraMap_eq]

variable (K) in
def alg : Subring K⟦X⟧ := (Subalgebra.algebraicClosure K[X] K⟦X⟧).toSubring

theorem Over.of_smul {M : Matrix ι κ K⟦X⟧} {d : K⟦X⟧} (h : Over (alg K) (d • M)) (h0 : d ≠ 0) (hd : d ∈ alg K) : Over (alg K) M :=
  fun i j => IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero h0) hd (h i j)

theorem coe_mem_alg (f : K[X]) : (f : K⟦X⟧) ∈ alg K := algebraMap_eq f ▸ isAlgebraic_algebraMap f

def ser (M : Matrix ι κ K[X]) : Matrix ι κ K⟦X⟧ := M.map fun a : K[X] => (a : K⟦X⟧)

theorem ser_alg (M : Matrix ι κ K[X]) : Over (alg K) (ser M) := fun _ _ => coe_mem_alg _

theorem ser_mul [Fintype κ] (M : Matrix ι κ K[X]) (N : Matrix κ μ K[X]) : ser (M * N) = ser M * ser N :=
  Matrix.map_mul (f := coeToPowerSeries.ringHom)

theorem ser_sub (M N : Matrix ι κ K[X]) : ser (M - N) = ser M - ser N := Matrix.ext fun _ _ => coe_sub _ _

theorem ser_one [DecidableEq ι] : ser (1 : Matrix ι ι K[X]) = 1 := Matrix.map_one _ coe_zero Polynomial.coe_one

theorem constantCoeff_ser (M : Matrix ι κ K[X]) : (ser M).map PowerSeries.constantCoeff = M.map constantCoeff := by
  ext; simp [ser]

variable [Fintype ι] [DecidableEq ι]

theorem exists_factor {P : Matrix ι ι K[X]} (hP : P * P = P) (h1 : P ≠ 1) :
    ∃ m < Fintype.card ι, ∃ (G : Matrix ι (Fin m) K[X]) (H : Matrix (Fin m) ι K[X]), G * H = P ∧ H * G = 1 := by
  let e := Pi.basisFun K[X] ι
  let f := Matrix.toLin e e P
  obtain ⟨m, b⟩ := (LinearMap.range f).basisOfPid e
  let G := LinearMap.toMatrix b e (LinearMap.range f).subtype
  let H := LinearMap.toMatrix e b f.rangeRestrict
  have h : G * H = P := by rw [← LinearMap.toMatrix_comp]; exact LinearMap.toMatrix_toLin e e P
  have h' : H * G = 1 := by
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    refine congrArg _ (LinearMap.ext ?_)
    rintro ⟨_, v, rfl⟩
    exact Subtype.ext (show f (f v) = f v by rw [← Matrix.toLin_mul_apply, hP])
  refine ⟨m, lt_of_le_of_ne ?_ fun hm => h1 ?_, G, H, h, h'⟩
  · simpa using e.card_le_card_of_submodule _ b
  · rw [← h, ← mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simpa using hm)), h']

variable [NumberField K] (S : Sys K ι)

theorem derivative_ser_mul (H : Matrix κ ι K[X]) :
    (S.q : K⟦X⟧) • (ser H * S.fund).map (PowerSeries.derivative (R := K)) = ser (S.q • H.map derivative + H * S.A) * S.fund := by
  have : ser (S.q • H.map derivative + H * S.A) = (S.q : K⟦X⟧) • (ser H).map (PowerSeries.derivative (R := K)) + ser (H * S.A) :=
    Matrix.ext fun i j => by simp [ser, PowerSeries.derivative_coe]
  rw [this, leibniz, smul_add, ← Matrix.mul_smul (ser H), S.solves_fund, Matrix.add_mul, Matrix.smul_mul, ser_mul, Matrix.mul_assoc]
  rfl

def nabla (P : Matrix ι ι K[X]) : Matrix ι ι K[X] := S.q • P.map derivative + P * S.A - S.A * P

variable {S} (ih : ∀ m < Fintype.card ι, ∀ T : Sys K (Fin m), T.Flat → T.Algebraic) (hS : S.Flat) {P : Matrix ι ι K[X]}
include ih hS

theorem quotient_alg (hP : P * P = P) (h1 : P ≠ 1) (hE : nabla S P * P = nabla S P) : Over (alg K) (ser P * S.fund) := by
  obtain ⟨m, hm, G, H, h, h'⟩ := exists_factor hP h1
  have hH : H * P = H := by rw [← h, ← Matrix.mul_assoc, h', Matrix.one_mul]
  let T : Sys K (Fin m) := ⟨S.q, (S.q • H.map derivative + H * (nabla S P + S.A)) * G, S.unit⟩
  have hA : S.q • H.map derivative + H * S.A = T.A * H := by
    conv_lhs => rw [← hH, derivative_mul]
    simp only [T, Matrix.mul_assoc, h, Matrix.add_mul, hE]
    simp only [nabla, sub_add_cancel, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_add, add_assoc]
  have hT : T.Solves (ser H * S.fund) := (derivative_ser_mul S H).trans (by rw [hA, ser_mul, Matrix.mul_assoc]; rfl)
  have hf := (hT.mul_const (G.map constantCoeff)).eq_fund (by
    rw [Matrix.map_mul, Matrix.map_mul, S.constantCoeff_fund, Matrix.mul_one, constantCoeff_ser, ← Matrix.map_one (constantCoeff (R := K)) (map_zero _) (map_one _),
      ← h', Matrix.map_mul]
    congr 1)
  have := ih m hm T (hS.within T.arithmetic ⟨1, one_ne_zero, fun i j => by
    rw [one_smul, ← hf, Sys.mem_span]
    refine ⟨.of fun k l => H i k * C ((G l j).coeff 0), ?_⟩
    rw [Finset.sum_comm]
    simp [mul_apply, ser, Finset.sum_mul, mul_right_comm]⟩)
  rw [← h, ser_mul, Matrix.mul_assoc, hT.eq_fund_mul]
  exact (ser_alg G).mul (Over.mul this fun i j => by rw [map_apply, ← coe_C]; exact coe_mem_alg _)

theorem algebraic_of_projector (hP : P * P = P) (h0 : P ≠ 0) (h1 : P ≠ 1) (hE : nabla S P * P = nabla S P) : S.Algebraic := by
  have hPE : P * nabla S P = 0 := by
    have : nabla S (P * P) = nabla S P * P + P * nabla S P := by
      simp only [nabla, derivative_mul, smul_add, add_mul, sub_mul, mul_add, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
      abel
    rwa [hP, hE, left_eq_add] at this
  have hd : nabla S.dual (1 - P)ᵀ = -(nabla S P)ᵀ := by
    have : (1 - Pᵀ).map derivative = -(P.map derivative)ᵀ := Matrix.ext fun i j => by simp [one_apply, apply_ite derivative]
    simp only [nabla, Sys.dual, transpose_sub, transpose_one, this, transpose_add, transpose_smul, transpose_mul, smul_neg, sub_mul, mul_sub, one_mul,
      mul_one, neg_mul, mul_neg]
    abel
  have hu := (isUnit_iff_isUnit_det _).1 S.isUnit_fund
  have right := quotient_alg ih hS hP h1 hE
  have left : Over (alg K) (S.fund⁻¹ * ser (1 - P)) := by
    have := quotient_alg (P := (1 - P)ᵀ) ih hS.dual (by rw [← transpose_mul]; simp [sub_mul, mul_sub, hP]) (by simpa using h0)
      (by rw [hd, neg_mul, ← transpose_mul, sub_mul, hPE, one_mul, sub_zero])
    rw [S.fund_dual, show ser (1 - P)ᵀ = (ser (1 - P))ᵀ from rfl, ← transpose_mul] at this
    exact fun i j => this j i
  let U := S.fund⁻¹ * (ser P * S.fund)
  have hU : S.fund * U = ser P * S.fund := mul_nonsing_inv_cancel_left _ _ hu
  have dU : (S.q : K⟦X⟧) • U.map (PowerSeries.derivative (R := K)) = S.fund⁻¹ * (ser (nabla S P) * S.fund) := by
    rw [nabla, ser_sub, sub_mul, ← derivative_ser_mul, ser_mul, mul_assoc, ← hU, leibniz _ S.fund, smul_add, ← Matrix.smul_mul, S.solves_fund, mul_assoc,
      ser, add_sub_cancel_left, Matrix.mul_smul, nonsing_inv_mul_cancel_left _ _ hu]
  have aU : Over (alg K) U := by
    have : Algebra.IsAlgebraic ℤ K := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (.of_finite ℚ x)⟩
    let I : Subring K⟦X⟧ :=
      { carrier := {y | AlmostIntegral y}, add_mem' := .add, mul_mem' := .mul, neg_mem' := .neg
        one_mem' := by simpa using AlmostIntegral.coe (f := (1 : K[X])) fun _ => Algebra.IsAlgebraic.isAlgebraic _
        zero_mem' := by simpa using AlmostIntegral.coe (f := (0 : K[X])) fun _ => Algebra.IsAlgebraic.isAlgebraic _ }
    have iU : Over I U := Over.mul (fun i j => by have := (Sys.flat_iff.1 hS.dual).2 j i; rwa [S.fund_dual] at this)
      (Over.mul (fun i j => AlmostIntegral.coe fun _ => Algebra.IsAlgebraic.isAlgebraic _) (Sys.flat_iff.1 hS).2)
    have : Over (alg K) ((S.q : K⟦X⟧) • U.map (PowerSeries.derivative (R := K))) := by
      rw [dU, show nabla S P = (1 - P) * (nabla S P * P) by rw [hE, sub_mul, hPE, one_mul, sub_zero]]
      simpa only [ser_mul, mul_assoc] using (left.mul (ser_alg (nabla S P))).mul right
    exact fun i j => AlmostIntegral.isAlgebraic (iU i j) (this.of_smul (by simpa using S.q_ne_zero) (coe_mem_alg _) i j)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = S.fund⁻¹ * ser (1 - P) + ser P := ⟨_, rfl⟩
  have aZ : Over (alg K) Z := hZ ▸ left.add (ser_alg P)
  have aZY : Over (alg K) (Z * S.fund) := by
    rw [hZ, add_mul, ser_sub, ser_one, mul_assoc, sub_mul, one_mul, mul_sub, nonsing_inv_mul _ hu, ← ser_one]
    exact Over.add (fun i j => (alg K).sub_mem (ser_alg 1 i j) (aU i j)) right
  have Z0 : Z.map PowerSeries.constantCoeff = 1 := by
    have : S.fund⁻¹.map PowerSeries.constantCoeff = 1 := by simpa [S.fund_dual, transpose_map] using S.dual.constantCoeff_fund
    rw [hZ, Matrix.map_add _ (map_add _), Matrix.map_mul, this, one_mul, ← Matrix.map_add _ (map_add _), ser_sub, sub_add_cancel, ser_one]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  let V : Matrix ι ι (alg K) := .of fun i j => ⟨Z i j, aZ i j⟩
  have hV : Z = (alg K).subtype.mapMatrix V := rfl
  refine Over.of_smul (M := S.fund) (d := Z.det) ?_ (fun h => ?_) (by rw [hV, ← RingHom.map_det]; exact V.det.2)
  · have : Over (alg K) Z.adjugate := by rw [hV, ← RingHom.map_adjugate]; exact fun i j => (V.adjugate i j).2
    simpa [← mul_assoc, adjugate_mul] using this.mul aZY
  · simpa [h, Z0] using (PowerSeries.constantCoeff (R := K)).map_det Z

theorem algebraic_of_pair {c : ι → K} {h : ι → K[X]} (hc : c ≠ 0) (hh : h ≠ 0) (h0 : pair S c h = 0) : S.Algebraic := by
  have : Module.Free K[X] (pair S c).range := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := (pair S c).rangeRestrict.exists_rightInverse_of_surjective (pair S c).range_rangeRestrict
  obtain ⟨P, hP⟩ := Matrix.toLinearMapRight'.surjective (LinearMap.id - s ∘ₗ (pair S c).rangeRestrict)
  replace hP (v) : v ᵥ* P = v - s ((pair S c).rangeRestrict v) := LinearMap.congr_fun hP v
  have kill (i) : pair S c (P i) = 0 := by
    rw [show P i = Pi.single i 1 ᵥ* P from (single_one_vecMul i P).symm, hP, map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hs ((pair S c).rangeRestrict _))).symm
  have keep (v) (hv : pair S c v = 0) : v ᵥ* P = v := by
    rw [hP, show (pair S c).rangeRestrict v = 0 from Subtype.ext hv, map_zero, sub_zero]
  refine algebraic_of_projector (P := P) ih hS (funext fun i => keep _ (kill i)) ?_ ?_ (funext fun i => keep _ ?_)
  · rintro rfl
    exact hh (by simpa using (keep h h0).symm)
  · rintro rfl
    refine hc (funext fun i => ?_)
    simpa [pair_apply, one_apply, apply_ite Polynomial.toPowerSeries, constantCoeff_sol] using congrArg PowerSeries.constantCoeff (kill i)
  · change pair S c (step S (P i) - S.A i ᵥ* P) = 0
    simp [← derivative_pair, vecMul_eq_sum, kill]

end PCurvatureTheory.Reduce
