import ZilberPink.Siegel.HeightBound.GeometricStatements
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)

open scoped MatrixOrder in
theorem cong_tr {n : Type} [Fintype n] [DecidableEq n] {H S : Matrix n n ℝ} (hH : H.PosDef) (hS : S.PosSemidef) :
    0 ≤ (H * S).trace ∧ ((H * S).trace = 0 → S = 0) := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  have h := hH.posSemidef.mul_mul_conjTranspose_same C
  rw [← Matrix.mul_assoc, trace_mul_cycle, star_eq_conjTranspose]
  refine ⟨h.trace_nonneg, fun h0 => ?_⟩
  have h1 := h.trace_eq_zero_iff.1 h0
  have h2 : C = 0 := by
    ext i j
    by_contra hne
    have h3 := hH.dotProduct_mulVec_pos (x := C i) fun e => hne (congrFun e j)
    have h4 : (C * H * Cᴴ) i i = star (C i) ⬝ᵥ H *ᵥ C i := by
      rw [Matrix.mul_assoc]
      rfl
    rw [← h4, h1] at h3
    exact lt_irrefl _ h3
  rw [h2, Matrix.mul_zero]

theorem cong : CongruentFormsTraceBound := by
  intro V _ _ Q θ φ n x N G A hsym hpos hcomm hN hli hst hGA
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hst j)
  let Θ : Matrix (Fin n) (Fin n) ℝ := of fun k j => c j k
  have hθφ : ∀ u, θ (φ u) = φ (θ u) := fun u => LinearMap.congr_fun hcomm u
  let gr : (Fin n → V) → Matrix (Fin n) (Fin n) ℝ := fun y => of fun i j => Q (y i) (θ (y j))
  have hP : G * Θ = gr x := by
    ext i j
    simp only [gr, Θ, Matrix.mul_apply, of_apply, ← hc j, map_sum, map_smul, smul_eq_mul, (hGA _ _).1, mul_comm]
  have hS : A * Θ = gr fun i => φ (x i) := by
    ext i j
    simp only [gr, Θ, Matrix.mul_apply, of_apply, hθφ, ← hc j, map_sum, map_smul, smul_eq_mul, (hGA _ _).2, mul_comm]
  have hherm : ∀ y, (gr y).IsHermitian := fun y => by
    ext i j
    exact hsym _ _
  have hq : ∀ y (t : Fin n → ℝ), star t ⬝ᵥ gr y *ᵥ t = Q (∑ i, t i • y i) (θ (∑ i, t i • y i)) := fun y t => by
    rw [map_sum Q, LinearMap.sum_apply]
    simp only [gr, dotProduct, mulVec, of_apply, map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul, star_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hnn : ∀ u, 0 ≤ Q u (θ u) := fun u => by
    by_cases h : u = 0
    · simp [h]
    · exact (hpos u h).le
  have p1 : (gr x).PosDef := .of_dotProduct_mulVec_pos (hherm x) fun t ht => by
    rw [hq]
    exact hpos _ fun h => ht (funext (Fintype.linearIndependent_iff.1 hli t h))
  have p2 : (gr fun i => φ (x i)).PosSemidef := .of_dotProduct_mulVec_nonneg (hherm _) fun t => by
    rw [hq]
    exact hnn _
  have p3 : (N • gr x - gr fun i => φ (x i)).PosSemidef := .of_dotProduct_mulVec_nonneg
    (IsHermitian.sub (by rw [IsHermitian, conjTranspose_smul, star_trivial, (hherm x).eq]) (hherm _)) fun t => by
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, hq, hq, smul_eq_mul, sub_nonneg]
      simpa only [map_sum φ, map_smul φ] using hN (∑ i, t i • x i)
  have d1 := p1.det_pos.ne'
  have d2 := d1
  rw [← hP, det_mul, mul_ne_zero_iff] at d2
  have e1 : G.adjugate = G.det • G⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ d2.1.isUnit, one_smul]
  have e2 : (G⁻¹ * A).trace = ((gr x)⁻¹ * gr fun i => φ (x i)).trace := by
    rw [← hP, ← hS, Matrix.mul_inv_rev, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
      mul_nonsing_inv _ d2.2.isUnit, Matrix.one_mul]
  obtain ⟨t1, t2⟩ := cong_tr p1.inv p2
  have t3 := (cong_tr p1.inv p3).1
  rw [Matrix.mul_sub, Matrix.mul_smul, nonsing_inv_mul _ d1.isUnit, trace_sub, trace_smul, trace_one,
    Fintype.card_fin, smul_eq_mul] at t3
  rw [e1, Matrix.smul_mul, trace_smul, smul_eq_mul, e2]
  by_cases h0 : ((gr x)⁻¹ * gr fun i => φ (x i)).trace = 0
  · refine Or.inl fun i => ?_
    by_contra h
    exact (hpos _ h).ne' (congrFun (congrFun (t2 h0) i) i)
  · refine Or.inr ⟨mul_ne_zero d2.1 h0, ?_⟩
    rw [abs_mul, abs_of_nonneg t1, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end SiegelZilberPink.SiegelHeightBound
