import PCurvature.Units.GeometricArrays.Main
import PCurvature.Units.Diagonal.Main
import PCurvature.Units.FrobeniusStructures.Main
import PCurvature.Units.ScalarEquation.CyclicVector
import PCurvature.Units.TameSeries.Main

noncomputable section
namespace PCurvatureTheory.Diag.Scalar
open Polynomial Matrix
open scoped PowerSeries
variable {F : Type*} [Field F] {p k s : ℕ} [Fact p.Prime] (g : F →+* ℂ_[p])

def ser (c : ℂ_[p]) : F[X] →+* ℂ_[p]⟦X⟧ := coeToPowerSeries.ringHom.comp ((taylorAlgHom c).toRingHom.comp (mapRingHom g))

theorem ser_apply (c P) : ser g c P = (taylor c (P.map g) : ℂ_[p][X]) := rfl

theorem ser_derivative (c P) : ser g c (derivative P) = PowerSeries.derivative (ser g c P) := by
  simp [ser_apply, PowerSeries.derivative_coe, taylor_apply, derivative_comp]

theorem sum_basis (D : Nodes p s) (j) {P : ℂ_[p][X]} (h : P.natDegree < s) :
    ∑ i, PowerSeries.C (P.eval (D.point i) / aeval (D.point i) D.lead) * D.basis j i = D.expand j P := by
  have inj : D.point.Injective := fun i j h => by_contra fun ne =>
    ((D.apart ne).map (algebraMap ℤ_[p] ℂ_[p])).ne_zero (by rw [map_sub]; exact sub_eq_zero.2 h)
  conv_rhs => rw [Lagrange.eq_interpolate (s := .univ) (f := P) inj.injOn (degree_le_natDegree.trans_lt (by simpa))]
  simp only [Nodes.basis, Nodes.expand, Lagrange.interpolate_apply, ← coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : aeval (D.point i) D.lead ≠ 0 := by
    rw [Nodes.point, aeval_algebraMap_apply_eq_algebraMap_eval]; exact ((D.unit i).map _).ne_zero
  simp only [taylor_mul, taylor_C, coeToPowerSeries.ringHom_apply, coe_mul, coe_C, ← mul_assoc]
  rw [← map_mul, div_mul_cancel₀ _ this]

theorem gauge_eq {B : Type*} [CommRing B] (φ : F[X] →+* B) (δ : B → B) (hδ : ∀ P, φ (derivative P) = δ (φ P)) {d q : F[X]}
    {W A M : Matrix (Fin k) (Fin k) F[X]} {Y Y' N : Matrix (Fin k) (Fin k) B} (h : d • (q • W.map derivative + W * A) = q • (M * W))
    (hd : IsUnit (φ d)) (hq : q ∣ d) (hY : φ q • Y' = A.map φ * Y) (hM : M.map φ = φ d • N) :
    (W.map φ).map δ * Y + W.map φ * Y' = N * (W.map φ * Y) := by
  have sm (u : F[X]) (M : Matrix (Fin k) (Fin k) F[X]) : (u • M).map φ = φ u • M.map φ := Matrix.ext fun i j => map_mul φ u (M i j)
  have der : (W.map derivative).map φ = (W.map φ).map δ := Matrix.ext fun _ _ => hδ _
  have := congr_arg (·.map φ * Y) h
  simp only [sm, Matrix.map_add _ (map_add φ), Matrix.map_mul, hM, der, smul_mul_assoc, add_mul, mul_assoc, ← hY, mul_smul_comm, ← smul_add] at this
  rwa [smul_comm, (isUnit_of_dvd_unit (map_dvd φ hq) hd).smul_left_cancel, hd.smul_left_cancel] at this

theorem geo_of_gauge [Fact (p ≠ 2)] {G Y : Matrix (Fin k) (Fin k) ℂ_[p]⟦X⟧} {c c' : Matrix (Fin k) (Fin k) ℂ_[p]} {u : ℂ_[p]⟦X⟧}
    (hG : ∀ x y, GeoSeries (G x y)) (hG' : ∀ x y, GeoSeries (G.adjugate x y)) (hu : GeoSeries u) (det : u * G.det = 1)
    (hc : c'.map PowerSeries.C * c.map (PowerSeries.C (R := ℂ_[p])) = 1) (x y)
    (H : ∀ x y, GeoSeries ((G * Y * c'.map PowerSeries.C) x y) ∧ GeoSeries ((G * Y * c'.map PowerSeries.C)⁻¹ x y)) :
    GeoSeries (Y x y) ∧ GeoSeries (Y⁻¹ x y) := by
  have const (c : Matrix (Fin k) (Fin k) ℂ_[p]) (x y) : GeoSeries (c.map PowerSeries.C x y) := .C _
  constructor
  · have : Y = (u • G.adjugate) * (G * Y * c'.map PowerSeries.C * c.map PowerSeries.C) := by
      rw [mul_assoc _ _ (c.map _), hc, mul_one, ← mul_assoc, smul_mul_assoc, adjugate_mul, smul_smul, det, one_smul, one_mul]
    rw [this]
    exact .matrix_mul (fun x y => hu.mul (hG' x y)) (GeoSeries.matrix_mul (fun x y => (H x y).1) (const _)) x y
  · have : Y⁻¹ = c'.map PowerSeries.C * ((G * Y * c'.map PowerSeries.C)⁻¹ * G) := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv hc, mul_assoc, mul_assoc, nonsing_inv_mul _ (.of_mul_eq_one_right _ det),
        ← mul_assoc, hc, one_mul, mul_one]
    rw [this]
    exact .matrix_mul (const _) (GeoSeries.matrix_mul (fun x y => (H x y).2) hG) x y

theorem Cyclic.geo [Fact (p ≠ 2)] {S : Sys F (Fin k)} {W d a} (h : Cyclic S W d a) (D : Nodes p d.natDegree)
    (hD : D.lead.map (algebraMap ℤ_[p] ℂ_[p]) = d.map g) {Y : Fin d.natDegree → Matrix (Fin k) (Fin k) ℂ_[p]⟦X⟧}
    (hY : ∀ j, ser g (D.point j) S.q • (Y j).map (PowerSeries.derivative (R := ℂ_[p])) = S.A.map (ser g (D.point j)) * Y j)
    (h0 : ∀ j, (Y j).map PowerSeries.constantCoeff = 1) (hF : ∀ j, HasFrobenius (Y j)) (j x y) :
    GeoSeries (Y j x y) ∧ GeoSeries ((Y j)⁻¹ x y) := by
  let l (ν : Fin k × Fin d.natDegree) := ((a ν.1.rev).map g).eval (D.point ν.2) / aeval (D.point ν.2) D.lead
  suffices ∀ j, ∃ Z, IsFund (D.system l j) Z ∧ HasFrobenius Z ∧
      ((∀ x y, GeoSeries (Z x y) ∧ GeoSeries (Z⁻¹ x y)) → GeoSeries (Y j x y) ∧ GeoSeries ((Y j)⁻¹ x y)) by
    choose Z h₁ h₂ h₃ using this
    exact h₃ j (geo_fund D l Z h₁ h₂ j)
  intro j
  specialize hY j
  set φ := ser g (D.point j)
  have hd : φ d = ((taylor (D.c j) D.lead).map (algebraMap ℤ_[p] ℂ_[p]) : ℂ_[p][X]) := by rw [map_taylor, hD]; rfl
  have unit : IsUnit ((taylor (D.c j) D.lead).coeff 0) := by simpa using D.unit j
  have hu : φ d * (φ d)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hd, constantCoeff_coe, coeff_map]; exact (unit.map _).ne_zero)
  obtain ⟨r, hr⟩ := h.dvd
  set G := W.map φ
  have hG (x y) : GeoSeries (G x y) := .coe _
  have geo : GeoSeries ((φ d)⁻¹ * φ (S.q * r)) := (GeoSeries.of_mul unit (by rw [← hd, hu]; exact .one)).mul (.coe _)
  have det : (φ d)⁻¹ * φ (S.q * r) * G.det = 1 := by
    rw [← hu, show G.det = φ W.det from (φ.map_det W).symm, mul_assoc, ← map_mul, mul_right_comm, ← hr, mul_comm]
  have uG := IsUnit.of_mul_eq_one_right _ det
  set c := G.map PowerSeries.constantCoeff
  have uc : IsUnit c.det := (RingHom.map_det PowerSeries.constantCoeff G) ▸ uG.map PowerSeries.constantCoeff
  have hc : c⁻¹.map PowerSeries.C * c.map (PowerSeries.C (R := ℂ_[p])) = 1 := by rw [← Matrix.map_mul, nonsing_inv_mul _ uc]; simp
  have hZ : G * Y j * c⁻¹.map PowerSeries.C * c.map PowerSeries.C = G * Y j := by rw [mul_assoc _ _ (c.map _), hc, mul_one]
  have hG' (x y) : GeoSeries (G.adjugate x y) := by rw [show G.adjugate = W.adjugate.map φ from (φ.map_adjugate W).symm]; exact .coe _
  refine ⟨G * Y j * c⁻¹.map PowerSeries.C, ⟨?_, ?_⟩, (hF j).gauge hG geo det hZ, geo_of_gauge hG hG' geo det hc x y⟩
  · rw [Fund.deriv_mul, Fund.deriv_const, mul_zero, add_zero, ← mul_assoc, Fund.deriv_mul]
    refine congr_arg (· * _) (gauge_eq φ _ (ser_derivative g _) h.eq (.of_mul_eq_one _ hu) (dvd_of_mul_right_dvd h.dvd) hY (Matrix.ext fun i n => ?_))
    simp only [map_apply, of_apply, Matrix.smul_apply, Nodes.system, companion, smul_eq_mul, Algebra.algebraMap_self, PowerSeries.map_id, id]
    split_ifs
    · simp only [l, Fin.rev_rev]
      rw [sum_basis D j (by simpa using h.degree n), Nodes.expand, hD, mul_left_comm]
      exact (mul_one _).symm.trans (congr_arg _ hu.symm)
    all_goals simp
  · rw [Matrix.map_mul, Matrix.map_mul, h0, mul_one, Matrix.map_map (M := c⁻¹)]
    simpa only [Function.comp_def, PowerSeries.constantCoeff_C, Matrix.map_id'] using mul_nonsing_inv c uc

end PCurvatureTheory.Diag.Scalar
