import PCurvature.ZeroEstimate.Basic
import PCurvature.ZeroEstimate.FrobeniusAntecedent.FrameChanges

noncomputable section
namespace PCurvatureTheory.Zero.Antecedent
open Polynomial Matrix
open scoped PowerSeries
variable {κ R ι : Type*} [Field κ] [CommRing R] [Algebra κ R] [Fintype ι] [DecidableEq ι] {p δ L : ℕ} [Fact p.Prime] [CharP κ p]

theorem exists_denominator {q : κ[X]} (q0 : q.coeff 0 ≠ 0) (hq : q.natDegree ≤ δ) :
    ∃ (g : κ[X]) (c : κ), g.coeff 0 = 1 ∧ g.natDegree ≤ δ ∧ expand κ p g = C c * q ^ p :=
  ⟨(C (q.coeff 0)⁻¹ * q).map (frobenius κ p), (q.coeff 0)⁻¹ ^ p, by rw [coeff_map, coeff_C_mul, inv_mul_cancel₀ q0, map_one],
    natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans hq), by rw [← map_expand, map_frobenius_expand, mul_pow, C_pow]⟩

theorem exists_frame (hp : p ≠ 0) (point : R →ₐ[κ] κ) {Y : Matrix ι ι R⟦X⟧} (Y0 : Y.map (PowerSeries.constantCoeff (R := R)) = 1)
    {q : κ[X]} (q0 : q.coeff 0 ≠ 0) (hq : q.natDegree ≤ δ) (hL : L ≠ 0)
    (hY : ∀ i ≤ p, Over Y (i * δ) (L * p) ((q.map (algebraMap κ R) : R⟦X⟧) ^ i • Y.map (hasse i))) :
    ∃ V : Frame κ R ι ((Fintype.card ι + 1) * (δ + 1)), V.point = point ∧ Over Y ((δ + 1) * p) (L * p) (ex hp V.Z) ∧
      ∀ i k, i + k ≤ L → V.Solves i (.span {PowerSeries.X ^ k}) := by
  have := point.toRingHom.domain_nontrivial
  have : CharP R p := charP_of_injective_algebraMap (algebraMap κ R).injective p
  obtain ⟨g, c, g0, hg, e⟩ := exists_denominator (p := p) q0 hq
  let G : R⟦X⟧ := g.map (algebraMap κ R)
  have step (i) (hi : i ≤ p) : Over Y (δ * p) (L * p) (PowerSeries.expand p hp G • Y.map (hasse i)) := by
    convert (hY i hi).smul (g := (C c * q ^ (p - i)).map (algebraMap κ R))
      (natDegree_map_le.trans ((natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le _ hq))) using 1
    · rw [← add_mul, Nat.sub_add_cancel hi, mul_comm]
    · rw [smul_smul, ← Polynomial.coe_pow, ← Polynomial.coe_mul, ← Polynomial.map_pow, ← Polynomial.map_mul, mul_assoc, ← pow_add,
        Nat.sub_add_cancel hi, ← e, map_expand, Fund.coe_expand p hp]
  let Z := G • Y.map (psi p)
  have Z0 : Z.map (PowerSeries.constantCoeff (R := R)) = 1 := by
    rw [← Y0]
    ext a b
    simp only [Z, G, map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_psi, coeff_coe, coeff_map, g0, map_one, one_mul, mul_zero]
  have hZ : Over Y ((δ + 1) * p) (L * p) (ex hp Z) := by
    convert Over.sum fun i (hi : i ∈ Finset.range p) => (step i (Finset.mem_range.1 hi).le).smul (g := (-X) ^ i) (D' := p)
      ((natDegree_pow_le_of_le i (m := 1) (by simp)).trans (by simpa using (Finset.mem_range.1 hi).le)) using 1
    · ring
    · ext a b : 2
      simp [Z, expand_psi, Matrix.sum_apply, Finset.mul_sum, mul_left_comm]
  have iter (i) : ∀ k, i + k ≤ L → Over Y ((δ + 1) * (i + 1) * p) (k * p) (ex hp (Z.map (fun y => G * PowerSeries.derivative y)^[i])) := by
    induction i with
    | zero => exact fun k hk => hZ.mono (by simp) (Nat.mul_le_mul_right p (by omega))
    | succ i ih =>
      intro k hk
      refine ((((ih (k + 1) (by omega)).mono le_rfl (Nat.succ_mul k p).ge).hasse fun j hj =>
        (step j hj).mono le_rfl (Nat.mul_le_mul_right p (by omega))).mono (by nlinarith) le_rfl).congr fun a b => ?_
      simp only [ex_apply, map_apply, Function.iterate_succ_apply', Matrix.smul_apply, smul_eq_mul, hasse_expand, map_mul, sub_self, dvd_zero]
  obtain ⟨Δ, Δ0, hΔ, back⟩ := hZ.symm (mul_ne_zero hL hp) Y0 (by rw [← Z0]; ext a b; simp)
  refine ⟨⟨point, Z, g, Δ.contract p, Z0, g0, by simpa [coeff_contract hp], by nlinarith, contract_le hp (hΔ.trans (by nlinarith))⟩, rfl, hZ, fun i k hk => ?_⟩
  obtain ⟨A, hA, e⟩ := over_iff.1 (((back.mono le_rfl (Nat.mul_le_mul_right p (show k ≤ L by omega))).trans ((iter i k hk).scale Δ)).mono
    (D' := (Fintype.card ι + 1) * (δ + 1) * (i + 1) * p) (Nat.le.intro (k := Fintype.card ι * (δ + 1) * i * p) (by ring)) le_rfl).psi
  refine ⟨A, fun a b => ⟨hA a b, Ideal.mem_span_singleton.2 ?_⟩⟩
  have := e a b
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ex_apply, psi_mul_expand, psi_coe hp] at this
  exact this

end PCurvatureTheory.Zero.Antecedent
