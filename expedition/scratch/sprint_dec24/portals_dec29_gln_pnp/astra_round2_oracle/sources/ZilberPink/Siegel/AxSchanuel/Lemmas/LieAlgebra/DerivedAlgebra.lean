import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part02

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelZilberPink.AxSchanuelOnArc

private lemma mulVec_eq_zero_of_mulVec_mulVec {n : Type} [Fintype n] {H z : Matrix n n ℝ}
    (hH : H.PosDef) (hz : zᵀ * H = H * z) (v : n → ℝ) (h : z *ᵥ (z *ᵥ v) = 0) :
    z *ᵥ v = 0 := by
  by_contra hne
  have hpos := hH.dotProduct_mulVec_pos hne
  have hzero : star (z *ᵥ v) ⬝ᵥ H *ᵥ (z *ᵥ v) = 0 := by
    rw [star_trivial, mulVec_mulVec, ← hz, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, h, zero_dotProduct]
  linarith

private lemma mul_eq_zero_of_mul_mul {n : Type} [Fintype n] [DecidableEq n]
    {H z : Matrix n n ℝ} (hH : H.PosDef) (hz : zᵀ * H = H * z) (M : Matrix n n ℝ)
    (h : z * (z * M) = 0) : z * M = 0 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun x => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  apply mulVec_eq_zero_of_mulVec_mulVec hH hz
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, h, Matrix.zero_mulVec]

private lemma mul_eq_zero_of_pow_mul {n : Type} [Fintype n] [DecidableEq n]
    {H z : Matrix n n ℝ} (hH : H.PosDef) (hz : zᵀ * H = H * z) (k : ℕ) (M : Matrix n n ℝ)
    (h : z ^ (k + 1) * M = 0) : z * M = 0 := by
  induction k generalizing M with
  | zero => simpa using h
  | succ k ih =>
    apply mul_eq_zero_of_mul_mul hH hz
    apply ih
    rw [← mul_assoc, ← pow_succ]
    exact h

theorem anticommuting_mem_derived_span : A3 := by
  intro g J L hJ hsp hlie hnor z hz
  obtain ⟨hzL, hzp⟩ := Submodule.mem_inf.mp hz
  have hanti : z * J + J * z = 0 := by simpa [pp] using hzp
  have hzJ : z * J = -(J * z) := eq_neg_of_add_eq_zero_left hanti
  obtain ⟨hJJ, -, hH⟩ := hJ
  have hself : zᵀ * (-(Matrix.J (Fin g) ℝ * J)) = (-(Matrix.J (Fin g) ℝ * J)) * z := by
    have hzsp : zᵀ * Matrix.J (Fin g) ℝ = -(Matrix.J (Fin g) ℝ * z) :=
      eq_neg_of_add_eq_zero_left (hsp z hzL)
    calc zᵀ * (-(Matrix.J (Fin g) ℝ * J)) = -((zᵀ * Matrix.J (Fin g) ℝ) * J) := by
          rw [mul_neg, mul_assoc]
      _ = Matrix.J (Fin g) ℝ * (z * J) := by rw [hzsp, neg_mul, neg_neg, mul_assoc]
      _ = (-(Matrix.J (Fin g) ℝ * J)) * z := by rw [hzJ, mul_neg, neg_mul, mul_assoc]
  have hpowL : ∀ m : ℕ, J * z ^ (m + 1) ∈ L := by
    intro m
    induction m with
    | zero =>
      have hhalf : J * z ^ (0 + 1) = (1 / 2 : ℝ) • (J * z - z * J) := by
        rw [hzJ, zero_add, pow_one]
        module
      rw [hhalf]
      exact L.smul_mem _ (hnor z hzL)
    | succ m ih =>
      have hright : (J * z ^ (m + 1)) * z = J * z ^ (m + 1 + 1) := by
        rw [mul_assoc, ← pow_succ]
      have hleft : z * (J * z ^ (m + 1)) = -(J * z ^ (m + 1 + 1)) := by
        rw [← mul_assoc, hzJ, neg_mul, mul_assoc, ← pow_succ']
      have hhalf : J * z ^ (m + 1 + 1) =
          (1 / 2 : ℝ) • ((J * z ^ (m + 1)) * z - z * (J * z ^ (m + 1))) := by
        rw [hright, hleft]
        module
      rw [hhalf]
      exact L.smul_mem _ (hlie _ ih z hzL)
  have hcommJ : Commute J (z * z) := by
    show J * (z * z) = z * z * J
    rw [mul_assoc z z J, hzJ, mul_neg, ← mul_assoc z J z, hzJ, neg_mul, neg_neg, mul_assoc]
  have hodd : ∀ n : ℕ, z * (z * z) ^ (n + 1) ∈ commutatorSpan (L : Set (Mat g ℝ)) := by
    intro n
    set W := (z * z) ^ (n + 1) with hW
    have hWJ : Commute J W := hcommJ.pow_right _
    have hWz : Commute z W := ((Commute.refl z).mul_right (Commute.refl z)).pow_right _
    have hWL : J * W ∈ L := by
      have hexp : W = z ^ (2 * n + 1 + 1) := by
        rw [hW, ← sq, ← pow_mul]
        congr 1
      rw [hexp]
      exact hpowL _
    have hzL1 : J * z ∈ L := by simpa using hpowL 0
    have hfirst : (J * W) * (J * z) = -(z * W) := by
      calc (J * W) * (J * z) = J * (W * J) * z := by simp only [mul_assoc]
        _ = (J * J) * (W * z) := by rw [← hWJ.eq]; simp only [mul_assoc]
        _ = -(z * W) := by rw [hJJ, neg_one_mul, ← hWz.eq]
    have hsecond : (J * z) * (J * W) = z * W := by
      calc (J * z) * (J * W) = J * (z * J) * W := by simp only [mul_assoc]
        _ = -((J * J) * (z * W)) := by rw [hzJ]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = z * W := by rw [hJJ, neg_one_mul, neg_neg]
    have hbracket : z * W = (-1 / 2 : ℝ) • ((J * W) * (J * z) - (J * z) * (J * W)) := by
      rw [hfirst, hsecond]
      module
    rw [hbracket]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J * W, hWL, J * z, hzL1, rfl⟩)
  have hpoly : ∀ s : Polynomial ℝ,
      z * ((z * z) * Polynomial.aeval (z * z) s) ∈ commutatorSpan (L : Set (Mat g ℝ)) := by
    intro s
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← pow_succ']
    exact Submodule.smul_mem _ _ (hodd i)
  have hint : IsIntegral ℝ (z * z) := IsIntegral.of_finite ℝ (z * z)
  obtain ⟨q, hpq, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (minpoly.ne_zero hint) 0
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [Polynomial.C_0, sub_zero, Polynomial.X_dvd_iff] at hq
    exact hq
  have hmin : (z * z) ^ Polynomial.rootMultiplicity 0 (minpoly ℝ (z * z)) *
      Polynomial.aeval (z * z) q = 0 := by
    have := minpoly.aeval ℝ (z * z)
    rw [hpq] at this
    simpa using this
  set Q := Polynomial.aeval (z * z) q with hQdef
  have hzQ : z * Q = 0 := by
    apply mul_eq_zero_of_pow_mul hH hself (2 * Polynomial.rootMultiplicity 0 (minpoly ℝ (z * z)))
    rw [pow_succ', pow_mul, sq, mul_assoc, hmin, mul_zero]
  have hQ : Q = (z * z) * Polynomial.aeval (z * z) (Polynomial.divX q) +
      algebraMap ℝ (Mat g ℝ) (q.coeff 0) := by
    rw [hQdef]
    nth_rewrite 1 [← Polynomial.X_mul_divX_add q]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have hsum : z * ((z * z) * Polynomial.aeval (z * z) (Polynomial.divX q)) =
      -(q.coeff 0 • z) := by
    rw [hQ, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one] at hzQ
    exact eq_neg_of_add_eq_zero_left hzQ
  have hzeq : z = (-(q.coeff 0)⁻¹) • (z * ((z * z) *
      Polynomial.aeval (z * z) (Polynomial.divX q))) := by
    rw [hsum, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  rw [hzeq]
  exact Submodule.smul_mem _ _ (hpoly _)

end SiegelZilberPink.AxSchanuelOnArc
