/- Reading edition
Proves trace identities and norm inequalities for Hermitian idempotent projectors and
their conjugates under a Killing-form involution, together with casting lemmas for real
and rational matrices into complex ones.
-/

import Mathlib
import P.PureShimura.A.ArithmeticMonodromyReductionSteps

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
open scoped ComplexOrder MatrixOrder

section
variable {n : ℕ}

theorem mul_proj_mul_conjTranspose {q : SquareMatrix n ℂ} (hq : qᴴ = q) (hqIdem : q * q = q) (A : SquareMatrix n ℂ) :
    (A * q) * (A * q)ᴴ = A * q * Aᴴ := by
  rw [conjTranspose_mul, hq]
  linear_combination (norm := noncomm_ring) A * hqIdem * Aᴴ

theorem trace_proj_mul_conjTranspose {p : SquareMatrix n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (A : SquareMatrix n ℂ) :
    trace ((p * A) * (p * A)ᴴ) = trace (p * (A * Aᴴ)) := by
  rw [conjTranspose_mul, hp, show p * A * (Aᴴ * p) = p * (A * Aᴴ) * p by noncomm_ring, trace_mul_cycle, hpp]

theorem trace_two_sided_proj {p q : SquareMatrix n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (hqIdem : q * q = q) (N : SquareMatrix n ℂ) :
    trace ((p * N * q) * (p * N * q)ᴴ) = trace (p * N * q * Nᴴ) := by
  have e : (p * N * q) * (p * N * q)ᴴ = p * (N * q * Nᴴ) * p := by
    rw [conjTranspose_mul, conjTranspose_mul, hp, hq]
    linear_combination (norm := noncomm_ring) p * N * hqIdem * Nᴴ * p
  rw [e, trace_mul_cycle, hpp]
  simp only [mul_assoc]

theorem trace_decomp_three_blocks {p q : SquareMatrix n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (hqIdem : q * q = q) (N : SquareMatrix n ℂ) :
    trace (N * Nᴴ) = trace ((p * N * q) * (p * N * q)ᴴ) + trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) +
      trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
  have hq' : (1 - q)ᴴ = 1 - q := by rw [conjTranspose_sub, conjTranspose_one, hq]
  have hIdem : (1 - q) * (1 - q) = 1 - q := by linear_combination (norm := noncomm_ring) hqIdem
  have hp' : (1 - p)ᴴ = 1 - p := by rw [conjTranspose_sub, conjTranspose_one, hp]
  have hpp' : (1 - p) * (1 - p) = 1 - p := by linear_combination (norm := noncomm_ring) hpp
  rw [trace_two_sided_proj hp hpp hq hqIdem, trace_two_sided_proj hp hpp hq' hIdem, trace_proj_mul_conjTranspose hp' hpp', ← trace_add, ← trace_add]
  congr 1
  noncomm_ring

theorem trace_mul_conjTranspose_nonneg (A : SquareMatrix n ℂ) : 0 ≤ trace (A * Aᴴ) := (posSemidef_self_mul_conjTranspose A).trace_nonneg

theorem norm_eq_re_of_nonneg {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 h
  have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h2])
  conv_lhs => rw [e]
  rw [Complex.norm_real, Real.norm_of_nonneg h1]

theorem trace_proj_norm_le_re {t p q N dualMatrix : SquareMatrix n ℂ} (htInvol : t * t = 1) (hN : Nᴴ = t * dualMatrix * t)
    (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (hqIdem : q * q = q)
    (htPos2 : t * p = p ∨ t * p = -p) (hqt2 : q * t = q ∨ q * t = -q) :
    ‖trace (p * N * q * dualMatrix)‖ ≤ (trace (t * dualMatrix * t * N)).re ∧ (trace (p * N * q * dualMatrix) = 0 → p * N * q = 0) := by
  have hGramEq : dualMatrix = t * Nᴴ * t := by
    rw [hN]
    linear_combination (norm := noncomm_ring) -(htInvol * dualMatrix * t * t) - dualMatrix * htInvol
  have c : trace (p * N * q * dualMatrix) = trace ((t * p) * N * (q * t) * Nᴴ) := by
    rw [hGramEq, show p * N * q * (t * Nᴴ * t) = (p * N * q * t * Nᴴ) * t by noncomm_ring, trace_mul_comm]
    congr 1
    noncomm_ring
  have key : trace (p * N * q * dualMatrix) = trace (p * N * q * Nᴴ) ∨
      trace (p * N * q * dualMatrix) = -trace (p * N * q * Nᴴ) := by
    rw [c]
    rcases htPos2 with h1 | h1 <;> rcases hqt2 with h2 | h2 <;> rw [h1, h2]
    · left; rfl
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · left; congr 1; noncomm_ring
  have T1 := trace_two_sided_proj hp hpp hq hqIdem N
  have h0 := trace_mul_conjTranspose_nonneg (p * N * q)
  have hs : trace (t * dualMatrix * t * N) = trace ((p * N * q) * (p * N * q)ᴴ) +
      trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) + trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
    rw [← trace_decomp_three_blocks hp hpp hq hqIdem N, ← hN, trace_mul_comm]
  have hTraceNorm : ‖trace (p * N * q * dualMatrix)‖ = (trace ((p * N * q) * (p * N * q)ᴴ)).re := by
    rw [← norm_eq_re_of_nonneg h0, T1]
    rcases key with k | k
    · rw [k]
    · rw [k, norm_neg]
  refine ⟨?_, fun z => ?_⟩
  · rw [hTraceNorm, hs, Complex.add_re, Complex.add_re]
    have a := Complex.nonneg_iff.1 (trace_mul_conjTranspose_nonneg (p * N * (1 - q)))
    have b := Complex.nonneg_iff.1 (trace_mul_conjTranspose_nonneg ((1 - p) * N))
    linarith [a.1, b.1]
  · apply trace_mul_conjTranspose_self_eq_zero_iff.1
    rw [T1]
    rcases key with k | k
    · rw [← k, z]
    · rw [← neg_eq_zero, ← k, z]

theorem conjTranspose_conj_eq {B invMatrix P A A' : SquareMatrix n ℂ} (hMulInv16 : B * invMatrix = 1) (hP : Bᴴ * B = P) (h : Aᴴ * P = P * A') :
    (B * A * invMatrix)ᴴ = B * A' * invMatrix := by
  have hAdjointMul : invMatrixᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, hMulInv16, conjTranspose_one]
  rw [conjTranspose_mul, conjTranspose_mul]
  linear_combination (norm := noncomm_ring) -(invMatrixᴴ * Aᴴ * Bᴴ) * hMulInv16 + invMatrixᴴ * Aᴴ * hP * invMatrix + invMatrixᴴ * h * invMatrix -
    invMatrixᴴ * hP * A' * invMatrix + hAdjointMul * B * A' * invMatrix

theorem conj_projector_hermitian_idem {B invMatrix K θ a : SquareMatrix n ℂ} (hMulInv16 : B * invMatrix = 1) (hBB' : invMatrix * B = 1) (hP : Bᴴ * B = -(K * θ))
    (hThetaMap2 : θᴴ * K = K * θ) (htBound2 : (B * θ * invMatrix)ᴴ = B * θ * invMatrix) (hA7 : a * a = a) (haAux6 : aᴴ * K = K * a)
    (haLower2 : θ * a = a ∨ θ * a = -a) :
    (B * a * invMatrix)ᴴ = B * a * invMatrix ∧ (B * a * invMatrix) * (B * a * invMatrix) = B * a * invMatrix ∧
    ((B * θ * invMatrix) * (B * a * invMatrix) = B * a * invMatrix ∧ (B * a * invMatrix) * (B * θ * invMatrix) = B * a * invMatrix ∨
     (B * θ * invMatrix) * (B * a * invMatrix) = -(B * a * invMatrix) ∧ (B * a * invMatrix) * (B * θ * invMatrix) = -(B * a * invMatrix)) := by
  have hH : (B * a * invMatrix)ᴴ = B * a * invMatrix := by
    refine conjTranspose_conj_eq hMulInv16 hP ?_
    rcases haLower2 with h | h
    · have c : aᴴ * θᴴ = aᴴ := by rw [← conjTranspose_mul, h]
      linear_combination (norm := noncomm_ring) aᴴ * hThetaMap2 - c * K - haAux6 + K * h
    · have c : aᴴ * θᴴ = -aᴴ := by rw [← conjTranspose_mul, h, conjTranspose_neg]
      linear_combination (norm := noncomm_ring) aᴴ * hThetaMap2 - c * K + haAux6 + K * h
  refine ⟨hH, by linear_combination (norm := noncomm_ring) B * a * hBB' * a * invMatrix + B * hA7 * invMatrix, ?_⟩
  rcases haLower2 with h | h
  · have e : (B * θ * invMatrix) * (B * a * invMatrix) = B * a * invMatrix := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * invMatrix + B * h * invMatrix
    refine Or.inl ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, hH, htBound2] at this
  · have e : (B * θ * invMatrix) * (B * a * invMatrix) = -(B * a * invMatrix) := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * invMatrix + B * h * invMatrix
    refine Or.inr ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, conjTranspose_neg, hH, htBound2] at this

theorem trace_conj_eq {B invMatrix : SquareMatrix n ℂ} (hBB' : invMatrix * B = 1) (X : SquareMatrix n ℂ) : trace (B * X * invMatrix) = trace X := by
  rw [trace_mul_cycle, hBB', one_mul]

theorem killing_trace_norm_le {K θ G pairedMatrix π π₀ B invMatrix : SquareMatrix n ℂ} (hMulInv16 : B * invMatrix = 1) (hBB' : invMatrix * B = 1) (hB : Bᴴ * B = -(K * θ))
    (hThetaSq3 : θ * θ = 1) (hThetaMap2 : θᴴ * K = K * θ) (hGK : Gᴴ * K = K * pairedMatrix)
    (hp1 : π * π = π) (hp2 : πᴴ * K = K * π) (hp3 : θ * π = π ∨ θ * π = -π)
    (hIdem11 : π₀ * π₀ = π₀) (hAdjComm : π₀ᴴ * K = K * π₀) (hq3 : θ * π₀ = π₀ ∨ θ * π₀ = -π₀) :
    ‖trace (π * G * π₀ * pairedMatrix)‖ ≤ (trace (θ * pairedMatrix * θ * G)).re ∧ (trace (π * G * π₀ * pairedMatrix) = 0 → π * G * π₀ = 0) := by
  have htBound2 : (B * θ * invMatrix)ᴴ = B * θ * invMatrix := conjTranspose_conj_eq hMulInv16 hB (by linear_combination (norm := noncomm_ring) -(hThetaMap2 * θ))
  have hAdjEq : (B * G * invMatrix)ᴴ = B * (θ * pairedMatrix * θ) * invMatrix :=
    conjTranspose_conj_eq hMulInv16 hB (by linear_combination (norm := noncomm_ring) -(hGK * θ) + K * hThetaSq3 * pairedMatrix * θ)
  obtain ⟨hBlockA, hBlockB, hBlockC⟩ := conj_projector_hermitian_idem hMulInv16 hBB' hB hThetaMap2 htBound2 hp1 hp2 hp3
  obtain ⟨hBlockQA, hCoreInput5, hBlockQC⟩ := conj_projector_hermitian_idem hMulInv16 hBB' hB hThetaMap2 htBound2 hIdem11 hAdjComm hq3
  have htInvol : (B * θ * invMatrix) * (B * θ * invMatrix) = 1 := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * θ * invMatrix + B * hThetaSq3 * invMatrix + hMulInv16
  have hN : (B * G * invMatrix)ᴴ = (B * θ * invMatrix) * (B * pairedMatrix * invMatrix) * (B * θ * invMatrix) := by
    rw [hAdjEq]
    linear_combination (norm := noncomm_ring) -(B * θ * hBB' * pairedMatrix * invMatrix * B * θ * invMatrix) - B * θ * pairedMatrix * hBB' * θ * invMatrix
  have core := trace_proj_norm_le_re htInvol hN hBlockA hBlockB hBlockQA hCoreInput5 (hBlockC.imp (·.1) (·.1)) (hBlockQC.imp (·.2) (·.2))
  have e1 : (B * π * invMatrix) * (B * G * invMatrix) * (B * π₀ * invMatrix) * (B * pairedMatrix * invMatrix) = B * (π * G * π₀ * pairedMatrix) * invMatrix := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (invMatrix * B) * π₀ * (invMatrix * B) * pairedMatrix * invMatrix +
      B * π * G * hBB' * π₀ * (invMatrix * B) * pairedMatrix * invMatrix + B * π * G * π₀ * hBB' * pairedMatrix * invMatrix
  have e2 : (B * θ * invMatrix) * (B * pairedMatrix * invMatrix) * (B * θ * invMatrix) * (B * G * invMatrix) = B * (θ * pairedMatrix * θ * G) * invMatrix := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * pairedMatrix * (invMatrix * B) * θ * (invMatrix * B) * G * invMatrix +
      B * θ * pairedMatrix * hBB' * θ * (invMatrix * B) * G * invMatrix + B * θ * pairedMatrix * θ * hBB' * G * invMatrix
  have hProdEq : (B * π * invMatrix) * (B * G * invMatrix) * (B * π₀ * invMatrix) = B * (π * G * π₀) * invMatrix := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (invMatrix * B) * π₀ * invMatrix + B * π * G * hBB' * π₀ * invMatrix
  rw [e1, trace_conj_eq hBB', e2, trace_conj_eq hBB'] at core
  refine ⟨core.1, fun z => ?_⟩
  have h0 := core.2 z
  rw [hProdEq] at h0
  linear_combination (norm := noncomm_ring) invMatrix * h0 * B - hBB' * (π * G * π₀) * (invMatrix * B) - (π * G * π₀) * hBB'

theorem map_real_mul {A B : SquareMatrix n ℝ} : (A * B).map ((↑) : ℝ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Complex.ofRealHom)
theorem map_rat_mul3 {A B : SquareMatrix n ℚ} : (A * B).map ((↑) : ℚ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem conjTranspose_map_real (A : SquareMatrix n ℝ) : (A.map ((↑) : ℝ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
theorem conjTranspose_map_rat (A : SquareMatrix n ℚ) : (A.map ((↑) : ℚ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
end

theorem transcendental_ratio_disc_variation : transcendentalRatioDiscVariation := by
  intro D g π π₀ θ x hx hg hθ hπ
  dsimp only
  obtain ⟨h3, hpd⟩ : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hx
  obtain ⟨sqrtMatrix, a0, hS⟩ : ∃ S : SquareMatrix D.n ℝ, Sᵀ = S ∧ S * S = -(killingMatrix2 D.L ℝ * PureShimura2.L.twistMatrix D.L x) :=
    ⟨CFC.sqrt _, (CFC.sqrt_nonneg _).posSemidef.1, CFC.sqrt_mul_sqrt_self _ hpd.posSemidef.nonneg⟩
  obtain ⟨invMatrix2, hRightInv⟩ := (isUnit_of_mul_isUnit_left (x := sqrtMatrix) (y := sqrtMatrix) (by rw [hS]; exact hpd.isUnit)).exists_right_inv
  have hLeftInv := mul_eq_one_comm.1 hRightInv
  have hMapRealComplex : (killingMatrix2 D.L ℝ).map ((↑) : ℝ → ℂ) = killingMatrix2 D.L ℂ := by ext i j; simp [killingMatrix2]
  have hMapRatComplex : (killingMatrix2 D.L ℚ).map ((↑) : ℚ → ℂ) = killingMatrix2 D.L ℂ := by ext i j; simp [killingMatrix2]
  have hSymmComm : (PureShimura2.L.twistMatrix D.L x)ᵀ * killingMatrix2 D.L ℝ = killingMatrix2 D.L ℝ * PureShimura2.L.twistMatrix D.L x := by
    have e := PureShimura2.L.ad_transpose_killing (L := D.L) x
    simp only [PureShimura2.L.twistMatrix, pow_two, transpose_add, transpose_one, transpose_smul, transpose_mul, two_smul]
    linear_combination (norm := noncomm_ring) (ad D.L ℝ x)ᵀ * e + (ad D.L ℝ x)ᵀ * e - e * ad D.L ℝ x - e * ad D.L ℝ x
  have hgg : g.1 * g⁻¹.1 = 1 := Units.mul_inv g
  have hgk := PureShimura2.L.harm.killingMatrix2 hg hgg
  have hMatMulInv : SubdataAndModularForms.hMem8 g.1 * SubdataAndModularForms.hMem8 g⁻¹.1 = 1 := by
    simp only [SubdataAndModularForms.hMem8]
    rw [← map_rat_mul3, hgg]
    exact Matrix.map_one _ (by simp) (by simp)
  have hUnitaryKilling : (SubdataAndModularForms.hMem8 g.1)ᴴ * killingMatrix2 D.L ℂ * SubdataAndModularForms.hMem8 g.1 = killingMatrix2 D.L ℂ := by
    simp only [SubdataAndModularForms.hMem8]
    rw [conjTranspose_map_rat, ← hMapRatComplex, ← map_rat_mul3, ← map_rat_mul3, hgk]
  have hGK : (SubdataAndModularForms.hMem8 g.1)ᴴ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * SubdataAndModularForms.hMem8 g⁻¹.1 := by
    linear_combination (norm := noncomm_ring) -((SubdataAndModularForms.hMem8 g.1)ᴴ * killingMatrix2 D.L ℂ) * hMatMulInv + hUnitaryKilling * SubdataAndModularForms.hMem8 g⁻¹.1
  have hThetaSq3 : θ * θ = 1 := by
    rw [hθ, ← map_real_mul, PureShimura2.L.involution_mul_self h3]
    exact Matrix.map_one _ (by simp) (by simp)
  have hThetaMap2 : θᴴ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * θ := by
    rw [hθ, conjTranspose_map_real, ← hMapRealComplex, ← map_real_mul, ← map_real_mul, hSymmComm]
  have hNegGram : -(killingMatrix2 D.L ℝ * PureShimura2.L.twistMatrix D.L x) = sqrtMatrixᵀ * sqrtMatrix := by rw [a0, hS]
  have hB : (sqrtMatrix.map ((↑) : ℝ → ℂ))ᴴ * sqrtMatrix.map (↑) = -(killingMatrix2 D.L ℂ * θ) := by
    rw [conjTranspose_map_real, ← map_real_mul, ← hNegGram, hθ, ← hMapRealComplex, ← map_real_mul]
    ext i j
    simp
  have hMulInv16 : sqrtMatrix.map ((↑) : ℝ → ℂ) * invMatrix2.map (↑) = 1 := by
    rw [← map_real_mul, hRightInv]
    exact Matrix.map_one _ (by simp) (by simp)
  have hBB' : invMatrix2.map ((↑) : ℝ → ℂ) * sqrtMatrix.map (↑) = 1 := by
    rw [← map_real_mul, hLeftInv]
    exact Matrix.map_one _ (by simp) (by simp)
  have hm : ∀ A : SquareMatrix D.n ℚ, (W.realSquareMatrix A).map ((↑) : ℝ → ℂ) = SubdataAndModularForms.hMem8 A := fun A => by
    ext i j; simp [W.realSquareMatrix, SubdataAndModularForms.hMem8]
  have hTraceEq : ((weightedProductSum D x g : ℝ) : ℂ) = trace (θ * SubdataAndModularForms.hMem8 g⁻¹.1 * θ * SubdataAndModularForms.hMem8 g.1) := by
    rw [hθ, ← hm, ← hm, ← map_real_mul, ← map_real_mul, ← map_real_mul]
    simp [weightedProductSum, Matrix.trace]
  obtain ⟨a1, a2, a3⟩ := hπ π (by simp)
  obtain ⟨hScaledLe, hTagCapacity, hFirstCardLe⟩ := hπ π₀ (by simp)
  have c := killing_trace_norm_le hMulInv16 hBB' hB hThetaSq3 hThetaMap2 hGK a1 a2 a3 hScaledLe hTagCapacity hFirstCardLe
  have e : weightedProductSum D x g = (trace (θ * SubdataAndModularForms.hMem8 g⁻¹.1 * θ * SubdataAndModularForms.hMem8 g.1)).re := by rw [← hTraceEq, Complex.ofReal_re]
  rw [e]
  exact c

end PureShimura2.PadicLevelBounds
