/- Reading edition
Derives bounds for jets and connection data from short row pairings, then combines these
estimates to bound numerators of transformed polynomial coefficients.
-/

import P.SpecialPoints.C.ComplexValueBoundsForJetMatrices
import P.SpecialPoints.G.GenericEvaluationAndFramePairings

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.C.EffectiveBounds2
open Matrix MvPolynomial PureShimura2 PureShimura2.matrixSubring2 PureShimura2.matrixSubring2.P PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight PureShimuraBounds2.K.P
open MatrixGroup (AuxiliaryBounds TorsionExponents AlgNumbers)
open normProduct (GradedPairingData ratMatrixToComplex)
open M (hCrossIntegral FrobeniusNorm AlgRelTransitivity SubFamily GeneralPosition2 PrimeAvoidanceFiniteness BoundedIntegralProps)
variable {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (r1 : AlgRelTransitivity F) {T : AuxiliaryBounds} {m : T.termModel} {R n : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
include g in
theorem ack_le_growth_of_le_nine (k : ℕ) (l : k ≤ 9 := by omega) (x : ℕ) : A k x ≤ F x := aLeM g (n := 1) l x
theorem supported_at_generic_of_exists (h : GeneralPosition2 ξ) {a : complementDigitSum m n} (e : ∃ x, a.Support2 x) : a.Support2 ξ := fun z => e.elim fun x u => u (by
  rw [h (z.trans (map_zero _).symm), map_zero])
variable (ms : M.HasBoundedModelData m R) (p : FrameworkConditions ξ ε) {a : complementDigitSum m n}
include r1 p
theorem value_bound_clear_chart_denominator (i : a.Support2 ξ) {f : T.F} {Φ : T.R} {e k : ℕ} (l : e ≤ F R) (q : T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ)
    (l' : 20 ≤ k := by omega) : (firstRadius ℂ ((scaleOfGrowthBound g ms.1.1).affineLineGrading k) (hCrossIntegral m ξ) (T.ev ξ Φ) → firstRadius ℂ ((scaleOfGrowthBound g ms.1.1).affineLineGrading (k + 1)) (hCrossIntegral m ξ) (ε f)) ∧
      (firstRadius ℂ ((scaleOfGrowthBound g ms.1.1).affineLineGrading k) (hCrossIntegral m ξ) (ε f) → firstRadius ℂ ((scaleOfGrowthBound g ms.1.1).affineLineGrading (k + 1)) (hCrossIntegral m ξ) (T.ev ξ Φ)) := by
  have : levelPowerOperator (scaleOfGrowthBound g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : levelPowerOperator (scaleOfGrowthBound g ms.1.1) e 1 := ⟨l⟩
  have u : ∀ {x}, SubFamily m R x → firstRadius ℂ ((scaleOfGrowthBound g ms.1.1).affineLineGrading k) (hCrossIntegral m ξ) (T.ev ξ x) := fun h =>
    value_bound_scale_mono (i := 1) (value_bound_mono (value_bound_of_polynomial_rep ms.1 h ξ) (ack_le_growth_of_le_nine g 1 (by omega) R))
  have : levelPowerOperator (scaleOfGrowthBound g ms.1.1) (lexKey ℂ (m.κ → ℂ)) 1 := ⟨le_affineLineGrading_of_le _ _ _⟩
  have o := valuation_condition_algebraic_iff p q
  have i' : T.ev ξ (m.z (a.I 0) * m.J a.I) ≠ 0 := i
  rw [map_mul] at o i'
  exact coordWeight (s := scaleOfGrowthBound g ms.1.1) r1 o i' (u (coordinate_polynomial_representation ms.1 (a.I 0))) (u (ms.2 a.I)) l'
theorem jet_and_structure_bounds_of_pairings (kl : realizedFrameIdentities) (gatherAt : genericDerivativeBound F) {D : Datum2} {K : scaleFactor5.LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {ψ : T.F →+* μ.M} {c : matrixSubring2.FiniteCoords μ n} (i : a.Support2 ξ) {N : ℕ} (l : N ≤ R)
    (γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = blockMinGram c w b w' b' ∧ firstRadius ℂ ((scaleOfGrowthBound g ms.1.1).affineLineGrading 30) (hCrossIntegral m ξ) (ε f))
    {L : Subring T.F} {P : isChartPlace L N n} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ok : P.withinBounds) (hs : a.Has2 P)
    (re : Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i))) (bs : ∀ i, (w i).length ≤ 2 ∧ P.jets (w i) (b i) = Pi.single i 1) :
    (∀ u e i, u.length ≤ 3 → firstRadius ℂ ((scaleOfGrowthBound g ms.1.1).affineLineGrading 32) (hCrossIntegral m ξ) (ε (P.jets u e i))) ∧
      (∀ i j k, firstRadius ℂ ((scaleOfGrowthBound g ms.1.1).affineLineGrading 32) (hCrossIntegral m ξ) (ε (P.Γ i j k))) ∧ ∀ j i k, firstRadius ℂ ((scaleOfGrowthBound g ms.1.1).affineLineGrading 37) (hCrossIntegral m ξ) (ε (P.c j i k)) := by
  have : levelPowerOperator (scaleOfGrowthBound g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : levelPowerOperator (scaleOfGrowthBound g ms.1.1) (lexKey ℂ (m.κ → ℂ)) 1 := ⟨le_affineLineGrading_of_le _ _ _⟩
  have : levelPowerOperator (scaleOfGrowthBound g ms.1.1) N 0 := ⟨l⟩
  have : levelPowerOperator (scaleOfGrowthBound g ms.1.1) n 0 := ⟨a.hn.trans_le ms.1.2.2.2.1⟩
  have := everyAtom.complex_equivalence_extension.scaleOfGrowthBound g ms.1.1
  obtain ⟨hKlFirst, hKAddTwo⟩ := kl D K μ n c N L P _ _ re
  have hBsLe := fun i => (bs i).1.trans (Nat.le_succ 2)
  choose γ h1 h2 using fun u e (h : List.length u ≤ 3) j => γ u e (w j) (b j) h (hBsLe j)
  have y : (of fun i j => γ (w i) (b i) (hBsLe i) j) * (of fun i j => ((P.c i * P.c j).trace : T.F)) = 1 :=
    Matrix.map_injective ψ.injective (by
      show Matrix.map _ ψ = Matrix.map _ ψ
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero ψ) (map_one ψ), ← hKlFirst]
      exact congrArg (· * _) (Matrix.ext fun i j => (h1 _ _ _ _).trans (blockMinGram_eq c w w b b i j).symm))
  have y' := congrArg (Matrix.map · ε) y
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero ε) (map_one ε)] at y'
  have hj : ∀ u e i, u.length ≤ 3 → firstRadius ℂ ((scaleOfGrowthBound g ms.1.1).affineLineGrading 32) (hCrossIntegral m ξ) (ε (P.jets u e i)) := fun u e i h =>
    algebraic_over_coords_of_vec_mul_eq (s := scaleOfGrowthBound g ms.1.1) r1 (ack_le_growth_of_le_nine g 2) (r := fun i => ε (P.jets u e i)) (v := fun j => ε (γ u e h j)) (funext fun j => by
      have : ∑ i, (P.jets u e i : T.F) * γ (w i) (b i) (hBsLe i) j = γ u e h j := ψ.injective (by
        rw [h1, blockMinGram, ← realized_jet_row_eq re, ← dotProduct_mulVec]
        simp only [map_sum, map_mul, h1]
        rfl)
      rw [← this]
      simp only [map_sum, map_mul]
      rfl) y' (fun i j => h2 _ _ _ _) (fun j => h2 _ _ _ _) i
  refine ⟨hj, minimalBreakpoints (s := scaleOfGrowthBound g ms.1.1) r1 ok (ε.comp L.subtype) bs (fun k j x h => ?_) hj fun b j k =>
    (ψ.injective.comp Subtype.val_injective) (hKAddTwo b j k)⟩
  rw [Sc.succ_of_scale_by_q, RingHom.comp_apply, Subring.subtype_apply, (hs j).2]
  exact gatherAt T m _ (model_bound_mono2 ms.1 ((scaleOfGrowthBound g ms.1.1).up (i := 0))) ξ ε p n a j x i h
omit p
include g
theorem bounded_transform_numerators_of_inputs (fr : LocalStructureStatement) (gb : existsNormalizedJetFrame) (kl : realizedFrameIdentities) (no : PrimeAvoidanceFiniteness F) (en : BoundedIntegralProps F) (gatherAt : genericDerivativeBound F) (selectByKeyOrder : ShortRowPairingAndTransformRepresentations F) (hFirstCond : boundedPairingNumerators F) : boundedTransformNumerators (hxPolar F) :=
    fun T D o C m is R s E₀ K μ ψ a c hTraceInput hTracePairing hIgnore ex hc hr l H ν 𝒬 sh w b hw Q hQ e => by
  have ms := hTraceInput.2.1
  obtain ⟨f, ⟨e', he, Φ, fx, -, dg, q⟩, hf⟩ := selectByKeyOrder.2 T D o C m is R s E₀ K μ ψ a c hTraceInput hTracePairing hIgnore ex hc hr l H ν 𝒬 sh w b hw Q hQ e
  refine ⟨f, ⟨e', he.trans ((scaleOfGrowthBound g ms.1.1).up (i := 1) (j := 99)), Φ, fx, ?_, dg, q⟩, hf⟩
  obtain ⟨ξ, hXi⟩ := (no T m R ms.1).2.1
  obtain ⟨ε, p⟩ := fourPermutations hXi
  have i := supported_at_generic_of_exists hXi ex
  have r := hr ξ i
  have up := fun k => model_bound_mono2 ms.1 ((scaleOfGrowthBound g ms.1.1).up (i := 0) (j := k))
  have γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = blockMinGram c w b w' b' ∧ firstRadius ℂ ((scaleOfGrowthBound g ms.1.1).affineLineGrading 30) (hCrossIntegral m ξ) (ε f) :=
    fun w b w' b' h h' => by
      obtain ⟨f, h, e, he, Φ, -, sp, -, q⟩ := hFirstCond T D o C m is R s E₀ K μ ψ a c hTraceInput hTracePairing hIgnore ex hc hr w b w' b' h h'
      exact ⟨f, h, (value_bound_clear_chart_denominator g r1 ms p i he q).1 (value_bound_scale_mono (i := 2) (value_bound_mono (value_bound_of_polynomial_rep (up 1) sp ξ) (ack_le_growth_of_le_nine g 1 (by omega) _)))⟩
  obtain ⟨P, w₀, b₀, ok, hs, re, -, bs⟩ := gb T D o m K μ ψ _ a c ξ (regularSubring T m.Γ ξ) hIgnore hc hr i (fun _ => Iff.rfl) s E₀ hTracePairing
  have cs := (jet_and_structure_bounds_of_pairings g r1 ms p kl gatherAt i sh.sz.1.1 γ ok hs re fun i => ⟨(bs i).1, (bs i).2.1⟩).2.2
  have hValXi := fun f => (hIgnore.val ξ f _).1 (p.2 f)
  obtain ⟨-, ⟨g₀, k, mk, gi, hGInv⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh.toTaggedSlotIndex hTracePairing K μ c _ P _ _ _ (ε.comp (Subring.subtype _)) ok re r fun f => hValXi f
  obtain ⟨⟨c₀, hCZeroSpec⟩, ⟨𝒟, hDSpec⟩, -⟩ := sh.inv
  replace hCZeroSpec := fun g => (hCZeroSpec ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c₀.factorial_ne_zero)⟩ g).1
  have ev : ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), entrywiseSpecializes μ (o.pr ξ) (of fun i => c.row (w i) (b i))
    ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ))) := fun w b i j => ⟨row_mem2 r _ _ _, rfl⟩
  have hInvRel : entrywiseSpecializes μ (o.pr ξ) (killingMatrix2 D.L μ.M)⁻¹ (killingMatrix2 D.L ℂ)⁻¹ := by
    rw [show killingMatrix2 D.L μ.M = (killingMatrix2 D.L ℂ).map (algebraMap ℂ μ.M) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℂ μ.M) _).symm, matrix_map_inv]
    exact .const r.1 _
  have hRowRel : entrywiseSpecializes μ (o.pr ξ) (of fun i => c.row (w i) (b i))ᵀ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ)))ᵀ := fun i j => ev w b j i
  have e1 := val_coeff_linear_substitution r.1 (((entrywiseSpecializes.const r.1 E₀).mul r.1 hInvRel).mul r.1 hRowRel) Q e
  have e2 := ((ev w₀ b₀).mul r.1 hInvRel).mul r.1 hRowRel
  rw [← hf, (hValXi f).2, ← substPoly_map_id, ← ((hCZeroSpec k).1 mk).2 Q hQ, ← substPoly_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hGInv, Matrix.mul_assoc g₀,
    Matrix.mul_assoc g₀] at e1
  have : levelPowerOperator (scaleOfGrowthBound g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : levelPowerOperator (scaleOfGrowthBound g ms.1.1) (lexKey ℂ (m.κ → ℂ)) 1 := ⟨le_affineLineGrading_of_le _ _ _⟩
  have : levelPowerOperator (scaleOfGrowthBound g ms.1.1) s.N 0 := ⟨sh.sz.1.1⟩
  have : BoxRow (scaleOfGrowthBound g ms.1.1) s.L 0 := ⟨sh.sz.1⟩
  have : levelPowerOperator (scaleOfGrowthBound g ms.1.1) e' 1 := ⟨he⟩
  have : levelPowerOperator (scaleOfGrowthBound g ms.1.1) T.k 0 := ⟨ms.1.2.2.2.2.1⟩
  have : levelPowerOperator (scaleOfGrowthBound g ms.1.1) T.n 0 := ⟨ms.1.2.2.2.1⟩
  have := everyAtom.complex_equivalence_extension.scaleOfGrowthBound g ms.1.1
  have z := val (s := scaleOfGrowthBound g ms.1.1) (a := hCrossIntegral m ξ) r1 (ack_le_growth_of_le_nine g 2) (sh.sz.2.2.2.2 Q hQ) (eq_zero_of_zsmul_eq_zero ms.1.1) 𝒟 (fun h u => by
    obtain ⟨δ, d, k, mk, t⟩ := hDSpec h (sh.standard_statement.1 ▸ u)
    exact ⟨δ, d, k, ((hCZeroSpec k).1 mk).2 Q hQ, t⟩) gi.1 gi.2.1 (fun j i k => value_bound_scale_mono (cs j i k)) (fun i j => by
      obtain ⟨f, h, t⟩ := γ (w₀ i) (b₀ i) (w j) (b j) ((bs i).1.trans (Nat.le_succ 2)) ((hw j).trans (Nat.le_succ 2))
      exact (((hValXi f).2.symm.trans (congrArg _ (h.trans (blockMinGram_eq c w₀ w b₀ b i j).symm))).trans (e2 i j).2) ▸ value_bound_scale_mono t) e
  rw [← e1] at z
  have hEnFirst := (en T m _ (up 63) Φ).1 ξ hXi ((value_bound_clear_chart_denominator g r1 ms p i he q).2 z)
  have hEnSecond := ((en T m _ (up 64) Φ).2 (by rw [Sc.succ_of_scale_by_q]; exact hEnFirst)).2.2.1 _ (le_affineLineGrading_of_le _ _ _) dg fx
  exact polynomial_representation_mono hEnSecond (((scaleOfGrowthBound g ms.1.1).succ_of_scale_by_q 64).ge.trans ((scaleOfGrowthBound g ms.1.1).up (j := 99)))
end PureShimuraBounds2.C.EffectiveBounds2
