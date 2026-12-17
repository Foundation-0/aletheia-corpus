/- Reading edition
Establishes level three invariance of represented function values and combines frame
identities, row transitions and reconstruction to bound numerators of short jet pairings.
-/

import P.SpecialPoints.S.ShortJetIndexingAndReconstruction
import P.SpecialPoints.S.ShortJetPairingNumeratorControl

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.C.J
open Matrix PureShimura2 PureShimura2.matrixSubring2
open K (scaleOfGrowthBound)
open MatrixGroup (AuxiliaryBounds TorsionExponents Is)
open M (hCrossIntegral SubFamily)
theorem fixed_by_level_three_of_val (lv : PureShimura2.F.CanonicalHeights2) {T : AuxiliaryBounds} {D : Datum2} {o : TorsionExponents T D} {C : D.ThetaFamilyData} {m : T.termModel} (is : Is o 1 C 3 m) {K : scaleFactor5.LocalAlgebraicChart D} {μ : DifferentialFieldModel K}
    {ψ : T.F →+* μ.M} (hIgnore : hasSplitHeight μ o m ψ) {x : T.X} (f : T.F) (z : ℂ) (h : Val m.Γ x f z) : fixedByLevelThree (ψ f) := fun γ hγ π p => by
  have k : ∀ γ ∈ D.level2 3, D.Hom D (castMap2 γ) := fun γ h => ((lv D 3).2 γ (((lv D 3).1 γ).1 h).1).2.2
  obtain ⟨g, e⟩ := (o.inj.2 (castMap2 γ)).2 ⟨1, one_pos, k γ hγ, castMap2 γ⁻¹, k _ (inv_mem hγ), (L.cast_integral_matrix_inv_products γ).2, (L.cast_integral_matrix_inv_products γ).1,
    fun i j => ⟨by simp [castMap2], by simp [castMap2]⟩⟩
  exact P.automorphism_fixes_image hIgnore discrete_value_height_bounds_holds ((is.level2 g).2 ⟨γ, hγ, by rw [Matrix.one_mul, Matrix.mul_one, e]; rfl⟩) (e ▸ p) h
theorem bounded_pairing_numerators_of_inputs {F : ℕ → ℕ} (H : GenericDerivativeAndHeightInputs F) (lv : PureShimura2.F.CanonicalHeights2) (noether_normalization2 : M.PrimeAvoidanceFiniteness F) (en : M.BoundedIntegralProps F) (assemble_differential_row_bounds : ShortRowPairingAndTransformRepresentations F) (ackermannBound2 : boundedRowTransition F) (jet_row_reconstruction_of_inputs : jetRowReconstruction) (gb : existsNormalizedJetFrame)
    (kl : realizedFrameIdentities) : boundedPairingNumerators (hxPolar F) := by
  rintro T D o C m is R s E₀ K μ ψ a c scaleChain adjugateTracePairing hIgnore ⟨x₁, hx₁⟩ hc hMulZero v e v' e' l₁ l₂
  obtain ⟨down, ms, x, g, hNormSq, xs, hOrbit⟩ := id scaleChain
  obtain ⟨f, hf, hfBound⟩ := assemble_differential_row_bounds.1 T D o C m is R s E₀ K μ ψ a c scaleChain adjugateTracePairing hIgnore ⟨x₁, hx₁⟩ hc hMulZero v e v' e' l₁ l₂
  obtain ⟨a₀, hx⟩ := ((discrete_value_height_bounds_holds T).2.2 m s.m).1 a.hn x
  obtain ⟨c₀, hc₀, hPointInput⟩ := hIgnore.co _ a₀
  obtain ⟨Q, w, b, ok, hRecord, re, -, hw⟩ := gb T D o m K μ ψ _ a₀ c₀ x (regularSubring T m.Γ x) hIgnore hc₀ hPointInput hx (fun _ => mem_regularSubring_iff) s E₀ adjugateTracePairing
  obtain ⟨ξ, hξ⟩ := (noether_normalization2 T m R ms.1).2.1
  obtain ⟨ε, gp⟩ := exists_framework_of_general_position hξ
  obtain ⟨π, pb, hPull⟩ := exists_field_action_val_compat T g
  obtain ⟨π', pl, hLocalInput⟩ := hIgnore.pull g π pb
  have hFixed : a₀.Support2 ξ := one_smul T.G ξ ▸ supported_on_smul a₀ hξ hx 1
  obtain ⟨κ, hKappaAlg, hKappaVal, hκ⟩ := ackermannBound2 T m R ms.1 ξ ε gp D o K μ ψ _ a₀ a₀ c₀ c₀ g π' hIgnore
    (fun b => ⟨(hc₀ b).1, (hc₀ b).1, fun f => ⟨(hc₀ b).2 f, (hc₀ b).2 f⟩⟩) pl hOrbit hFixed hFixed
  choose j hj using fun (u : LatticeExpression s.m) k => assemble_differential_row_bounds.1 T D o C m is R s E₀ K μ ψ a₀ c₀ scaleChain adjugateTracePairing hIgnore ⟨x, hx⟩ hc₀ hPointInput (dyadicScale u) u.2 (w k) (b k)
    ((List.length_filterMap_le _ _).trans_eq List.length_ofFn) (Nat.le_succ_of_le (hw k).1)
  obtain ⟨p, hp, hpProp⟩ := exists_polynomial_coord_evaluation (ms.2 a₀.I)
  have l : R ≤ F R := (AlgebraicHeight.le_ack_iterate2 9 R).trans (H.g.le R)
  have hNLeR : s.N ≤ R := (adjugateTracePairing.2.1.1.ge.trans (rank_le_width E₀)).trans down
  have hFixedG : a₀.Support2 (g • x) := by
    obtain ⟨t, e⟩ := (o.im.2 x (g • x)).1 ((o.eqv g x).trans hNormSq.1).symm
    rw [complementDigitSum.Support2, e, homogeneous_iff.1 (coord_mul_jacobian_degree_bound a₀)]
    exact mul_ne_zero (pow_ne_zero _ t.ne_zero) hx
  have iso : D.EquivariantBasisChanges D (o.mat g) := by
    obtain ⟨d, -, hom, β, -, -, e1, -⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    exact ⟨P.rank_eq_of_right_inverse e1, rfl, hom⟩
  have hw' := fun i => And.intro (hw i).1 (hw i).2.1
  have r := small H hIgnore hc₀ pl hLocalInput (j := of j) jet_row_reconstruction_of_inputs (frobenius_norm_mono ms.1 l) (hNLeR.trans l) gp iso hNormSq (hPointInput x hx) hx (fixed_by_level_three_of_val lv is hIgnore) pb hPull
    (fun j => (hp j).imp fun _ h => ⟨AlgebraicHeight.permutation_expansion_mono h.1 l, h.2⟩) hpProp (fun j => AlgebraicHeight.alg_bound_mono (xs j) l)
    (algebraic_over_coords_pi.2 fun i => ((en T m R ms.1 _).2 (coordinate_monic_relation_bound (PureShimuraBounds2.K.P.eq_zero_of_zsmul_eq_zero ms.1.1) i)).1 ξ)
    (algebraic_over_coords_pi.2 fun i => (congrArg _ ((ev_rho_eq_ev_inv_smul g⁻¹ (m.z i) ξ).trans (by rw [inv_inv]; rfl))).mp (((en T m R ms.1 _).2 (hOrbit i)).1 ξ))
    ok re hw' (Y := of fun i j => (Q.c i * Q.c j).trace) (kl D K μ _ c₀ _ _ Q _ _ re).1 hj hKappaAlg (hKappaVal x hx hFixedG) hκ
  have u := (scaleOfGrowthBound H.g (frobenius_norm_mono ms.1 l).1).up (Nat.zero_le 28)
  have t := GenericValueBounds.coordinateTail H.g H.r1 en H.gatherAt ackermannBound2 kl ⟨frobenius_norm_mono ms.1 (l.trans u), fun I => (ms.2 I).imp fun _ h =>
    ⟨AlgebraicHeight.permutation_expansion_mono h.1 (l.trans u), h.2⟩⟩ hIgnore gp hc₀ hc hFixed (one_smul T.G ξ ▸ supported_on_smul a hξ hx₁ 1) ((hNLeR.trans l).trans u) ok hRecord re hw' r l₁ l₂ hf
    (hfBound.imp fun _ h => ⟨h.1.trans u, h.2⟩)
  have z : F^[50] ((scaleOfGrowthBound H.g (frobenius_norm_mono ms.1 l).1).affineLineGrading 28) ≤ hxPolar F R :=
    (Function.iterate_add_apply F 50 29 R).ge.trans ((scaleOfGrowthBound H.g ms.1.1).up (i := 50 + 29) (j := 99))
  obtain ⟨d, le, Φ, fx, ⟨P', p1, p2⟩, q⟩ := t
  exact ⟨f, hf, d, le.trans z, Φ, fx, ⟨P', AlgebraicHeight.permutation_expansion_mono p1 z, p2⟩, q⟩
end PureShimuraBounds2.C.J
