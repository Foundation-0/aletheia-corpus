/- Reading edition
Proves every rational matrix has a clearing denominator, denominators behave under sums,
alternating pairings and traces, and establishes algebraic identities and congruences for
the alternating bilinear form used in split data transport.
-/

import P.MixedShimura.P.ParabolicBlocksAndProjectorActions
import P.MixedShimura.R.RationalDenominatorBounds
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_base_change_iff_forall_linear_map mem_of_cast_mem_span commutator_mem_span lieOfPredicate commutator_mem mem_normalizer_iff3 tailIndicator lowProjection pp IsSymplecticLieWithLowScalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem exists_denominator {m n : Type} [Fintype m] [Fintype n] (α : Matrix m n ℚ) : ∃ q, Lower2 q α :=
  ⟨∏ p : m × n, (α p.1 p.2).den, lower_iff_exists_int_entries.2 ⟨Finset.prod_pos fun _ _ => Rat.den_pos _, fun i j => by
    obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun p : m × n => (α p.1 p.2).den) (Finset.mem_univ (i, j))
    exact ⟨c * (α i j).num, by rw [e]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩⟩⟩
theorem Lower2.add {m n : Type} {D : ℕ} {α β : Matrix m n ℚ} (h : Lower2 D α) (h' : Lower2 D β) : Lower2 D (α + β) := by
  simpa using h.sub2 h'.neg2
theorem Lower2.scaledBoxBudget {a b : ℕ} {p q : MixedShimura2.IsPowerProductForm g r ℚ} (h : Lower2 a p) (h' : Lower2 b q) : Lower2 (a * b) (alternatingPairing ℚ p q) :=
  (((h'.translateWitt.mul denom_J).mul h).of_dvd2 (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩).sub2
    (((h.translateWitt.mul denom_J).mul h').of_dvd2 (Nat.mul_pos h.1 h'.1) ⟨1, by ring⟩)
theorem Lower2.trace {a : ℕ} {Y : ReducedFourVertexData r ℚ} (h : Lower2 a Y) (χ : ReducedFourVertexData r ℤ) :
    ∃ z : ℤ, (z : ℚ) = a * (χ.map (Int.cast : ℤ → ℚ) * Y).trace := by
  obtain ⟨-, A, e⟩ := h
  refine ⟨(χ * A).trace, (map_trace_mul (Int.castRingHom ℚ) χ A).trans ?_⟩
  erw [e]
  rw [Matrix.mul_smul, trace_smul]; rfl
theorem map_altBilinear {K : Type} [Field K] [CharZero K] (p q : MixedShimura2.IsPowerProductForm g r ℚ) : cast2 K (alternatingPairing ℚ p q) = alternatingPairing K (cast2 K p) (cast2 K q) :=
  altForm_map (Rat.castHom K) p q

theorem pair_congruence_of_projector_compat (E : Ext) {σ : ℂ ≃+* ℂ} {T T' : CoordinateFamily (g + r)} {u} (mm : GaloisThetaTransport2 σ T T' u) {𝔨 B L} (t : IsSplitGadget 𝔨 B L)
    (ad : MixedShimura2.IsAdmissibleExtension (mk true 𝔨 B L) T) {D : ℕ} {P P' : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ} (pp : P * P = (D : ℤ) • P)
    (hB : ∀ w, w ∈ B ↔ IsTrivialOn D P w) (hP : ∀ N : ℕ, 0 < N → uniformHeightOrSubspace.placeDividesInt N (rowSchedule (Fin r) (castBlock (u N)) * P - P' * rowSchedule (Fin r) (castBlock (u N))))
    (D_one_pos : 0 < D) : (∀ χ : ReducedFourVertexData r ℤ, (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) → ∀ x y, IsTrivialOn D P' x → IsTrivialOn D P' y →
      (χ.map (Int.cast : ℤ → ℚ) * alternatingPairing ℚ x y).trace = 0) ∧ ∀ (c : ℤ) v X, toSubmodule2 (c : ℚ) 0 v X ∈ specialHull ⊥ T' → ∀ N : ℕ, 0 < N →
      ∃ (b z : MixedShimura2.IsPowerProductForm g r ℚ) (n : ReducedFourVertexData r ℚ), Lower2 1 b ∧ Lower2 1 z ∧ Lower2 1 n ∧
        (D : ℚ) • (v - (c : ℚ) • b) - blockMatrixAction (P'.map (Int.castRingHom ℚ)) (v - (c : ℚ) • b) = (N : ℚ) • z ∧ ∀ χ : ReducedFourVertexData r ℤ,
        (∀ S ∈ L, (χ.map (Int.cast : ℤ → ℚ) * S).trace = 0) →
          ∃ s : ℤ, (χ.map (Int.cast : ℤ → ℚ) * (X + alternatingPairing ℚ v b - (c : ℚ) • n)).trace = (N : ℚ) * (s : ℚ) := by
  have k := exists_projector_and_trace_congruences E mm t ad pp hB hP
  let ψ := Int.castRingHom ℚ
  refine ⟨fun χ h x y hx hy => ?_, fun c v X h N hPos13 => ?_⟩
  · obtain ⟨a, a0, x', ex⟩ := exists_denominator x
    obtain ⟨b, hB2, y', hYEq⟩ := exists_denominator y
    have z : ψ (χ * altForm (blockMatrixAction P' x') (blockMatrixAction P' y')).trace = 0 :=
      eq_zero_of_forall_dvd3 fun N hPos13 => ((k N hPos13).1 χ h x' y').imp fun s e => by rw [e]; simp
    rw [map_trace_mul, altForm_map, projectorAction_map, projectorAction_map, show x'.map ψ = _ from ex, show y'.map ψ = _ from hYEq, map_smul, map_smul,
      fixed_iff_projectorAction_eq_smul.1 hx, fixed_iff_projectorAction_eq_smul.1 hy] at z
    change (_ * alternatingPairing ℚ _ _).trace = 0 at z
    simp only [map_smul, LinearMap.smul_apply, Matrix.mul_smul, trace_smul, smul_eq_zero, Nat.cast_eq_zero, a0.ne', hB2.ne',
      D_one_pos.ne', false_or] at z
    exact z
  obtain ⟨a, ha⟩ := exists_denominator v
  obtain ⟨a', ha'⟩ := exists_denominator X
  obtain ⟨q0, V, hDecomp35⟩ := ha.up ha'.1
  obtain ⟨-, X', hXEq11⟩ := ha'.of_dvd2 q0 (dvd_mul_left _ _)
  generalize a * a' = q at q0 hDecomp35 hXEq11
  replace hDecomp35 : V.map ψ = _ := hDecomp35
  replace hXEq11 : X'.map ψ = _ := hXEq11
  have hqNe6 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have qc : ψ (q * c) = q * c := by simp
  obtain ⟨-, b, n, k⟩ := k (q * N) (Nat.mul_pos q0 hPos13)
  obtain ⟨hQFirst, hQSecond⟩ := k (q * c) V X' (by
    have := (specialHull ⊥ T').smul_mem (q : ℚ) h
    rw [smul_to_submodule _ _ _ _ _ E.zero_add_shift_eq_mixed_add_zero.1, smul_zero] at this
    rwa [show intToRat (parabolicElement _ V X') = toSubmodule2 _ 0 _ _ from parabolicElement_map ψ _ V X', hDecomp35, hXEq11, qc])
  choose z hz using hQFirst
  refine ⟨b.map ψ, (of z).map ψ, n.map ψ, Lower2.int _, Lower2.int _, Lower2.int _, smul_right_injective _ hqNe6 ?_,
    fun χ h => (hQSecond χ h).imp fun s e => mul_left_cancel₀ hqNe6 ?_⟩
  · have := congrArg (·.map ψ) (show _ = ((q * N : ℕ) : ℤ) • of z from Matrix.ext hz)
    have e1 : (V - ((q : ℤ) * c) • b).map ψ = (q : ℚ) • (v - (c : ℚ) • b.map ψ) := by
      rw [Matrix.map_sub _ (map_sub ψ), map_matrix_smul, hDecomp35, qc, smul_sub, smul_smul]
    clear * - this e1
    beta_reduce at this
    rwa [Matrix.map_sub _ (map_sub ψ), map_matrix_smul, projectorAction_map, e1, map_matrix_smul, map_natCast, map_natCast, map_smul, smul_comm,
      ← smul_sub, Nat.cast_mul, mul_smul] at this
  · have := congrArg ψ e
    clear * - this hDecomp35 hXEq11 qc
    rw [map_trace_mul, Matrix.map_sub _ (map_sub ψ), Matrix.map_add _ (map_add ψ), map_matrix_smul, altForm_map, hDecomp35, hXEq11, qc] at this
    change (_ * (_ + alternatingPairing ℚ _ _ - _)).trace = _ at this
    rw [map_smul, LinearMap.smul_apply, mul_smul, ← smul_add, ← smul_sub, Matrix.mul_smul, trace_smul] at this
    exact this.trans (by simp [mul_assoc])

theorem rearrange {b v w z b₁ v₁ : MixedShimura2.IsPowerProductForm g r ℚ} {x y : ℚ} (h : b = w - x • y • z + b₁) (e : v - v₁ = w) (S n : ReducedFourVertexData r ℚ) :
    S + alternatingPairing ℚ v w = (S + alternatingPairing ℚ v b - n) + (n + x • alternatingPairing ℚ (y • v) z - alternatingPairing ℚ w b₁) - alternatingPairing ℚ v₁ b₁ := by
  rw [h, ← e]
  simp only [map_add, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply]
  abel
theorem rearrange_rules {p w v₁ : MixedShimura2.IsPowerProductForm g r ℚ} {s X c : ReducedFourVertexData r ℚ} {v : MixedShimura2.IsPowerProductForm g r ℝ} (e : -p - v₁ = w)
    (hXEq11 : -((2 : ℚ) • s) + alternatingPairing ℚ (-p) w = X) : local_rules (realMatrix (-c) + (2 : ℝ)⁻¹ • alternatingPairing ℝ (cast2 ℝ (-w)) v) =
      local_rules (realMatrix s + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix p) v) + local_rules (cast2 ℝ ((2 : ℚ)⁻¹ • X - c) + (2 : ℝ)⁻¹ • alternatingPairing ℝ (cast2 ℝ v₁) (v + cast2 ℝ (-w))) := by
  have hReplaceNeg : ∀ {m n : Type} (a : Matrix m n ℚ), cast2 ℝ (-a) = -cast2 ℝ a := fun a => by ext; simp
  rw [local_rules, local_rules, local_rules, ← Matrix.map_add _ ofReal_add, ← hXEq11, show v₁ = -p - w by rw [← e]; abel]
  congr 1
  change cast2 ℝ _ + _ = cast2 ℝ s + _ • alternatingPairing ℝ (cast2 ℝ p) _ + _
  simp only [Special2.G.cast_sub2, Special2.G.cast_add6, Special2.G.cast_smul3, map_altBilinear, hReplaceNeg, map_add, map_sub, map_neg, LinearMap.sub_apply,
    LinearMap.neg_apply, alternating_pairing_self, Rat.cast_inv, Rat.cast_ofNat]
  module

theorem split_data_transport_reduction_proof : SplitDataTransportReduction := by
  intro E hO hR hS hK g r
  obtain ⟨cO, hO⟩ := hO r
  obtain ⟨cR, hR⟩ := hR g r
  obtain ⟨cS, hS⟩ := hS g r
  have b1 := uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.id2.pow cR
  have b2 := ((uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const 2).mul (uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.id2.pow cO)).mul (b1.mul b1)
  obtain ⟨c, hc⟩ := ((((uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const 2).mul b2).mul b2).add ((b1.add (uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const 2)).pow cS)).add uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.id2
  clear b1 b2
  refine ⟨c, fun σ T T' u Y 𝔨 B L mm t ad => ?_⟩
  replace hc := hc (Y + 2) (by omega)
  beta_reduce at hc
  obtain ⟨m1, -, -, -, hShiftAux, hShiftCompat, hShiftSpec⟩ := E.zero_add_shift_eq_mixed_add_zero
  obtain ⟨D₀, χ, hDZeroSpec, hDZeroBound, hχ, ho⟩ := hO L Y t.1.2.1 t.2.2.2
  obtain ⟨D, P, hP2, pj, hB⟩ := hR (tau2 T) mm.src.2 B Y t.2.2.1 fun w h => span_induction_cast (U := 𝔨.toSubmodule)
    (mulRightLinearMap _ ℝ (realMatrix w)) _ (fun a x => by
      have := rat_cast_mem_base_change (K := ℝ) (t.1.2.2.1 a x w h)
      rwa [Special2.G.cast_mul5] at this) _ (((hShiftSpec g r T mm.src).2.1 _ _ _ t.1).1.1 ad).1.2.2
  obtain ⟨P', pj', hP⟩ := hK g r σ _ _ _ D P mm.pure pj
  obtain ⟨γ, hGamma, B', hBSpec, st, s1, s2, hB'⟩ := hS (tau2 T') mm.tgt.2 D P' pj'
  obtain ⟨hProjectionAux, k⟩ := pair_congruence_of_projector_compat E mm t.1 ad pj.2.1 hB hP pj.1
  clear hO hR hS hK hP hB
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 pj.1.ne'
  have D2 : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hDZeroSpec.ne'
  have hq : ∀ X : ReducedFourVertexData r ℚ, X.IsSymm → (D₀ : ℚ) • X - (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) ∈ L :=
    fun X x => mem_of_cast_mem_span (K := ℚ) (ho ℚ X x)
  have hMemLOfTraceZero : ∀ X : ReducedFourVertexData r ℚ, X.IsSymm → (∀ i j, ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace = 0) → X ∈ L := fun X x h => by
    have := hq X x
    rwa [show (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = 0 from Matrix.ext h, sub_zero,
      Submodule.smul_mem_iff _ D2] at this
  have hPairSymm : ∀ a b : MixedShimura2.IsPowerProductForm g r ℚ, (alternatingPairing ℚ a b).IsSymm := fun a b => ((m1 g r).1 ℚ 0 0 0 0 0 a b 0 0).2.2.2.1
  have bL : ∀ a b, IsTrivialOn D P' a → IsTrivialOn D P' b → alternatingPairing ℚ a b ∈ L := fun a b x y =>
    hMemLOfTraceZero _ (hPairSymm a b) fun i j => hProjectionAux _ (hχ i j).2.2.2 a b x y
  obtain ⟨pr, r1, r2, hProjectionSpec⟩ : ∃ pr : MixedShimura2.IsPowerProductForm g r ℚ →ₗ[ℚ] MixedShimura2.IsPowerProductForm g r ℚ, (∀ w, IsTrivialOn D P' (pr w)) ∧
      (∀ w, blockMatrixAction (P'.map (Int.castRingHom ℚ)) w = (D : ℚ) • pr w) ∧ ∀ w, Lower2 1 w → Lower2 D (pr w) :=
    ⟨(D : ℚ)⁻¹ • blockMatrixAction (P'.map (Int.castRingHom ℚ)), fun w => by
      rw [LinearMap.smul_apply, ← map_smul]; exact fixed_projectorAction_of_idempotent pj'.2.1 _, fun w => (smul_inv_smul₀ D1 _).symm,
      fun w ⟨_, W, e⟩ => ⟨pj.1, blockMatrixAction P' W, by
        rw [Nat.cast_one, one_smul] at e
        rw [LinearMap.smul_apply, smul_inv_smul₀ D1, ← e]; exact projectorAction_map (Int.castRingHom ℚ) P' W⟩⟩
  obtain ⟨p, s, hs, hw⟩ := (hShiftSpec g r T' mm.tgt).1
  obtain ⟨n₁, -, v1, hNOneSpec⟩ := group_action_mem_and_coordinates E (one_mem _) p hs mm.tgt
  have hTgt := (hShiftCompat g r _ (group_condition_of_symplectic_and_symm E (one_mem _) p hs)).2.2.1 ⊥ T' mm.tgt
  rw [show toR (1 : MatrixFamily g ℚ) = 1 from Special2.G.cast_one6, Matrix.one_mul] at v1 hNOneSpec
  generalize rationalSymplecticAction (jacobiBlockMatrix 1 p s) T' = T₁ at hw n₁ v1 hNOneSpec hTgt
  have a₁ := ((hShiftAux g r).2.2 T₁ n₁).1
  obtain ⟨t₁, le₁, e₁, -⟩ := (hShiftSpec g r T₁ n₁).2.2.1 _ a₁.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, hMem, hss⟩ := ((hShiftSpec g r T₁ n₁).2.1 _ _ _ t₁).1.1 (by rw [← e₁ hw]; exact a₁)
  have mem : ∀ (c : ℤ) v X, toSubmodule2 (c : ℚ) 0 (v + (c : ℚ) • p) (X + alternatingPairing ℚ p v + (2 * c : ℚ) • s) ∈ MixedShimura2.partner T₁ →
      toSubmodule2 (c : ℚ) 0 v X ∈ specialHull ⊥ T' := fun c v X h => (hTgt _).2 (by
    rw [conjugate_lie_block E (one_mem _) p hs c Special2.G.infinitesimal_symplectic_zero]
    simpa [pairing_eq_bilinear_pairing, specialHull] using le_sup_left (b := modular_uniform_below_budget g ⊥) h)
  have hLeComapB : weight_polynomial_matrix_bound (MixedShimura2.partner T₁) ≤ B'.comap (mulLeftLinearMap _ ℚ (intToRat γ.1)) := fun v h => (hB' v).2 (fixed_iff_projectorAction_eq_smul.2
    (sub_eq_zero.1 (Matrix.ext fun i j => eq_zero_of_forall_dvd3 fun N hPos13 => by
      obtain ⟨b, z, n, -, hz, -, e, -⟩ := k 0 v (-alternatingPairing ℚ p v) (mem _ _ _ (by
        simpa using le₁ ((mem_mk_false_iff E t₁).2 ⟨0, zero_mem _, v, h, 0, zero_mem _, rfl⟩))) N hPos13
      obtain ⟨x, hx⟩ := (lower_iff_exists_int_entries.1 hz).2 i j
      simp only [Int.cast_zero, zero_smul, sub_zero] at e
      exact ⟨x, by rw [e, hx]; simp⟩)).symm)
  have lL : two_pow_mono (MixedShimura2.partner T₁) ≤ L := fun S h => hMemLOfTraceZero S (t₁.2.1 S h) fun i j => eq_zero_of_forall_dvd3 fun N hPos13 => by
    obtain ⟨b, z, n, -, -, -, -, e⟩ := k 0 0 S (mem _ _ _ (by
      simpa using le₁ ((mem_mk_false_iff E t₁).2 ⟨0, zero_mem _, 0, zero_mem _, S, h, rfl⟩))) N hPos13
    simpa using e _ (hχ i j).2.2.2
  have hNegPSpec := k 1 (-p) (-((2 : ℚ) • s)) (mem _ _ _ (by simpa [alternating_pairing_self, lowerRightBlock2] using hw))
  simp only [Int.cast_one, one_smul, r2, ← smul_sub] at hNegPSpec
  obtain ⟨w, hWEq⟩ : ∃ w, -p - pr (-p) = w := ⟨_, rfl⟩
  have hSolveForB : ∀ b z (N : ℕ), (D : ℚ) • (-p - b - pr (-p - b)) = (N : ℚ) • z → b = w - (D : ℚ)⁻¹ • (N : ℚ) • z + pr b :=
    fun b z N e => by rw [← e, inv_smul_smul₀ D1, ← hWEq, map_sub]; abel
  have hWLower : Lower2 D w := by
    obtain ⟨b, z, -, hb, hz, -, e, -⟩ := hNegPSpec 1 one_pos
    have := ((hb.of_dvd2 pj.1 (one_dvd _)).sub2 (hProjectionSpec b hb)).add ((hz.inv_nat_smul pj.1).of_dvd2 pj.1 (by simp))
    nth_rewrite 1 [hSolveForB b z 1 e] at this
    simpa using this
  have hDSqPos := Nat.mul_pos pj.1 pj.1
  obtain ⟨X, hXEq11⟩ : ∃ X, -((2 : ℚ) • s) + alternatingPairing ℚ (-p) w = X := ⟨_, rfl⟩
  have hXSymm : X.IsSymm := hXEq11 ▸ (hs.smul _).neg.add (hPairSymm _ _)
  obtain ⟨Ω, eΩ⟩ : ∃ Ω, (of fun i j => ((χ i j).map (Int.cast : ℤ → ℚ) * X).trace) = Ω := ⟨_, rfl⟩
  have hOmegaLower : Lower2 (D * D) Ω := eΩ ▸ lower_iff_exists_int_entries.2 ⟨hDSqPos, fun i j => by
    obtain ⟨q, q0, V, hDecomp35⟩ := exists_denominator (-p)
    obtain ⟨b, z, n, hb, hz, hn, e, e'⟩ := hNegPSpec q q0
    obtain ⟨x, hx⟩ := e' _ (hχ i j).2.2.2
    obtain ⟨y, hy⟩ := (((hn.of_dvd2 hDSqPos (one_dvd _)).add ((((Lower2.int V).scaledBoxBudget hz).inv_nat_smul pj.1).of_dvd2 hDSqPos (by simp))).sub2
      (hWLower.scaledBoxBudget (hProjectionSpec b hb))).trace (χ i j)
    have : X = (-((2 : ℚ) • s) + alternatingPairing ℚ (-p) b - n) + (n + (D : ℚ)⁻¹ • alternatingPairing ℚ (V.map Int.cast) z - alternatingPairing ℚ w (pr b)) -
        alternatingPairing ℚ (pr (-p)) (pr b) := by
      rw [← hXEq11, hDecomp35]
      exact rearrange (hSolveForB b z q e) hWEq _ _
    refine ⟨(D * D : ℕ) * (q * x) + y, ?_⟩
    rw [of_apply, this, Matrix.mul_sub, Matrix.mul_add, trace_sub, trace_add, hx, hProjectionAux _ (hχ i j).2.2.2 _ _ (r1 _) (r1 _),
      sub_zero, mul_add, ← hy]
    push_cast
    rfl⟩
  obtain ⟨c₀, sc, hCZeroLower, hHalfXSubCZeroMemL⟩ : ∃ c₀ : ReducedFourVertexData r ℚ, c₀.IsSymm ∧ Lower2 (2 * D₀ * (D * D)) c₀ ∧ (2 : ℚ)⁻¹ • X - c₀ ∈ L := by
    refine ⟨((2 * D₀ : ℕ) : ℚ)⁻¹ • Ω, IsSymm.smul (eΩ ▸ IsSymm.ext fun i j => by rw [of_apply, of_apply, (hχ i j).2.1]) _,
      hOmegaLower.inv_nat_smul (by omega), ?_⟩
    have := L.smul_mem ((2 * D₀ : ℕ) : ℚ)⁻¹ (hq X hXSymm)
    rwa [eΩ, smul_sub, smul_smul, show ((2 * D₀ : ℕ) : ℚ)⁻¹ * D₀ = 2⁻¹ by push_cast; field_simp] at this
  have hGammaSymplectic := ((E.fr.hL2 g).2.1 γ).1
  have hGammaSymplEq := SymplecticGroup.mem_iff'.1 hGammaSymplectic
  have hBPrimeCompat : IsSplitGadget hGamma B' L := ⟨hBSpec.2.1, t.1.2.1, st, fun a x b y => by
    rw [← mul_nonsing_inv_cancel_left _ a (SymplecticGroup.symplectic_det hGammaSymplectic)] at x ⊢
    rw [← mul_nonsing_inv_cancel_left _ b (SymplecticGroup.symplectic_det hGammaSymplectic)] at y ⊢
    change altForm _ _ ∈ L
    rw [altForm_similitude (hGammaSymplEq.trans (one_smul ℚ _).symm), one_smul]
    exact bL _ _ ((hB' _).1 x) ((hB' _).1 y)⟩
  obtain ⟨n₂, t2, v2, hNTwoSpec⟩ := group_action_mem_and_coordinates E hGammaSymplectic (intToRat γ.1 * -w) sc.neg mm.tgt
  have hMemSpan : lowerUnit T' + cast2 ℝ (-w) ∈ baseChangeSubmodule ℝ (B'.comap (mulLeftLinearMap _ ℚ (intToRat γ.1))) := by
    have := add_mem (scalar_extension_mono hLeComapB hMem) (rat_cast_mem_base_change (A := pr (-p)) ((hB' _).2 (r1 _)))
    rwa [v1, add_assoc, show realMatrix p = cast2 ℝ p from rfl, ← Special2.G.cast_add6, show p + pr (-p) = -w by rw [← hWEq]; abel] at this
  have hqNe6 : realMatrix (intToRat γ.1 * -w) = toR (intToRat γ.1) * cast2 ℝ (-w) := Special2.G.cast_mul5 _ _
  have up : (D + 2) ^ cS ≤ (Y + 2) ^ c := le_trans (by gcongr) ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hc))
  refine ⟨_, _, hGamma, B', group_condition_of_symplectic_and_symm E hGammaSymplectic _ sc.neg, denom_unipotent_lift ((Lower2.int γ.1).of_dvd2 hCZeroLower.1 (one_dvd _))
    (((Lower2.int γ.1).mul hWLower.neg2).of_dvd2 hCZeroLower.1 ⟨2 * D₀ * D, by ring⟩) hCZeroLower.neg2,
    le_trans (by gcongr) ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hc)),
    ⟨hBPrimeCompat, generator_bound_mono s1 up, generator_bound_mono s2 up, generator_bound_mono t.2.2.2 (by omega)⟩, ((hShiftSpec g r _ n₂).2.1 _ _ _ hBPrimeCompat).1.2
      ⟨by rw [t2, ← (E.fr.hL2 g).1]; exact hBSpec, ?_, ?_⟩⟩
  · rw [v2, hqNe6, ← Matrix.mul_add]
    exact span_induction_cast (mulLeftLinearMap _ ℝ (toR (intToRat γ.1))) _ (fun a x => by
      have := rat_cast_mem_base_change (K := ℝ) (U := B') (A := intToRat γ.1 * a) x
      rwa [Special2.G.cast_mul5] at this) _ hMemSpan
  · have b1 : alternatingPairing ℝ (cast2 ℝ (pr (-p))) (lowerUnit T' + cast2 ℝ (-w)) ∈ baseChangeSubmodule ℝ L := span_induction_cast (alternatingPairing ℝ _) _
      (fun a x => map_altBilinear (K := ℝ) _ a ▸ rat_cast_mem_base_change (bL _ a (r1 _) ((hB' a).1 x))) _ hMemSpan
    have b2 := add_mem (scalar_extension_mono lL hss) (Special2.G.real_cast_mem_complex_span_iff.2 (add_mem (rat_cast_mem_base_change (K := ℝ) hHalfXSubCZeroMemL) (Submodule.smul_mem _ (2 : ℝ)⁻¹ b1)))
    have hPairMulEq : scaledBoxBudget (toR (intToRat γ.1) * cast2 ℝ (-w)) (toR (intToRat γ.1) * lowerUnit T') = alternatingPairing ℝ (cast2 ℝ (-w)) (lowerUnit T') :=
      (altForm_similitude (k := 1) (by
        have := congrArg (cast2 ℝ) hGammaSymplEq
        rw [Special2.G.cast_mul5, Special2.G.cast_mul5, Special2.G.cast_J] at this
        exact this.trans (one_smul _ _).symm) _ _).trans (one_smul _ _)
    rwa [hNTwoSpec, hqNe6, hPairMulEq, rearrange_rules hWEq hXEq11, ← add_assoc, ← hNOneSpec]
end MixedShimura2.PointedDifferentialAlgebra
