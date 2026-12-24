/- Reading edition
Controls multiplicative increases in counting bounds and replaces successive subgroup
saturations by a single saturation under an intermediate congruence subgroup.
-/

import P.SpecialPoints.L.LocalEquivalenceHeightBoundStatements
import P.SpecialPoints.S.SlotDegreeNumericBound
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds2.FinitenessProof.CongruenceCountingBounds
open PureShimura2 PureShimuraBounds2.K PureShimuraBounds2.U.isDefinedAtLevel PureShimuraBounds2.F.TowerBounds Closure3 Matrix

theorem mul_le_count_bound_of_succ_le {c x κ κ' : ℕ} (n δ e : ℕ) (h : c ≤ κ') (h' : x ≤ SampleDomain n κ' δ e) (l : κ' + 1 ≤ κ) : c * x ≤ SampleDomain n κ δ e := by
  have u : ∀ m x, slotDegree m x < slotDegree m (x + 1) := fun m x => m.rec x.lt_succ_self fun _ => Nat.pow_lt_pow_right one_lt_two
  have v : ∀ m x, slotDegree (m + 2) x * slotDegree (m + 2) x ≤ slotDegree (m + 2) (x + 1) := fun m x => by
    change 2 ^ 2 ^ slotDegree m x * 2 ^ 2 ^ slotDegree m x ≤ 2 ^ 2 ^ slotDegree m (x + 1)
    rw [← pow_add, ← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (u m x))
  exact (Nat.mul_le_mul (h.trans (le_add_self.trans (F.TowerBounds.exponent_le_slotDegree _ _))) h').trans ((v (n ^ 2 + 97) _).trans (slot_degree_mono_arg _ (by omega)))
theorem boundedSet_mono {n r M s a b : ℕ} {L : LieLattice2 n} {J} {θ : Fin r → Frame2 L J → ℂ} {ζ C} (h : uniformCountingBound L J θ M s ζ C a) (p : 0 < a) (l : a ≤ b) :
    uniformCountingBound L J θ M s ζ C b := fun Γ u V w r' Θ δ d e K e0 k z c c' => let ⟨a1, a2, a3⟩ := h Γ u V w r' Θ δ d e K e0 k z c c'
  ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
    rw [← Nat.cast_mul]
    rcases (C δ 1 * d).eq_zero_or_pos with y | y
    · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩
theorem group_compatibility_of_lifts {D : Datum2} (M : ℕ) {Γ : Subgroup (IntGL D.n)} (h : ∀ γ ∈ Γ, IsAut2 D.L D.y₀ γ) :
    ∃ Λ, D.level2 M ≤ Λ ∧ Λ ≤ D.level2 1 ∧ ∀ T, orbitSet (D.level2 M) (orbitSet Γ T) = orbitSet Λ T := by
  have one : ∀ γ, γ ∈ D.level2 1 ↔ IsAut2 D.L D.y₀ γ := fun γ => ((L.canonical_heights_holds3 D 1).1 γ).trans (and_iff_left fun i j => by simp)
  have le : D.level2 M ≤ D.level2 1 := fun β b => (one β).2 (((L.canonical_heights_holds3 D M).1 β).1 b).1
  have nm : ∀ γ ∈ Γ, ∀ β ∈ D.level2 M, γ * β * γ⁻¹ ∈ D.level2 M := fun γ a β b => ((L.canonical_heights_holds3 D M).1 _).2
    ⟨(one _).1 (mul_mem (mul_mem ((one γ).2 (h γ a)) (le b)) (inv_mem ((one γ).2 (h γ a)))), fun i j => by
      rw [show (γ * β * γ⁻¹).1 - 1 = γ.1 * (β.1 - 1) * γ⁻¹.1 by
        rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul], mul_apply]
      refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
      rw [mul_apply]
      exact Finset.dvd_sum fun l _ => ((((L.canonical_heights_holds3 D M).1 β).1 b).2 l k).mul_left _⟩
  have am : ∀ (a b : IntGL D.n) x, act2 (a * b) x = act2 a (act2 b x) := fun a b x =>
    (congrArg (· *ᵥ x) (L.cast_integral_matrix_mul a b)).trans (mulVec_mulVec ..).symm
  refine ⟨{ carrier := {g | ∃ γ ∈ Γ, g * γ⁻¹ ∈ D.level2 M}
            mul_mem' := fun ⟨γ, u, p⟩ ⟨δ, v, q⟩ => ⟨γ * δ, mul_mem u v, by simpa [mul_assoc] using mul_mem p (nm γ u _ q)⟩
            one_mem' := ⟨1, one_mem _, by simp⟩
            inv_mem' := fun ⟨γ, u, p⟩ => ⟨γ⁻¹, inv_mem u, by simpa [mul_assoc] using nm γ⁻¹ (inv_mem u) _ (inv_mem p)⟩ },
    fun β b => ⟨1, one_mem _, by simpa using b⟩, fun g ⟨γ, u, p⟩ => by simpa using mul_mem (le p) ((one γ).2 (h γ u)), fun T => Set.ext fun y =>
      ⟨fun ⟨β, b, _, ⟨γ, u, x, m, rfl⟩, e⟩ => ⟨β * γ, ⟨γ, u, by simpa using b⟩, x, m, e.trans (am ..).symm⟩,
        ?_⟩⟩
  rintro ⟨g, ⟨γ, u, p⟩, x, m, e⟩
  exact ⟨_, p, _, ⟨γ, u, x, m, rfl⟩, by rw [e, ← am, inv_mul_cancel_right]⟩

theorem top : uniformFromCore := fun sp fr integerLift scaleChain mv tr gradingRep intervalProjection cm F ok gatherAt eq n L J M s m sl M0 nilpotentComm l r θ ζ normExponent => by
  have g := ok.inducedMap.1.toMonotoneWithAckermannLowerBound
  have b : ScaleAtLeast65536 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (scaleOfGrowthBound g b).affineLineGrading i := fun i => le_self_add.trans ((scaleOfGrowthBound g b).up (Nat.zero_le i))
  have hGradingOk : ∀ i, Small2 L ((scaleOfGrowthBound g b).affineLineGrading i) := fun i => ⟨sl.1.trans (o i), fun a j k => (sl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', hFirstCond, hSum⟩ := ok.hyPos n L _ b (hGradingOk 0) J m
  obtain ⟨θ', normExponent, back⟩ := mv n L J m J' hFirstCond M s r θ ζ normExponent
  refine back _ _ _ ?_
  clear back
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Datum2, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ hFirstCond⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : isBoundedDatum D ((scaleOfGrowthBound g b).affineLineGrading 1) := ⟨(scaleOfGrowthBound g b).exists_model_with_given_periods 1, hGradingOk 1, hSum⟩
  have lv : logT M ((scaleOfGrowthBound g b).affineLineGrading 1) := ⟨M0, nilpotentComm, l.trans (o 1)⟩
  obtain ⟨S, N, hSNSpec⟩ := exists_choice_with_source ok.hFinMod
  have e2 := (scaleOfGrowthBound g b).succ_of_scale_by_q 1
  have u0 : hFirstFamily ((scaleOfGrowthBound g b).affineLineGrading 1) ≤ (scaleOfGrowthBound g b).affineLineGrading 2 := (ok.inducedMap.1.hAtZero3 _).trans e2.ge
  obtain ⟨n1, ⟨k₀, hKZeroLe, bs⟩, -, hPeriod, -⟩ := N.nm D M _ sd lv
  have : levelPowerOperator (scaleOfGrowthBound g b) ((S.C D).r M) 2 := ⟨n1.trans u0⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) r 0 := ⟨normExponent.card.trans (o 0)⟩
  obtain ⟨Θ, k, a, hAdjointPairs, ch, hOneLeITwo, hThetaSpec⟩ := integerLift D M k₀ _ _ r θ' _ ζ M0 nilpotentComm bs ((scaleOfGrowthBound g b).exists_model_with_given_periods 2) (hKZeroLe.trans u0) (imported_model_mono normExponent (o 2))
  have : levelPowerOperator (scaleOfGrowthBound g b) k 2 := ⟨hAdjointPairs⟩
  obtain ⟨α, a1, a2, a3⟩ := G.coordinate_map_of_bracket_preserving (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.inducedMap D D α 0 M M _ sd sd lv lv a1 (fun _ => bounded_polynomial_root_of_idempotent sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have hFlagGood : coeffBound2 ((scaleOfGrowthBound g b).affineLineGrading 9) (· ∈ natSmulCancels D.X ((S.C D).θ M)) := P.predicate_bound_mono ((((IsBoundedDefinable.of_dist_le2 (s := scaleOfGrowthBound g b) (P.predicate_bound_mono gp u0)).comp _
    (fun x => (x, x)) _).isFormula_congr fun _ x => ⟨fun ⟨y, m, s, s0, e⟩ => ⟨y, m, s, s, s0, s0, Prod.ext e e⟩,
      fun ⟨y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩).h) ((scaleOfGrowthBound g b).up (by decide))
  have B := ((S.C D).base M M0 nilpotentComm).1
  obtain ⟨a', x1, hApprox⟩ := scaleChain D M _ _ _ M0 nilpotentComm B _ k a ch.hom.1 ch.hom.2 hOneLeITwo _ ((scaleOfGrowthBound g b).exists_model_with_given_periods 9) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) hFlagGood
    (P.predicate_bound_mono hThetaSpec (ack_iterate_le g b 2 7 le_rfl))
  obtain ⟨-, -, ξ, hTraceOrtho, topGram, hSetEq, -⟩ := K.everyAtom.kerFixedField ((scaleOfGrowthBound g b).affineLineGrading 19) {z | flagWeightsSatisfy ((scaleOfGrowthBound g b).affineLineGrading 19) z} ((scaleOfGrowthBound g b).exists_model_with_given_periods 19) fun _ => id
  have hMemAdjoin : ∀ z, flagWeightsSatisfy ((scaleOfGrowthBound g b).affineLineGrading 19) z → z ∈ IntermediateField.adjoin ℚ {ξ} := fun z h => hSetEq ▸ IntermediateField.subset_adjoin _ _ h
  have hGrowth := G.scale_at_ninety_nine_le_ack_bound g ok.inducedMap.2 s b
  have hLargeLevel : 65536 ≤ (scaleOfGrowthBound g b).affineLineGrading 2 := (scaleOfGrowthBound g b).exists_model_with_given_periods 2
  have chartData2 := ok.chartData2 D _ M _ sd (hSNSpec D) lv
  have hcLe2 := ok.hcLe2 D _ M _ sd (hSNSpec D) lv
  beta_reduce at chartData2 hcLe2
  rw [show F ((scaleOfGrowthBound g b).affineLineGrading 1) = (scaleOfGrowthBound g b).affineLineGrading 2 from e2.symm] at chartData2 hcLe2
  have ch' : ThetaCoordinateChange D _ θ' Θ k (k₀ - 1) a' := ⟨ch.cone, ⟨ch.hom.1, fun m => (x1 m).1⟩, fun y u => G.projectively_equivalent_trans (ch.par y u) (hApprox y u), ch.inv⟩
  have sc := sp S D M M0 nilpotentComm ξ (hMemAdjoin _ (bounded_polynomial_root_mono hPeriod (u0.trans (scaleOfGrowthBound g b).up)))
  have : levelPowerOperator (scaleOfGrowthBound g b) s 0 := ⟨o 0⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) M 0 := ⟨l.trans (o 0)⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) D.n 0 := ⟨(hGradingOk 0).1⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) k₀ 2 := ⟨hKZeroLe.trans u0⟩
  refine ⟨boundedSet_mono (gradingRep D M s r θ' ζ ((scaleOfGrowthBound g b).affineLineGrading 2) ((scaleOfGrowthBound g b).affineLineGrading 10) _ _ _ M0 nilpotentComm normExponent (e2 ▸ (gatherAt D _ sd).2.2 1 one_pos (le_affineLineGrading_of_le _ _ _)) (le_affineLineGrading_of_le _ _ _) (by omega)
    (tr D M _ _ _ M0 nilpotentComm B r θ' Θ k _ a' ξ ((scaleOfGrowthBound g b).affineLineGrading 20) _ _ ch' (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _) (bounded_polynomial_root_mono hTraceOrtho (ack_iterate_le g b 19 1 le_rfl))
      (fun m i => hMemAdjoin _ (bounded_polynomial_root_mono ((x1 m).2.2 i) (ack_iterate_le g b 9 10 le_rfl))) (fun σ f y u => (sc.is_galois_of_algebraic_alg_closed σ f y u).imp fun _ c => c.1.2)
      (fr D M _ _ _ M0 nilpotentComm B ξ _ _ topGram.tower_top.isAlgebraic sc chartData2 hcLe2 (by omega) (le_affineLineGrading_of_le _ _ _)))
    fun δ e => mul_le_count_bound_of_succ_le (κ' := (scaleOfGrowthBound g b).affineLineGrading 30) _ δ e (le_affineLineGrading_of_le _ _ _) (right2.auxiliary_power_bounds _ δ e (le_affineLineGrading_of_le _ _ _) (scaleOfGrowthBound g b).up (le_affineLineGrading_of_le _ _ _) (le_affineLineGrading_of_le _ _ _))
      ((le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 99).trans hGrowth)) (by omega) ((le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 99).trans hGrowth), fun Γ ar T => ⟨fun ω ⟨E, c, d, t⟩ => ?_, cm D M Γ M0 ar T⟩⟩
  have b' : ScaleAtLeast65536 (ω + s + 65536) := le_add_self
  have up : ∀ i, (scaleOfGrowthBound g b).affineLineGrading i ≤ (scaleOfGrowthBound g b').affineLineGrading i := fun i => g.mono.iterate i (show s + 65536 ≤ ω + s + 65536 by omega)
  have o' : ω ≤ (scaleOfGrowthBound g b').affineLineGrading 1 := (show ω ≤ ω + s + 65536 by omega).trans ((scaleOfGrowthBound g b').up (Nat.zero_le 1))
  have hProdCoeffMono : ∀ {σ} {P : MvPolynomial σ ℂ} {x y}, productCoeff x P → x ≤ y → productCoeff y P := fun p l => ⟨p.1.trans l, fun i => bounded_polynomial_root_mono (p.2 i) l⟩
  obtain ⟨Λ, u, v, w⟩ := group_compatibility_of_lifts M ar.1
  obtain ⟨𝒢, g1, g2⟩ := eq D _ M _ (is_bounded_datum_mono sd (up 1)) (hSNSpec D) ⟨M0, nilpotentComm, lv.2.2.trans (up 1)⟩ Λ u v (orbitSet (D.level2 M) T)
    ⟨E, fun a h i => (c a h i).trans (Nat.cast_le.2 o'), d, (congrArg _ t).trans (w _)⟩
  obtain ⟨η, ⟨P, p⟩, 𝓔, x, y⟩ := intervalProjection D _ r _ θ' Θ k _ a' ((scaleOfGrowthBound g b').affineLineGrading 20) _ ch' ((scaleOfGrowthBound g b').exists_model_with_given_periods 20) ((le_affineLineGrading_of_le _ _ 20).trans (up 20))
    ((le_affineLineGrading_of_le _ _ 20).trans (up 20)) ((le_affineLineGrading_of_le _ _ 20).trans (up 20)) (fun m => hProdCoeffMono (x1 m).2 ((ack_iterate_le g b 9 11 le_rfl).trans (up 20)))
    (P.predicate_bound_mono hFlagGood ((le_affineLineGrading_of_le _ _ 20).trans (up 20))) ⟨𝒢, fun P h => hProdCoeffMono (g1 P h) (((scaleOfGrowthBound g b').succ_of_scale_by_q 1).ge.trans (scaleOfGrowthBound g b').up), g2⟩
  have e := ((ack_iterate_le (k := 60) g b' 20 7 le_rfl).trans (scaleOfGrowthBound g b').up).trans (G.scale_at_ninety_nine_le_ack_bound g ok.inducedMap.2 (ω + s) b')
  have z : ∀ {σ} {P : MvPolynomial σ ℤ}, SizeAtMost2 _ P → SizeAtMost2 _ P := fun u => ⟨u.1.trans e, fun m => (u.2 m).trans (Nat.cast_le.2 e)⟩
  exact ⟨η, ⟨P, p.1, z p.2.1, p.2.2⟩, 𝓔, fun P h => z (x P h), y⟩

end PureShimuraBounds2.FinitenessProof.CongruenceCountingBounds
