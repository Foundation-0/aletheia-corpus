/- Reading edition
Shows two algebraic numbers admit an algebraic generator whose fixing automorphisms fix
both, and combines the core hypotheses with height and pigeonhole inputs to obtain
uniformly bounded generators.
-/

import P.PureShimura.F.FrobeniusLiftAndBoundLemmas
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.P.PrimitiveElementBoundsViaAckermann
import P.SpecialPoints.B.BoundedLieModelsAndEnvironmentAssembly
import P.PureShimura.G.GaloisTorusReductionAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open Transfer4 (RulePiece logT Eqv queryKey Lower2 coordWeight)
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [hp : Fact p.Prime] {e : Environment D C p}
variable {Y c₀ Λ} {P : CoordinateFamily e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : RationalSubspace D.n} {r₀ c c' : ℕ}
omit hp in
theorem exists_algebraic_generator_fixing_pair {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition ζ).conj2 (PureShimuraBounds2.Y.Condition ζ')) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (z : ℂ) => IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  PureShimuraBounds2.QuantitativeReduction.bracket2 9 (exists_common_algebraic_generator h h') fun R b s => (PureShimuraBounds2.QuantitativeReduction.CoordPolynomial.bounded_primitive_element_holds R _ _ b s.1 s.2).imp fun _ k => ⟨k.1, PureShimuraBounds2.QuantitativeReduction.BoundedMatrixModels.is_algebraic_rat_of_height_bound k.1, k.2⟩
omit hp in
theorem core_yields_uniform_generators : CoreYieldsUniformGenerators := by
  rintro S ⟨env, rec, root, hBaseFact, grp, -, inner_frame_apply_eq_matrix_sum, base, rat, frobenius_twist_separable_of_inputs, one_le_Co, tor, pass, height_bound_of_coordinate_selection, theta, hThetaAux, den, ord, -, -⟩ hb lieCenter D hD r₀ hr h2
  obtain ⟨g, c1, ζ, hZeta, env⟩ := env D hD
  obtain ⟨radius, ζ', hR, hGram, rec⟩ := rec D hD
  obtain ⟨cRoot, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, hZ, hZAux⟩ := exists_algebraic_generator_fixing_pair hZeta hGram
  obtain ⟨yBound, hY, hBaseFact⟩ := hBaseFact D _ g hD
  obtain ⟨c2, -, grp⟩ := grp D _ g hD
  obtain ⟨frameBound, -, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D _ g hD
  obtain ⟨cBase, -, base⟩ := base D _ g hD
  obtain ⟨ratBound, -, rat⟩ := rat D _ g hD
  obtain ⟨cComm, -, frobenius_twist_separable_of_inputs⟩ := frobenius_twist_separable_of_inputs D _ g hD
  obtain ⟨etaConstant, -, one_le_Co⟩ := one_le_Co D _ g hD
  obtain ⟨cTor, -, tor⟩ := tor g.toTaggedSlotIndex
  obtain ⟨passBound, hP, pass⟩ := pass D _ g hD
  obtain ⟨cHeight, -, height_bound_of_coordinate_selection⟩ := height_bound_of_coordinate_selection D _ g hD
  obtain ⟨ordBound, -, ord⟩ := ord D _ g hD
  obtain ⟨auxBound, -, hb⟩ := hb D _ g hD
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨denBound, den⟩ := den D
  have h0 : 0 < cRoot * (passBound * radius) := by positivity
  obtain ⟨finalBound, -, lieCenter⟩ := lieCenter r₀ _ hr.out.pos h0 D _ g hD
  refine ⟨_, c1 + radius + yBound + c2 + frameBound + cBase + ratBound + cComm + etaConstant + cTor + passBound + cHeight + ordBound + auxBound + finalBound + r₀, z, h0, hZ,
    fun p v y u cp cy cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (hZAux _ hz).1
  have G : IsCompatibleGauge e := fun a h => ⟨((inner_frame_apply_eq_matrix_sum p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : SameCoset e (3 * r₀) radius cRoot := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (hZAux _ hz).2, root p⟩
  obtain ⟨Y, hBaseFact⟩ := hBaseFact p e eg (by omega)
  obtain ⟨E, b, γ, hGamma, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, hEta, hEtaBound, hEtaMulLe, hEtaLt⟩ := (one_le_Co p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk hGamma cy cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η hEta hEtaBound
  obtain ⟨hFirstCond, hSum, hRatCond, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 hEtaMulLe
  have wn := bs.2.2.2.2.2
  have hBaseAux := frobenius_twist_separable_of_inputs p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, hRhoSpec⟩ := tor p e.toLoc (congrArg DominatesLogIterates.toTaggedSlotIndex eg) (by omega) b {j ^ m} (mem_full_and_reduction_of_factorization wn).1 hBaseAux.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem hFirstCond m, hBaseAux.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) hSum), Commute.pow_left hRatCond m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := exists_valuation_pow_bound (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, hPassSpec⟩ := pass p e eg (by omega) _ Y hBaseFact ⊤ _ b γ ϱ B bs (mem_full_and_reduction_of_factorization wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := hPassSpec.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := height_bound_of_coordinate_selection p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (hPassSpec.fix _ _ pp (hRhoSpec _ (Finset.mem_singleton_self _))) (hEtaLt.pow hm)
  have ta := ta γ (mem_good_of_mem_levelSet bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (passBound * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP hBaseFact (generalPosition_of_expansion bs).1
    (generalPosition_of_expansion bs).2 bs wn hPassSpec ha
  obtain ⟨α, β, -, -, -, -, -, -, hCentralizerBounds, hCubicBound, mt', hShiftChain, δ, d1, d2, d3, hCombinedWidthBound⟩ := hPassSpec.bounded_equiv_of_indep_specialization R G (by omega) hR bs.2.2.2.1 mt ta mv (passBound * radius)
  obtain ⟨t, ht, sp⟩ := (hThetaAux D _ x mt').2
  obtain ⟨θ, N, -, hThetaSpec, -, hThetaPowers⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (commute_of_mem_realSpan mt'.1.2.2 ((mt'.2 _).1 ht))
  have hThetaPowOne := hThetaPowers 1 one_pos
  rw [pow_one] at hThetaPowOne
  have i0 : isFixedTorusConjugate D _ θ := ⟨hThetaSpec.2.1, (denominatorBound_of_heightData hThetaSpec).2.1, fun z hz => (hThetaPowOne.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have hSubAddBound := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (natDegree_minpoly_le_of_mem_adjoin hThetaPowOne.1) 1) _)
  have hDenBound := fun δ N' i => den _ x θ δ N N' mt' i0 i (denominatorBound_of_heightData hThetaSpec) hSubAddBound
  have hEBound := frobenius_level_bound_of_estimates (E := (yBound * passBound * (a + 1) * p ^ (passBound * (B + 1) + 1)) ^ ordBound + N + (N + 2) ^ denBound * p ^ (cRoot * (passBound * radius)) +
      ((N + 2) ^ denBound + (cRoot * (passBound * radius) + 1) * (f * radius)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ hGamma lw (G.inv2 (mem_good_of_mem_levelSet bs.2.2.2.1)).1
    (fun q => (entry_bound_one_of_mem_levelSet bs.2.2.2.1 q).2) hCentralizerBounds hCubicBound mt' ((hShiftChain γ).1 ta) i0 (denominatorBound_of_heightData hThetaSpec) (hDenBound θ 1 i0).2.1 ⟨(hDenBound θ 1 i0).1, hSubAddBound⟩
    (fun δ N' i => (hDenBound δ N' i).2.2) d1 d2 (Nat.mul_pos hPassSpec.frob.1 hR) d3 hCombinedWidthBound
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ finalBound ≤ p ^ (c1 + radius + yBound + c2 + frameBound + cBase + ratBound + cComm + etaConstant + cTor + passBound + cHeight + ordBound + auxBound + finalBound + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨hFirstConclusion, hSecondConclusion⟩ := lieCenter p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk hGamma hEBound
  refine ⟨_, _, x, w, _, θ, δ, hEBound, ?_, fun hCondition => ?_, trivial⟩
  · rw [mul_comm cRoot]
    exact ((mul_dvd_mul_right hPassSpec.frob.2.2.1 radius).trans (coordWeight_mul_dvd hR)).trans ((dvd_mul_right _ _).trans (coordWeight_mul_dvd hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := hFirstConclusion hCondition
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩
end PureShimura2.LatticeModel
