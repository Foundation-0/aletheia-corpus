/- Reading edition
Establishes polynomial bounds for logarithms, torsion orders and a combined parameter
expression, then assembles the core hypotheses with these bounds to deduce shared-channel
data.
-/

import P.PureShimura.L.LogarithmicSizeBoundAssembly
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.U.UniformGeneratorAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open Transfer4 (RulePiece logT Eqv queryKey Lower2 coordWeight)
theorem log_bound_of_polynomial_growth (alpha_coroot thetaImage c₀ : ℕ) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition alpha_coroot).conj2 ((PureShimuraBounds2.Y.Condition thetaImage).conj2 (PureShimuraBounds2.Y.Condition c₀))) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun d => ∀ (X : ℝ) (r N B : ℕ), 2 ≤ X → ((B + 2 : ℕ) : ℝ) ≤ X → 0 < r → 0 < N → 0 < c₀ →
    Real.log r ≤ X ^ alpha_coroot → N ≤ (B + 2) ^ thetaImage → Le X (Real.log (r * N * c₀ : ℕ)) d :=
  ⟨_, fun X r N B hX hB hrZeroCond n0 c0 hr hN => ((Le.add (i := alpha_coroot) ⟨hX, Real.log_natCast_nonneg r, hr⟩
    ((Le.hNormLeR (i := 1) ⟨hX, Nat.cast_nonneg _, by rwa [pow_one]⟩ thetaImage).of_nat_le hN)).add (Le.c hX c₀)).of_dist_le2 (Real.log_natCast_nonneg _) (by
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_self (N.cast_nonneg (α := ℝ)), Real.log_le_self (c₀.cast_nonneg (α := ℝ))])⟩
theorem torsion_order_bound (r₀ thetaImage hLowerBound6 widthFactor cS : ℕ) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition r₀).conj2 ((PureShimuraBounds2.Y.Condition thetaImage).conj2 ((PureShimuraBounds2.Y.Condition hLowerBound6).conj2 ((PureShimuraBounds2.Y.Condition widthFactor).conj2 (PureShimuraBounds2.Y.Condition cS))))) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun d => ∀ (Z : ℝ) (p B N m N' : ℕ), Le Z p 1 → Le Z (B + 2 : ℕ) 1 → N ≤ (B + 2) ^ thetaImage →
    m ≤ p ^ widthFactor → (N' : ℝ) ≤ (N * p + Real.log (((r₀ * N) ^ (r₀ * N * p) ^ hLowerBound6) ^ m : ℕ)) ^ cS → Le Z N' d :=
  ⟨_, fun Z p B N m N' hp hB hN hm h =>
    have n := (hB.hNormLeR thetaImage).of_nat_le hN
    have a := (Le.c hp.1 r₀).digitIndex n
    (((n.mul hp).add (((((a.digitIndex hp).hNormLeR hLowerBound6).digitIndex ((hp.hNormLeR widthFactor).of_nat_le hm)).digitIndex a).of_dist_le2 (Real.log_natCast_nonneg _)
      (by rw [← pow_mul]; exact log_pow_le_mul _ _))).pow cS).of_dist_le2 N'.cast_nonneg h⟩
theorem combined_parameter_bound (d₀ thetaImage cN cP2 cH hFixedCone cOrd cAux4 c cRec cExtra : ℕ) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition d₀).conj2 ((PureShimuraBounds2.Y.Condition thetaImage).conj2 ((PureShimuraBounds2.Y.Condition cN).conj2 ((PureShimuraBounds2.Y.Condition cP2).conj2 ((PureShimuraBounds2.Y.Condition cH).conj2 ((PureShimuraBounds2.Y.Condition hFixedCone).conj2 ((PureShimuraBounds2.Y.Condition cOrd).conj2 ((PureShimuraBounds2.Y.Condition cAux4).conj2 ((PureShimuraBounds2.Y.Condition c).conj2 ((PureShimuraBounds2.Y.Condition cRec).conj2 (PureShimuraBounds2.Y.Condition cExtra))))))))))) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun d => ∀ (Z : ℝ) (p B N N' b f : ℕ), 1 < p → Le Z p 1 → Le Z (B + 2 : ℕ) 1 →
    N ≤ (B + 2) ^ thetaImage → Le Z N' d₀ → p ^ b ≤ (N' * p) ^ cN → f ≤ p ^ cP2 → ∀ n, n = cP2 * (b + 1) → ∀ N₀,
    N₀ = p ^ (2 * n) * N' * p ^ (2 * n) → Le Z ((hFixedCone * cP2 * ((2 * n * p + 2) ^ cH + 1) * p ^ (n + 1)) ^ cOrd + N₀ +
      (N₀ + 2) ^ cAux4 * p ^ c + ((N₀ + 2) ^ cAux4 + (c + 1) * (f * cRec)) + (N * p) ^ cExtra : ℕ) d :=
  ⟨_, fun Z p B N N' b f h1 hp hB hN h' hb hf n e N₀ e' =>
    have k := Le.c hp.1
    have hPrimePowBound : Le Z (p ^ n : ℕ) _ := (((((h'.digitIndex hp).hNormLeR cN).of_nat_le hb).digitIndex hp).hNormLeR cP2).of_nat_le (by rw [e, ← pow_succ, ← pow_mul, mul_comm])
    have p2 : Le Z (p ^ (2 * n) : ℕ) _ := (hPrimePowBound.hNormLeR 2).of_nat_le (by rw [← pow_mul, mul_comm])
    have n0 : Le Z N₀ _ := ((p2.digitIndex h').digitIndex p2).of_nat_le e'.le
    have d := (n0.add7 (k 2)).hNormLeR cAux4
    ((((((((k hFixedCone).digitIndex (k cP2)).digitIndex ((((((k 2).digitIndex (hPrimePowBound.of_nat_le (Nat.lt_pow_self h1).le)).digitIndex hp).add7 (k 2)).hNormLeR cH).add7 (k 1))).digitIndex
      ((hPrimePowBound.digitIndex hp).of_nat_le (pow_succ p n).le)).hNormLeR cOrd).add7 n0).add7 (d.digitIndex (hp.hNormLeR c))).add7
      (d.add7 ((k (c + 1)).digitIndex (((hp.hNormLeR cP2).of_nat_le hf).digitIndex (k cRec))))).add7 ((((hB.hNormLeR thetaImage).of_nat_le hN).digitIndex hp).hNormLeR cExtra)⟩
theorem core_yields_shared_channel : CoreYieldsSharedChannel := by
  rintro S ⟨env, rec, root, hBaseFact, grp, red, inner_frame_apply_eq_matrix_sum, base, rat, frobenius_twist_separable_of_inputs, one_le_Co, tor, pass, height_bound_of_coordinate_selection, theta, -, den, ord, -, hFinalEstimate⟩ reduction_of_inputs hb chart_assembly_proof hTLeL small
    controlled_approx_of_same_point reduction_of_stabilizer_inputs finite_coord_valuations_below_one D selectionMatrix hCommutant2 r₀ hr h2
  obtain ⟨g, c1, ζ, hZeta, env⟩ := env D selectionMatrix
  obtain ⟨cRec, ζ', hR, hGram, rec⟩ := rec D selectionMatrix
  obtain ⟨cRoot, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, hZ, hZAux⟩ := exists_algebraic_generator_fixing_pair hZeta hGram
  obtain ⟨hFixedCone, hY, hBaseFact⟩ := hBaseFact D _ g selectionMatrix
  obtain ⟨c2, -, grp⟩ := grp D _ g selectionMatrix
  obtain ⟨cFrame, h3, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D _ g selectionMatrix
  obtain ⟨cBase, -, base⟩ := base D _ g selectionMatrix
  obtain ⟨widthFactor, -, rat⟩ := rat D _ g selectionMatrix
  obtain ⟨cComm, -, frobenius_twist_separable_of_inputs⟩ := frobenius_twist_separable_of_inputs D _ g selectionMatrix
  obtain ⟨hLowerBound6, -, one_le_Co⟩ := one_le_Co D _ g selectionMatrix
  obtain ⟨cTor, -, tor⟩ := tor g.toTaggedSlotIndex
  obtain ⟨cP2, hP, pass⟩ := pass D _ g selectionMatrix
  obtain ⟨cHeight, -, height_bound_of_coordinate_selection⟩ := height_bound_of_coordinate_selection D _ g selectionMatrix
  obtain ⟨cOrd, -, ord⟩ := ord D _ g selectionMatrix
  obtain ⟨cRed, -, red⟩ := red D _ g selectionMatrix
  obtain ⟨cApprox, -, chart_assembly_proof⟩ := chart_assembly_proof D _ g selectionMatrix
  obtain ⟨cTransfer, -, hTLeL⟩ := hTLeL D _ g selectionMatrix
  obtain ⟨cS, -, small⟩ := small finite_coord_valuations_below_one D _ g selectionMatrix
  obtain ⟨cN, -, controlled_approx_of_same_point⟩ := controlled_approx_of_same_point D _ g selectionMatrix
  obtain ⟨cExtra, -, reduction_of_stabilizer_inputs⟩ := reduction_of_stabilizer_inputs D _ g selectionMatrix
  obtain ⟨alpha_coroot, reduction_of_inputs⟩ := reduction_of_inputs D selectionMatrix hCommutant2 g z hZ
  obtain ⟨cH, hb⟩ := hb D selectionMatrix hCommutant2
  obtain ⟨thetaImage, theta⟩ := theta D
  obtain ⟨cAux4, den⟩ := den D
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = c1 + cRec + hFixedCone + c2 + cFrame + cBase + widthFactor + cComm + hLowerBound6 + cTor + cP2 + cHeight + cOrd + cRed + cApprox + cTransfer + cS + cN + cExtra +
    cH + r₀ := ⟨_, rfl⟩
  have := PureShimuraBounds2.Y.FieldInequalityAt.logDetDefect hc0.le
  obtain ⟨d1, hFactorialBound⟩ := log_bound_of_polynomial_growth alpha_coroot thetaImage c0.factorial
  obtain ⟨d2, hSmallBound⟩ := torsion_order_bound r₀ thetaImage hLowerBound6 widthFactor cS
  obtain ⟨d3, hCombinedBound⟩ := combined_parameter_bound d2 thetaImage cN cP2 cH hFixedCone cOrd cAux4 (cRoot * (cP2 * cRec)) cRec cExtra
  refine ⟨cRoot * (cP2 * cRec), d1 + alpha_coroot + d3, by positivity, fun y k hη U t B scaleChain hScale ho gen hMem hB => ?_⟩
  intro X
  have hX : ((B + 2 : ℕ) : ℝ) ≤ X := by
    push_cast
    linarith [ho.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]
  have hX2 : 2 ≤ X := le_trans (by exact_mod_cast Nat.le_add_left 2 B) hX
  have hGenAux := commute_of_mem_realSpan gen.1.2.2 fun a h => ad_mulVec_comm_zero (gen.2.2.1 a h)
  obtain ⟨θ, N, hN, hTheta⟩ := theta y gen.1.1 t B hB hGenAux
  obtain ⟨r, k₁, hR2, hrZeroCond, hK, hScaleBound, fr, hDimensionGain, reduction_of_inputs⟩ := reduction_of_inputs y k hη U t B hScale ho gen hMem hB
  refine ⟨r * N * c0.factorial, k₁, hR2, Nat.mul_pos (Nat.mul_pos hrZeroCond hTheta.1.1) c0.factorial_pos,
    (hFactorialBound X r N B hX2 hX hrZeroCond hTheta.1.1 c0.factorial_pos hScaleBound hN).up (by omega), fr.trans (Nat.mul_le_mul_right _ (by omega)),
    fun q a b => ((hDimensionGain q a b).mul_right _).mul_right _, fun p v u cp nd hPrimeAux mk cg hGroupAux => ?_⟩
  haveI := Fact.mk v.hp.1
  have hc : c0 < p := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left _)
  have hNCoprimeP : N.Coprime p := (v.hp.1.coprime_iff_not_dvd.2 fun h => nd ((h.mul_left _).mul_right _)).symm
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (hZAux _ (hPrimeAux z hK)).1
  replace grp := grp p e eg (by omega)
  replace inner_frame_apply_eq_matrix_sum := (inner_frame_apply_eq_matrix_sum p e eg (by omega)).2
  replace height_bound_of_coordinate_selection := height_bound_of_coordinate_selection p e eg (by omega)
  replace red := red p e eg (by omega)
  replace hTLeL := fun γ => hTLeL p e eg (by omega) r₀ U t y u γ θ N
  have G : IsCompatibleGauge e := fun a h => ⟨(inner_frame_apply_eq_matrix_sum a (grp.2.1 h)).1, ((grp.1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : SameCoset e (3 * r₀) cRec cRoot := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (hZAux _ (hPrimeAux z hK)).2, root p⟩
  obtain ⟨Y, hBaseFact⟩ := hBaseFact p e eg (by omega)
  replace pass := pass p e eg (by omega) _ Y hBaseFact
  obtain ⟨good, reduction_of_inputs⟩ := reduction_of_inputs p e eg (fun h => nd ((h.mul_right _).mul_right _)) hPrimeAux
  obtain ⟨E₀, b₀, γ, hGamma, bs₀⟩ := base p e eg (by omega) y u good mk
  obtain ⟨E, b, Λ, bs, ap⟩ := reduction_of_inputs _ b₀ γ rfl bs₀
  have hγ := mem_good_of_mem_levelSet (e := e) bs.2.2.2.1
  obtain ⟨-, rat, hRatAux⟩ := rat p e eg (by omega) _ b γ bs
  have hCommAux := frobenius_twist_separable_of_inputs p e eg (by omega) _ b γ bs
  have cm : ∀ {η j η' j'}, HasLocalProductExpansion _ η j → HasLocalProductExpansion _ η' j' → η * η' = η' * η → j * j' = j' * j := fun a a' h =>
    ((rat _ _ ((rat _ _ a).1 _ _ a').1).1 _ _ ((rat _ _ a').1 _ _ a).1).2.1 h
  have hGammaAux := commute_of_fixes_offset hTheta.2.1 (G γ hγ).1 (limit_fixes_of_congruence e.v.hp.1 (by omega) hGamma (hFinalEstimate D _ _ y u mk t hGenAux))
  have θy : normProduct.translateWitt θ y = y := translate_eq_self_of_fixes_span gen.1.2.2 fun a h => pow_one θ ▸ ((hTheta.2.2 1 one_pos).2 a).2 (gen.2.2.1 a h)
  have hThetaMem : auxWidth p θ ∈ LinearGroup D p := ⟨N, θ, 1, hTheta.1, (Matrix.mul_one _).symm, fun M _ _ => ⟨1, one_mem _, congruentMod_iff_entry_bounds.2 fun q => by
    rw [show castMap2 (1 : IntGL D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, adelic_map_one]; exact entry_bound_sub_self (norm_nonneg _)⟩⟩
  have r1 : IntegralChangeOfBasis (⟨y, 1, E⟩ : CoordinateFamily e) ⟨y, 1, E⟩ := by
    obtain ⟨_, -, -, -, -, _, _, a, -⟩ := bs.2.1
    exact (red.1 _ a.2.1).1
  have hThetaPowersRelated : ∀ i : ℕ, IntegralChangeOfBasis (⟨y, 1, E⟩ : CoordinateFamily e) ⟨y, 1 * auxWidth p θ ^ i, E⟩ := fun i => by
    obtain ⟨-, -, β, -, e1, -⟩ := id hTheta.1
    induction i with
    | zero => rwa [pow_zero, Matrix.mul_one]
    | succ i ih => exact (((red.2.1 _ _).2 ih).2.1 ⟨y, _, E * normProduct.ratMatrixToComplex β⟩ (.inr ⟨N, hNCoprimeP, θ, hTheta.1, θy.symm, by simp [pow_succ'],
        by rw [Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec, e1, rat_cast_single_one, Matrix.mul_one]⟩)).eventual_base_mem E
  obtain ⟨thetaLift, hEqOn⟩ := hRatAux _ (inner_frame_apply_eq_matrix_sum _ hThetaMem).2 (hThetaPowersRelated cFrame)
  obtain ⟨-, -, -, thetaExponent, hThetaAux, -, hPoint⟩ := (rat _ _ hEqOn).2 (Commute.pow_left hGammaAux.symm cFrame)
  rw [← pow_mul] at hPoint
  obtain ⟨η, hEta, hEtaBound, hEtaMulLe, hEtaLt, hEtaProp, hEtaEq, i, hIndexPower⟩ := (one_le_Co p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk hGamma scaleChain
    cg).2 t θ N hNCoprimeP hTheta hGenAux hGroupAux
  obtain ⟨j, sj⟩ := hRatAux η hEta hEtaBound
  obtain ⟨-, -, -, m, hm, hm', pp⟩ := (rat η j sj).2 hEtaMulLe
  have ηθ : η ^ m * auxWidth p θ ^ (cFrame * thetaExponent) = _ * _ := Commute.pow_pow (commute_of_fixes_offset hTheta.2.1 (G η hEta).1 hEtaProp) _ _
  have u0 := (rat _ _ pp.1).2 pp.2.1
  have hRatPoint := (rat _ _ hPoint.1).2 hPoint.2.1
  classical
  obtain ⟨ϱ, t1, t2, hTorOn⟩ := tor p e.toLoc (congrArg DominatesLogIterates.toTaggedSlotIndex eg) (by omega) b {j ^ m, thetaLift ^ thetaExponent} (mem_full_and_reduction_of_factorization bs.2.2.2.2.2).1 hCommAux.1
    bs.2.2.1 (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨u0.1, hCommAux.2 _ _ pp, u0.2.1, u0.2.2.1, ⟨trivial, cm pp.1 hPoint.1 ηθ⟩, pp.2.2⟩,
        hRatPoint.1, hCommAux.2 _ _ hPoint, hRatPoint.2.1, hRatPoint.2.2.1, ⟨cm hPoint.1 pp.1 ηθ.symm, trivial⟩, hPoint.2.2⟩)
  have hTorJPow := hTorOn _ (Finset.mem_insert_self _ _)
  have hTorThetaPow := hTorOn _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨B₀, hB₀⟩ := exists_valuation_pow_bound (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, hOrderAux⟩ := pass ⊤ _ b γ ϱ B₀ bs (mem_full_and_reduction_of_factorization bs.2.2.2.2.2).2 t1 t2 hB₀
  obtain ⟨c, x, h, a1, a2⟩ := hOrderAux.unit
  have traceOrthogonalCenter := (G.inv2 (mem_good_of_mem_levelSet hOrderAux.on.1)).1
  obtain ⟨𝔱, δ₀, d₀, mt, i0, c₀, hConst, e0, -, hHeightAux, -, ta, hTorControl⟩ := height_bound_of_coordinate_selection Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (hOrderAux.fix _ _ pp hTorJPow) (hEtaLt.pow hm)
  obtain ⟨δ', i', -, e'⟩ := hOrderAux.exists_rational_frobenius_lift R (by omega) mt
  obtain ⟨θ', hThetaLift⟩ := exists_conjugating_frobenius (hOrderAux.fix _ _ hPoint hTorThetaPow) traceOrthogonalCenter (ta _ hPoint.1.1 ηθ.symm)
  obtain ⟨tg, -, hTransferAux⟩ := hTLeL γ Z.a 𝔱 Z.y δ' _ hr.out h2 (by omega) gen mk hGamma cg hGroupAux hTheta hOrderAux.on.1 mt (ta γ hγ pp.2.1.symm)
    (Nat.mul_pos hOrderAux.frob.1 hR) i' e' ⟨_, θ', Nat.mul_pos h3 hThetaAux, hThetaLift⟩
  have n0 := (hEtaEq.pow m).1
  obtain ⟨η₁, j₁, q, N', p1, a₁, n1, s1, g1, sp⟩ := small p e eg (by omega) _ b γ θ N Z.a 𝔱 δ₀ _ (i * m) bs hNCoprimeP hTheta.1 θy hGammaAux.symm tg i0
    hHeightAux n0 (integral_of_monic_relation traceOrthogonalCenter (entry_bound_one_of_mem_levelSet hOrderAux.on.1) c₀ (denominatorBound_of_heightData hConst) e0 (hEtaEq.pow m)) (by
      obtain ⟨l, hl⟩ : ((r₀ * N) ^ i) ^ m ∣ (((r₀ * N) ^ (r₀ * N * p) ^ hLowerBound6) ^ m) ^ (i * m) := by
        rw [← pow_mul]
        exact pow_dvd_pow_of_dvd ((dvd_pow_self _ (pow_pos (Nat.mul_pos (Nat.mul_pos hr.out.pos hTheta.1.1) e.v.hp.1.pos) _).ne').trans
          (dvd_pow_self _ hm.ne')) _
      have := Lower2.mul (lower_of_level_bound traceOrthogonalCenter (entry_bound_one_of_mem_levelSet hOrderAux.on.1) c₀ (denominatorBound_of_heightData hConst) e0 (hIndexPower.pow m)) (k := l)
        (Nat.pos_of_mul_pos_left (hl ▸ pow_pos n0 _))
      rwa [mul_comm, ← hl] at this)
  have u1 := (rat _ _ p1.1).2 p1.2.1
  have hCommControl := (hTorControl ϱ t1 hTorJPow).2 j₁ p1.1.2.1 u1.2.1 (cm p1.1 pp.1 ((tg.2.2 _ p1.1.1).2 _ pp.1.1 a₁ (ta _ pp.1.1 rfl)))
  obtain ⟨targetSubspace, δ₁, d₁, m1, hTargetIndex, c₁, hTargetConst, e1, e2, -, -, -, hTargetTorControl⟩ := height_bound_of_coordinate_selection Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (hOrderAux.fix _ _ p1 hCommControl) g1
  obtain ⟨wn, approxPoint, hApproxPoint, t8⟩ := chart_assembly_proof p e eg (by omega) U t Λ _ b γ η₁ j₁ ϱ gen ap bs p1 (hTransferAux _ p1.1.1 a₁).1 (hTransferAux _ p1.1.1 a₁).2 t1 t2 hCommControl
    (hTargetTorControl ϱ t1 hCommControl).1
  obtain ⟨approxWitness, B₁, t9, t10, hB₁, hB₂⟩ := controlled_approx_of_same_point p e eg (by omega) Λ approxPoint j₁ u1.1 Z.E δ₁ Z.y N' hApproxPoint (t8 _ hCommControl)
    (hTargetTorControl approxPoint (diagonalTorsion_top hApproxPoint) (t8 _ hCommControl)).1 (by
      rw [Matrix.rank, LinearMap.range_eq_top.2 (a1.surjective_mulVec a2.1), finrank_top, Module.finrank_fin_fun]) e2 m1.1.1
    (absHeight_of_lower hTargetConst (lower_of_level_bound traceOrthogonalCenter (entry_bound_one_of_mem_levelSet hOrderAux.on.1) c₁ (denominatorBound_of_heightData hTargetConst) e1 n1)) (translate_eq_self_of_fixes_span m1.1.2.2 hTargetIndex.2.2)
  have hThetaPowCommute : auxWidth p θ ^ (cFrame * thetaExponent) * η₁ = _ * _ := Commute.pow_left ((tg.2.2 _ p1.1.1).1.2 a₁).2.symm _
  clear hTargetTorControl e2 e1 hTargetConst c₁ hTargetIndex m1 hTransferAux tg hThetaLift e' i' hTorControl ta hHeightAux e0 hConst c₀ i0 mt traceOrthogonalCenter a1 a2 a₁ hOrderAux
  obtain ⟨f, h₁, Q, Z, Δ, hOrderAux⟩ := pass Λ _ b γ approxWitness B₁ bs (mem_full_and_reduction_of_factorization wn).2 t9 (t10 _ (t8 _ t2)) hB₂
  obtain ⟨c, x, h, a1, a2⟩ := hOrderAux.unit
  have traceOrthogonalCenter := (G.inv2 (mem_good_of_mem_levelSet hOrderAux.on.1)).1
  obtain ⟨𝔱, δ₂, d₂, mt, hIndex, c₂, hConst2, e0, -, -, rk, ta, -⟩ := height_bound_of_coordinate_selection Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (hOrderAux.fix _ _ p1 (t10 _ (t8 _ hCommControl))) g1
  obtain ⟨θ', hSupported, hThetaLiftAux⟩ := exists_conjugating_frobenius (hOrderAux.fix _ _ hPoint (t10 _ (t8 _ hTorThetaPow))) traceOrthogonalCenter (ta _ hPoint.1.1 hThetaPowCommute)
  obtain ⟨x, hx, w, w', E', kw, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y U t Λ _ b γ approxWitness _ f h₁ Q Z Δ _ hY hP hBaseFact gen ap bs wn hOrderAux
    (hb p e.v _ (by omega))
  obtain ⟨α, β, a, b', hPairingBound, hProjection, dα, hFactorEq, hCentralizer, hBlockBound, mt', hShiftChain, δ, g2, hLeftComp, hRightComp, hSizeBound⟩ := hOrderAux.bounded_equiv_of_indep_specialization R G (by omega) hR bs.2.2.2.1 mt
    (ta γ hγ p1.2.1.symm) mv (cP2 * cRec)
  have tr : ∀ {z η}, auxWidth p z * Z.a = Z.a * η → auxWidth p (β * z * α) * w'⁻¹ = w'⁻¹ * η := fun h => by
    rw [adelic_map_mul, adelic_map_mul, Matrix.mul_assoc, ← hFactorEq, Matrix.mul_assoc, h, hFactorEq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← adelic_map_mul, hPairingBound,
      adelic_map_one, Matrix.one_mul]
  have hInvInv : w'⁻¹⁻¹ = w' := inv_eq_right_inv hCentralizer
  have tγ := (hShiftChain γ).1 (ta γ hγ p1.2.1.symm)
  have i0 := hIndex.map a b' hPairingBound hProjection
  have n0 := Lower2.lower_mul (Lower2.lower_mul (Lower2.inv2 dα hPairingBound) (lower_of_level_bound traceOrthogonalCenter (entry_bound_one_of_mem_levelSet hOrderAux.on.1) c₂ (denominatorBound_of_heightData hConst2) e0 n1)) dα
  have hDimLeDegreeAddRank : D.n ≤ (minpoly ℚ (β * δ₂ * α)).natDegree - 1 + Module.finrank ℚ (𝔱.map β.mulVecLin) := by
    have h4 := minpoly_degree_le_rational hCentralizer (tr e0) q
    have h5 := Submodule.finrank_map_le α.mulVecLin (𝔱.map β.mulVecLin)
    rw [← Submodule.map_comp, ← mulVecLin_mul, hProjection, mulVecLin_one, Submodule.map_id] at h5
    exact rk.trans (Nat.add_le_add (sp.trans (Nat.sub_le_sub_right h4 1)) h5)
  have hDenominator := fun δ N' i => den _ x _ δ _ N' mt' i0 i n0 hDimLeDegreeAddRank
  have hF := Nat.mul_pos hOrderAux.frob.1 hR
  obtain ⟨tg, hTransfer, -⟩ := hTLeL γ w'⁻¹ _ x (δ ^ (f * cRec)) (cRoot * (cP2 * cRec) * (f * cRec)) hr.out h2 (by omega) gen mk hGamma cg hGroupAux hTheta
    ((grp.1 _ (.inr ⟨3, rfl⟩)).2 _ kw).2.1 mt' (fun z h => by rw [hInvInv, ← mulVec_mulVec, tγ z h, mulVec_mulVec, hCentralizer, one_mulVec])
    (by positivity) (g2.pow _) (by
      rw [← Matrix.one_mul (auxWidth p _), ← hCentralizer, Matrix.mul_assoc _ w', hRightComp, Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.1 hCentralizer,
        Matrix.mul_one]) ⟨_, _, Nat.mul_pos h3 hThetaAux, hSupported.map a b' hPairingBound hProjection, tr hThetaLiftAux⟩
  rw [hInvInv] at hTransfer
  obtain ⟨⟨s1', hFirstAux⟩, s2⟩ := reduction_of_stabilizer_inputs p e eg (by omega) _ b γ u t θ N w w' _ U x bs mk hGamma hNCoprimeP hTheta hGenAux lw tg hx hTransfer fun M l => (st M l).1.2
  have hTwoLeXAddP : 2 ≤ X + p := le_add_of_le_of_nonneg hX2 p.cast_nonneg
  have lp : Le (X + p) p 1 := ⟨hTwoLeXAddP, p.cast_nonneg, by rw [pow_one]; linarith⟩
  have hBAddTwoBound : Le (X + p) (B + 2 : ℕ) 1 := ⟨hTwoLeXAddP, Nat.cast_nonneg _, by rw [pow_one]; exact le_add_of_le_of_nonneg hX p.cast_nonneg⟩
  refine ⟨_, _, x, w, _, _, δ, frobenius_level_bound_of_estimates
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ hGamma lw (G.inv2 hγ).1 (fun q => (entry_bound_one_of_mem_levelSet bs.2.2.2.1 q).2) hCentralizer hBlockBound mt' tγ i0 n0
    (hDenominator _ 1 i0).2.1 ⟨(hDenominator _ 1 i0).1, hDimLeDegreeAddRank⟩ (fun δ N' i => (hDenominator δ N' i).2.2) g2 hLeftComp hF hRightComp hSizeBound
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ ?_⟩) ?_ ?_ ?_, ?_,
    (hCombinedBound _ p B N N' B₁ f e.v.hp.1.one_lt lp hBAddTwoBound hN (hSmallBound _ p B N m N' lp hBAddTwoBound hN hm' s1) hB₁ hOrderAux.frob.2.1 _ rfl _ rfl).up (by omega),
    ⟨s1', fun N g a b c d f => (hFirstAux N g a b c d f).trans (Nat.cast_le.2 (Nat.le_add_left _ _))⟩, s2⟩
  iterate 4 omega
  rw [mul_comm cRoot]
  exact ((mul_dvd_mul_right hOrderAux.frob.2.2.1 cRec).trans (coordWeight_mul_dvd hR)).trans ((dvd_mul_right _ _).trans (coordWeight_mul_dvd hT))
end PureShimura2.LatticeModel
