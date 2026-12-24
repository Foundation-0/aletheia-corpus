/- Reading edition
Propagates an effective stabilizer witness through integral descent and Wronskian transfer
to an explicit quadratic bound, then combines periodic, auxiliary, and descent witnesses
into an effective conclusion.
-/

import P.SpecialPoints.C.ChosenConstantsFromStatements
import P.PureShimura.C.CongruenceGaloisBoundAssembly
import P.PureShimura.T.TripleProductCountingBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex Asymptotics PureShimura2.Z.logT
open Transfer4 (IsAdaptedPoint Lower2 queryKey digitIndex)
open W (Le HasBoundedRepresentative reindexRat)
open E (ComplexSubfield)
open PureShimura2.LinearGroup (sameValueAt_trans sameValueAt_symm congr_refl2 sameValueAt_mul2 congr_one_mul_comm)
theorem effective_descent_of_stabilizer (S : Scheme2) (pf : ValuationDecayExponentBound) (hSmul3 : AdaptedPointTransferByGaloisCompatibility) (continuous_automorphy_det : ConjugateModularFormTransfer) (integral_homogeneous_descent_of_fin : integralHomogeneousDescent) (cls : SchemeClassFromZeroBound) (sigma_equivariant : transferAcrossDomain) {D : Datum2} {c : ℕ} (hc : PureShimuraBounds2.EffectiveStabilizerBounds.C.geometricStabilizerBound S D c) :
    PureShimuraBounds2.EffectiveStabilizerBounds.C.periodicStabilizerConst S D (2 * D.n ^ 2 + 2 * c + 4) := by
  replace hc := fun y a => hc y a
  refine fun X B N k x y p v E n w m ψ lv hPrimary hSecondary ho hX hStAux st h o hundred_le_lam => by_contra fun ne => ?_
  generalize S.C D = C at hc hPrimary hSecondary ho st h o
  obtain ⟨hLevelBound, hLevelSpec, cp⟩ := id lv
  obtain ⟨k₀, wt⟩ := (first_index_card_le_two_pow_T C).full
  have hThetaCoords : ∀ i, D.IsAutomorphicForm N k₀ fun x => C.θ 3 x i := fun i =>
    ⟨(first_index_card_le_two_pow_T C).holomorphic i, fun γ g => (heightSubmodule.P.automorphic_of_tuple_coord wt i).2 γ (LinearGroup.roundedWeight_le_scaled hLevelSpec g)⟩
  obtain ⟨r, hRSpec, powAct⟩ := continuous_automorphy_det D C N k₀ hLevelBound hLevelSpec wt
  obtain ⟨e, f, e0, hEBound, hf⟩ := integral_homogeneous_descent_of_fin D _ (C.θ 3) N k₀ w n B ψ hThetaCoords h r hRSpec
  obtain ⟨cl, s, s1, s2, hClassSpec⟩ := cls D p E N v.hp.1 cp
  have nz := (first_index_card_le_two_pow_T C).model.ne
  have hMemX6 : ∀ g ∈ approxClosure D p E N, reindexRat g y ∈ D.X := fun g q => q.1.2 y hSecondary.1
  have ac : ∀ (γ : IntGL D.n) g, reindexRat (queryKey γ.1 * g) y = act2 γ (reindexRat g y) := fun γ g => (action_mul4 (castMap2 γ) g y).trans (actOn_intCast_eq_arithmeticAction γ _)
  obtain ⟨-, j, -, hZeroCaseBound, -⟩ := st 0 0 0 ⟨(EntrywiseAnalyticAt.P.relMatrix D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  have hEPos8 : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le hZeroCaseBound)
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have hOrderCondition := ho.1
  have := pf p v k _ _ s (fun g => f (reindexRat g y)) (fun g => C.θ 3 (reindexRat g y)) _ _ ((X + 2) ^ (2 * c))
    ((r * (e * m) : ℕ) / E - E * (r * (e * n * w) : ℕ)) hSecondary.2.1 (by positivity) (by positivity) (fun g q => ⟨fun z => ?_,
      (hf _ (hMemX6 g (s2 q))).1, ?_⟩) fun σ hσ => ?_
  · refine (le_mul_pow_of_div_sub_le (ρ := r * e) (by positivity) hEPos8 n.cast_nonneg w.cast_nonneg hStAux d0 s.card.cast_nonneg (by linarith)
      (by linarith) (by linarith) ((Nat.cast_le.2 s1).trans ((Nat.cast_pow _ _).trans_le
        (pow_le_pow_left₀ hEPos8.le (by linarith) _))) ?_).not_gt hundred_le_lam
    push_cast at this
    simpa only [mul_assoc] using this
  · obtain ⟨γ, a, i, z⟩ := (hf _ (hMemX6 g (s2 q))).2.1 z
    exact ne ⟨_, (cl g (s2 q) γ (LinearGroup.roundedWeight_le_scaled hLevelSpec a)).2 a, i, (congrArg _ (ac γ g)).trans z⟩
  · obtain ⟨g1, ⟨j, l, d⟩, -⟩ := s2 q
    obtain ⟨a, t, t0, b⟩ := hc y hSecondary.1 X g _ hOrderCondition ⟨nz y hSecondary.1, ho.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩ g1 d
    have := (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)
    have := Real.log_natCast_nonneg (p ^ j)
    exact ⟨a, t, t0, fun i => W.CramerKernelSpan.mono (b i) ((pow_le_pow_left₀ (by positivity) (by nlinarith) c).trans_eq
      (pow_mul _ 2 c).symm)⟩
  obtain ⟨u, mu⟩ := exists_positivePowerValues_of_fixed C hSecondary hσ
  obtain ⟨u₀, hUSpec⟩ := exists_positivePowerValues_of_fixed C hPrimary hσ
  have hSigmaAtY := hσ _ hSecondary.2.2.1
  obtain ⟨f', hExtendedInput, hf'⟩ := powAct σ y y u _ _ f hSigmaAtY mu hEBound fun x q => (hf x q).1
  generalize r * (e * n * w) = K at hEBound hExtendedInput hf hf' ⊢
  obtain ⟨x', realSquareMatrix⟩ := jet_block_map_eq_top C hLevelBound hLevelSpec mu x hPrimary.1
  obtain ⟨γ, g, rfl, cg⟩ := exists_congruence_elt_of_activity C hLevelBound realSquareMatrix hUSpec
  obtain ⟨v', hVPrimeSpec, hVPrimeBound⟩ := realSquareMatrix
  obtain ⟨α, j, a1, a2, a3, hAuxEstimate, l⟩ := st K _ f' ⟨hExtendedInput.1, fun x q => by
      obtain ⟨x₁, realSquareMatrix⟩ := jet_block_map_eq_top C hLevelBound hLevelSpec mu x q
      obtain ⟨t, -, t1, t2⟩ := hf' _ _ realSquareMatrix
      exact valuation_le_sup_pow v ((congrArg₂ (Le _ K) t2 t1).mpr (heightLe_scale (le_map_equiv (hf _ (C.wf _ _ _ _ realSquareMatrix.choose_spec.1).1).1 σ) t)) (nz x q),
    fun γ a x q t b => by
      rw [hExtendedInput.2 γ a x q, pow_mul, smul_left_injective ℂ (nz x q) (b.symm.trans (Z.Lower.modular_transform hThetaCoords a q))]; rfl⟩
    (hSmul3 D C σ _ x v' N _ _ (Option _) (fun i => i.elim f fun i x => C.θ 3 x i ^ K) (fun i => i.elim f' fun i x => C.θ 3 x i ^ K)
      hLevelBound hLevelSpec hSigmaAtY hVPrimeSpec (fun i => by cases i; exacts [⟨hEBound, hExtendedInput⟩, ⟨homogeneous_pow3 (hThetaCoords _) K, homogeneous_pow3 (hThetaCoords _) K⟩])
      (fun x q => (Function.ne_iff.1 (nz x q)).elim fun i n => ⟨some i, pow_ne_zero K n⟩) (fun z z' ⟨t, a, b⟩ => by
        obtain ⟨t, t0, t1, t2⟩ := hf' z z' ⟨t, a, sameValueAt_trans b hVPrimeBound⟩
        refine ⟨t ^ K, pow_ne_zero K t0, funext fun i => ?_⟩
        cases i
        exacts [t2, (congrArg (· ^ K) (congrFun t1 _)).trans ((mul_pow _ _ _).trans (congrArg _ (map_pow σ _ _).symm))]) none
      ((hf _ (action_mem_domain2 g hPrimary.1)).2.2 m fun δ a => by
        rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply]
        refine o _ (mul_mem (LinearGroup.roundedWeight_le_scaled hLevelSpec a) g) u u₀ ⟨σ, hσ, mu⟩ ⟨σ, hσ, hUSpec⟩ (sameValueAt_trans (sameValueAt_mul2 congr_refl2 ?_) cg)
        simpa using sameValueAt_mul2 (congr_one_of_mem_congruence a) (congr_refl2 (A := γ.1))))
  obtain ⟨g', q, realSquareMatrix⟩ := sigma_equivariant D C σ y u p E N v.hp.1 lv mu α ⟨a1, ⟨j, a2, a3⟩, hAuxEstimate⟩
  obtain ⟨δ, a, g₀, q₀, rfl⟩ := hClassSpec g' q
  obtain ⟨t, t0, t1, t2⟩ := hf' _ _ realSquareMatrix
  have n1 := nz _ (hMemX6 _ q)
  rw [ac, Z.Lower.modular_transform hThetaCoords a (hMemX6 _ (s2 q₀))] at t1 n1
  rw [ac, hEBound.2 δ a _ (hMemX6 _ (s2 q₀)), pow_mul, map_mul, map_pow σ _ K, ← mul_assoc, ← mul_pow] at t2
  have p0 := v.ν.pos (mul_ne_zero t0 ((map_ne_zero σ).2 (left_ne_zero_of_smul n1)))
  refine ⟨g₀, q₀, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (l.trans_eq ?_)) (pow_pos p0 K)⟩
  · exact ((congrArg v.ν t2).trans ((map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _)))).symm
  · rw [neg_sub, ← mul_assoc (v.ν _ ^ K), ← mul_pow, Real.mul_iSup_of_nonneg p0.le]
    refine congrArg (· ^ K * _) (iSup_congr fun i => (congrArg v.ν ((congrFun t1 i).trans ?_)).trans (map_mul _ _ _))
    exact (congrArg (t * ·) (map_mul σ _ _)).trans (mul_assoc _ _ _).symm
end PureShimura2.AlgebraicIdempotentExists.Q
namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex PureShimura2.Z.logT
open Transfer4 (RulePiece logT IsAdaptedPoint ForwardStep queryKey)
open W (reindexRat HasBoundedRepresentative)
open GeometricPointStabilizers (SymplecticGrowth IsSeparatedSet IsAdmissibleField)
theorem effective_witness_of_descent_and_aux {level17 : ℕ} (specLinear : PureShimuraBounds2.ScaleAtLeast65536 level17) (S : Scheme2) (isogeny_conjugation_holds : Auxiliary56.correspondenceIntertwinesLevelGroups) (hBound63 : Auxiliary56.vanishingOrderAxioms) (pl : FaithfulEmbeddingsFromColumns) (cls : SchemeClassFromZeroBound) (directionalDerivative11 : SubdataAndModularForms.boundedIntegralityClosure) {D₀ : Datum2} (cr : SubdataAndModularForms.hasBoundedRepresentationData D₀)
    {n c₁ c₂ c₃ : ℕ} (_ : D₀.n ≤ level17) (_ : c₁ ≤ level17) (_ : c₂ ≤ level17) (_ : c₃ ≤ level17) (hStab8 : PureShimuraBounds2.EffectiveStabilizerBounds.C.thetaComparisonBound S D₀ n c₁) (aux : PureShimuraBounds2.EffectiveStabilizerBounds.C.analyticDimensionBound2 S n c₂)
    (lp : PureShimuraBounds2.EffectiveStabilizerBounds.C.periodicStabilizerConst S D₀ c₃) : ∃ c ≤ PureShimuraBounds2.A 30 level17, PureShimuraBounds2.EffectiveStabilizerBounds.C.indexedSchemeStabilizerBound2 S D₀ n c := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨hCoreCondition, -⟩, -⟩, -⟩ := cr
  obtain ⟨e, _, he⟩ : ∃ e ≤ PureShimuraBounds2.A 20 level17, ∀ U : ℝ, 2 ≤ U → (4 * U ^ 2 + U + hSmulFixed U (fiberMap c₂ U + 1)) ^ c₂ ≤ U ^ e := by
    refine (PureShimuraBounds2.Setup6.exists_aeval_power_bound ((4 * .X ^ 2 + .X + hSmulFixed .X (fiberMap c₂ .X + 1)) ^ c₂)).imp fun e h => ⟨h.1.trans (by
      simp only [hSmulFixed, fiberMap, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_id]; repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis (by with_reducible assumption) | exact PureShimuraBounds2.Setup6.up (by with_reducible assumption) | exact PureShimuraBounds2.Setup6.constantLift specLinear (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad specLinear | apply PureShimuraBounds2.Setup6.segmentProfile specLinear | apply PureShimuraBounds2.Setup6.scale2 specLinear), fun U q => le_of_eq_of_le ?_ (h.2 U q)⟩
    simp only [hSmulFixed, fiberMap, map_pow, map_add, map_mul, map_one, Polynomial.aeval_X,
      show Polynomial.aeval U (4 : Polynomial ℕ) = 4 from map_natCast _ 4,
      show Polynomial.aeval U (3 : Polynomial ℕ) = 3 from map_natCast _ 3]
  replace cls := cls D₀
  have hTwoNSqLe : 2 * D₀.n ^ 2 ≤ PureShimuraBounds2.A 2 level17 := by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift specLinear (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad specLinear | apply PureShimuraBounds2.Setup6.segmentProfile specLinear | apply PureShimuraBounds2.Setup6.scale2 specLinear | apply PureShimuraBounds2.Setup6.toPoint2 specLinear
  generalize 2 * D₀.n ^ 2 = a at cls hTwoNSqLe
  refine ⟨(2 * a + 4 + 1) * (c₁ + a + c₃ + 1) * e, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift specLinear (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad specLinear | apply PureShimuraBounds2.Setup6.segmentProfile specLinear | apply PureShimuraBounds2.Setup6.scale2 specLinear | apply PureShimuraBounds2.Setup6.toPoint2 specLinear, ?_⟩
  intro D X Γ M A 𝒢 k x y x' p p' v v' E Z d R s0 hDegClosure projNumer projDenom projX _ cp hX st st' hFourthRoots hAlgLift
  obtain ⟨hDBound, hDown, lv, hTwoLeX, hXBound, lA, ι, Y₀, hLevelAux, hYAux, hA⟩ := id s0
  have hCoprimeLog : ∀ q, M.Coprime q → logT q (M ^ 3) := fun q c =>
    ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), c.pow_left 3⟩
  have hDyadicP := hCoprimeLog p (Nat.coprime_mul_iff_right.1 cp).1
  have hDyadicQ := hCoprimeLog p' (Nat.coprime_mul_iff_right.1 cp).2
  have hEPos8 := pos_of_forwardStep st
  obtain ⟨hELeX, ZX⟩ : (E : ℝ) ≤ X ∧ (Z : ℝ) ≤ X := by
    constructor <;> linarith [E.cast_nonneg (α := ℝ), Z.cast_nonneg (α := ℝ), p.cast_nonneg (α := ℝ), p'.cast_nonneg (α := ℝ)]
  obtain ⟨hCls, s₁, n₁, m₁, e₁⟩ := cls p E _ v.hp.1 hDyadicP.2.2
  obtain ⟨-, s₂, n₂, m₂, e₂⟩ := cls p' E _ v'.hp.1 hDyadicQ.2.2
  have fin : ∀ Q : Vec2 D.n ℝ → Prop, (∀ α ∈ A, ∃ g ∈ s₁, ∃ g' ∈ s₂, Q (reindexRat (α * g * g') x')) →
      ∃ Ξ : Finset _, R ≤ Ξ.card ∧ IsSeparatedSet D Γ Z Ξ ∧ ∀ b ∈ Ξ, Q b ∧ b ∈ productImage A s₁ s₂ x' := fun Q h => by
    choose! g a g' a' q using h
    refine (hAlgLift (fun α => if α ∈ A then g α * g' α else 1 * 1) fun α => ?_).imp fun Ξ o => ⟨o.1, o.2.1, fun b m => ?_⟩
    · split_ifs with i
      exacts [mul_mem_approxClosure_data (m₁ (a α i)) (m₂ (a' α i)), mul_mem_approxClosure_data (one_mem_approxClosure hEPos8) (one_mem_approxClosure hEPos8)]
    · obtain ⟨α, i, rfl⟩ := o.2.2 b m
      rw [if_pos i, ← Matrix.mul_assoc]
      exact ⟨q α i, mem_periodPoints_iff.2 ⟨α, i, _, a α i, _, a' α i, rfl⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨α₀, a₀⟩
  · obtain ⟨Ξ, l, -, q⟩ := fin (fun _ => False) fun _ m => (Finset.notMem_empty _ m).elim
    rw [Finset.eq_empty_of_forall_notMem fun b m => (q b m).1, Finset.card_empty, Nat.le_zero] at l
    rw [l, Nat.cast_zero]
    positivity
  by_contra! hundred_le_lam
  have hTBound : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (2 * a + 4 : ℕ) * X + 2 → j ≤ c₁ + a + c₃ + 1 →
      t ^ j ≤ (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) := fun t j t0 l l' => (pow_le_pow_left₀ t0 (l.trans (by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right (nat_add_one_le_pow hTwoLeX (2 * a + 4)) (show 0 ≤ X by linarith)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ (one_le_two.trans hTwoLeX)) l')
  rw [pow_mul, pow_mul] at hundred_le_lam
  generalize (X ^ (2 * a + 4 + 1)) ^ (c₁ + a + c₃ + 1) = U at hundred_le_lam hTBound
  push_cast at hTBound
  have hAXNonneg : 0 ≤ a * X := by positivity
  have hXLeU : X ≤ U := (pow_one X).symm.trans_le (hTBound X 1 (by linarith) (by linarith) (by omega))
  have hTwoLeU := hTwoLeX.trans hXLeU
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨r, w, z, em, hPairData, ch, w₁, w₂, lw, pb⟩ := hStab8 D ι Y₀ hDBound hDown hLevelAux
  have hCastLeU : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (hTBound (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have hHeightW := hCastLeU w (le_self_add.trans em.pos.2.2.2.2)
  have hHeightR := hCastLeU r (le_add_self.trans em.pos.2.2.2.2)
  have hHeightWTwo := hCastLeU w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A, ∀ g ∈ approxClosure D₀ p E (M ^ 3), encodedChartWitness ((S.C D₀).θ 3) z (α * g) w₁ w₂ U := fun α i g q => by
    obtain ⟨j, l, dg⟩ := q.2.1
    obtain ⟨hScaledNLe, hTagCapacity⟩ := mul_preserves_denominators (hA α i).1 lv.1 (hA α i).2.1 (equivariant_of_mem_approxClosure q) dg
    obtain ⟨p1, p2, hTwoPowLeAck, -, f, hResidueLift, hQuinticRel, hQuinticImage⟩ := pb _ _ hScaledNLe hTagCapacity (mul_pos lv.1 dg.1)
    have := Real.log_natCast_nonneg (M * p ^ j)
    refine ⟨p1, p2, hTwoPowLeAck, by linarith, f, hResidueLift, hQuinticRel, fun i => mono37 (hQuinticImage i) (hTBound _ _ (by positivity) ?_ (by omega)) fun _ _ => rfl⟩
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 lv.1.ne') (Nat.cast_ne_zero.2 dg.1.ne')]
    linarith [(Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)]
  have hPeriodSub : ∀ {q} {s t : Finset _} {u}, ↑s ⊆ approxClosure D₀ p E (M ^ 3) → ↑t ⊆ approxClosure D₀ q E (M ^ 3) → u ∈ D₀.X → ↑(productImage A s t u) ⊆ D.X := fun a b c _ m => by
    obtain ⟨α, i, g, j, g', l, rfl⟩ := mem_periodPoints_iff.1 m
    rw [reindexRat_mul]
    exact (pb α i g (a j)).1.2 _ ((b l).1.2 _ c)
  have hOneSub : ↑({1} : Finset (SquareMatrix D₀.n ℚ)) ⊆ approxClosure D₀ p E (M ^ 3) := fun g m => Finset.mem_singleton.1 m ▸ one_mem_approxClosure hEPos8
  obtain ⟨Ξ, hXiSub, i0, hPeriodYSub, hPeriodXSub, hUnionAux⟩ : ∃ Ξ : Finset _, ↑Ξ ⊆ D.X ∧ A.image (reindexRat · x) ⊆ Ξ ∧ productImage A {1} s₁ y ⊆ Ξ ∧ productImage A s₁ s₂ x' ⊆ Ξ ∧
      Real.log (1 + Ξ.card) ≤ (2 * a + 3 : ℕ) * X := ⟨A.image (reindexRat · x) ∪ productImage A {1} s₁ y ∪ productImage A s₁ s₂ x', fun b m =>
    (Finset.mem_union.1 m).elim (fun m => (Finset.mem_union.1 m).elim (fun m => let ⟨α, i, e⟩ := Finset.mem_image.1 m
      e ▸ (hA α i).1.2.2.2.1 x projNumer.1.1) fun m => hPeriodSub hOneSub m₁ projDenom.1.1 m) fun m => hPeriodSub m₁ m₂ projX.1.1 m,
    Finset.subset_union_left.trans Finset.subset_union_left, Finset.subset_union_right.trans Finset.subset_union_left,
    Finset.subset_union_right, log_card_le_of_bounds hTwoLeX lA hELeX n₁ n₂ ((Finset.card_union_le _ _).trans (add_le_add
      ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (card_product_image_le _ _ _ _))) (card_product_image_le _ _ _ _)))⟩
  obtain ⟨s, 𝔇, β, h, hChProp, wr⟩ := ch Ξ hXiSub
  have hLogNonneg : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  push_cast at hUnionAux
  replace hChProp := gaussianRayAgreement_mono hChProp (hTBound _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := gaussianRay_section_bounds hChProp
  have hp : ∀ b ∈ A.image (reindexRat · x), HasBoundedRepresentative (4 * U ^ 2) (s b) := fun b m => by
    obtain ⟨α, i, rfl⟩ := Finset.mem_image.1 m
    have := (pl _ _ _ _ _ _ _ _ _ _ (pb α i 1 (one_mem_approxClosure hEPos8))).1 x projNumer.1.1 X (by linarith)
    rw [Matrix.mul_one] at this
    exact uniformBasisDegreeBound_mono (hs _ (hXiSub (i0 m)) _ (this (coordinateRankEmbedding_ne_zero em (hXiSub (i0 m))) (size_bound_of_integral_size projNumer.1.1 projNumer.2.1)))
      (by nlinarith [mul_le_mul hHeightWTwo hXLeU (by linarith) (by linarith)])
  obtain ⟨K, K0, F, hFProp, hZeroBounded, hLowGapTop, hShift, -⟩ := aux D Γ M w Ξ (4 * U ^ 2) s 𝔇 β h hDown ⟨⟨r, _, z, (hCastLeU _ le_rfl).trans UY, em, hPairData,
    gaussianRayAgreement_mono hChProp UY⟩, wr, lv, by linarith, by linarith, hXiSub, _, i0 (Finset.mem_image_of_mem _ a₀),
      hp _ (Finset.mem_image_of_mem _ a₀)⟩ _ i0 (productImage A s₁ s₂ x') d Z R (hSmulFixed w (⌊fiberMap c₂ U⌋₊ + 1)) 0 hp
    (hFourthRoots.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b
      ((Finset.mem_image.1 m).imp fun _ e => ⟨e.1, e.2.symm⟩)⟩) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ fiberMap c₂ U by rw [fiberMap]; positivity)
        have := ZX.trans hXLeU
        have : 0 ≤ fiberMap c₂ U := by rw [fiberMap]; positivity
        simp only [hSmulFixed]
        push_cast
        gcongr) (he U hTwoLeU)) d.cast_nonneg) hundred_le_lam)
  have hEquivariant : ∀ α ∈ A, ∀ δ ∈ D₀.level2 (M ^ 3), ∃ γ ∈ Γ, ∀ (g : SquareMatrix D₀.n ℚ) u, reindexRat (α * (queryKey δ.1 * g)) u = act2 γ (reindexRat (α * g) u) :=
    fun α i δ q => ((isogeny_conjugation_holds D₀ D n X Γ M A hCoreCondition s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun g u => by
      rw [← Matrix.mul_assoc, o.2, Matrix.mul_assoc, reindexRat_mul, reindexRat_intMatrix_eq_action]⟩
  have hGamma := (hBound63 D).2.2 Γ lv.2.2.2 _ F hFProp
  have hPeriodStep : ∀ {q} (u : RulePiece q) (t₀ t₁ : Finset (SquareMatrix D₀.n ℚ)) u₀ u₁ (j : ℕ), logT q (M ^ 3) → IsAdmissibleField S M 𝒢 k X u₀ → IsAdmissibleField S M 𝒢 k X u₁ →
      ForwardStep (S.C D₀) u E (M ^ 3) u₀ u₁ → ↑t₀ ⊆ approxClosure D₀ p E (M ^ 3) → t₀.card ≤ E ^ a → (∀ g ∈ t₀, ∀ γ ∈ D₀.level2 3,
        ∃ δ ∈ D₀.level2 (M ^ 3), ∃ g' ∈ t₀, queryKey γ.1 * g * queryKey γ⁻¹.1 = queryKey δ.1 * g') →
      (∀ g ∈ approxClosure D₀ q E (M ^ 3), ∃ δ ∈ D₀.level2 (M ^ 3), ∃ g' ∈ t₁, g = queryKey δ.1 * g') → productImage A t₀ t₁ u₁ ⊆ Ξ →
      (∀ α ∈ A, ∃ g ∈ t₀, IsAdaptedPoint D F (reindexRat (α * g) u₀) ((K + j) * (⌊fiberMap c₂ U⌋₊ + 1) + j)) →
      ∀ α ∈ A, ∃ g ∈ t₀, ∃ g' ∈ t₁, IsAdaptedPoint D F (reindexRat (α * g * g') u₁) j := by
    intro q u t₀ t₁ u₀ u₁ j lq p0 p1 st m0 n0 powAct hBeforeSub sub o α i
    by_contra! no
    obtain ⟨k', G, hIgnore, hScaledFixed, hGraphDefect, hGBound, hLocal⟩ := hShift j (productImage {α} t₀ t₁ u₁) (fun b m => let ⟨_, a, c⟩ := mem_periodPoints_iff.1 m
      sub (mem_periodPoints_iff.2 ⟨_, Finset.mem_singleton.1 a ▸ i, c⟩)) fun b m => by
        obtain ⟨_, a, g, c, g', c', rfl⟩ := mem_periodPoints_iff.1 m
        exact Finset.mem_singleton.1 a ▸ no g c g' c'
    choose! ψ h1 h2 h3 using fun g (m : g ∈ t₀) => (pl _ _ _ _ _ _ _ _ _ _ (pb α i g (m0 m))).2 _ _ G hScaledFixed.1.1
      ((directionalDerivative11 _ _ _ _ _ _ _ _ _ _ z one_pos hGraphDefect).1 sz)
    obtain ⟨g, c, l, z0⟩ := lp (2 * X) _ _ k u₀ u₁ q u E _ _ ((K + j) * (⌊fiberMap c₂ U⌋₊ + 1)) (fun l => ψ (t₀.equivFin.symm l)) lq
      p0.1 p1.1 ⟨by linarith, p1.2.1.2.imp fun _ a => ⟨a.1, fun i => ⟨(a.2 i).1, W.CramerKernelSpan.mono (a.2 i).2 (by linarith)⟩⟩⟩
      (by linarith [p1.2.2.1]) (by positivity) st (fun l => ⟨h1 _ (Subtype.prop _), h2 _ (Subtype.prop _)⟩)
      (fun γ c t t' g1 g2 cg => by
        obtain ⟨_, -, hInvSpec⟩ := (S.C D₀).inv _ _ _ _ g1.choose_spec.2
        obtain ⟨β, b, γ', c', e⟩ := hDegClosure γ c (mem_submonoid_of_congr lq.1 𝒢 (hInvSpec _ lq.1) cg (p1.2.2.2 t g1) (p0.2.2.2 t' g2)) α i
        obtain ⟨g, m, o⟩ := o β b
        obtain ⟨δ, c1, g', m', e'⟩ := powAct g m γ c
        obtain ⟨γ₁, c2, e1⟩ := hEquivariant α i δ c1
        have hMemX6 := (pb α i g' (m0 m')).1.2 _ (action_mem_domain2 c p0.1.1)
        refine ⟨t₀.equivFin ⟨g', m'⟩, ?_⟩
        rw [Equiv.symm_apply_apply]
        refine (h3 g' m' _ (action_mem_domain2 c p0.1.1)).2 _ (hLocal _ hMemX6 _ ((hGamma γ₁ c2 _ hMemX6 _).1 ?_))
        have := (hGamma γ' c' _ ((pb β b g (m0 m)).1.2 _ p0.1.1) _).2 o
        change IsAdaptedPoint D F (act2 γ₁ (reindexRat (α * g') _)) _
        change IsAdaptedPoint D F (act2 γ' (reindexRat (β * g) _)) _ at this
        rwa [← e1, ← e', ← reindexRat_intMatrix_eq_action, ← reindexRat_mul, Matrix.mul_assoc, Matrix.mul_assoc, cast_inv_mul_cast2, Matrix.mul_one, ← Matrix.mul_assoc, e,
          Matrix.mul_assoc, reindexRat_mul, reindexRat_intMatrix_eq_action]) (by
        push_cast
        simp only [mul_one]
        exact budget_lt_floor_bound hTwoLeU (by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg (by positivity) r.cast_nonneg
          ((Nat.cast_le.2 n0).trans ((Nat.cast_pow _ _).trans_le (hTBound _ _ E.cast_nonneg (by linarith) (by omega)))) hIgnore
          (hCastLeU w₁ (le_self_add.trans lw)) hHeightWTwo (hTBound _ _ (by positivity) (by linarith) (by omega)) hHeightR)
    generalize t₀.equivFin.symm l = g₀ at z0
    obtain ⟨g₀, m⟩ := g₀
    replace z0 := (h3 g₀ m _ (c.1.2 _ p1.1.1)).1 z0
    obtain ⟨δ, c1, g₁, m1, rfl⟩ := hBeforeSub g c
    obtain ⟨δ', c2, g', m', e'⟩ := powAct g₀ m δ⁻¹ (LinearGroup.roundedWeight_le_scaled lq.2.1 (inv_mem c1))
    obtain ⟨γ, hGammaMem, e1⟩ := hEquivariant α i _ (mul_mem c1 c2)
    have mm := mem_periodPoints_iff.2 ⟨α, Finset.mem_singleton_self α, g', m', g₁, m1, rfl (a := reindexRat (α * g' * g₁) u₁)⟩
    have e2 : reindexRat (α * g₀) (reindexRat (queryKey δ.1 * g₁) u₁) = act2 γ (reindexRat (α * g' * g₁) u₁) := by
      rw [reindexRat_mul (α * g'), ← e1, castMatrix_mul3, Matrix.mul_assoc, ← e', inv_inv, ← Matrix.mul_assoc (queryKey δ.1),
        ← Matrix.mul_assoc (queryKey δ.1), show queryKey δ.1 * queryKey δ⁻¹.1 = 1 from evalPolynomial_mul_inv δ, Matrix.one_mul, reindexRat_mul (queryKey δ.1), ← reindexRat_mul,
        Matrix.mul_assoc]
    have := hScaledFixed.2 γ⁻¹ (inv_mem hGammaMem) _ (action_mem_domain2 (lv.2.2.2 hGammaMem) (hXiSub (sub (mem_periodPoints_iff.2 ⟨α, i, g', m', g₁, m1, rfl⟩))))
    rw [LinearGroup.arithmetic_action_inv_apply2, ← e2, show G (reindexRat (α * g₀) (reindexRat (queryKey δ.1 * g₁) u₁)) = 0 from z0, mul_zero] at this
    exact hGBound _ mm this
  obtain ⟨hFin, l, fr, q⟩ := fin (IsAdaptedPoint D F · (w * K)) (hPeriodStep v' s₁ s₂ y x' _ hDyadicQ projDenom projX st' m₁ n₁
    (fun g m γ c => e₁ _ (hCls g (m₁ m) γ c).1) e₂ hPeriodXSub fun α i => by
      obtain ⟨_, m, o⟩ := hPeriodStep v {1} s₁ x y ((K + w * K) * (⌊fiberMap c₂ U⌋₊ + 1) + w * K) hDyadicP projNumer projDenom st hOneSub (Nat.one_le_pow _ _ hEPos8)
        (fun g m γ _ => ⟨1, one_mem _, g, m, by
          rw [Finset.mem_singleton.1 m, Matrix.mul_one, ← castMatrix_mul3, mul_inv_cancel, Matrix.mul_one]⟩) e₁ hPeriodYSub
        (fun α i => ⟨1, Finset.mem_singleton_self _, by
          rw [Matrix.mul_one]
          exact (congrArg _ (by rw [hSmulFixed]; ring)).mp (hZeroBounded _ (Finset.mem_image_of_mem _ i))⟩) α i
      rwa [Finset.mem_singleton.1 m, Matrix.mul_one] at o)
  obtain ⟨b, m, o⟩ := hLowGapTop hFin (fun b m => ⟨1, one_mem _, b, (q b m).2, (EntrywiseAnalyticAt.P.arithmeticAction_one_apply b).symm⟩) l fr
  exact o (q b m).1
end PureShimura2.AlgebraicIdempotentExists.Q
