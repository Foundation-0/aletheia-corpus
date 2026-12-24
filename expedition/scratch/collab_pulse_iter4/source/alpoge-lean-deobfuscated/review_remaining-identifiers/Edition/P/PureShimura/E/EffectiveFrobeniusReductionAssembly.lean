/- Reading edition
Establishes Galois frame transport, Frobenius matrix factorization, and chart isogeny
compatibility, then combines rigidity, valuation, descent, and effective divisibility
inputs to prove the effective Frobenius reduction theorem.
-/

import P.PureShimura.F.FrobeniusLiftMatrixConstruction
import P.PureShimura.U.UniformPrimeBoundsForThetaBases

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HeightCountStatement.N
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K PureShimura2.LatticeModel.A PureShimura2.LatticeModel.Witness PureShimura2.MatrixGroup
open normProduct (Place2 GaussianRayAgreement IsBoundedIsogeny translateWitt ratMatrixToComplex queryKey ThetaRatioCoordinates)
open ModPFrobenius (rescaleRange Condition IsGoodPoint4)
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : HasLocalProductExpansion C p} {d : ℕ} {a : GaussianRayAgreement e.v C e.s 3} {α : SquareMatrix D.n ℚ}
  {x : a.R →+* e.v.V} {y y' : Vec2 D.n ℝ} {E E' : Matrix (Fin e.s.N) (Fin D.n) ℂ} {u : ℕ → SquareMatrix D.n ℤ}

theorem exists_frame_after_step (m : a ∈ e.𝒜 3) (o : a.On2 x y E) (h : C.GaloisCompatibleData e.σ y y' u) : ∃ E', a.On2 (e.σ'.comp x) y' E' := by
  obtain ⟨-, X, s, -, q⟩ := (C.ex 3 _ three_pos dvd_rfl (e.exists_iterated_contraction.fix _ (.inl e.hTransfer5.1)).1).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨i, f, co, -⟩ := e.F.fn 3 a m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  exact exists_on_of_theta_proportional co m X (s := s * e.σ (C.θ 3 y i)) fun l => by
    rw [q, RingHom.comp_apply, e.hTransfer5.2, t, mul_assoc, ← map_mul, mul_div_cancel₀ _ n]; rfl
theorem exists_regular_frobenius_factorization {δ₀} (c : d.Coprime p) (h : IsBoundedIsogeny D D d δ₀) (fx : translateWitt δ₀ e.c = e.c) (hd : IsBoundedIsogeny D D p e.δ) (localShiftPoint : ∀ k, e.E₀ * ratMatrixToComplex δ₀ = matrixToComplex e k * e.E₀ →
    ∃ g, (p : ℂ) • (e.E₀ * ratMatrixToComplex e.δ) = matrixToComplex e (hCofWeight p e.H e.μ _ * g) * e.E₀) : ∃ E' G, e.a₀.On2 (e.σ'.comp e.x₀) e.c E' ∧
      (p : ℂ) • (E' * ratMatrixToComplex e.δ) = matrixToComplex e G * e.E₀ ∧ IsRegular G.det ∧ ∃ g, G = hCofWeight p e.H e.μ _ * g := by
  obtain ⟨m, o⟩ := e.initialMem
  obtain ⟨u, mk⟩ := (e.exists_iterated_contraction.fix _ (.inl e.hTransfer5.1)).2
  obtain ⟨E', o'⟩ := exists_frame_after_step m o mk
  obtain ⟨k, E₁, o₁, q₁⟩ := exists_conditionAt m c h (fx.symm ▸ o)
  obtain ⟨g, q⟩ := localShiftPoint k (model_hom_ext_of_projection m (fx ▸ o₁) o ▸ q₁)
  obtain ⟨k', t⟩ := exists_conditionAt m c (admissible_one2 h.1) ((rational_action_one e.c).symm ▸ o')
  have f := (PolynomialAction.isAut_unipotent_real ⟨d, 1, c, admissible_one2 h.1, t⟩ m).2
  obtain ⟨E₂, o₂, q₂⟩ := t
  rw [rational_action_one] at o₂
  rw [rat_cast_single_one, Matrix.mul_one] at q₂
  have z : (p : ℂ) • (E₂ * ratMatrixToComplex e.δ) = matrixToComplex e (k' * (hCofWeight p e.H e.μ _ * g)) * e.E₀ := by
    rw [q₂, Matrix.mul_assoc, ← Matrix.mul_smul, q, ← Matrix.mul_assoc, ← map_mul]
  refine ⟨E₂, _, o₂, z, .of_ne_zero fun n => ?_, _, by
    rw [← mul_assoc, (e.K.hRelation3 _ _ e.pad.2 (Ideal.mem_span_singleton_self _)).mul_index_eq_index_mul_shift f, mul_assoc]⟩
  obtain ⟨w, hwNeZero, hVecMulZero⟩ := exists_vecMul_eq_zero_iff.2 ((e.v.V.subtype.map_det _).symm.trans ((congrArg _ n).trans (map_zero _)))
  have := congrArg (of (fun _ : Fin e.s.N => w) * · * ratMatrixToComplex e.δ⁻¹) z
  simp only [← Matrix.mul_assoc _ _ e.E₀, show of (fun _ => w) * matrixToComplex e _ = 0 from Matrix.ext fun _ => congrFun hVecMulZero, Matrix.zero_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ratMatrix_mul_inv_of_isogeny hd, Matrix.mul_one, smul_eq_zero, Nat.cast_eq_zero, hd.1.ne', false_or] at this
  exact hwNeZero (funext fun i => congrFun₂ (left_cancel_of_onChart o₂ (this.trans (Matrix.zero_mul _).symm)) i i)
theorem step_and_coprime_lift_of_fixed (relfinrank_bounds_of_orbit_card : AdaptedValuationEstimates) (hd : IsBoundedIsogeny D D p e.δ) (fx : translateWitt e.δ e.c = e.c) (hOn6 : e.a₀.On2 (e.σ'.comp e.x₀) e.c E')
    (q₀ : (p : ℂ) • (E' * ratMatrixToComplex e.δ) = matrixToComplex e e.G₀ * e.E₀) : FixesInvariantVectors D e.δ ∧ ∀ a ∈ e.𝒜 3, ∀ x d α k, Nat.Coprime d p → IsBoundedIsogeny D D d α → TranslatedFrameRelation a x α k →
      ∃ α' β, IsBoundedIsogeny D D d α' ∧ β * α = α' * e.δ ∧ FixesInvariantVectors D β ∧ natSmulCancels a β x k (translateWitt α e.c) := by
  obtain ⟨u, mk⟩ := (e.exists_iterated_contraction.fix _ (.inl e.hTransfer5.1)).2
  refine (relfinrank_bounds_of_orbit_card D C p _ _ _ _ _ _ _ u Fact.out e.K.hp.2 e.exists_iterated_contraction hd e.hTransfer5.1 fx mk).imp_right fun t a m x d α k c h w => ?_
  obtain ⟨α', β, u', a1, a2, a3, hIterAckFour, hIterAckFive, hTail⟩ := t d α c h
  have r := bounded_det2 (PolynomialAction.isAut_unipotent_real ⟨d, α, c, h, w⟩ m).1
  obtain ⟨E, o, q⟩ := w
  obtain ⟨F, o'⟩ := exists_frame_after_step m o a2
  have s := e.F.sg _ _ (.inl e.hTransfer5.1) e.hTransfer5.2 _ e.initialMem.1 a m d α α' _ _ _ _ _ _ _ _ _ _ _ h e.initialMem.2 o mk a2 a3 hOn6 o' q
  refine ⟨α', β, a1, hIterAckFour, hTail, hIterAckFive, E, F, o, by rwa [← rational_action_mul, hIterAckFour, rational_action_mul, fx], ?_⟩
  rw [← Matrix.mul_one E, ← mul_one (ratMatrixToComplex β), ← ratMatrix_mul_inv_of_isogeny h, ← Matrix.mul_assoc E, q, ← Matrix.mul_assoc (matrixToComplex e _), ← Matrix.mul_assoc (matrixToComplex e _),
    ← map_mul, nonsing_inv_mul_cancel_right _ _ r, map_mul, Matrix.mul_assoc _ _ e.E₀, ← q₀, ← mul_assoc, ← rat_cast_int_matrix_mulVec, hIterAckFour, rat_cast_int_matrix_mulVec,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc _ E',
    show matrixToComplex e (k.map e.σ') = (matrixToComplex e k).map e.σ from Matrix.ext fun _ _ => e.hTransfer5.2 _]
theorem uniformResidues_of_isUnit_eval {i f} (co : ThetaRatioCoordinates a i f) (o : a.On2 x y E) {h : MvPolynomial (Fin (C.r 3)) ℤ} (n : IsUnit (x (MvPolynomial.aeval f h))) :
    normProduct.UniformResiduesBelowDepth e.v C (h.map (Int.castRingHom _)) y := ⟨i, (co _ _ _ o).1, by
  have : (e.v.V.subtype.comp x).comp (MvPolynomial.aeval f).toRingHom = (MvPolynomial.aeval (R := e.v.V)
      fun j => C.θ 3 y j / C.θ 3 y i).toRingHom.comp (MvPolynomial.map (Int.castRingHom _)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun j => by simp [(co _ _ _ o).2]
  exact (congrArg _ (DFunLike.congr_fun this h)).symm.trans ((e.v.V.valuation_eq_one_iff _).1 n)⟩
theorem mul_mem15 {V : ValuationSubring ℂ} {κ : Type} {F G : MvPowerSeries κ ℂ} (h : rescaleRange V F) (h' : rescaleRange V G) : rescaleRange V (F * G) := fun a => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact sum_mem fun _ _ => mul_mem (h _) (h' _)
theorem boundedGraphInput_of_height_bound (frame_relation_congruence_invariance : frameRelationCongruenceInvariance) {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {ε : m.κ ≃ Fin (C.r 3)} {δ : T.G} (hδ : e.δ = o.mat δ) (is : Is o 1 C 3 m)
    (inj : ∀ x, (m.CoordinateFamily e.v.V x → ∃ I τ, IsGoodPoint4 m e.v.V x I τ) ∧ ∀ I τ, IsGoodPoint4 m e.v.V x I τ → ∀ a : m.A e.v.V ⊤, rescaleRange e.v.V (τ a.1))
    (hReduction56 : ∀ x, normProduct.inSomeLocalChart e.v C (o.pr x) → ∃ t : ℂˣ, m.CoordinateFamily e.v.V (t • x)) (huSpec3 : SquareMatrix3.FrobeniusCompatibility3 e.v C o m δ)
    (rowSchedule : ∀ y, m.CoordinateFamily e.v.V y → ∃ s : ℂˣ, m.CoordinateFamily e.v.V (s • δ • y)) (relation_of_limit : a ∈ e.𝒜 3) {i f} (co : ThetaRatioCoordinates a i f)
    (exp : ∀ x y E I τ, a.On2 x (o.pr y) E → IsGoodPoint4 m e.v.V y I τ → ∃ Θ : a.R →+* ModPFrobenius.productCoeff T ℂ, (∀ r, rescaleRange e.v.V (Θ r) ∧
      MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (ε.symm l)) = Θ (f l) * τ (m.z (ε.symm j)))
    {B : Type} [CommRing B] {ι : a.R →+* B} {On2 g} (height_bound_of_offdiag : normProduct.powerSeriesChartCompatible a ι On2 g o m ε.symm f) : BoundedGraphInput a ι On2 g i f :=
    fun s φ x y E γ c s1 l n s2 h q => by
  have X := (inChart_of_onChart h).choose_spec.1
  obtain ⟨y, rfl, pt⟩ : ∃ z, o.pr z = y ∧ m.CoordinateFamily e.v.V z := by
    obtain ⟨z, rfl⟩ := o.im.1.ge X
    exact (hReduction56 z (inChart_of_onChart h)).elim fun t u => ⟨_, ((o.im.2 _ _).2 ⟨t, rfl⟩).symm, u⟩
  obtain ⟨I, τ, hTauSpec⟩ := (inj y).1 pt
  obtain ⟨Θ, t1, t2⟩ := exp x y E I τ h hTauSpec
  obtain ⟨g', hg⟩ := (o.inj.2 _).2 ⟨1, height_of_mem_congruence c⟩
  have hInvMem : g'⁻¹ ∈ m.Γ := inv_mem ((is.level2 g').2 ⟨γ, c, (one_mul _).trans (hg.trans (mul_one _).symm)⟩)
  have hFixZ : ∀ j, T.ρ g'⁻¹ (m.z j) = m.z j := fun j => (m.full _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ hInvMem
  have ev : ∀ (g : T.G) y f, T.ev (g • y) f = T.ev y (T.ρ g⁻¹ f) := fun g y f => by
    rw [← T.ev_smul_action g (T.ρ g⁻¹ f), ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  have hFixDegree : ∀ c, T.ρ g'⁻¹ (m.generatorMonomial c) = m.generatorMonomial c := fun c => by simp only [AuxiliaryBounds.termModel.generatorMonomial, Finsupp.prod, map_prod, map_pow, hFixZ]
  have hPtSmul : m.CoordinateFamily e.v.V (g' • y) := by simpa only [AuxiliaryBounds.termModel.CoordinateFamily, ev, hFixZ, hFixDegree] using pt
  have f1 : f i = 1 := (den relation_of_limit).eq e.pad.1 hNormLeR prime_condition_of_descent fun x ⟨_, _, _, _, _, _, u, _⟩ => Subtype.ext (((co _ _ _ u).2 i).trans
    ((div_self (co _ _ _ u).1.2.1).trans (by simp)))
  have s1' : ∀ r, s (ι r) = r := DFunLike.congr_fun s1
  have k := height_bound_of_offdiag _ y (δ * g') I τ (Θ.comp s) (by rwa [map_mul, hg, ← hδ]) hTauSpec (fun r => (t1 _).2) (by
    simpa only [RingHom.comp_apply, s1'] using t2) i
  have hTauShift : ∀ j, τ (T.ρ (δ * g')⁻¹ (m.z j)) = Θ (φ (f (ε j))) * τ (T.ρ (δ * g')⁻¹ (m.z (ε.symm i))) := fun j =>
    mul_left_cancel₀ (a := Θ (s (g i))) (fun z => n (Subtype.ext ((t1 _).2.symm.trans (z ▸ map_zero _)))) (by
      simpa only [RingHom.comp_apply, ε.symm_apply_apply, ← mul_assoc, ← map_mul, ← s2] using k (ε j))
  have hTauEq : ∀ j, τ (m.z j) = Θ (f (ε j)) * τ (m.z (ε.symm i)) := fun j => by simpa [f1] using t2 i (ε j)
  have un : ∀ (g : T.G) {F : m.κ → _} {w}, (∀ j, τ (T.ρ g⁻¹ (m.z j)) = F j * w) → IsUnit w := fun g F w r => by
    obtain ⟨J, u, -⟩ := m.theta_tangent_eq_zero_of_proportional (g • y)
    rw [map_mul, ev, ← hTauSpec.2.2.1, r, map_mul] at u
    exact MvPowerSeries.isUnit_iff_constantCoeff.2 (right_ne_zero_of_mul (left_ne_zero_of_mul u)).isUnit
  obtain ⟨w, hw⟩ := un _ hTauShift
  obtain ⟨t, ht⟩ := rowSchedule _ hPtSmul
  rw [hδ]
  refine frame_relation_congruence_invariance D C p _ _ _ X γ c ?_
  rw [← mulVec_castInt_eq, ← hg, ← o.eqv]
  refine huSpec3.frobenius_orbit_lift_of_inputs 1 (T.ρ δ⁻¹) _ I (τ.comp (T.ρ g'⁻¹)) (fun x f => by rw [one_smul, ev]) ⟨hPtSmul, ?_, fun f => (hTauSpec.2.2.1 _).trans (ev _ _ _).symm,
    fun b => by rw [ev, hFixZ]; exact (congrArg τ (hFixZ _)).trans (hTauSpec.2.2.2 b)⟩ ⟨τ (m.z (ε.symm i)) ^ p * w⁻¹.1, t,
    ((un 1 (by simpa using hTauEq)).pow p).mul w⁻¹.isUnit, ht, fun j a => ?_⟩
  · simpa only [ModPFrobenius.logHeight2, ev, map_mul, hFixZ, hFixDegree, m.hJMem5 I _ hInvMem] using hTauSpec.2.1
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (l (f (ε j)))
  have : τ (m.z (ε.symm i)) ^ p * w⁻¹.1 * τ (T.ρ g'⁻¹ (T.ρ δ⁻¹ (m.z j))) - τ (T.ρ g'⁻¹ (m.z j)) ^ p =
      MvPowerSeries.C (p : ℂ) * (τ (m.z (ε.symm i) ^ p) * Θ r) := by
    rw [← AlgEquiv.mul_apply, ← map_mul T.ρ, ← _root_.mul_inv_rev, hTauShift, ← hw, hFixZ, hTauEq j, eq_add_of_sub_eq hr, map_add, map_mul, map_pow, map_pow,
      map_natCast, map_natCast]
    linear_combination τ (m.z (ε.symm i)) ^ p * (p * Θ r + Θ (f (ε j)) ^ p) * w.inv_mul
  refine (congrArg (fun F => e.v.V.valuation (MvPowerSeries.coeff a F)) this).trans_lt ?_
  rw [MvPowerSeries.coeff_C_mul, map_mul]
  exact (mul_le_of_le_one_right' ((e.v.V.valuation_le_one_iff _).2 (mul_mem15 ((inj y).2 I τ hTauSpec
    ⟨_, pow_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) p⟩) (t1 r).1 a))).trans_lt e.v.lt

theorem effective_frob_reduction_assembly {ℱ : ℕ → ℕ} {S : Scheme2} (hGround6 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (norm2 : IsPrimrecBoundedIndex.EtaleChartLiftingStatement) (sec : IsPrimrecBoundedIndex.AnalyticCurveStatement) (inj : ModPFrobenius.GoodPointStatement) (etale_chart_unique_lift : etaleChartUniqueLiftInput) (exists_symmetric_section : residueEtaleJacobianSelection) (congruence_invariant_frame_rigidity : congruenceInvariantFrameRigidity)
    (frame_relation_congruence_invariance : frameRelationCongruenceInvariance) (relfinrank_bounds_of_orbit_card : AdaptedValuationEstimates) (hStep71 : integralHomogeneousDescent) (ind : InducedHomFamilyExists) (hReduction56 : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S) (localShiftPoint : PureShimuraBounds2.M.FrobHodgeFrameDivisibility ℱ) : PureShimuraBounds2.M.ExistsFrobFrameOperator (PureShimuraBounds2.hxPolar ℱ) S := by
  intro D 𝔱 T o m x R hSetup z₀ _ ε _ s l H μ N K 𝒢 sh hScaleChain p hp n₀ v r m₀ δ g 𝒜 F
  have b := hSetup.2.1
  have is := z₀.is
  let slotIndex : TaggedSlotIndex := ⟨s, l, H, μ, sh.2.1, sh.1.symm, sh.2.2⟩
  obtain ⟨d, δ₀, dl, h₀, f₀, localShiftPoint⟩ := localShiftPoint D _ 𝔱 R hSetup
  replace hReduction56 := (hReduction56 D _ 3 T o m R z₀).2
  rw [sh.1] at hScaleChain
  obtain ⟨c, cl, -, inc⟩ := uniform_bound_of_groundRelation hGround6 _ _ H sh.2.1 R hSetup.1.1 hScaleChain
  have k := codeBit_closed IsPrimrecBoundedIndex.hasActiveRole IsPrimrecBoundedIndex.exists_aux_bound_of_ack_estimates IsPrimrecBoundedIndex.hgZero2
  have mor := IsPrimrecBoundedIndex.chartComparison_holds
  have can := IsPrimrecBoundedIndex.evaluation_eq_and_mem_of_height_bounds
  have ext := IsPrimrecBoundedIndex.residuePowerLifting
  have n : (¬ p ∣ d ∧ ℱ R < p) ∧ c + rowSchedule k slotIndex + rowSchedule IsPrimrecBoundedIndex.parameterFiber slotIndex + rowSchedule mor slotIndex + rowSchedule can slotIndex + rowSchedule ext slotIndex < p := by
    have := hGround6.selectCoordinateBlock hSetup.1.1
    have := hGround6.mul (ℱ R) (a := 99) (c := ℱ R)
    have := (PureShimuraBounds2.FiniteGrowthAlgebra.killingDet_add_three_le sh.2.1 hScaleChain (PureShimuraBounds2.FiniteGrowthAlgebra.ninety_nine_le_of_large hSetup.1.1)).trans (PureShimuraBounds2.FiniteGrowthAlgebra.power_scale_le_growth hGround6 hSetup.1.1)
    have : rowSchedule k slotIndex ≤ _ := nat_find_le_of_exists_le _ (thetaBound_goodPrimeData _ _ H sh.2.1)
    have : rowSchedule IsPrimrecBoundedIndex.parameterFiber slotIndex ≤ _ := nat_find_le_of_exists_le _ (IsPrimrecBoundedIndex.thetaBound_residue _ _ H sh.2.1)
    have : rowSchedule mor slotIndex ≤ _ := nat_find_le_of_exists_le _ (IsPrimrecBoundedIndex.thetaBound_algebraMap _ _ H sh.2.1)
    have : rowSchedule can slotIndex ≤ _ := nat_find_le_of_exists_le _ (IsPrimrecBoundedIndex.thetaBound_extension _ _ H sh.2.1)
    have : rowSchedule ext slotIndex ≤ _ := nat_find_le_of_exists_le _ (IsPrimrecBoundedIndex.thetaBound_residuePowerLifting _ _ H sh.2.1)
    beta_reduce at cl
    exact ⟨⟨Nat.not_dvd_of_pos_of_lt h₀.1 (by omega), by omega⟩, by omega⟩
  obtain ⟨u, -, hUSpec⟩ := g.countable_algebraicClosure_rat.2
  have hTransfer5 : v.IsThetaFrobCongruent u.σ := fun a h => by
    have := (u.fr a).2 ((hUSpec a).1 h)
    by_cases z : u.σ a - a ^ p = 0
    · simp [z]
    rwa [← not_le, ← inv_le_one₀ (u.ν.pos z), ← map_inv₀, ← hUSpec, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
      inv_le_one₀ ((Valuation.pos_iff _).2 z), not_le] at this
  obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := g.exists_iterated_contraction.hLiftCongr.2
  obtain ⟨a₀, m₀', x₀, E₀, hOn6⟩ := F.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
  let e : _ → HasLocalProductExpansion (S.C D) p := fun G => ⟨slotIndex, v, _, 𝔱, _, r, _, N, K, 𝒢, 𝒜, F.toBaseFamilyAxioms, g.wittAdditionPullback.1, g.exists_iterated_contraction.toDiagonalFrameData,
    ⟨.of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero), g.countable_algebraicClosure_rat.1⟩, u.σ, (u.σ.toRingHom.comp v.V.subtype).codRestrict v.V fun a =>
      (hUSpec _).2 ((u.fr _).1.trans_le ((hUSpec _).1 a.2)), ⟨hTransfer5, fun _ => rfl⟩, a₀, x₀, E₀, ⟨m₀', hOn6⟩, G, use k (by omega), norm2, mor, can,
    by omega, by omega, by omega⟩
  have st := fun β h => (g.huSpec3.diagonal_equalizer_stable β h).imp_left (pow_one p ▸ · : _ → IsBoundedIsogeny D D p β)
  have hd := (st _ ⟨1, one_mem _, 1, one_mem _, by rw [show queryKey _ = _ from intMatrix_cast_one, one_mul, mul_one]⟩).1
  obtain ⟨fx, localShiftPoint⟩ := localShiftPoint p v _ _ hp.out n.1.1 g.exists_iterated_contraction.bounded_equiv_of_indep_specialization
  obtain ⟨E', G, o', q, hESpec⟩ := exists_regular_frobenius_factorization (e := e 0) (hp.out.coprime_iff_not_dvd.2 n.1.1).symm h₀ f₀ hd fun k w =>
    diagonal_prime_pow_eq (e := e 0) v.V ▸ localShiftPoint s E₀ k (a₀.fr _ _ _ hOn6).2.1 w
  obtain ⟨hFxLift, hFxBound⟩ := step_and_coprime_lift_of_fixed (e := e G) relfinrank_bounds_of_orbit_card hd fx o' q
  obtain ⟨j, h, h1, h2, h3⟩ := g.huSpec3.one
  obtain ⟨j', h', h4, h5, hJSpec⟩ := hStep71 D _ p v r _ _ _ g.countable_algebraicClosure_rat.2 hTransfer5 (g.exists_iterated_contraction.fix _ (.inl hTransfer5)).1 g.exists_iterated_contraction.dense.1 j h h1 h2
  obtain ⟨κ, cr⟩ := F.existsLift
  refine ⟨_, exists_lift_coords (e := e G) ⟨⟨ext, (by omega : rowSchedule ext slotIndex < p)⟩, sec, etale_chart_unique_lift, exists_symmetric_section, hFxBound, hESpec, fun a relation_of_limit i f co => ⟨_, F.commutant_bound_of_pow_sub a relation_of_limit i f co j' h' h4 h5, fun x y E w z =>
    (h3 y (hJSpec y (uniformResidues_of_isUnit_eval (e := e G) co w z))).imp fun _ t => ⟨t.1, t.2.2⟩⟩, fun β w => ⟨(st β w).1, (st β w).2.1, ?_⟩⟩ (fun a relation_of_limit => ?_)
    congruence_invariant_frame_rigidity hFxLift ind fun R k k' _ _ _ _ x x' g t => inc ⊤ R k k' x x' g ?_⟩
  · obtain ⟨γ, g1, γ', g2, rfl⟩ := w
    exact ⟨1, _, _, Nat.coprime_one_left p, admissible_inv (height_of_mem_congruence g1), height_of_mem_congruence g2, by
      rw [mul_assoc, mul_assoc, show queryKey γ.1 * (castMap2 γ)⁻¹ = 1 from admissible_mul_inv (height_of_mem_congruence g1), mul_one]; rfl⟩
  · obtain ⟨i, f, co, -⟩ := F.fn 3 a relation_of_limit
    obtain ⟨B, _, ι, On2, ε', g', c1, c2, hGSpec⟩ := cr 3 1 _ g.huSpec3.diagonal_equalizer_stable a relation_of_limit i f co
    exact ⟨i, f, B, _, ι, On2, g', κ, ε', co, c1, hGSpec a relation_of_limit i f co, boundedGraphInput_of_height_bound (e := e G) frame_relation_congruence_invariance rfl is (fun x => (inj T m _ p g.bigraded_power_criterion.hRelation3 x).imp_right
      fun t I τ c a => (t I τ c a).1) (fun x => ((hReduction56 p hp.out n.1.2 v.V v.lt v.lt).2.1 x).1) g.huSpec3 (g.bigraded_power_criterion.rowSchedule δ) relation_of_limit co (F.exp a relation_of_limit i f co) c2⟩
  · have := t.2
    exact IsPrimrecBoundedIndex.isUnit_natCast_of_coprime (Ideal.mem_span_singleton_self _) (hp.out.coprime_factorial_of_lt (by omega)).symm

end PureShimura2.HeightCountStatement.N
