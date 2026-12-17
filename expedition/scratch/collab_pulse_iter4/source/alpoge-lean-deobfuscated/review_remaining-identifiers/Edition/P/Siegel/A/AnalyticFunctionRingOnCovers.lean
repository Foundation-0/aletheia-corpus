/- Reading edition
Defines the ring of functions locally analytic on a set, proves it is an integral domain
on connected covers, and shows analyticity of theta quotients and algebraicity of special
values.
-/

import P.Siegel.I.IntegralClosureOfTranscendenceBasis
import P.Siegel.S.SymplecticPairingAndLogRatio

set_option autoImplicit false

noncomputable section
namespace Siegel2.uniformHeightOrSubspace.encodedChartWitness
open Siegel2.FrobeniusProjectiveFiltration MvPolynomial Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5)

section EntrywiseAnalyticAt
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def EntrywiseAnalyticAt (S : Set X) : Subring (S → ℂ) where
  carrier := {F | ∃ F' : X → ℂ, (∀ p ∈ S, AnalyticAt ℂ F' p) ∧ ∀ p : S, F p = F' p}
  mul_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F * G, fun p hp => (h p hp).mul (h' p hp), fun p => by simp [e, e']⟩
  one_mem' := ⟨fun _ => 1, fun _ _ => analyticAt_const, fun _ => rfl⟩
  add_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F + G, fun p hp => (h p hp).add (h' p hp), fun p => by simp [e, e']⟩
  zero_mem' := ⟨fun _ => 0, fun _ _ => analyticAt_const, fun _ => rfl⟩
  neg_mem' := fun ⟨F, h, e⟩ => ⟨-F, fun p hp => (h p hp).neg, fun p => by simp [e]⟩

def analyticElement {S : Set X} (F : X → ℂ) (h : ∀ p ∈ S, AnalyticAt ℂ F p) : EntrywiseAnalyticAt S := ⟨fun p => F p, F, h, fun _ => rfl⟩

def evalRingHom4 {S : Set X} (p : S) : EntrywiseAnalyticAt S →+* ℂ := (Pi.evalRingHom (fun _ : S => ℂ) p).comp (EntrywiseAnalyticAt S).subtype

def constantLift (S : Set X) : ℂ →+* EntrywiseAnalyticAt S :=
  (Pi.constRingHom S ℂ).codRestrict (EntrywiseAnalyticAt S) fun z => ⟨fun _ => z, fun _ _ => analyticAt_const, fun _ => rfl⟩

theorem ext_of_eval_eq {S : Set X} {a b : EntrywiseAnalyticAt S} (h : ∀ p, evalRingHom4 p a = evalRingHom4 p b) : a = b := Subtype.ext (funext h)

end EntrywiseAnalyticAt

theorem analytic_functions_isDomain (hC : AnalyticUniformization.IdentityPrincipleOnCover) (hIndexJ : AnalyticUniformization.hJCube) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (ParameterFiberPair g d e)} {Γ : Subgroup (SubFamily g)} (hc : IsEquivariantSheetCover h S Γ) (hs : ∀ p ∈ S, p.2.1 ∈ AnalyticUniformization.heightSubmodule g)
    (hS : IsConnected S) : IsDomain (EntrywiseAnalyticAt S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (EntrywiseAnalyticAt S) := (evalRingHom4 ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (EntrywiseAnalyticAt S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, hFSpec⟩ := a.2
    obtain ⟨G, hG, hGSpec⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => ext_of_eval_eq fun q => (hGSpec q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (ext_of_eval_eq fun p => (hFSpec p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, hLocProp, hLocBound⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := hLocBound _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((hLocProp s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => actFiber γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := act5 γ) (f := fun w => (s w).1)
        (((hIndexJ g).2.2 γ).1 _ (hs _ ((hLocProp s hs').2 _ (mem_ball_self hr)))).continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, actFiber γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC g d _ h S Γ hc hS.isPreconnected G (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.exists_stabilize_of_monotone γ hγ _ ((hLocProp s hs').2 w h1)
    have := congrArg (evalRingHom4 ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (hGSpec ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((hFSpec ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem analyticAt_projection {g : ℕ} (b : Bool) (v : Point3 (g + g)) : AnalyticAt ℂ (blockComponent3 b) v := by
  refine AnalyticAt.pi fun q => ?_
  simp only [blockComponent3, AnalyticUniformization.upperTriangularCoords, sym, Matrix.submatrix_apply, Matrix.of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : AnalyticUniformization.archimedeanSum (g + g) => ℂ) _).analyticAt v

theorem thetaQuotient_analyticAt (hA : jacobianIdentity) {g M m : ℕ} (l : ℕ) (c₀ : LayeredIndex g M) (b : Bool) (a : AuxVar2 g) (q : StepFiber (g + g) (Fin m))
    (h : sym (blockComponent3 b q.1) ∈ siegelProof g) (h0 : thetaConstantAtLevel M (sym (blockComponent3 b q.1)) c₀ ≠ 0) :
    AnalyticAt ℂ (fun q : StepFiber (g + g) (Fin m) => modular_uniform_below_budget l c₀ (sym (blockComponent3 b q.1)) a) q := by
  have h1 : ∀ y, AnalyticAt ℂ (fun q : StepFiber (g + g) (Fin m) => exceptionRateNNReal (sym (blockComponent3 b q.1)) y) q := fun y =>
    AnalyticAt.comp (g := fun v : Point3 g => exceptionRateNNReal (sym v) y) (f := fun q : StepFiber (g + g) (Fin m) => blockComponent3 b q.1) (hA g y _ h)
      (AnalyticAt.comp (g := blockComponent3 b) (analyticAt_projection b _) analyticAt_fst)
  exact (h1 _).div (h1 _) h0

theorem eq_optionEquiv_iff {n : ℕ} {w : Option (Fin n) → ℂ} {f : Fin (n + 1) → ℂ} :
    w = netParams f ↔ ∀ i, f i = w (finSuccEquiv n i) :=
  ⟨fun h i => by simp [h, netParams], fun h => funext fun o => by simp [netParams, h]⟩

theorem isAlgebraic_root_value {h : ℕ} (hh : 0 < h) (k : ℤ) : IsAlgebraic ℚ (intToComplex h k) := by
  refine IsAlgebraic.of_pow (n := 8 * h ^ 2) (by positivity) ?_
  have hh' : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have : intToComplex h k ^ (8 * h ^ 2) = 1 := by
    rw [intToComplex, ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; field_simp⟩
  rw [this]; exact isAlgebraic_one

theorem fourth_power_expansion {g : ℕ} {h : ℤ} {ζ : ℤ → ℂ} {u : AuxVar2 g → ℂ} (S : Scheme2 h ζ u) (κ : ℂ) (a : AuxVar2 g) :
    ∃ s : (SymplecticIndex g → Fin 2) → Fin 2, (u a / κ) ^ 4 = ∑ m, ζ (4 * h ^ 2 * (s m : ℕ) + 2 * h * toFamily2 (-a) (basisThreePointLimit m)) / 2 ^ g *
      (u (h • basisThreePointLimit m) / κ) ^ 3 * (u (-a + -a + h • basisThreePointLimit m) / κ) := by
  obtain ⟨s, hs⟩ := S.exists_complex_compatible_form
  refine ⟨fun m => ⟨(s m % 2).toNat, by omega⟩, ?_⟩
  have e := hs a a a (-a) (-a) (by module)
  simp only [add_neg_cancel, zero_add, S.even] at e
  have e1 : (u a / κ) ^ 4 = 2 ^ g * (u a * u a * u a * u a) / (2 ^ g * κ ^ 4) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]; ring
  rw [e1, e, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e2 : (((s m % 2).toNat : ℕ) : ℤ) = s m - 2 * (s m / 2) := by omega
  rw [ValuationGaloisDescent.char_eq_of_congr S (b := 4 * h ^ 2 * ((s m % 2).toNat : ℕ) + 2 * h * toFamily2 (-a) (basisThreePointLimit m)) (s m / 2) (by rw [e2]; ring)]
  ring

theorem homogeneousHeight_holds (hC : AnalyticUniformization.IdentityPrincipleOnCover) (hIndexJ : AnalyticUniformization.hJCube) (hA : jacobianIdentity) (hS : AdaptedProfileScheme) (hE : ResiduePowerLifting) : HomogeneousHeightComparison := by
  intro g M m n hDim L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l hT hξ cast_val_of_dvd hl p₀ hp₀ hind
  classical
  haveI := analytic_functions_isDomain hC hIndexJ cast_val_of_dvd.cast_val_of_dvd cast_val_of_dvd.hs cast_val_of_dvd.conn
  have hTwoLPos : 0 < 2 * l := by have := hl.pos; omega
  obtain ⟨⟨M', hM'⟩, ⟨_, ⟨hM, -⟩, -⟩, -⟩ := hDim
  let W : Fin (n + 1) → EntrywiseAnalyticAt 𝒮 := fun i => analyticElement (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let evalHom : MvPolynomial (Fin (n + 1)) ℚ →+* EntrywiseAnalyticAt 𝒮 := eval₂Hom ((constantLift 𝒮).comp (algebraMap ℚ ℂ)) W
  have hComp : ∀ p : 𝒮, (evalRingHom4 p).comp evalHom = polyEval2 fun i => p.1.1 (finSuccEquiv n i) := fun p => ringHom_ext2 fun i => by
    rw [polyEval_X, RingHom.comp_apply, eval₂Hom_X']; rfl
  have hIntegral : ∀ i, evalHom.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((constantLift 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact evalHom.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → evalHom.IsIntegralElem (constantLift 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (evalHom.comp C) ((constantLift 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let xiFun : Fin m → EntrywiseAnalyticAt 𝒮 := fun i => analyticElement (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, evalHom.IsIntegralElem (xiFun i) := fun i => by
    obtain ⟨q, hq, e⟩ := mem_closure_iff_isIntegralElem.1 (hξ i)
    refine ⟨q, hq, ext_of_eval_eq fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := cast_val_of_dvd.periodPoints2 p p.2
    rw [Polynomial.hom_eval₂, hComp, map_zero, ← funext (eq_optionEquiv_iff.1 e1), show evalRingHom4 p (xiFun i) = val φ (ξ i) from e2 i]
    exact eval_specialization_eq_zero φ (hξ i) e
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (blockComponent3 b p.2.1) ∈ siegelProof g ∧ thetaConstantAtLevel M (sym (blockComponent3 b p.2.1)) c₀ ≠ 0 ∧
      ∀ c, p.2.2 (cond b (I.u' c) (I.u c)) = valueRatio M c₀ (sym (blockComponent3 b p.2.1)) c := by
    intro b p hp
    obtain ⟨a1, a2, a3, hPeriod, -, hRest⟩ := (cast_val_of_dvd.periodPoints2 p hp).1
    cases b
    exacts [⟨a1, a3, fun c => (hRest c).1⟩, ⟨a2, hPeriod, fun c => (hRest c).2⟩]
  let U : Bool → AuxVar2 g → EntrywiseAnalyticAt 𝒮 := fun b a => analyticElement (fun p => modular_uniform_below_budget l c₀ (sym (blockComponent3 b p.2.1)) a) fun p hp =>
    AnalyticAt.comp (g := fun q : StepFiber (g + g) (Fin m) => modular_uniform_below_budget l c₀ (sym (blockComponent3 b q.1)) a)
      (thetaQuotient_analyticAt hA l c₀ b a _ (hτ b p hp).1 (hτ b p hp).2.1) analyticAt_snd
  have hUEval : ∀ b a (p : 𝒮), evalRingHom4 p (U b a) = hShiftIndep2 (2 * l) (sym (blockComponent3 b p.1.2.1)) a / thetaConstantAtLevel M (sym (blockComponent3 b p.1.2.1)) c₀ :=
    fun _ _ _ => rfl
  have iU : ∀ b a, evalHom.IsIntegralElem (U b a) := by
    intro b
    have sys := fun p : 𝒮 => (hS g (2 * l) hTwoLPos _ (hτ b p p.2).1).1
    have hUIntegral : ∀ μ : SymplecticIndex g → Fin 2, evalHom.IsIntegralElem (U b (((2 * l : ℕ) : ℤ) • basisThreePointLimit μ)) := fun μ => by
      let c : LayeredIndex g M := fun i => ⟨8 * M' * μ i, by
        have := Nat.mul_le_mul_left (8 * M') (Nat.lt_succ_iff.1 (μ i).2); omega⟩
      have : U b (((2 * l : ℕ) : ℤ) • basisThreePointLimit μ) = xiFun (cond b (I.u' c) (I.u c)) := ext_of_eval_eq fun p => by
        refine Eq.trans ?_ ((hτ b p p.2).2.2 c).symm
        rw [hUEval, valueRatio, hShiftIndep2]
        have h1 : (M' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h2 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h3 : (M : ℚ) = 16 * M' := by exact_mod_cast hM'
        refine congrArg (fun y => exceptionRateNNReal _ y / _) (funext fun i => ?_)
        show _ = ((8 * M' * μ i : ℕ) : ℚ) / M
        simp only [Pi.smul_apply, smul_eq_mul, basisThreePointLimit, h3]
        push_cast; field_simp; ring
      rw [this]; exact iX _
    refine isIntegralElem_of_fourth_power_relation (κ := SymplecticIndex g → Fin 2) evalHom (U b)
      (ValuationGaloisDescent.range_finite_of_periodic _ (N := 8 * ((2 * l : ℕ) : ℤ) ^ 2) (by positivity) fun a ν => ext_of_eval_eq fun p => ?_) fun a => ?_
    · have e : (8 * ((2 * l : ℕ) : ℤ) ^ 2) • ν = (4 * ((2 * l : ℕ) : ℤ)) • (2 * ((2 * l : ℕ) : ℤ)) • ν := by module
      rw [hUEval, hUEval, e, ValuationGaloisDescent.apply_add_four_mul_smul (sys p), ValuationGaloisDescent.pairing_smul_left4, ValuationGaloisDescent.char_eq_of_congr (sys p) (b := 0) (toFamily2 ν a) (by ring), (sys p).z0, one_mul]
    · let c : ((SymplecticIndex g → Fin 2) → Fin 2) → (SymplecticIndex g → Fin 2) → EntrywiseAnalyticAt 𝒮 := fun s μ =>
        constantLift 𝒮 (intToComplex (2 * l) (4 * ((2 * l : ℕ) : ℤ) ^ 2 * (s μ : ℕ) + 2 * ((2 * l : ℕ) : ℤ) * toFamily2 (-a) (basisThreePointLimit μ)) / 2 ^ g) *
          U b (((2 * l : ℕ) : ℤ) • basisThreePointLimit μ) ^ 3
      have h0 : ∏ s, (U b a ^ 4 - ∑ μ, c s μ * U b (-a + -a + ((2 * l : ℕ) : ℤ) • basisThreePointLimit μ)) = 0 := ext_of_eval_eq fun p => by
        obtain ⟨s, hs⟩ := fourth_power_expansion (sys p) (thetaConstantAtLevel M (sym (blockComponent3 b p.1.2.1)) c₀) a
        rw [map_prod, map_zero]
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        simp only [map_sub, map_pow, map_sum, map_mul, c, hUEval]
        exact sub_eq_zero.2 hs
      obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.1 h0
      refine ⟨c s, _, fun μ => (iC _ ?_).mul _ ?_, sub_eq_zero.1 hs⟩
      · rw [div_eq_mul_inv]
        exact (isAlgebraic_root_value hTwoLPos _).mul ((isAlgebraic_nat 2).pow g).inv
      · rw [pow_three]; exact (hUIntegral μ).mul _ ((hUIntegral μ).mul _ (hUIntegral μ))
  obtain ⟨embedding, φ₀, e1, e2⟩ := cast_val_of_dvd.periodPoints2 p₀ hp₀
  have hAlgIndep : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := exists_extension5 hT φ₀ (by rw [funext (eq_optionEquiv_iff.1 e1)]; exact hAlgIndep)
  have hjT : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (var_mem_rational_hull T i)).trans (eq_optionEquiv_iff.1 e1 i)
  have hjXi : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := integral_values_lift_and_extend hE hT.1 evalHom (evalRingHom4 ⟨p₀, hp₀⟩) j (by
    rw [hComp]; exact ringHom_ext2 fun i => by rw [polyEval_X, RingHom.comp_apply, polyEval_X, hjT])
  choose Z hOneLeZ2 hMem86 using fun k => h1 _ (iC _ (isAlgebraic_root_value hTwoLPos k))
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : GeneralPosition2 g L := ⟨Z, V false, V true, j, zilber_pink_main p₀.2, symTrueBlock p₀.2⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : integralClosureSubring T →+* ℂ, IsSpecialization4 G c₀ l T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (evalRingHom4 ⟨p, hp⟩)
    exact ⟨ψ, ⟨eq_optionEquiv_iff.2 fun i => hψ _ (hIntegral i) _ (hjT i), fun i => (hψ _ (iX i) _ (hjXi i)).symm,
      fun k => hψ _ (iC _ (isAlgebraic_root_value hTwoLPos k)) _ (hMem86 k),
      fun a => ⟨hψ _ (iU false a) _ (v2 false a), hψ _ (iU true a) _ (v2 true a)⟩⟩,
      fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, hMem86, fun a => ⟨v2 false a, v2 true a⟩⟩,
    ⟨eq_optionEquiv_iff.2 hjT, fun i => (hjXi i).symm, hMem86, fun a => ⟨v2 false a, v2 true a⟩⟩, h3, fun p hp e => ?_⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext hjXi]; exact embedding
  · obtain ⟨ψ, ⟨u1, hLeMul, hTripleDiffZero, u4⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := exists_extension5 hT ψ (by rw [funext (eq_optionEquiv_iff.1 u1), e]; exact hAlgIndep)
    obtain ⟨s, hs⟩ := exists_algEquiv_compose hT j j' fun i => by rw [hj' _ (var_mem_rational_hull T i), eq_optionEquiv_iff.1 u1 i, e, hjT]
    have k : ∀ a ∈ integralClosureSubring T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (mem_closure_of_isAlgebraic h)).trans (ha a h)),
      eq_optionEquiv_iff.2 fun i => (k _ (var_mem_rational_hull T i)).trans (eq_optionEquiv_iff.1 u1 i), fun i => (hLeMul i).trans (k _ (hξ i)).symm,
      fun i => (k _ (hOneLeZ2 i)).trans (hTripleDiffZero i),
      fun a => ⟨(k _ (v1 false a)).trans (u4 a).1, (k _ (v1 true a)).trans (u4 a).2⟩⟩

end Siegel2.uniformHeightOrSubspace.encodedChartWitness
