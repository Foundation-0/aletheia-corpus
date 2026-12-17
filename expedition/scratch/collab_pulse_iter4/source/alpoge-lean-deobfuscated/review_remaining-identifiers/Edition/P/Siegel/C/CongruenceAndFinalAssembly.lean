/- Reading edition
Shows equal reductions modulo N give congruent quotients, that reindexing preserves balls,
and assembles the final statement from the supplied analytic, arithmetic and Siegel action
hypotheses.
-/

import P.Siegel.A.AlgebraicSpecializationZeroLocus
import P.Siegel.A.AnalyticFunctionRingOnCovers

set_option autoImplicit false

noncomputable section
namespace Siegel2.uniformHeightOrSubspace.encodedChartWitness
open Siegel2.FrobeniusProjectiveFiltration MvPolynomial Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5)

theorem arithmeticAction_mul_apply (hL : GramDeterminantBounds) {g : ℕ} (γ δ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (γ * δ).1 τ = act2 γ.1 (act2 δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  have e : intToRat (γ * δ).1 = intToRat γ.1 * intToRat δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, e]
  exact ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1

theorem congr_mul_inv_of_mod_eq {g N : ℕ} {γ δ : SubFamily g}
    (h : γ.1.map (Int.cast : ℤ → ZMod N) = δ.1.map (Int.cast : ℤ → ZMod N)) : CongruentMod N (γ * δ⁻¹).1 1 := by
  have e1 : δ.1 * δ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel δ)
  have e2 : (γ * δ⁻¹).1 - 1 = (γ.1 - δ.1) * δ⁻¹.1 := by rw [sub_mul, e1]; rfl
  intro i j
  rw [e2, Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun h i) k).symm

theorem reindex_mem_ball {n : ℕ} {w w0 : Fin (n + 1) → ℂ} {r : ℝ} (hr : 0 < r) (h : w ∈ ball w0 r) :
    netParams w ∈ ball (netParams w0) r :=
  (dist_pi_lt_iff hr).2 fun _ => (dist_pi_lt_iff hr).1 h _

theorem final_statement_of_inputs (hMonomialLiftAux : AlgebraicLocusFromLocalCharts) (hP1 : F.hMulBound6) (hIndexJ : AnalyticUniformization.hJCube) (hA : jacobianIdentity) (hOneLeAPow : BoundedThetaActionMatrices) (hL : GramDeterminantBounds) : BoundedProjectorRealization := by
  intro g M m n hNCondition L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l G hT hξ hU cast_val_of_dvd hl ok hLifting s hs
  classical
  have hM : 0 < M := let ⟨_, ⟨_, ⟨h, _⟩, _⟩, _⟩ := hNCondition; h
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × AuxVar2 g → L := Sum.elim ξ fun k => cond k.1 (G.U' k.2) (G.U k.2)
  let f : StepFiber (g + g) (Fin m) → Fin m ⊕ Bool × AuxVar2 g → ℂ := fun q =>
    Sum.elim q.2 fun k => modular_uniform_below_budget l c₀ (sym (blockComponent3 k.1 q.1)) k.2
  have hx : ∀ k, x k ∈ integralClosureSubring T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a).1, (hU a).2]
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (blockComponent3 b p.2.1) ∈ siegelProof g ∧ thetaConstantAtLevel M (sym (blockComponent3 b p.2.1)) c₀ ≠ 0 := by
    intro b p hp
    obtain ⟨a1, a2, a3, hPointCondition, -⟩ := (cast_val_of_dvd.periodPoints2 p hp).1
    cases b
    exacts [⟨a1, a3⟩, ⟨a2, hPointCondition⟩]
  have heq : ∀ (b : Bool) (γ : Γ), ∀ p ∈ 𝒮,
      sym (blockComponent3 b (actFiber γ.1 p.2).1) = act2 (ρ b γ).1 (sym (blockComponent3 b p.2.1)) := by
    intro b γ p hp
    cases b
    exacts [(cast_val_of_dvd.stab γ p hp).1, (cast_val_of_dvd.stab γ p hp).2]
  let cls : Γ → Bool → MatrixFamily g (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have hEqualClassValues : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (actFiber γ.1 p.2) = f (actFiber δ.1 p.2) := by
    intro γ δ e p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, actFiber]
    · have hp' := hτ b _ (cast_val_of_dvd.cast_val_of_dvd.exists_stabilize_of_monotone δ.1 δ.2 p hp)
      obtain ⟨-, _, h1⟩ := hOneLeAPow g M hNCondition c₀ (ρ b (γ * δ⁻¹)) (cast_val_of_dvd.st b _).1 (cast_val_of_dvd.st b _).2
      have h2 := ((h1 _ hp'.1 hp'.2).2.2 l hl).2 (by rw [map_mul, map_inv]; exact congr_mul_inv_of_mod_eq (congrFun e b))
      have h3 : sym (blockComponent3 b (actFiber γ.1 p.2).1) = act2 (ρ b (γ * δ⁻¹)).1 (sym (blockComponent3 b (actFiber δ.1 p.2).1)) := by
        rw [heq b γ p hp, heq b δ p hp, ← arithmeticAction_mul_apply hL _ _ (hτ b p hp).1, ← map_mul, inv_mul_cancel_right]
      show modular_uniform_below_budget l c₀ (sym (blockComponent3 b (actFiber γ.1 p.2).1)) a = modular_uniform_below_budget l c₀ (sym (blockComponent3 b (actFiber δ.1 p.2).1)) a
      rw [h3]
      exact congrFun h2 a
  have hEvalRename : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (complexify2 (shiftedRenamedPoly J))) =
      eval (netParams w) (complexify2 (shiftedRenamedPoly J)) := fun w => eval_rename _ _ _
  have hReindexInverse : ∀ w : Option (Fin n) → ℂ, netParams (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (eq_optionEquiv_iff.2 fun _ => rfl).symm
  let φ' : integralClosureSubring T →+* ℂ := (G.j.comp (s : L →+* L)).comp (integralClosureSubring T).subtype
  have hValEqJ : ∀ a ∈ integralClosureSubring T, val φ' a = G.j (s a) := fun a ha => val_of_cleared_denominator φ' ha
  obtain ⟨q, hq, e⟩ := specialization_mem hMonomialLiftAux hP1 x hx G.j (rename (finSuccEquiv n).symm (complexify2 (shiftedRenamedPoly J)))
    {a | ∃ q, (netParams a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := cast_val_of_dvd.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [hReindexInverse], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [hEvalRename]; exact (cast_val_of_dvd.cast_val_of_dvd.mem _ hq).1)
    (fun w0 h0 => by
      rw [hEvalRename] at h0
      obtain ⟨r, hr, 𝓑, hLocalFamily, hLocalCondition, hLocalSpec⟩ := cast_val_of_dvd.cast_val_of_dvd.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (actFiber (Function.invFun cls c).1 (t (netParams w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ hLocalFamily, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (hLocalCondition t ht).2 (netParams w) (reindex_mem_ball hr hw)
        have hm' := fun w hw => cast_val_of_dvd.cast_val_of_dvd.exists_stabilize_of_monotone _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (netParams (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (netParams w)) w :=
          ((hLocalCondition t ht).1 _ (reindex_mem_ball hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => actFiber (Function.invFun cls c).1 (t (netParams w))) w :=
          (DifferentiableAt.comp (g := act5 (Function.invFun cls c).1) (f := fun w => (t (netParams w)).1) w
            (((hIndexJ _).2.2 _).1 _ (cast_val_of_dvd.hs _ (hm w hw))).differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun q : StepFiber (g + g) (Fin m) => modular_uniform_below_budget l c₀ (sym (blockComponent3 b q.1)) a) w
            (thetaQuotient_analyticAt hA l c₀ b a _ (hτ b _ (hm' w hw)).1 (hτ b _ (hm' w hw)).2).differentiableAt d2
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := hLocalSpec _ hq (reindex_mem_ball hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = actFiber γ (t (netParams a.1)) from e']
        exact hEqualClassValues ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (netParams a.1, t (netParams a.1)) ((hLocalCondition t ht).2 _ (reindex_mem_ball hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, hPhiCondition, -, u4⟩, hφ⟩ := hLifting _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (eq_optionEquiv_iff.1 (rfl : netParams a.1 = netParams a.1) i).trans (eq_optionEquiv_iff.1 u1 i).symm
      · rintro (i | ⟨_ | _, b⟩)
        exacts [hPhiCondition i, (u4 b).1.symm, (u4 b).2.symm])
    φ' (fun b hb => by rw [hValEqJ b (mem_closure_of_isAlgebraic hb), hs b hb])
    (by
      have e1 : (eval (netParams fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (intPolyEval T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [netParams, intPolyEval, hValEqJ _ (var_mem_rational_hull T i), alg_equiv_fixes_var]
      rw [hEvalRename]
      have hNeZero37 : J ≠ 0 := fun hNeZero37 => cast_val_of_dvd.nd (by rw [hNeZero37]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) hNeZero37 ?_
      refine eval_hom_injective hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * J)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ k))
    rw [ok.root]; exact isAlgebraic_root_value (by omega) k)
  refine ⟨_, hq, congrArg netParams (funext fun i => hValEqJ _ (var_mem_rational_hull T i)), fun i => ?_, fun k => ?_, fun a => ⟨?_, ?_⟩⟩
  · exact (congrFun e (.inl i)).symm.trans (hValEqJ _ (hξ i))
  · show G.j (s (G.ζ k)) = _
    rw [hs _ (hz k), ok.root]
  · exact (hValEqJ _ (hU a).1).symm.trans (congrFun e (.inr (false, a)))
  · exact (hValEqJ _ (hU a).2).symm.trans (congrFun e (.inr (true, a)))

end Siegel2.uniformHeightOrSubspace.encodedChartWitness
