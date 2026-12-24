/- Reading edition
Proves analyticity of determinant fiber maps and surjectivity of the vector field action,
then transports polynomial relations and cone equations from the domain to conjugate data
over preconnected sets.
-/

import P.PureShimura.C.ConeEquationsAndChartLifts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.S
open Matrix Complex Filter Topology MvPolynomial
open Siegel2 (NonzeroScalarProportional)
open EntrywiseAnalyticAt.P (E relMatrix chart_single_step_contraction chart2 integral_automorph_props arithmeticAction_mem_of_terms base_point_mem_domain)
variable {D : Datum2} (K : LocalAlgebraicChart D) {x y : Vec2 D.n ℝ} {f : ComplexFunction2 D} {k m r : ℕ} {S : Set (Vec2 D.n ℝ)} {s : ℂ}

theorem det_fiber_analyticAt (M : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (fun q => (M * K.parameterFiber q).det) q :=
  (det_adjugate_mem_subalgebra (𝓡 := analyticAtSubalgebra2 q) (F := fun q => M * K.parameterFiber q) fun _ _ => left_auxiliary_condition_proof (fun _ => analyticAt_const) fun l => left_auxiliary_condition_proof
    (N.ComplexStructureProjections.HasPolynomialCoordinates.e2 (v := fun q : ℂ × (Fin K.N → ℂ) => K.B *ᵥ q.2) (fun i => left_auxiliary_condition_proof (W := fun j _ => K.B i j) (W' := fun j (q : ℂ × (Fin K.N → ℂ)) => q.2 j) (fun _ => analyticAt_const)
      (analyticAt_pi_iff.1 analyticAt_snd)) l) fun _ => analyticAt_const).1
theorem surjective_flow (valuation_criterion_of_bound : valuationModelCriterion) (s0 : s ≠ 0) (v : Fin K.N → ℂ) : Function.Surjective (K.V · (s, v)) := fun ⟨a, w⟩ => by
  have := ((valuation_criterion_of_bound D K).2.1 (s, v)).1.map_add (a / s, 0) (0, K.B *ᵥ w)
  refine ⟨_, this.trans ?_⟩
  rw [((valuation_criterion_of_bound D K).2.1 (s, v)).2]
  simp [LocalAlgebraicChart.V, L.ad_zero, mul_div_cancel₀ _ s0]

variable {θ θ' : Vec2 D.n ℝ → Fin r → ℂ} {G G' : Vec2 D.n ℝ → SquareMatrix D.n ℂ}
theorem patchState (hSplit20 : JetCorrespondenceRingLaws) (valuation_criterion_of_bound : valuationModelCriterion) (hSum8 : ConjugationDataLaws) (hIterationAux : factorization3) (c : HasBoundedDuplicationModel D) (hFirstCond : K.IsComponentwiseRelated c k θ θ')
    (hStep53 : ∀ a b, K.J c (k * m) (G · a b) (G' · a b)) (op : PolynomialAction D S) (pc : IsPreconnected S) (m0 : c.y' ∈ S)
    (ho : ∀ x ∈ S, (∀ i, isChartAnalyticAt D (θ' · i) x) ∧ ∀ a b, isChartAnalyticAt D (G' · a b) x) : ∀ q ∈ natSmulCancels K S,
    (∀ P, (∀ q ∈ natSmulCancels K D.X, eval (fun i => K.hat k (θ · i) q) P = 0) → eval₂ (c.σ : ℂ →+* ℂ) (fun i => K.hat k (θ' · i) q) P = 0) ∧
    ∀ Q, (∀ q ∈ natSmulCancels K D.X, ConeLiftCondition K Q k m (.id ℂ) 1 θ G (logDeriv2 K · q) q) →
      ConeLiftCondition K Q k m c.σ c.h θ' G' (fun L => K.lam c * q.1⁻¹ * (L.map c.σ * c.h⁻¹ * K.parameterFiber q).det) q := fun q hq => by
  obtain ⟨⟨hPairFirst2, s0⟩, a1, a2, -⟩ := hSplit20 _ _ K.V (valuation_criterion_of_bound D K).1 c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Subring ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ F F', (F, F') ∈ 𝒮 ↔
      K.G c F F' ∧ AnalyticOnNhd ℂ F' (natSmulCancels K S) := ⟨hPairFirst2 ⊓ ⨅ q : natSmulCancels K S, (analyticAtSubalgebra2 q.1).toSubring.comap (RingHom.snd _ _),
    fun F F' => and_congr (s0 _) (Subring.mem_iInf.trans Subtype.forall)⟩
  have T : ∀ a ∈ 𝒮, (∀ q ∈ natSmulCancels K D.X, a.1 q = 0) → a.2 q = 0 := fun a u z =>
    ((hS a.1 a.2).1 u).2.eqOn_zero_of_preconnected_of_eventuallyEq_zero (z₀ := (c.s, K.cd c.y')) ((isConnected_compl_singleton_of_one_lt_rank
      (by simp) 0).isPreconnected.prod (pc.image _ (K.hAnalytic2.2.mono fun x h => (op x h).1))) ⟨c.ok.2.2.2.1, _, m0, rfl⟩
      ((a2 _ _ ((hS a.1 a.2).1 u).1).2.2.2 ((surjective_flow K valuation_criterion_of_bound c.ok.2.2.2.1 _).comp (hSum8 D K c).2.1.2)
        (Eventually.mono (cone_mem_nhds K domain_open_rel_self c.ok.1 one_ne_zero) z)) hq
  have cs := fun a => (hS _ _).2 ⟨a1 a, analyticOnNhd_const⟩
  have hAnalytic2 : ∀ k f, (∀ x ∈ S, isChartAnalyticAt D f x) → AnalyticOnNhd ℂ (K.hat k f) (natSmulCancels K S) := fun k f h => by
    rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
    exact hat_analyticAt_chart K (op x hx).1 (h x hx)
  have h1 := fun i => (hS _ _).2 ⟨hFirstCond i, hAnalytic2 _ _ fun x h => (ho x h).1 i⟩
  have h2 := fun i j => (hS _ _).2 ⟨hStep53 i j, hAnalytic2 _ _ fun x h => (ho x h).2 i j⟩
  have h3 : ∀ l F F', (F, F') ∈ 𝒮 → (coordWeight K.V (0, 1 *ᵥ Pi.single l 1) F, coordWeight K.V (0, c.h *ᵥ Pi.single l 1) F') ∈ 𝒮 :=
    fun l F F' u => by
      have e : c.τ (0, 1 *ᵥ Pi.single l 1) = (0, c.h *ᵥ Pi.single l 1) := Prod.ext (map_zero c.σ)
        (congrArg (c.h *ᵥ ·) (funext fun i => by simp [Pi.single_apply, one_apply, apply_ite c.σ]))
      exact (hS _ _).2 ⟨e ▸ (a2 _ _ ((hS _ _).1 u).1).1 _, fun q h => analyticAt_fderiv_apply3 (((hS _ _).1 u).2 q h) ((valuation_criterion_of_bound D K).1 _ _)⟩
  refine ⟨fun P => T _ (eval_mem_pairSet (σ := c.σ) cs h1 P), fun Q => translateWitt (Q := Q) (α := D.L.c) (B := K.B.map star) (k := k) (σ := c.σ) (ω := logDeriv2 K) (ω' := fun L q => K.lam c * q.1⁻¹ *
    (L.map c.σ * c.h⁻¹ * K.parameterFiber q).det) cs T h1 h2 (fun l i => h3 l _ _ (h1 i)) (fun l i j => h3 l _ _ (h2 i j)) fun L =>
      (hS _ _).2 ⟨?_, fun q h => (analyticAt_const.mul (analyticAt_fst.inv h.1)).mul (det_fiber_analyticAt K _ q)⟩⟩
  obtain ⟨f1, f2, hfSpec⟩ := hIterationAux D K c
  exact (a2 _ _ ((s0 _).1 (mul_mem ((s0 (_, _)).2 ((a2 _ _ hfSpec).2.1 one_ne_zero)) (det_mem_pairSet (σ := c.σ) (fun a => (s0 _).2 (a1 a))
    (fun i a => (s0 (_, _)).2 (f2 i a)) L)))).2.2.1 _ _ .rfl
      (((det_fiber_analyticAt K _ _).continuousAt.eventually_ne f1).mono fun q h => det_conj_inv_scaled_eq h _ _ _ _ _)

theorem exists_bounded_algebraic_lift (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (hSplit20 : JetCorrespondenceRingLaws) (valuation_criterion_of_bound : valuationModelCriterion) (hSum8 : ConjugationDataLaws) (hyPolar : AdaptedProfileScheme) (it : ChartAnalyticityLaws) (hIterationAux : factorization3) : ModelTransitionBounds := by
  intro D K k r θ bs c θ' m G G' S hG hFirstCond hStep53 op pc m0 ho x hx
  have sp := patchState K hSplit20 valuation_criterion_of_bound hSum8 hIterationAux c hFirstCond hStep53 op pc m0 ho
  have hX := (op x hx).1
  refine ⟨fun 𝒯 b ⟨T, t1, t2⟩ n => ?_, fun y hy d ⟨a, a0, e⟩ => ?_⟩
  · obtain ⟨y, hy, s, s0, e⟩ := b.model.image (c.σ.symm ∘ θ' x) (fun z => n (funext fun i => by simpa using congrFun z i))
      ⟨T, t1, (map_prod c.σ.symm _ _).symm.trans_ne ((map_ne_zero _).2 t2)⟩ fun j P p z => by
        have := (sp (1, K.cd x) ⟨one_ne_zero, x, hx, rfl⟩).1 P (by
          rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
          simp only [hat_at_chart K hx]
          exact (eval_smul_of_isHomogeneous9 p _ (θ x)).trans (by rw [z x hx, mul_zero]))
        simp only [hat_at_chart K hX, one_pow, one_mul] at this
        refine (map_eq_zero (c.σ : ℂ →+* ℂ)).1 ((eval₂_comp_left _ (.id ℂ) _ P).trans (Eq.trans ?_ this))
        exact congrArg (eval₂ _ · P) (funext fun i => c.σ.apply_symm_apply _)
    refine ⟨y, hy, (c.σ s)⁻¹, by simpa using s0, funext fun i => (eq_inv_mul_iff_mul_eq₀ (by simpa using s0)).2 ?_⟩
    exact (map_mul c.σ _ _).symm.trans (c.σ.symm_apply_eq.1 (congrFun e i)).symm
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a bs.2.1
  have s0 := ne_zero_pow bs.2.1.ne' a0
  obtain ⟨ho', Q, hQ⟩ := compatible_and_exists_form K ch idealUnit it valuation_criterion_of_bound hyPolar bs hG
  obtain ⟨R, hR⟩ := weightLevelSet K valuation_criterion_of_bound Q k m
  have hHatEq : (fun i => K.hat k (θ' · i) (s, K.cd x)) = c.σ ∘ fun i => K.hat k (θ · i) (1, K.cd y) := by
    simp only [hat_at_chart K hX, hat_at_chart K hy, one_pow, one_mul]
    exact e.symm
  have hSp := (sp (s, K.cd x) ⟨s0, x, hx, rfl⟩).2 Q hQ
  rw [ConeLiftCondition, hHatEq] at hSp
  have eg := (hat_matrix_at_chart K (k := k * m) (s := 1) hy G).trans (by rw [one_pow, one_smul] : _ = G y)
  obtain ⟨w, hWidthBound, hDistBound, hWeights, hScaleLe, hAddBound⟩ := exists_conjugate_transform c.σ bs.2.1 (hQ (1, K.cd y) ⟨one_ne_zero, y, hy, rfl⟩) hSp
    ((congrArg det (hat_matrix_at_chart K hX G')).trans_ne ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d)))
    (mul_ne_zero (hSum8 D K c).1 (inv_ne_zero s0)) c.ok.2.2.1.1 (projection_eq_conj_mul_and_inv K).2
    (by simp only [logDeriv2, fiber_at_chart K hy, (parameterFiber K hy ch idealUnit).2.2, det_one, inv_one, one_mul])
    ((congrArg _ (fiber_at_chart K hX)).trans (parameterFiber K hX ch idealUnit).2.2) (eg.symm ▸ mul_map_star_B_eq_of_proj_eq_zero K hy ch idealUnit (hG.2 y hy).1) fun _ => rfl
  have hDist := hDistBound
  rw [eg, hat_matrix_at_chart K hX] at hDist
  have d1 : (G y).det ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d (by
    rw [← det_smul, ← hDist, det_mul]
    exact mul_eq_zero_of_right _ ((c.σ.map_det _).symm.trans (by rw [z, map_zero])))
  have c1 := hR (.id ℂ) 1 θ G _ 1 det_one domain_open_rel_self ho' (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d1
  have c2 := hR c.σ c.h θ' G' S w hWidthBound op ho (fun q h => ⟨_, (sp q h).2 Q hQ⟩) s s0 x hx d
  simp only [kerFixedField] at c1
  refine ⟨⟨c.σ, y, x, c.h * w, s, hy, hX, N.ComplexStructureProjections.mul_mem12 c.ok.2.2.1 ⟨hWidthBound ▸ isUnit_one, hWeights⟩, s0, ?_⟩, rfl, rfl, rfl,
    fun i => (hSplit20 _ _ K.V (valuation_criterion_of_bound D K).1 _ _ _ _).2.2.2.1 (Set.range (fun j => (analytic_inputs K k m θ G 1 j, analytic_inputs K k m θ' G' w j)) ∪
      Set.range fun a : ℂ => (fun _ => a, fun _ => c.σ a)) ?_ (_, _) (.inl ⟨.inl i, rfl⟩), ?_, ?_⟩
  · have : D.bracket2 x * (c.h * w * (E D y * K.B.map star).map c.σ) = c.h * w * (E D y * K.B.map star).map c.σ := by
      rw [hScaleLe, fiber_at_chart K hX, ← Matrix.mul_assoc (D.bracket2 x), (parameterFiber K hX ch idealUnit).1]
    rw [← (parameterFiber K hy ch idealUnit).2.1, Matrix.map_mul (L := E D y * K.B.map star), Matrix.mul_assoc (D.bracket2 x),
      ← Matrix.mul_assoc (c.h * w), ← Matrix.mul_assoc (D.bracket2 x), this]
  · rintro _ (⟨j, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨(c1 j).1, (c2 j).1, val hHatEq hWidthBound hDistBound j, fun z => ⟨_, eval_mem_pairSet (σ := c.σ) (fun a => Subring.subset_closure (.inr ⟨a, rfl⟩))
        (fun j => Subring.subset_closure (.inl ⟨j, rfl⟩)) (R z j), (c1 j).2 z, (c2 j).2 z⟩⟩
    · exact ⟨analyticAt_const, analyticAt_const, rfl, fun z => ⟨0, zero_mem _, .of_forall fun _ => by simp [coordWeight],
        .of_forall fun _ => by simp [coordWeight]⟩⟩
  · show c.h * w * (G y).map c.σ = s ^ (k * m) • (c.h * G' x)
    rw [mul_assoc, hDist, Matrix.mul_smul]
  · refine (mul_pow _ _ _).trans ((congrArg (s ^ k * ·) hAddBound).trans ?_)
    simp only [← mul_pow, mul_comm s, inv_mul_cancel_right₀ s0]

end PureShimura2.scaleFactor5.S
