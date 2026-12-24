/- Reading edition
Constructs theta bases from base data, shows products of linear combinations of growth
functions remain growth functions, and assembles the permutation expansion from closedness
and existence hypotheses.
-/

import P.PureShimura.P.ProductsOfThetaBases

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.LinearGroup.ThetaProductConstruction
open Matrix Complex Set MvPolynomial PureShimura2.HasLocalProductExpansion
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (relImage)
open Siegel4.FiniteIndexZilberPink (closed_iff2)
variable {D E : Datum2} {κ : Type} [Fintype κ] {M j : ℕ} {θ : Vec2 D.n ℝ → κ → ℂ}

theorem exists_theta_base_of_base (lo : HasLocalProductExpansion.LocalLogApproximationAndSeparation) {𝒯} (B : D.Base M θ 𝒯) (m0 : 0 < M) (base_ad_cube_mul_vec : 3 ∣ M) : ∃ k, ThetaBaseData D M (D.level2 M) k θ := by
  obtain ⟨k, hk0, hkSpec⟩ := B.full
  refine ⟨k * 1, ⟨by omega, m0, base_ad_cube_mul_vec, ⟨le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩, fun i =>
    (hkSpec 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun _ _ => (eval_X i).symm⟩⟩,
    fun y u y' v h => ((B.sep y u y' v).1 h).imp fun γ a => ⟨a.1, y, rfl, a.2⟩, B.theta_tangent_eq_zero_of_proportional, fun x u => ?_⟩
  obtain ⟨T, t, t0⟩ := B.model.ratIndicator x u
  obtain ⟨c, c0, -⟩ := hMax2 (B.model.ne x u)
  have ev : ∀ z : κ → ℂ, eval z (X c * ∏ i ∈ T, X i) = z c * ∏ i ∈ T, z i := fun z => by simp
  refine ⟨1 + T.card, X c * ∏ i ∈ T, X i, by omega, (isHomogeneous_X ℂ c).mul (by
    simpa using IsHomogeneous.prod T X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i), (ev _).trans_ne (mul_ne_zero c0 t0),
    fun ε ε0 => (lo D M κ θ 𝒯 m0 base_ad_cube_mul_vec B ε ε0).imp fun K a => ⟨a.1, a.2.1, fun y v w n =>
      a.2.2 T t y v (le_of_mul_le_mul_left ?_ (norm_pos_iff.2 n))⟩⟩
  rw [ev, norm_mul, pow_add, pow_one, mul_left_comm] at w
  rw [mul_left_comm, mul_left_comm ε]
  exact w.trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ c) (norm_nonneg _))
theorem coordStepRel_spec (lv : F.CanonicalHeights2) (m0 : FrobeniusNorm) {P : GaloisCorrespondence2 E} (h : ∀ M σ z z' w, 0 < M → 3 ∣ M → P.GaloisCompatibleData σ z z' w →
    ∃ R : Vec2 E.n ℝ → Vec2 E.n ℝ → Prop, (∀ x' ∈ E.X, ∃ x, R x x' ∧ P.IsConjugateAtLevel σ w M x x') ∧
    ∀ W, approxClosure E M W → ∀ x ∈ E.X, x ∉ W → ∃ f : Vec2 E.n ℝ → ℂ, ∃ f' ∈ E.polynomialGrowthFunctions, f x ≠ 0 ∧ (∀ a ∈ W, f a = 0) ∧
      ∀ a a', R a a' → (f a = 0 ↔ f' a' = 0)) : LocalPowers P := fun M σ z z' w m1 base_ad_cube_mul_vec mk W cl => by
  obtain ⟨R, hRSpec, h⟩ := h M σ z z' w m1 base_ad_cube_mul_vec mk
  obtain ⟨-, -, -, a⟩ := m0 E P σ z z' w mk
  have key : ∀ x x', P.IsConjugateAtLevel σ w M x x' → x' ∈ orbitSet (E.level2 M) (relImage (P.IsConjugateAtLevel σ w M) W) → x ∈ W :=
    fun x x' b ⟨γ, g, y', ⟨y, hyMem, y2⟩, e⟩ => by
      obtain ⟨δ, d, _, rfl, rfl⟩ := ((a M y y' m1 base_ad_cube_mul_vec y2).2 x x' b).2 ⟨γ, g, y', rfl, e⟩
      exact orbit_eq_saturation.1 cl.2 δ d _ hyMem
  have sub : relImage (P.IsConjugateAtLevel σ w M) W ⊆ E.X := fun x' ⟨_, _, _, b, _⟩ => (P.wf _ _ _ _ b).2.1
  refine ⟨closed_iff2.2 ⟨sub, fun x' u n => ?_⟩, orbit_eq_saturation.2 fun γ g x' u => ?_⟩
  · obtain ⟨x, b, b'⟩ := hRSpec x' u
    obtain ⟨f, f', f1, f2, hCombined3, hFBound⟩ := h W cl x (b'.elim fun _ c => (P.wf _ _ _ _ c.1).1) fun v => n ⟨x, v, b'⟩
    exact ⟨f', f1, fun v => f2 ((hFBound x x' b).2 v), fun y' v => (hRSpec y' (sub v)).elim fun y c =>
      (hFBound y y' c.1).1 (hCombined3 y (key y y' c.2 (subset_arithmetic_saturation _ _ v)))⟩
  · obtain ⟨x, -, b⟩ := hRSpec _ (arithmeticAction_mem_of_terms lv g (sub u))
    exact ⟨x, key _ _ b ⟨γ, g, x', u, rfl⟩, b⟩
theorem eval_eq_zero_iff_conj {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j) (σ : ℂ ≃+* ℂ) {x y : κ → ℂ} (h : NonzeroScalarProportional (fun i => σ (x i)) y) :
    eval x Q = 0 ↔ eval y (MvPolynomial.map (σ : ℂ →+* ℂ) Q) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  have := map_eval (σ : ℂ →+* ℂ) x Q
  rw [eval_smul_of_isHomogeneous11 (q.map _), mul_eq_zero_iff_left (pow_ne_zero j s0)]
  exact ⟨fun z => this.symm.trans (by rw [z, map_zero]), fun z => σ.injective ((this.trans z).trans (map_zero σ).symm)⟩
theorem linear_combination_prod_mem_growth (h : ∀ i, (fun y => θ y i) ∈ D.polynomialGrowthFunctions) (A : Matrix κ κ ℂ) (I : Fin j → κ) :
    (fun y => ∏ l, (A *ᵥ θ y) (I l)) ∈ D.polynomialGrowthFunctions :=
  prod_mem_subring (R := hFinMod D) fun _ _ => adjustedPlaceLogSum fun i _ => mul_mem (const_mem_holomorphic_growth _) (h i)

theorem hOrderAux (lv : F.CanonicalHeights2) (lo : HasLocalProductExpansion.LocalLogApproximationAndSeparation) (pd : ProductDatumExists) (lp : productCompat) (pm : BoundedEntries) (m0 : FrobeniusNorm) (wz : thetaClosedSetsProperty) (wp : thetaBaseProductProperty) (swapLabel : thetaBaseExistenceWithMatching) : HasPermutationExpansion :=
    fun g D' ρ π s T t D C => by
  obtain ⟨E, e, p⟩ := pd D D'
  obtain ⟨P, hP⟩ := pm D D' E e p (correspondenceOfDatum C) T
  refine ⟨E, e, P, p, hP, coordStepRel_spec lv m0 fun M σ z z' w m1 base_ad_cube_mul_vec mk => ?_⟩
  obtain ⟨Λ, k', κ', _, θ', B', a'⟩ := swapLabel g D' ρ π s T t M m1 base_ad_cube_mul_vec
  have b := (C.base M m1 base_ad_cube_mul_vec).1
  obtain ⟨k, B⟩ := exists_theta_base_of_base lo b m1 base_ad_cube_mul_vec
  obtain ⟨G, B''⟩ := wp D D' E e p M _ Λ k k' _ _ _ _ B B'
  obtain ⟨x₀, y₀, u, x₁, y₁, u', c, c', -, -, cg⟩ := (hP σ z z' w).1 mk
  obtain ⟨A, -, a⟩ := C.lin M σ x₀ y₀ u m1 base_ad_cube_mul_vec c
  obtain ⟨A', a'⟩ := a' σ x₁ y₁ u' c'
  obtain ⟨p1, p2⟩ := blockProjectionMatrix lp p
  refine ⟨fun x x' => NonzeroScalarProportional (fun i => σ (stateAt e (fun x (I : Fin k' → _) => ∏ l, C.θ M x (I l))
    (fun x (I : Fin k → _) => ∏ l, θ' x (I l)) x i)) (stateAt e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    (fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) x'), fun z hz => ?_, fun W cl x hx n => ?_⟩
  · obtain ⟨y, y', rfl⟩ := exists_paired_decomposition e z
    obtain ⟨h1, h2⟩ := (p.2.1 y y').1 hz
    obtain ⟨u₀, -, mk', hMk⟩ := (m0 D (correspondenceOfDatum C) σ x₀ y₀ u c).1
    obtain ⟨x, m⟩ := (correspondenceOfDatum C).tot M _ _ _ _ m1 base_ad_cube_mul_vec mk' y h1
    obtain ⟨v, d, hvd⟩ := (hMk M m1 x y).2 m
    obtain ⟨x', ⟨v', d', hVDPrime⟩, s', hSPrime, h'⟩ := a' y' h2
    obtain ⟨s, s0, h⟩ := (a x (C.wf _ _ _ _ d).1).2 y v d hvd
    refine ⟨prob e x x', ⟨s ^ k' * s' ^ k, mul_ne_zero (pow_ne_zero _ s0) (pow_ne_zero _ hSPrime), _root_.funext fun I => ?_⟩,
      fun N => shiftedVertexProduct e (v N) (v' N), (hP _ _ _ _).2 ⟨x, y, v, x', y', v', d, d', rfl, rfl, fun _ _ _ _ => by simp⟩, fun i j => ?_⟩
    · simp only [stateAt_baseChangePointMap, h, h', Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, map_mul, map_prod]
      ring
    have hDvd : (M : ℤ) ∣ (shiftedVertexProduct e (v M) (v' M) - shiftedVertexProduct e (u M) (u' M)) i j := by
      obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
      exacts [by simpa [shiftedVertexProduct] using hvd i j, by simp [shiftedVertexProduct], by simp [shiftedVertexProduct], by simpa [shiftedVertexProduct] using hVDPrime i j]
    have := hDvd.sub (cg M m1 i j)
    simp only [Matrix.sub_apply] at this ⊢
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨_, ⟨j, Q, q, -, rfl⟩, f2, hCombined3⟩ := (closed_iff2.1 (wz E M G _ _ _ B'' W cl)).2 x hx n
  exact ⟨_, _, eval_poly_mem_holomorphic_growth (θ := stateAt e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) (fun I => mul_mem (p1.hFinMod (linear_combination_prod_mem_growth b.holomorphic A I.1))
      (p2.hFinMod (linear_combination_prod_mem_growth (fun i => (B'.coordForm.2.2.2.2 i).1) A' I.2))) (MvPolynomial.map (σ : ℂ →+* ℂ) Q), f2, hCombined3,
    fun _ _ => eval_eq_zero_iff_conj q σ⟩

end PureShimura2.LinearGroup.ThetaProductConstruction
