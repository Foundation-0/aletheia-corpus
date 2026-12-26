/- Reading edition
Shows that proportionality of product vectors descends to the factors, that ratio fields
pass to factors, and that theta state vectors are continuous and proportional along
orbits, assembling a main consequence.
-/

import P.Shimura.T.TensorProductsOfProjectiveCoordinates
import P.PureShimura.S.SpecialPointsInProductDomains
import P.MixedShimura.M.MixedSiegelBlockSumInvariants

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.T
open Matrix PureShimura2 PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace MixedDatum
open Siegel2 (CoordinateFamily NonzeroScalarProportional)
open Siegel2.F (Closed2 coordForm AlgNumbers)
open MixedShimura2 (reindexedBlockDiagonal siegelBlockMatrices co modular_uniform_below_budget)
open MixedShimura2.C (projectively_equivalent_symm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

section
variable {κ κ₂ : Type} {π₁ π₂ : κ₂ → κ} {a a' b b' : κ → ℂ} {u : κ} (unitaryLieAlgebra : ∀ k, ∃ i, π₁ i = k ∧ π₂ i = u) (hu : b u ≠ 0)
include unitaryLieAlgebra hu
theorem proportional_left_of_product (h : NonzeroScalarProportional (fun i => a (π₁ i) * b (π₂ i)) fun i => a' (π₁ i) * b' (π₂ i)) (n : a ≠ 0) : NonzeroScalarProportional a a' := by
  obtain ⟨s, -, e⟩ := projectively_equivalent_symm h
  have e : a = (s * b' u / b u) • a' := funext fun k => by
    obtain ⟨i, rfl, rfl⟩ := unitaryLieAlgebra k
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, congrFun e i, Pi.smul_apply, smul_eq_mul]
    ring
  exact projectively_equivalent_symm ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩
theorem ratio_mem_of_product_ratios {K : Subfield ℂ} (h : ∀ i j, a (π₁ j) * b (π₂ j) / (a (π₁ i) * b (π₂ i)) ∈ K) (i j : κ) : a j / a i ∈ K := by
  obtain ⟨i, rfl, v⟩ := unitaryLieAlgebra i
  obtain ⟨j, rfl, w⟩ := unitaryLieAlgebra j
  have := h i j
  rwa [v, w, mul_div_mul_right _ _ hu] at this
end

section
variable (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (𝒟 : MixedShimura2.AsympMonotone g r M 𝔲) {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ}
  {𝒯 : Finset (Finset κ)} (b : B.D.Base M θ 𝒯) {p z : B.P r} (m : p ∈ B.X r) (h : z ∈ levelOrbit M {p})
include a 𝒟 m h in
theorem hom_isSaturated {T} (t : T ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p.1) : ∃ w ∈ levelOrbit M {((T, p.2) : B.P r)}, w.1 ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) z.1 ∧ B.flipFirstBlock w = B.flipFirstBlock z := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  have i := MixedShimura2.fixes_low_of_mem_level_group a.l u
  have w := ((MixedShimura2.eq_zero_of_posDef_adjoint_trace a.G a.l i ((a.l.subvar g r _ ((a.l.hOptimalInput g r).2.2.1 γ i).1).2.1 𝔲)).2.2 _ m.1).2.2.1.le ⟨T, t, rfl⟩
  refine ⟨_, ⟨γ, u, δ, v, _, rfl, rfl⟩, w, ?_⟩
  obtain ⟨S, -, e⟩ := (MixedShimura2.C.generated_lie_orbit_eq_grid_translates a.l 𝒟.symm (MixedShimura2.arithmeticAction_mem_of_terms a.G a.l i m.1)).le w
  refine congrArg (fun τ => prob B.e (B.π τ) _) (show MixedShimura2.tau2 (Siegel2.act2 γ.1 T) = _ from ?_)
  rw [e]
  ext i j
  simp [MixedShimura2.tau2, MixedShimura2.idempotent_combination_mul]
include a x b m h in
theorem mem_X_and_proportional_stateAt : z ∈ B.X r ∧ NonzeroScalarProportional (stateAt 𝒟.θ θ p) (stateAt 𝒟.θ θ z) := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  have d := PrimeFiltrationFamily.arithmetic_action_mem_domain (((x.lv _ M).1 δ).1 v).1 m.2
  exact ⟨⟨MixedShimura2.arithmeticAction_mem_of_terms a.G a.l (MixedShimura2.fixes_low_of_mem_level_group a.l u) m.1, d⟩, tensor_proportional2 (𝒟.proportional_arithmetic_action a.G a.l u m.1) ((b.sep _ m.2 _ d).2 ⟨δ, v, rfl⟩)⟩
include a x b in
theorem continuousOn_stateAt (i) : ContinuousOn (fun p => stateAt 𝒟.θ θ p i) (B.X r) :=
  ContinuousOn.mul (ContinuousOn.comp (g := fun T => 𝒟.θ T i.1) (fun _ t => (MixedShimura2.C.analyticAt_monomial_coords a.b.hB1 t _).continuousAt.continuousWithinAt)
    continuousOn_fst fun _ t => t.1) (((x.holomorphic_axioms_of_frame _).2.1 _ (b.holomorphic i.2).1).1.comp continuousOn_snd fun _ t => t.2)
end

theorem consequence_of_branch_hypotheses (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (l1 : SpecialSubvarietyAxioms) (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs) (al : SliceSubvarietyAndDimension) (main_statement_of_component_inputs : SpecialPointDensity) (slotDegree : ProductCompatibility4) : ProductCorrespondenceClosedOverField := by
  refine fun g => MixedShimura2.EventuallyOnPositiveMultiples.mono (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (a.b.frobBase g) (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (a.b.frobBase (g + g)) (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (a.b.stabilizer2 (g + g))
    (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (al (g + g)) (quadratic_limit_of_bounded_defect (g + g)))))) ?_
  rintro M m0 ⟨⟨c, 𝒮, hg⟩, ⟨c₂, scalePair, hg₂⟩, mu, al, quadratic_limit_of_bounded_defect⟩ hBound r 𝔲 otherSub 𝒟 otherDatum B B' E₂ e₂ 𝔥 G κ κ' _ _ θ θ' 𝒯 familyPrime K p₂ b b' le cm hDomain hSubalgebra
  generalize hW : {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ levelOrbit M {p.1}, ∃ z' ∈ levelOrbit M {p.2}, ExplicitAbc B B' e₂ 𝔥 G z z'} = W
  have hMemWIff : ∀ p, p ∈ W ↔ (p.1 ∈ B.X r ∧ p.2 ∈ B'.X r) ∧ ∃ z ∈ levelOrbit M {p.1}, ∃ z' ∈ levelOrbit M {p.2}, ExplicitAbc B B' e₂ 𝔥 G z z' :=
    fun p => hW ▸ Iff.rfl
  have hWSubsetProd : W ⊆ B.X r ×ˢ B'.X r := fun p h => ((hMemWIff p).1 h).1
  have hDetProd2 := a.b.hMLeB2 g r M c 𝒮 hg
  have hDetProdDouble := a.b.hMLeB2 _ (r + r) M c₂ scalePair hg₂
  obtain ⟨π₁, π₂, hπ, unitaryLieAlgebra⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨B₂, e, hEquivSpec⟩ : ∃ (B₂ : MixedDatum (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n), IsProductDatum e :=
    let ⟨D, e, hEquivSpec⟩ := y.pd B.D B'.D
    let ⟨S, ρ, π, s⟩ := y.exists_representation_and_projection (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, hEquivSpec⟩
  obtain ⟨-, _, slotDegree⟩ := slotDegree g r B B' B₂ e E₂ e₂ hEquivSpec p₂
  obtain ⟨U, -, slotDegree⟩ := slotDegree G
  replace slotDegree := slotDegree 𝔥
  let J : B.P r × B'.P r → B₂.P (r + r) := fun p => (reindexedBlockDiagonal p.1.1 p.2.1, prob e p.1.2 p.2.2)
  have hJMemIff : ∀ p, J p ∈ B₂.X (r + r) ↔ p ∈ B.X r ×ˢ B'.X r := fun p =>
    (and_congr ((a.l.orbitEquiv g r g r).1 _ _).1 (hEquivSpec.2.1 _ _)).trans and_and_and_comm
  have ad := fun Z => ((l1 _ (r + r) B₂).2 (𝔥, U) Z).1
  have sp : ∀ Z, IsAdmissibleExtension (B := B₂) (𝔥, U) Z → ∃ p ∈ W, Z = J p ∧ ExplicitAbc B B' e₂ 𝔥 G p.1 p.2 := fun ⟨Z, w⟩ h => by
    obtain ⟨T, T', rfl, -⟩ := hSubalgebra Z h.1
    obtain ⟨w, w', rfl⟩ := exists_concat_eq e w
    have t := (slotDegree (T, w) (T', w')).1 h
    exact ⟨((T, w), (T', w')), (hMemWIff _).2 ⟨(hJMemIff ((T, w), (T', w'))).1 ⟨h.1.1, ((B₂.levelPowerOperator_prod.2.1 _ _).1 h.2.1).2⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (MixedShimura2.arithmeticAction_one_apply _).symm (PrimeFiltrationFamily.arithmeticAction_one_apply _).symm⟩,
      _, ⟨1, one_mem _, 1, one_mem _, _, rfl, Prod.ext (MixedShimura2.arithmeticAction_one_apply _).symm (PrimeFiltrationFamily.arithmeticAction_one_apply _).symm⟩, t⟩, rfl, t⟩
  have hCoJ : ∀ p ∈ B.X r ×ˢ B'.X r, co M (J p).1 = fun k => co M p.1.1 (π₁ k) * co M p.2.1 (π₂ k) := fun p h =>
    funext (hπ _ h.1.1 _ h.2.1)
  have s1 := fun u k => unitaryLieAlgebra k (none, u) (.inr rfl)
  have s2 := fun u k => (unitaryLieAlgebra (none, u) k (.inl rfl)).imp fun _ => And.symm
  have n1 := fun p (h : p ∈ B.X r ×ˢ B'.X r) => MixedShimura2.C.co_ne_zero hDetProd2 h.1.1
  have hRightCoord := fun p (h : p ∈ B.X r ×ˢ B'.X r) => MixedShimura2.C.co_ne_zero hDetProd2 h.2.1
  have hPairNe := fun p (h : p ∈ B.X r ×ˢ B'.X r) => tensor_ne_zero4 (b.model.ne _ h.1.2) (b'.model.ne _ h.2.2)
  have cl : Closed2 (B.X r ×ˢ B'.X r) (coordForm fun p => htPos2 (stateAt 𝒟.θ θ p.1) (stateAt otherDatum.θ θ' p.2)) W := by
    obtain rfl | ⟨p₀, h₀⟩ := W.eq_empty_or_nonempty
    · exact closed_iff2.2 ⟨hWSubsetProd, fun _ _ _ => ⟨0, 1, MvPolynomial.isHomogeneous_one _ _, nofun, by simp⟩⟩
    obtain ⟨-, z₀, -, otherWitness, -, t₀⟩ := (hMemWIff _).1 h₀
    obtain ⟨o, w⟩ := ad _ ((slotDegree _ _).2 t₀)
    obtain ⟨hBotSymm⟩ := mu (r + r) ⊥ fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
    obtain ⟨n, Θ, hThetaBase, b₂⟩ := x.base B₂.D M m0 hBound
    have c0 := ((((quadratic_limit_of_bounded_defect _ _ hBotSymm hBound B₂ _ Θ hThetaBase b₂).2.1 ⊤).1 _).1 (al _ _ hBotSymm hBound B₂ _ Θ hThetaBase b₂ _ _ o (LieSubalgebra.lieSpan_le.2 (by
      rintro _ ⟨S, h, rfl⟩
      simp [(Submodule.mem_bot ℚ).1 h]))).1.1).1
    have c1 : Closed2 (B.X r ×ˢ B'.X r) (coordForm fun p => htPos2 (Θ (hJT e p.1.2 p.2.2)) (htPos2 (co M p.1.1) (co M p.2.1))) W :=
      closed_of_coordinate_pullback c0 J (fun i => (i.2, π₁ i.1, π₂ i.1)) hWSubsetProd fun p h => ⟨(hJMemIff p).2 h, fun i => by
        rw [MixedDatum.stateAt, hCoJ p h, mul_comm]; rfl, (hMemWIff p).trans ((and_iff_right h).trans ⟨?_, ?_⟩)⟩
    · have c2 := closed_of_product_base x hEquivSpec hBound b b' b₂ _ _ (fun p h => ⟨h.1.2, h.2.2, tensor_ne_zero4 (n1 p h) (hRightCoord p h)⟩) c1
      have hLeftProjection := closed_theta_of_closed_coordinates a.l a.b.hB1 𝒟 (·.1.1) (fun p h => ⟨h.1.1, tensor_ne_zero4 (hRightCoord p h) (hPairNe p h)⟩) (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (hMemWIff p).1 h
        obtain ⟨w, k, k1_2, k2⟩ := hom_isSaturated a 𝒟 m.1 u t
        obtain ⟨_, _, q, hLower8⟩ := hSubalgebra _ v.1
        obtain ⟨rfl, rfl⟩ := MixedShimura2.LT.BlockSum.pair_injective q
        exact ⟨((T, p.1.2), p.2), (hMemWIff _).2 ⟨⟨⟨t.1, m.1.2⟩, m.2⟩, w, k, z', u',
          hLower8 _ k1_2 _ (MixedShimura2.mem_own_lie_domain _ (mem_X_and_proportional_stateAt a x otherDatum b' m.2 u').1.1), k2 ▸ v.2⟩, rfl, rfl⟩)
        (hgPrime c2 (fun i => (i.2.1, i.2.2, i.1)) fun p i => by simp only [htPos2]; ring)
      have hRightProjection := closed_theta_of_closed_coordinates a.l a.b.hB1 otherDatum (·.2.1) (fun p h => ⟨h.2.1, tensor_ne_zero4 (b := htPos2 _ _) (a := 𝒟.θ p.1.1) (𝒟.model.ne _ h.1.1) (hPairNe p h)⟩)
        (fun p h T t => by
        obtain ⟨m, z, u, z', u', v⟩ := (hMemWIff p).1 h
        obtain ⟨w, k, k1_2, k2⟩ := hom_isSaturated a otherDatum m.2 u' t
        obtain ⟨_, _, q, hLower8⟩ := hSubalgebra _ v.1
        obtain ⟨rfl, rfl⟩ := MixedShimura2.LT.BlockSum.pair_injective q
        exact ⟨(p.1, (T, p.2.2)), (hMemWIff _).2 ⟨⟨m.1, t.1, m.2.2⟩, z, u, w, k,
          hLower8 _ (MixedShimura2.mem_own_lie_domain _ (mem_X_and_proportional_stateAt a x 𝒟 b m.1 u).1.1) _ k1_2, k2 ▸ v.2⟩, rfl, rfl⟩)
        (hgPrime hLeftProjection (fun i => (i.2.1, i.1, i.2.2)) fun p i => by simp only [htPos2]; ring)
      exact hgPrime hRightProjection (fun i => ((i.2.1, i.2.2.1), i.1, i.2.2.2)) fun p i => by simp only [htPos2, MixedDatum.stateAt]; ring
    · rintro ⟨z, u, z', u', t⟩
      have m : (z, z') ∈ B.X r ×ˢ B'.X r := ⟨(mem_X_and_proportional_stateAt a x 𝒟 b h.1 u).1, (mem_X_and_proportional_stateAt a x otherDatum b' h.2 u').1⟩
      obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := u
      obtain ⟨γ', u', δ', v', _, rfl, rfl⟩ := u'
      obtain ⟨s, s0, q⟩ := projectively_equivalent_symm (tensor_proportional2 (((hDetProd2.mem γ).1 u).2 _ h.1.1) (((hDetProd2.mem γ').1 u').2 _ h.2.1))
      obtain ⟨β, k, k'⟩ := hDetProdDouble.sep _ ((hJMemIff _).2 m).1 _ ((hJMemIff p).2 h).1 (by
        rw [hCoJ _ m, hCoJ p h]; exact ⟨s, s0, funext fun i => congrFun q (_, _)⟩)
      refine ⟨β, k, _, inv_mem ((mem_congruence_product_iff hEquivSpec x.lv hBound _).2 ⟨δ, v, δ', v', rfl⟩), _, (w _).2 ((slotDegree _ _).2 t), Prod.ext k' ?_⟩
      change hJT e _ _ = act2 _ (hJT e (act2 δ _) (act2 δ' _))
      rw [← action_pair_concat, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply]
    · rintro ⟨β, k, δ, v, Z, t, q⟩
      obtain ⟨z, m, rfl, t'⟩ := sp Z ((w Z).1 t)
      have m := hWSubsetProd m
      have pa := projectively_equivalent_symm (((hDetProdDouble.mem β).1 k).2 _ ((hJMemIff z).2 m).1)
      rw [← show (J p).1 = Siegel2.act2 β.1 (J z).1 from congrArg Prod.fst q, hCoJ p h, hCoJ z m] at pa
      obtain ⟨u, hu⟩ := (hDetProd2.off _ h.1.1).2 none
      obtain ⟨u', hu'⟩ := (hDetProd2.off _ h.2.1).2 none
      obtain ⟨γ, i, j⟩ := hDetProd2.sep _ h.1.1 _ m.1.1 (proportional_left_of_product (s1 u') hu' pa (n1 p h))
      obtain ⟨γ', i', j'⟩ := hDetProd2.sep _ h.2.1 _ m.2.1 (proportional_left_of_product (b' := co M z.1.1) (s2 u) hu (by simpa only [mul_comm] using pa) (hRightCoord p h))
      obtain ⟨α, f, α', f', d⟩ := (mem_congruence_product_iff hEquivSpec x.lv hBound _).1 (inv_mem v)
      have d2 : hJT e z.1.2 z.2.2 = hJT e (act2 α p.1.2) (act2 α' p.2.2) := by
        rw [← action_pair_concat, ← d, show hJT e p.1.2 p.2.2 = act2 δ (J z).2 from congrArg Prod.snd q, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel,
          PrimeFiltrationFamily.arithmeticAction_one_apply]; rfl
      obtain ⟨d3, hRightSndEq⟩ := (concat_inj_iff _ _ _ _).1 d2
      exact ⟨_, ⟨γ, i, α, f, _, rfl, Prod.ext j d3⟩, _, ⟨γ', i', α', f', _, rfl, Prod.ext j' hRightSndEq⟩, t'⟩
  obtain ⟨k1_2, k2⟩ := a.G.f.hBinaryInput _ _ (B.X r ×ˢ B'.X r) fun p => htPos2 (stateAt 𝒟.θ θ p.1) (stateAt otherDatum.θ θ' p.2)
  refine (k1_2 W cl).2.1 K (k2 K W {p ∈ W | ∀ i j, htPos2 (stateAt 𝒟.θ θ p.1) (stateAt otherDatum.θ θ' p.2) i / htPos2 (stateAt 𝒟.θ θ p.1) (stateAt otherDatum.θ θ' p.2) j ∈ K}
    (fun _ h => h.1) (fun p h => ⟨tensor_ne_zero4 (tensor_ne_zero4 (𝒟.model.ne _ (hWSubsetProd h.1).1.1) (b.model.ne _ (hWSubsetProd h.1).1.2))
      (tensor_ne_zero4 (otherDatum.model.ne _ (hWSubsetProd h.1).2.1) (b'.model.ne _ (hWSubsetProd h.1).2.2)), fun _ _ => h.2 _ _⟩) fun f hf z0 p h => ?_)
  obtain ⟨m, z, u, z', u', t⟩ := (hMemWIff p).1 h
  obtain ⟨m1, hLeftProportional⟩ := mem_X_and_proportional_stateAt a x 𝒟 b m.1 u
  obtain ⟨hRightMemX, hRightProportional⟩ := mem_X_and_proportional_stateAt a x otherDatum b' m.2 u'
  refine (MixedShimura2.eq_zero_iff_of_proportional hf (b := (z, z')) (tensor_proportional2 hLeftProportional hRightProportional)).1 ?_
  let π : B₂.P (r + r) → B.P r × B'.P r := fun Z =>
    ((Z.1.submatrix (MixedShimura2.blockIndexEquiv g r g r ∘ .inl) (MixedShimura2.blockIndexEquiv g r g r ∘ .inl), fun i => Z.2 (e (.inl i))),
      (Z.1.submatrix (MixedShimura2.blockIndexEquiv g r g r ∘ .inr) (MixedShimura2.blockIndexEquiv g r g r ∘ .inr), fun i => Z.2 (e (.inr i))))
  have πJ : ∀ p, π (J p) = p := fun p => Prod.ext (Prod.ext (Matrix.ext fun i j => by simp [π, J, reindexedBlockDiagonal]) (concat_left_part _ _))
    (Prod.ext (Matrix.ext fun i j => by simp [π, J, reindexedBlockDiagonal]) (concat_right_part _ _))
  obtain ⟨N, hN⟩ := MixedShimura2.C.exists_common_monomial_degree 𝒟
  obtain ⟨N', hN'⟩ := MixedShimura2.C.exists_common_monomial_degree otherDatum
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine closure_minimal (t := {0}) (Set.image_subset_iff.2 z0) isClosed_singleton
    ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
      ((continuousOn_stateAt a x 𝒟 b i.1).comp continuousOn_fst fun _ t => t.1).mul ((continuousOn_stateAt a x otherDatum b' i.2).comp continuousOn_snd fun _ t => t.2))
      (z, z') (show (z, z') ∈ B.X r ×ˢ B'.X r from ⟨m1, hRightMemX⟩)).mono fun _ h => hWSubsetProd h.1).mem_closure_image ?_)
  rw [← πJ (z, z')]
  refine map_mem_closure (f := π) (((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop)).prodMk
    ((continuous_fst.matrix_submatrix _ _).prodMk (by fun_prop))) (main_statement_of_component_inputs _ _ B₂ M c₂ scalePair hg₂ _ _ ((slotDegree _ _).2 t)) fun Z h => ?_
  obtain ⟨w, i, rfl, -⟩ := sp Z (((ad _ ((slotDegree _ _).2 t)).2 Z).1 h.1)
  have j := hWSubsetProd i
  obtain ⟨c1, c2⟩ := (SubmoduleModel.special_point_paired_iff hEquivSpec).1 h.2.2
  have q := fun i j => le (h.2.1 i j)
  rw [hCoJ w j] at q
  obtain ⟨v, hVSpec⟩ := (hDetProd2.off _ j.1.1).2 none
  obtain ⟨v', hv'⟩ := (hDetProd2.off _ j.2.1).2 none
  rw [πJ]
  exact ⟨i, tensor_ratio_mem (tensor_ratio_mem (fun _ _ => MixedShimura2.C.homogeneous_monomial_ratio_mem hN (n1 w j) (ratio_mem_of_product_ratios (s1 v') hv' q) _ _) (cm _ c1))
    (tensor_ratio_mem (fun _ _ => MixedShimura2.C.homogeneous_monomial_ratio_mem hN' (hRightCoord w j) (ratio_mem_of_product_ratios (s2 v) hVSpec (by simpa only [mul_comm] using q)) _ _) (hDomain _ c2))⟩
end MixedShimura3.T
