/- Reading edition
Constructs product charts from two analytic charts, proving injectivity of derivatives,
defining polynomial transfer, separation by points and defining primes for products, and
assembles the product chart input.
-/

import P.Shimura.B.BlockAnalyticity
import P.Shimura.E.EquivariantFrameCharts
import P.PureShimura.U.UniformizationAssembly

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.A
open Matrix Complex PureShimura2 Filter Topology Metric MvPolynomial MixedDatum Function
open Siegel2.AnalyticUniformization (archimedeanSum sym upperTriangularCoords matrixAnalyticOn hNoPrimeFactor isAlgebraicOver polyEvalAt)

theorem exists_character (j : Gate) {G : ℕ} {m : Type} [Fintype m] {U : Siegel2.AnalyticUniformization.Uniform2 G m} {v1} {C : Siegel2.AnalyticUniformization.LocalChartModel U v1} (h : MixedShimura2.AnalyticUniformization.IsGaloisCompatible2 U C) {Γ}
    (e : U.Γ = Γ) : ∃ ε : Γ →* ℤˣ, ∀ γ : Γ, ∀ v ∈ U.Ω, C.baseForm (Siegel2.AnalyticUniformization.act5 γ.1 v) = ((ε γ : ℤ) : ℂ) • (Siegel2.AnalyticUniformization.repMatrix ℂ γ.1 * C.baseForm v) := by
  subst e
  by_cases z : ∀ v ∈ U.Ω, C.baseForm v = 0
  · exact ⟨1, fun γ v hWitness => by rw [z _ (U.exists_stabilize_of_monotone γ γ.2 v hWitness).1, z v hWitness, mul_zero, smul_zero]⟩
  simp only [not_forall] at z
  obtain ⟨v, hWitness, n⟩ := z
  have : ∀ γ : U.Γ, ∃ ε : ℤˣ, ∀ v ∈ U.Ω, C.baseForm (Siegel2.AnalyticUniformization.act5 γ.1 v) = ((ε : ℤ) : ℂ) • (Siegel2.AnalyticUniformization.repMatrix ℂ γ.1 * C.baseForm v) := fun γ => by
    obtain ⟨s, s1, s2⟩ := h.sign γ γ.2
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans s1) with rfl | rfl
    exacts [⟨1, by simpa using s2⟩, ⟨-1, by simpa using s2⟩]
  choose ε e using this
  have mu : ∀ γ δ : Siegel2.SubFamily G, Siegel2.AnalyticUniformization.repMatrix ℂ (γ * δ) = Siegel2.AnalyticUniformization.repMatrix ℂ γ * Siegel2.AnalyticUniformization.repMatrix ℂ δ := fun _ _ =>
    Matrix.map_mul (f := Int.castRingHom ℂ)
  refine ⟨MonoidHom.mk' ε fun γ δ => ?_, e⟩
  have := e (γ * δ) v hWitness
  rw [Subgroup.coe_mul, (((j.action_identities_hold _ _).2 _ (U.boundary_condition_of_approx δ δ.2 v hWitness)).2.2.2 _).2, e γ _ (U.exists_stabilize_of_monotone δ δ.2 v hWitness).1, e δ v hWitness, mul_smul_comm,
    smul_smul, ← mul_assoc, ← mu] at this
  refine Units.ext (Int.cast_injective (α := ℂ) ((smul_left_injective ℂ (fun z => n ?_) this).symm.trans (Int.cast_mul _ _).symm))
  rw [← one_mul (C.baseForm v), ← Matrix.map_one _ Int.cast_zero Int.cast_one, ← mul_zero (Siegel2.AnalyticUniformization.repMatrix ℂ (γ.1 * δ.1)⁻¹), ← z, ← mul_assoc, ← mu,
    inv_mul_cancel]
  rfl

section
variable {a b m m' : Type} [Fintype a] [Fintype b] [Fintype m] [Fintype m']
theorem injective_fderiv_sum_elim {x : (a → ℂ) → m → ℂ} {x' : (b → ℂ) → m' → ℂ} {f : a → m} {f' : b → m'} {v : a ⊕ b → ℂ}
    (h : AnalyticAt ℂ x (v ∘ .inl)) (h' : AnalyticAt ℂ x' (v ∘ .inr)) (i : Injective (fderiv ℂ (fun y p => x y (f p)) (v ∘ .inl)))
    (i' : Injective (fderiv ℂ (fun y p => x' y (f' p)) (v ∘ .inr))) :
    Injective (fderiv ℂ (fun (y : a ⊕ b → ℂ) p => Sum.elim (x (y ∘ .inl)) (x' (y ∘ .inr)) (Sum.map f f' p)) v) := fun w w' e => by
  rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (analyticAt_sum_elim (analyticAt_comp_precomp _ h) (analyticAt_comp_precomp _ h')) _).differentiableAt] at e
  replace h := analyticAt_pi_iff.1 h
  replace h' := analyticAt_pi_iff.1 h'
  rw [fderiv_pi fun p => (h _).differentiableAt] at i
  rw [fderiv_pi fun p => (h' _).differentiableAt] at i'
  rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr w', i (_root_.funext fun p => (fderiv_comp_right _ (h _) w).symm.trans
    ((congrFun e (.inl p)).trans (fderiv_comp_right _ (h _) w'))), i' (_root_.funext fun p => (fderiv_comp_right _ (h' _) w).symm.trans
    ((congrFun e (.inr p)).trans (fderiv_comp_right _ (h' _) w')))]
end
theorem defining_poly_comp_injective {d d' : Type} {W W'} {ξ : (d → ℂ) → d → ℂ} {baseHom2 : (d' → ℂ) → d' → ℂ} {φ : (d → ℂ) → ℂ} {ι : d → d'}
    (i : Injective ι) (h : isAlgebraicOver W ξ φ) (e : ∀ v ∈ W', v ∘ ι ∈ W ∧ baseHom2 v ∘ ι = ξ (v ∘ ι)) : isAlgebraicOver W' baseHom2 fun v => φ (v ∘ ι) :=
  h.elim fun P p => ⟨P.map (rename ι).toRingHom, (Polynomial.map_ne_zero_iff (rename_injective ι i)).2 p.1, fun v hWitness => by
    rw [← p.2 _ (e v hWitness).1, polyEvalAt, polyEvalAt, Polynomial.map_map, ← (e v hWitness).2]
    exact congrArg (fun f => (P.map f).eval _) (RingHom.ext fun _ => eval_rename _ _ _)⟩
theorem defining_poly_zero {E d : Type} {W : Set E} {ξ : E → d → ℂ} : isAlgebraicOver W ξ fun _ => 0 :=
  ⟨Polynomial.X, Polynomial.X_ne_zero, fun _ _ => by simp [polyEvalAt]⟩

section
variable {g r L M M' : ℕ} {B : MixedDatum g} {G : UniformizingFamily B r L M} {m₁ m : Type} [Fintype m₁] [Fintype m]
  {U₁ : Siegel2.AnalyticUniformization.Uniform2 (g + r) m₁} (mu : MixedShimura2.AnalyticUniformization.IsAdmissibleUniformization U₁) (indicatorWeight : U₁.Γ = MixedShimura2.degree_closure_realization g r L)
  {a ρ WeightControlled AdmissibleSubspaceSequence h₁ h₂} (hWeightCtrl : FunctionalTranscendence.IsCompatibleChartData G.c M a ρ WeightControlled AdmissibleSubspaceSequence) {U : FunctionalTranscendence.Uniform2 ⟨Fin G.c.N, Fin B.D.n, B.D.level2 M, G.c.Ω, a, ρ, WeightControlled, AdmissibleSubspaceSequence, B.D.bracket2 B.D.y₀, G.c.op.1, h₁, h₂⟩ m}
  (hΓ : U.Γ = ⊤)
theorem continuous_sumElim {a b : Type} : Continuous fun p : (a → ℂ) × (b → ℂ) => Sum.elim p.1 p.2 :=
  continuous_pi fun i => i.rec (fun i => (continuous_apply i).comp continuous_fst) fun i => (continuous_apply i).comp continuous_snd
theorem isOpen_sum_preimage {a b : Type} [Fintype a] [Fintype b] {s t} (h : IsOpen s) (h' : IsOpen t) :
    IsOpen {v : a ⊕ b → ℂ | v ∘ .inl ∈ s ∧ v ∘ .inr ∈ t} := (h.preimage (rhoLinear Sum.inl).continuous).inter (h'.preimage (rhoLinear Sum.inr).continuous)
include mu hWeightCtrl in
theorem ac (γ : FunctionalTranscendence.SubFamily G.interp) {v : FunctionalTranscendence.Point3 G.interp} (h : v ∘ .inl ∈ U₁.Ω ∧ v ∘ .inr ∈ U.Ω) :
    FunctionalTranscendence.act5 γ v = Sum.elim (Siegel2.AnalyticUniformization.act5 γ.1.1 (v ∘ .inl)) (FunctionalTranscendence.act5 (g := ⟨_, _, _, _, a, ρ, WeightControlled, AdmissibleSubspaceSequence, _, G.c.op.1, h₁, h₂⟩) γ.2 (v ∘ .inr)) :=
  have m := U.boundary_condition_of_approx 1 (one_mem _) _ h.2
  (action_apply G γ ⟨mu.mem _ h.1, m⟩).trans (congrArg (Sum.elim _) ((FunctionalTranscendence.act_of_mem _ m).trans (hWeightCtrl.1 _ _).1).symm)
def toGeometricPoint3 : FunctionalTranscendence.Uniform2 G.interp (m₁ ⊕ m) where
  Γ := ⊤
  Ω := {v | v ∘ .inl ∈ U₁.Ω ∧ v ∘ .inr ∈ U.Ω}
  x v := Sum.elim (U₁.x (v ∘ .inl)) (U.x (v ∘ .inr))
  isOpen := isOpen_sum_preimage U₁.isOpen U.isOpen
  boundary_condition_of_approx _ _ v h := ⟨mu.mem _ h.1, U.boundary_condition_of_approx 1 (one_mem _) _ h.2⟩
  exists_stabilize_of_monotone γ _ v h := by
    rw [ac mu hWeightCtrl γ h]
    have b1 := U₁.exists_stabilize_of_monotone _ (indicatorWeight.ge γ.1.2) _ h.1
    have b2 := U.exists_stabilize_of_monotone γ.2 (hΓ.ge trivial) _ h.2
    exact ⟨⟨b1.1, b2.1⟩, congrArg₂ Sum.elim b1.2 b2.2⟩
  hAnalytic2 v h := analyticAt_sum_elim (analyticAt_comp_precomp _ (U₁.hAnalytic2 _ h.1)) (analyticAt_comp_precomp _ (U.hAnalytic2 _ h.2))
  theta_tangent_eq_zero_of_proportional v h := (U₁.theta_tangent_eq_zero_of_proportional _ h.1).elim fun _ i₁ => (U.theta_tangent_eq_zero_of_proportional _ h.2).elim fun _ i₂ => ⟨_, injective_fderiv_sum_elim (U₁.hAnalytic2 _ h.1) (U.hAnalytic2 _ h.2) i₁ i₂⟩
  proper K hK := by
    obtain ⟨K₁, b1, b2, first_index_card_le_two_pow_T⟩ := U₁.proper _ (hK.image (rhoLinear Sum.inl).continuous)
    obtain ⟨K₂, hPart8, hKSub, hKSpec⟩ := U.proper _ (hK.image (rhoLinear Sum.inr).continuous)
    refine ⟨_, ?_, (b2.prod hKSub).image continuous_sumElim, fun v h k => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨b1 hp.1, hPart8 hp.2⟩
    · obtain ⟨γ, c1, c2⟩ := first_index_card_le_two_pow_T _ h.1 ⟨_, k, rfl⟩
      obtain ⟨δ, -, finiteness_branch_of_auxiliary_results⟩ := hKSpec _ h.2 ⟨_, k, rfl⟩
      exact ⟨(⟨γ, indicatorWeight.le c1⟩, δ), trivial, (_, _), ⟨c2, finiteness_branch_of_auxiliary_results⟩, (ac mu hWeightCtrl (⟨γ, indicatorWeight.le c1⟩, δ) h).symm⟩
theorem product_separated (sep : FunctionalTranscendence.SeparatedByPoints U) : FunctionalTranscendence.SeparatedByPoints (toGeometricPoint3 mu indicatorWeight hWeightCtrl hΓ) := fun v h v' h' e => by
  obtain ⟨γ, c1, c2⟩ := mu.sep _ h.1 _ h'.1 (congrArg (· ∘ Sum.inl) e)
  obtain ⟨δ, -, finiteness_branch_of_auxiliary_results⟩ := sep _ h.2 _ h'.2 (congrArg (· ∘ Sum.inr) e)
  exact ⟨(⟨γ, indicatorWeight.le c1⟩, δ), trivial, (Sum.elim_comp_inl_inr v').symm.trans ((congrArg₂ Sum.elim c2 finiteness_branch_of_auxiliary_results).trans
    (ac mu hWeightCtrl (⟨γ, indicatorWeight.le c1⟩, δ) h).symm)⟩
theorem exists_defining_prime_product {P₁ P} (hP₁ : MixedShimura2.AnalyticUniformization.IsDefiningPrime U₁ P₁) (hP : FunctionalTranscendence.IsDefiningPrime U P) (cn : IsPreconnected U.Ω) (ne : (toGeometricPoint3 mu indicatorWeight hWeightCtrl hΓ).Ω.Nonempty) : ∃ P, FunctionalTranscendence.IsDefiningPrime (toGeometricPoint3 mu indicatorWeight hWeightCtrl hΓ) P := by
  set V := toGeometricPoint3 mu indicatorWeight hWeightCtrl hΓ
  refine ⟨vanishingIdeal ℂ (V.x '' V.Ω), ⟨(Ideal.ne_top_iff_one _).2 fun h => ne.elim fun v hWitness =>
    one_ne_zero ((map_one _).symm.trans (h _ ⟨v, hWitness, rfl⟩)), fun {p q} h => or_iff_not_imp_left.2 fun n => ?_⟩,
    Set.ext fun y => ⟨fun h => ?_, fun h p hp => hp _ h⟩⟩
  · have pc : IsPreconnected V.Ω := by
      convert (mu.conn.prod cn).image _ continuous_sumElim.continuousOn
      exact Set.ext fun v => ⟨fun h => ⟨(_, _), h, Sum.elim_comp_inl_inr v⟩, by rintro ⟨p, hp, rfl⟩; exact hp⟩
    have hAnalytic2 : ∀ p : MvPolynomial _ ℂ, AnalyticOnNhd ℂ (fun v => aeval (V.x v) p) V.Ω := fun p v hWitness =>
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 (V.hAnalytic2 v hWitness)) p
    simp only [mem_vanishingIdeal_iff, Set.forall_mem_image, not_forall, map_mul] at n h ⊢
    obtain ⟨v, hWitness, n⟩ := n
    exact (hAnalytic2 q).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc hWitness ((((hAnalytic2 p v hWitness).continuousAt.eventually_ne n).and
      (V.isOpen.mem_nhds hWitness)).mono fun y hy => (mul_eq_zero.1 (h hy.2)).resolve_left hy.1)
  · obtain ⟨v₁, b1, b2⟩ := hP₁.2.le (show y ∘ .inl ∈ _ from fun p hp => (aeval_rename _ _ _).symm.trans (h _ (by
      rintro _ ⟨v, hWitness, rfl⟩
      exact (aeval_rename _ _ _).trans (hP₁.2.ge ⟨_, hWitness.1, rfl⟩ p hp))))
    obtain ⟨v₂, first_index_card_le_two_pow_T, hPart8⟩ := hP.2.le (show y ∘ .inr ∈ _ from fun p hp => (aeval_rename _ _ _).symm.trans (h _ (by
      rintro _ ⟨v, hWitness, rfl⟩
      exact (aeval_rename _ _ _).trans (hP.2.ge ⟨_, hWitness.2, rfl⟩ p hp))))
    exact ⟨Sum.elim v₁ v₂, ⟨b1, first_index_card_le_two_pow_T⟩, (congrArg₂ Sum.elim b2 hPart8).trans (Sum.elim_comp_inl_inr y)⟩
def frameConstruction {c₀} (X : MixedShimura2.AnalyticUniformization.ThetaCoordinateChange g r M' L c₀) {v₁ v₂} (m1 : v₁ ∈ X.U.Ω) (C : FunctionalTranscendence.LocalChartModel U v₂) (hMuOne2 : C.μ = 1) (hGEquiv : ∀ γ, ∀ v ∈ U.Ω, C.baseForm (FunctionalTranscendence.act5 γ v) = FunctionalTranscendence.repMatrix ℂ γ * C.baseForm v)
    (hε : ∀ γ : MixedShimura2.degree_closure_realization g r L, ∀ v ∈ X.U.Ω, X.C.baseForm (Siegel2.AnalyticUniformization.act5 γ.1 v) = ((G.ε γ : ℤ) : ℂ) • (Siegel2.AnalyticUniformization.repMatrix ℂ γ.1 * X.C.baseForm v)) :
    FunctionalTranscendence.LocalChartModel (toGeometricPoint3 X.mu X.indicatorWeight hWeightCtrl hΓ) (Sum.elim v₁ v₂) where
  baseForm v := fromBlocks (X.C.baseForm (v ∘ .inl)) 0 0 (C.baseForm (v ∘ .inr))
  μ := 1
  f := Sum.map X.C.f C.f
  W := {v | v ∘ .inl ∈ X.C.W ∧ v ∘ .inr ∈ C.W}
  B := Sum.elim (fun k v => fromBlocks (X.C.B k (v ∘ .inl)) 0 0 0) fun k v => fromBlocks 0 0 0 (C.B k (v ∘ .inr))
  entryAnalytic := analyticOn_fromBlocks (fun i k _ h => analyticAt_comp_precomp _ (X.C.entryAnalytic i k _ h.1)) fun i k _ h => analyticAt_comp_precomp _ (C.entryAnalytic i k _ h.2)
  stab γ _ v h := ⟨1, one_ne_zero, by
    rw [one_smul, rep_eq_fromBlocks, fromBlocks_diag_mul, ac X.mu hWeightCtrl γ h, smul_mul_assoc, ← hε _ _ h.1, ← (hWeightCtrl.1 γ.2 0).2]
    exact congrArg _ (hGEquiv _ _ h.2)⟩
  flag v h := by
    have b1 := X.C.flag _ h.1
    have b2 : _ * AdmissibleSubspaceSequence.map _ * _ * _ = _ := C.flag _ h.2
    rw [(hWeightCtrl.2 _).2] at b2
    change (1 - fromBlocks _ 0 0 _) * G.AdmissibleSubspaceSequence.map _ * _ * fromBlocks _ 0 0 _ = 0
    rw [(G.hT v).2, one_sub_fromBlocks, one_sub_fromBlocks, fromBlocks_diag_mul, fromBlocks_diag_mul, fromBlocks_diag_mul, b2, ← fromBlocks_toBlocks (X.C.baseForm _), b1]
    simp [fromBlocks_multiply]
  isOpen := isOpen_sum_preimage X.C.isOpen C.isOpen
  mem := ⟨X.full.all.1.ge m1, C.mem⟩
  sub _ h := ⟨X.C.sub h.1, C.sub h.2⟩
  chart2 _ h := injective_fderiv_sum_elim (X.U.hAnalytic2 _ (X.C.sub h.1)) (U.hAnalytic2 _ (C.sub h.2)) (X.C.chart2 _ h.1) (C.chart2 _ h.2)
  analytic2 := analyticOnNhd_const
  ne _ h := ⟨one_ne_zero, (det_fromBlocks_zero₂₁ _ _ _).trans_ne (mul_ne_zero (X.C.ne _ h.1).2 (C.ne _ h.2).2)⟩
  regularB k := k.rec (fun k => analyticOn_fromBlocks (fun i l _ h => analyticAt_comp_precomp _ (X.C.regularB k i l _ h.1)) fun _ _ => analyticOnNhd_const)
    fun k => analyticOn_fromBlocks (fun _ _ => analyticOnNhd_const) fun i l _ h => analyticAt_comp_precomp _ (C.regularB k i l _ h.2)
  conn v h w := by
    have b1 := X.C.conn _ h.1 (w ∘ .inl)
    have b2 := C.conn _ h.2 (w ∘ .inr)
    simp only [hMuOne2, X.full.all.2, Pi.one_apply, _root_.inv_one, one_smul] at b1 b2 ⊢
    rw [deriv_fromBlocks, show hNoPrimeFactor ℂ (fun y => X.C.baseForm (y ∘ .inl)) v w = _ from
      (Matrix.ext fun i k => fderiv_comp_right _ (X.C.entryAnalytic i k _ (X.C.sub h.1)) w).trans b1, show hNoPrimeFactor ℂ (fun y => C.baseForm (y ∘ .inr)) v w = _ from
      (Matrix.ext fun i k => fderiv_comp_right _ (C.entryAnalytic i k _ (C.sub h.2)) w).trans b2, ← fromBlocks_diag_mul, Fintype.sum_sum_type]
    simp only [← fderiv_comp_right _ (analyticAt_pi_iff.1 (X.U.hAnalytic2 _ (X.C.sub h.1)) _), ← fderiv_comp_right _ (analyticAt_pi_iff.1 (U.hAnalytic2 _ (C.sub h.2)) _)]
    congr 1
    ext (i | i) (k | k) <;> simp [Matrix.sum_apply, toGeometricPoint3]
  exists_poly_eval_ne_zero := by
    rintro (l | l)
    exacts [defining_poly_comp_injective Sum.inl_injective (X.C.exists_poly_eval_ne_zero l) fun _ h => ⟨h.1, rfl⟩, defining_poly_comp_injective Sum.inr_injective (C.exists_poly_eval_ne_zero l) fun _ h => ⟨h.2, rfl⟩]
  algDomain := by
    rintro (k | k) (i | i) (l | l)
    exacts [defining_poly_comp_injective Sum.inl_injective (X.C.algDomain k i l) fun _ h => ⟨h.1, rfl⟩, defining_poly_zero, defining_poly_zero, defining_poly_zero, defining_poly_zero, defining_poly_zero, defining_poly_zero,
      defining_poly_comp_injective Sum.inr_injective (C.algDomain k i l) fun _ h => ⟨h.2, rfl⟩]
end

theorem product_chart_input (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (j : Gate) : LocalChartFamilyExists := by
  intro g r L M M' B c₀ X κ _ θ 𝒯 k₀ hM h3 hB z hz m1 n0
  obtain ⟨ε, hε⟩ := exists_character j X.full X.indicatorWeight
  obtain ⟨G, rfl⟩ := assemble_chart_data a x j g r L M B ε
  obtain ⟨a₂, ρ₂, WeightControlled, AdmissibleSubspaceSequence, hWeightCtrl, h₁, h₂⟩ := exists_action_data G.c M
  obtain ⟨T, hT, 𝒰, s1, s2, hModelSpec⟩ := FunctionalTranscendence.exists_chart_containing3 hB.model hz.2 n0
  obtain ⟨U, hΓ, hUOmega, hx, sep, cn, zc, im⟩ := x.ub B.D G.c M a₂ ρ₂ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hWeightCtrl κ θ 𝒯 hM hB T hT 𝒰 s1 k₀ s2
  have hBij := G.c.bij.2 _ hz.2
  have hCdMem : G.c.cd z.2 ∈ U.Ω := hUOmega ▸ ⟨hBij.1, by rwa [Set.mem_preimage, hBij.2.1]⟩
  obtain ⟨P, hP⟩ := zc ⟨_, hCdMem⟩
  obtain ⟨f, hf⟩ := im _ hCdMem
  have hU : ∀ v ∈ U.Ω, θ (G.c.pt v) k₀ ≠ 0 ∧ ∀ k, U.x v (some k) = Siegel2.F.embed2 θ k₀ (G.c.pt v) k := fun v hWitness =>
    ⟨Finset.prod_ne_zero_iff.1 (hUOmega.subset hWitness).2.2 _ s2, fun k => by rw [hx]; rfl⟩
  obtain ⟨C, hCSpec, hMuOne2, hGEquiv⟩ := exists_equivariant_chart x.ch x.aut j.hFrame33 x.mod x.bounded_wronskian_power_expansion B.D G.c M a₂ ρ₂ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hWeightCtrl κ θ 𝒯 U P k₀ f hM h3 hB hP hU _ hCdMem hf
  exact ⟨G, toGeometricPoint3 X.mu X.indicatorWeight hWeightCtrl hΓ, _, frameConstruction hWeightCtrl hΓ X m1 C hMuOne2 hGEquiv hε, Prod.ext (Siegel2.AnalyticUniformization.sym_unsym_of_transpose_eq hz.1.1) hBij.2.1, rfl, product_separated X.mu X.indicatorWeight hWeightCtrl hΓ sep,
    exists_defining_prime_product X.mu X.indicatorWeight hWeightCtrl hΓ X.zariski_closure_is_submonoid hP cn ⟨Sum.elim (upperTriangularCoords z.1) (G.c.cd z.2), m1, hCdMem⟩, fun v h => ⟨h.1, rfl, hU _ h.2⟩,
    fun p => ⟨f p, congrArg Sum.inr (congrFun hCSpec p)⟩, fun p => rfl, fun v h => ⟨_, show (1 : ℂ)⁻¹ • _ = _ by rw [_root_.inv_one, one_smul]; rfl⟩⟩
end MixedShimura3.A
