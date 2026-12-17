/- Reading edition
Proves continuity of the product embedding, existence of group elements acting
coordinatewise on products, coordinate scaling relations, and a ratio formula for tensor
products under coordinate updates.
-/

import P.SpecialSubvarieties.P.ProductEmbeddingsAndPeriodMaps
import P.Shimura.P.ProductCoordinateProportionality
import P.Shimura.C.ClosednessUnderTensorAndThetaChange
import P.Shimura.T.ThetaModelsAndOrbitCriteria
import P.SpecialPoints.F.FinitePowersOfPeriodDomains

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.T
open MvPolynomial Filter Topology Set Function PureShimura2 PureShimura2.LinearGroup.isChartPlace MixedShimura3 MixedShimura3.MixedDatum MixedShimura3.T MixedShimura3.M PureShimuraBounds2.U
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (Closed2 coordForm IsZeroLocusCorrespondence embed2)
open MixedShimura2 (co siegelBlockMatrices FixesLowVectors ThetaFamilyStructure)
open MixedShimura3.LevelStructure4 (projectively_equivalent_symm projectively_equivalent_trans proportional_of_chart_eq ne_zero_of_proportional_right)
variable {g r j M : ℕ}

theorem shiftedVertexProduct_multiplicative (x : LieAndAnalyticInputs) {D : Datum2} (base_ad_cube_mul_vec : 3 ∣ M) (j : ℕ) : ∀ (E : Datum2) (e : Fin j × Fin D.n ≃ Fin E.n), PeriodDomainPowers.PowerOfTwoConstraints e →
    (∀ w (f : Fin j → Vec2 D.n ℝ → ℂ), (∀ i, D.IsAutomorphicForm M w (f i)) → ∃ F, E.IsAutomorphicForm M w F ∧ ∀ p, F (PeriodDomainPowers.shiftedVertexProduct e p) = ∏ i, f i (p i)) ∧
    ∀ δ : Fin j → IntGL D.n, (∀ i, δ i ∈ D.level2 M) → ∃ η ∈ E.level2 M, ∀ p, act2 η (PeriodDomainPowers.shiftedVertexProduct e p) = PeriodDomainPowers.shiftedVertexProduct e fun i => act2 (δ i) (p i) := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨fun w f _ => ⟨1, ⟨(EntrywiseAnalyticAt.P.relMatrix E).one_mem, fun γ _ y _ => by simp [Datum2.idx5]⟩, fun _ => rfl⟩,
      fun _ _ => ⟨1, one_mem _, fun _ => Subsingleton.elim _ _⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := PeriodDomainPowers.scale2 D j
    obtain ⟨a, b⟩ := ih E e h
    have h := h.levelPowerOperator_prod.2 h'
    refine ⟨fun w f u => ?_, fun δ u => ?_⟩
    · obtain ⟨F, v, q⟩ := a w (Fin.tail f) fun i => u _
      refine ⟨fun z => f 0 (fun i => z (((PeriodDomainPowers.degreeBlock e).trans e') (.inl i))) * F fun i => z (((PeriodDomainPowers.degreeBlock e).trans e') (.inr i)),
        ⟨EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn ((EntrywiseAnalyticAt.P.relMatrix E').mul_mem (growth_pullback_left h x.ch (u 0).1) (growth_pullback_right h x.ch v.1)) fun _ _ => rfl, fun γ k z m => ?_⟩,
        fun p => ?_⟩
      · obtain ⟨α, s, β, t, rfl⟩ := (mem_congruence_product_iff h x.lv base_ad_cube_mul_vec γ).1 k
        obtain ⟨y, y', rfl⟩ := exists_concat_eq ((PeriodDomainPowers.degreeBlock e).trans e') z
        obtain ⟨c, c'⟩ := (concat_mem_domain_iff h y y').1 m
        beta_reduce
        rw [action_pair_concat, concat_left_part, concat_right_part, concat_left_part, concat_right_part, pair_map_intCast, point_map_block_diag_concat h x.ch c c', (u 0).2 α s y c, v.2 β t y' c']
        ring
      · beta_reduce
        rw [PeriodDomainPowers.flatten_eq_append_head_tail e, concat_left_part, concat_right_part, q, Fin.prod_univ_succ]; rfl
    · obtain ⟨η, v, q⟩ := b (Fin.tail δ) fun i => u _
      exact ⟨_, (mem_congruence_product_iff h x.lv base_ad_cube_mul_vec _).2 ⟨_, u 0, η, v, rfl⟩, fun p => by rw [PeriodDomainPowers.flatten_eq_append_head_tail e, PeriodDomainPowers.flatten_eq_append_head_tail e, action_pair_concat, q]; rfl⟩

theorem continuous_productEmbed : ∀ j, Continuous (MixedShimura2.periodMatrix3.shiftedVertexProduct (g := g) (r := r) j)
  | 0 => continuous_const
  | j + 1 => (((continuous_productEmbed j).comp (continuous_pi fun i => continuous_apply i.castSucc)).matrix_fromBlocks continuous_const continuous_const
      (continuous_apply (Fin.last j))).matrix_reindex (MixedShimura2.blockIndexEquiv _ _ g r) (MixedShimura2.blockIndexEquiv _ _ g r)
theorem iterProduct_mem_domain (wronskianProductTerm : MixedShimura2.periodMatrix3.CoordinateProductAndLevelCompatibility) (j) (T : Fin j → CoordinateFamily (g + r)) (h : ∀ i, T i ∈ siegelBlockMatrices g r) : MixedShimura2.periodMatrix3.shiftedVertexProduct j T ∈ siegelBlockMatrices (g * j) (r * j) :=
  ((wronskianProductTerm g r j 0).1.choose_spec T h).1
variable (a : OptimalSubvarietyInputs) (wronskianProductTerm : MixedShimura2.periodMatrix3.CoordinateProductAndLevelCompatibility)
include a
include wronskianProductTerm in
theorem exists_product_lowFixing : ∀ j (γ : Fin j → Siegel2.SubFamily (g + r)), (∀ i, FixesLowVectors (γ i)) → ∃ β : Siegel2.SubFamily (g * j + r * j), FixesLowVectors β ∧
    ∀ T, (∀ i, T i ∈ siegelBlockMatrices g r) → Siegel2.act2 β.1 (MixedShimura2.periodMatrix3.shiftedVertexProduct j T) = MixedShimura2.periodMatrix3.shiftedVertexProduct j fun i => Siegel2.act2 (γ i).1 (T i)
  | 0, _, _ => ⟨1, fun _ => Matrix.one_mulVec _, fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, u => by
    obtain ⟨β, v, q⟩ := exists_product_lowFixing j (Fin.init γ) fun _ => u _
    obtain ⟨δ, w, -, k⟩ := (a.l.orbitEquiv (g * j) (r * j) g r).2.1 β _ v (u (Fin.last j))
    exact ⟨δ, w, fun T m => (k _ (iterProduct_mem_domain wronskianProductTerm j _ fun _ => m _) _ (m _)).trans (congrArg (MixedShimura2.reindexedBlockDiagonal · _) (q _ fun _ => m _))⟩
variable (m0 : 0 < M) (rho_inv_mul_rho : 2 ∣ M)
include m0 rho_inv_mul_rho
theorem exists_coord_ne_zero5 {T : CoordinateFamily (g + r)} (m : T ∈ siegelBlockMatrices g r) : ∃ c, co M T (none, c) ≠ 0 := by
  obtain ⟨c, u⟩ := ne_iff.1 ((a.b.hScaledBasis g M m0 rho_inv_mul_rho (MixedShimura2.tau2 T) m.2).1 ((MixedShimura2.lowerUnit T).mulVec fun j => MixedShimura2.pairIndicator none j))
  refine ⟨c, ?_⟩
  rw [(((a.b.hB1 g r).1 T m).2.2.2 M (none, c)).1, Siegel2.ex]
  exact mul_ne_zero u (Complex.exp_ne_zero _)
include wronskianProductTerm in
theorem exists_coord_scaling : ∀ j (T₀ : Fin j → CoordinateFamily (g + r)), (∀ i, T₀ i ∈ siegelBlockMatrices g r) → ∀ i, ∃ μ : (Fin j → CoordinateFamily (g + r)) → ℂ, μ T₀ ≠ 0 ∧
    ∀ k, ∃ k', ∀ T, (∀ i, T i ∈ siegelBlockMatrices g r) → co M (MixedShimura2.periodMatrix3.shiftedVertexProduct j T) k' = μ T * co M (T i) k
  | 0, _, _, i => i.elim0
  | j + 1, T₀, u, i => by
    obtain ⟨π₁, π₂, h1, h2⟩ := (a.b.hB1 g r).2 (g * j) (r * j) M
    have h : ∀ T : Fin (j + 1) → CoordinateFamily (g + r), (∀ i, T i ∈ siegelBlockMatrices g r) → ∀ k, co M (MixedShimura2.periodMatrix3.shiftedVertexProduct (j + 1) T) k =
      co M (MixedShimura2.periodMatrix3.shiftedVertexProduct j (Fin.init T)) (π₁ k) * co M (T (Fin.last j)) (π₂ k) := fun T m => h1 _ (iterProduct_mem_domain wronskianProductTerm j _ fun _ => m _) _ (m _)
    cases i using Fin.lastCases with
    | last =>
      obtain ⟨c, v⟩ := exists_coord_ne_zero5 a m0 rho_inv_mul_rho (iterProduct_mem_domain wronskianProductTerm j (Fin.init T₀) fun _ => u _)
      exact ⟨fun T => co M (MixedShimura2.periodMatrix3.shiftedVertexProduct j (Fin.init T)) (none, c), v, fun k => (h2 (none, c) k (.inl rfl)).imp fun k' w T m => by
        rw [h T m, w.1, w.2]⟩
    | cast i =>
      obtain ⟨c, v⟩ := exists_coord_ne_zero5 a m0 rho_inv_mul_rho (u (Fin.last j))
      obtain ⟨μ, n, q⟩ := exists_coord_scaling j (Fin.init T₀) (fun _ => u _) i
      refine ⟨fun T => μ (Fin.init T) * co M (T (Fin.last j)) (none, c), mul_ne_zero n v, fun k => ?_⟩
      obtain ⟨k₁, q⟩ := q k
      exact (h2 k₁ (none, c) (.inr rfl)).imp fun k' w T m => by rw [h T m, w.1, w.2, q (Fin.init T) fun _ => m _, mul_right_comm]; rfl
omit rho_inv_mul_rho

variable (x : LieAndAnalyticInputs) {B : MixedDatum g} {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {𝒮 : Finset (Finset (Siegel2.LayeredIndex g M))}
  (blockSumEmbedding : ThetaFamilyStructure g r M 𝒮) (b : B.D.Base M θ 𝒯)
include x
omit m0 in
theorem modularAction_mem {N γ δ} (u : FixesLowVectors γ) (v : δ ∈ B.D.level2 N) {p} (h : p ∈ B.X r) : modularAction γ δ p ∈ B.X r :=
  ⟨MixedShimura2.arithmeticAction_mem_of_terms a.G a.l u h.1, HasLocalProductExpansion.arithmeticAction_mem_of_terms x.lv v h.2⟩
include blockSumEmbedding b
omit m0 in
theorem modularAction_graph_closed {γ δ} (u : FixesLowVectors γ) (v : δ ∈ B.D.level2 1) : IsZeroLocusCorrespondence (B.X r) (coordForm (MixedDatum.stateAt (co M) θ)) fun p z => p ∈ B.X r ∧ z = modularAction γ δ p := by
  have fwd : ∀ {γ δ}, FixesLowVectors γ → δ ∈ B.D.level2 1 → ∀ f ∈ coordForm (MixedDatum.stateAt (co M) θ), ∃ f' ∈ coordForm (MixedDatum.stateAt (co M) θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (modularAction γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨e, e0, m⟩ := blockSumEmbedding.mono
    obtain ⟨π, ζ, h1, -, h3⟩ := m γ u
    obtain ⟨G, g1, g2⟩ := ratio_scalar_descends x b v
    refine ⟨_, ⟨_, bind₁ (fun i => C (ζ i.1)⁻¹ * rename ((i.1.1, π i.1.1 i.1.2), ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    obtain ⟨s, -, hs⟩ := h3 _ w.1
    have h : NonzeroScalarProportional (co M p.1) fun i => (ζ i)⁻¹ * co M (Siegel2.act2 γ.1 p.1) (i.1, π i.1 i.2) :=
      ⟨s, fun z => MixedShimura2.C.co_ne_zero blockSumEmbedding (MixedShimura2.arithmeticAction_mem_of_terms a.G a.l u w.1) (funext fun i => by simpa [z] using hs (i.1, (π i.1).symm i.2)),
        funext fun i => by
          rw [inv_mul_eq_iff_eq_mul₀ fun z => by simpa [z, e0.ne'] using h1 i, hs, Pi.smul_apply, smul_eq_mul]; ring⟩
    refine (homogeneous_zero_iff_of_proportional hP (tensor_proportional2 h (g2 _ w.2))).symm.trans (Eq.congr_left ((MixedShimura2.eval_bind _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, htPos2, mul_assoc]
    exact congrArg _ ((eval_segre_rename_right (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  have u' := MixedShimura2.fixes_low_inv a.l u
  exact ⟨fun p z h => ⟨h.1, h.2 ▸ modularAction_mem a x u v h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, modularAction_mem a x u' (inv_mem v) h, by
    simpa only [inv_inv] using (action_inv_cancel4 a u' δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y => ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩,
    fun f h => (fwd u' (inv_mem v) f h).imp fun f' y => ⟨y.1, fun p z h => by rw [h.2, y.2 _ (modularAction_mem a x u v h.1), action_inv_cancel4 a u δ h.1]⟩⟩
theorem finite_modularAction_images {W : Set (B.P r)} (c : Closed2 (B.X r) (coordForm (MixedDatum.stateAt (co M) θ)) W) :
    {Y | ∃ γ, FixesLowVectors γ ∧ ∃ δ ∈ B.D.level2 1, Y = modularAction γ δ '' W}.Finite := by
  obtain ⟨G, hG⟩ := blockSumEmbedding.fin
  have := ((x.idx B.D).1 M m0).2
  have s := (closed_iff2.1 c).1
  have k : ∀ {γ γ' δ δ'}, FixesLowVectors γ' → γ'⁻¹ * γ ∈ MixedShimura2.degree_closure_realization g r M → δ'⁻¹ * δ ∈ B.D.level2 M → modularAction γ δ '' W ⊆ modularAction γ' δ' '' W := by
    rintro γ γ' δ δ' u v w _ ⟨p, m, rfl⟩
    have o := modularAction_mem a x (MixedShimura2.fixes_low_of_mem_level_group a.l v) w (s m)
    exact ⟨_, mem_of_proportional c m o ((MixedShimura3.LevelStructure4.sector_and_auxiliary_inputs blockSumEmbedding b (s m) o).2 ⟨_, v, _, w, p, rfl, rfl⟩), by
      rw [← actOn_mul a (MixedShimura2.fixes_low_of_mem_level_group a.l v) u _ _ (s m), mul_inv_cancel_left, mul_inv_cancel_left]⟩
  refine ((G.finite_toSet.prod (finite_univ (α := B.D.level2 1 ⧸ (B.D.level2 M).subgroupOf (B.D.level2 1)))).image
    fun t => modularAction t.1 t.2.out.1 '' W).subset ?_
  rintro _ ⟨γ, u, δ, v, rfl⟩
  obtain ⟨γ', m, u', w⟩ := (hG γ u).2
  have w' := QuotientGroup.out_eq' (s := (B.D.level2 M).subgroupOf (B.D.level2 1)) (QuotientGroup.mk ⟨δ, v⟩)
  have hInvMul := QuotientGroup.eq.1 w'
  have hInvMulSymm := QuotientGroup.eq.1 w'.symm
  exact ⟨(γ', QuotientGroup.mk ⟨δ, v⟩), ⟨m, trivial⟩, (k u (by simpa using inv_mem w) hInvMulSymm).antisymm (k u' w hInvMul)⟩

omit m0 blockSumEmbedding b
omit a x in
theorem tensorPow_ratio_update {A ι : Type} {φ : A → ι → ℂ} {p : Fin j → A} {c : Fin j → ι} (h : ∏ i, φ (p i) (c i) ≠ 0) (i t) :
    embed2 (fun (p : Fin j → A) (c : Fin j → ι) => ∏ i, φ (p i) (c i)) c p (update c i t) = embed2 φ (c i) (p i) t := by
  have := PeriodDomainPowers.hRowEq (fun i => φ (p i)) c i (c i)
  rw [update_eq_self] at this
  rw [embed2, PeriodDomainPowers.hRowEq fun i => φ (p i), this]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul (this ▸ h))

end ShimuraComponentBounds.T
