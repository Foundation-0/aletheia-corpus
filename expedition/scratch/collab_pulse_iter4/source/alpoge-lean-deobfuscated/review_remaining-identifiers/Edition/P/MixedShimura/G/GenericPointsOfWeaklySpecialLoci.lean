/- Reading edition
Shows countable algebraically closed extensions exist, that weakly special loci are closed
in the domain, and that they contain points whose coordinate growth attains the Lie
dimension.
-/

import P.MixedShimura.T.ThetaTransportAndModelSpecAssembly

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.periodMatrix3.WeakSpecialGeneric
open Matrix Complex Siegel2 Filter Topology MvPolynomial MixedShimura2.C
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} {𝔥 : Lie (g + r)} {T : CoordinateFamily (g + r)}

theorem exists_countable_alg_closed_extension (K : Subfield ℂ) (t : Set ℂ) (hK : Countable K) (ht : t.Countable) :
    ∃ L : Subfield ℂ, K ≤ L ∧ t ⊆ L ∧ Countable L ∧ IsAlgClosed L := by
  have : Countable (Subfield.closure (K ∪ t : Set ℂ)) := Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.Countable.union hK ht).le_aleph0 le_rfl))
  have s : (K ∪ t : Set ℂ) ⊆ (algebraicClosure (Subfield.closure (K ∪ t : Set ℂ)) ℂ).toSubfield := fun x h =>
    IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure h⟩ : Subfield.closure (K ∪ t : Set ℂ))
  exact ⟨_, fun x h => s (.inl h), fun x h => s (.inr h), ((Algebraic.countable (Subfield.closure (K ∪ t : Set ℂ)) ℂ).mono
    fun _ h => mem_algebraicClosure_iff.1 h).to_subtype, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed⟩

variable (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b1 : hBOne) (b : ThetaFamilyStructure g r M 𝒯) (a : TorsionMatrixCompatibility 𝔥 T)
include l a in
theorem hundred_le_lam : ∃ 𝔮, IsAdmissibleExtension 𝔮 T ∧ 𝔥 ≤ 𝔮 ∧ 𝔮 ≤ 𝔥.normalizer :=
  let ⟨_, hp, h⟩ := (l.hMatrixInput g r).2.1
  ⟨_, (h T a.1).1.admissible_inf_normalizer l a, le_inf (fun A m => (hp A).2 (a.2.1 A m)) 𝔥.le_normalizer, inf_le_right⟩
include G l a in
theorem mem_of_mem_closure2 : ∀ q ∈ siegelBlockMatrices g r, q ∈ closure (orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)) → q ∈ orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T) := by
  intro q hq cl
  obtain ⟨𝔮, cartanForm_map_one, complement_mul_add, hQSpec⟩ := hundred_le_lam l a
  obtain ⟨m1, hRhoInvMul, -, hMul⟩ := l.orbitEquiv g r g r
  obtain ⟨𝔨, hKSpec⟩ := hMul 𝔮 𝔥 𝔮 cartanForm_map_one.2.1 complement_mul_add hQSpec le_rfl
  have hGridAdd : ∀ {s y : CoordinateFamily (g + r)}, s ∈ siegelBlockMatrices g r → y ∈ siegelBlockMatrices g r → reindexedBlockDiagonal s y ∈ siegelBlockMatrices (g + g) (r + r) := fun u v => (m1 _ _).1.2 ⟨u, v⟩
  have a₂ := (hKSpec _).2 ⟨T, T, rfl, cartanForm_map_one, cartanForm_map_one, mem_own_lie_domain _ a.1⟩
  let Γ : Subgroup (SubFamily ((g + g) + (r + r))) :=
    { carrier := {δ | FixesLowVectors δ ∧ ∃ γ ∈ degree_closure_realization g r M, ∀ s ∈ siegelBlockMatrices g r, ∀ y ∈ siegelBlockMatrices g r, act2 δ.1 (reindexedBlockDiagonal s y) = reindexedBlockDiagonal s (act2 γ.1 y)}
      mul_mem' := fun ⟨u, γ, v, w⟩ ⟨u', γ', v', w'⟩ => ⟨fixes_low_mul l u u', γ * γ', mul_mem v v', fun s hs y hy => by
        rw [arithmeticAction_mul_apply G l u' u (hGridAdd hs hy), w' s hs y hy, w s hs _ (arithmeticAction_mem_of_terms G l (fixes_low_of_mem_level_group l v') hy),
          arithmeticAction_mul_apply G l (fixes_low_of_mem_level_group l v') (fixes_low_of_mem_level_group l v) hy]⟩
      one_mem' := ⟨fun _ => one_mulVec _, 1, one_mem _, fun s _ y _ => by rw [arithmeticAction_one_apply, arithmeticAction_one_apply]⟩
      inv_mem' := fun ⟨u, γ, v, w⟩ => ⟨fixes_low_inv l u, γ⁻¹, inv_mem v, fun s hs y hy => by
        have i := fixes_low_of_mem_level_group l (inv_mem v)
        have := arithmetic_action_inv_apply2 G l u (hGridAdd hs (arithmeticAction_mem_of_terms G l i hy))
        rwa [w s hs _ (arithmeticAction_mem_of_terms G l i hy), ← arithmeticAction_mul_apply G l i (fixes_low_of_mem_level_group l v) hy, mul_inv_cancel, arithmeticAction_one_apply] at this⟩ }
  obtain ⟨δ, ⟨-, γ, v, w⟩, X, hX, e⟩ := (l.closureProp _ _).2.2 Γ 𝔨 _ (fun _ h => h.1) a₂ _ (hGridAdd a.1 hq) (map_mem_closure (f := reindexedBlockDiagonal T)
    ((Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const continuous_id).matrix_reindex _ _) cl (by
      rintro _ ⟨γ, v, y, hy, rfl⟩
      obtain ⟨δ, u, -, w⟩ := hRhoInvMul 1 γ (fun _ => one_mulVec _) (fixes_low_of_mem_level_group l v)
      simp only [arithmeticAction_one_apply] at w
      exact ⟨δ, ⟨u, γ, v, w⟩, _, a₂.mem_lie_domain_iff_admissible.2 ((hKSpec _).2 ⟨T, y, rfl, cartanForm_map_one, cartanForm_map_one.mem_lie_domain_iff_admissible.1 (locus_mono complement_mul_add T hy), hy⟩), (w T a.1 y hy.1).symm⟩))
  obtain ⟨s, y, rfl, a1, a2, a3⟩ := (hKSpec X).1 (a₂.mem_lie_domain_iff_admissible.1 hX)
  obtain ⟨rfl, -, -, e⟩ := fromBlocks_inj.1 ((reindex _ _).injective (e.trans (w s a1.1 y a2.1)))
  exact ⟨γ, v, y, a3, e⟩

include G l k b1 b a
theorem gen (K : Subfield ℂ) [Countable K] :
    ∃ x ∈ lieLocus 𝔥 T, hFinMod 𝔥 T ≤ growthRate K (co M x) ∧ lieLocus 𝔥 T ⊆ F.pointClosureOver (siegelBlockMatrices g r) (co M) K x := by
  obtain ⟨D, Φ, Ξ, h⟩ := l.dataExists g r 𝔥 T a
  obtain ⟨op, hOpen17, z, -, im⟩ := h.op
  have hAnalytic2 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    analytic_at_mv_polynomial_eval2 (analytic_at_co_comp b1 (fun i j => h.hAnalytic2 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  have : Countable (MvPolynomial (PreservesUpper g r M) K) := Cardinal.mk_le_aleph0_iff.1
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨w₀, hw₀, gen⟩ := k.genericPoint3 _ D (Set.range fun Q w => eval (co M (Φ w)) (map K.subtype Q)) op
    (hOpen17.isConnected ⟨0, z⟩) (Set.countable_range _) (by rintro _ ⟨Q, rfl⟩; exact hAnalytic2 _)
  have m₀ : Φ w₀ ∈ lieLocus 𝔥 T := im.le ⟨_, hw₀, rfl⟩
  have sub : lieLocus 𝔥 T ⊆ F.pointClosureOver (siegelBlockMatrices g r) (co M) K (Φ w₀) := fun x hx => ⟨hx.1, by
    rintro _ ⟨n, P, -, o, rfl⟩ e
    obtain ⟨Q, rfl⟩ := over_iff_exists_map.1 o
    obtain ⟨w, hw, rfl⟩ := im.ge hx
    exact gen _ ⟨Q, rfl⟩ e w hw⟩
  have x0 := co_ne_zero b m₀.1
  refine ⟨_, m₀, ?_, sub⟩
  · obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (co_ne_zero b a.1)
    obtain ⟨Ψ, ρ, hPsiSpec, -, d, inj, mem⟩ := hSegment l b1 b a hc rfl
    obtain ⟨j, hj⟩ := G.f.hDominatesAck _ _ Ψ ρ hPsiSpec d inj
    refine ((k.hRK _ _ K _ _ x0 x0).1 c₀ (compare_vanishing_transfer (sub (mem_own_lie_domain _ a.1)) hc).1 _).2
      ⟨j, algebraic_independent_iff_eval_eq_zero.2 fun P o e => hj P fun w hw => ?_⟩
    obtain ⟨y, hy, e'⟩ := mem w hw
    rw [← e']
    exact eval_ratio_vanish_transfer (sub hy.1) hy.2 j o e

theorem exists_proportional_of_vanishing (K : Subfield ℂ) [Countable K] (r1 : ∀ x ∈ lieLocus 𝔥 T, growthRate K (co M x) ≤ hFinMod 𝔥 T) (x : PreservesUpper g r M → ℂ) (o : IsAdapted 𝒯 x)
    (hx : ∀ n (P : MvPolynomial (PreservesUpper g r M) ℂ), P.IsHomogeneous n → (∀ y ∈ lieLocus 𝔥 T, eval (co M y) P = 0) → eval x P = 0) :
    ∃ y ∈ lieLocus 𝔥 T, NonzeroScalarProportional (co M y) x := by
  classical
  obtain ⟨⟨U, hU, xU⟩, hO⟩ := o
  obtain ⟨x₀, m₀, -, sub⟩ := gen G l k b1 b a K
  have x0 := co_ne_zero b m₀.1
  obtain ⟨D, Φ, Ξ, h⟩ := l.dataExists g r 𝔥 T a
  obtain ⟨op, hOpen17, z, -, im⟩ := h.op
  have hAnalytic2 : ∀ P, AnalyticOnNhd ℂ (fun w => eval (co M (Φ w)) P) D := fun P w hw =>
    analytic_at_mv_polynomial_eval2 (analytic_at_co_comp b1 (fun i j => h.hAnalytic2 i j w hw) (im.le ⟨w, hw, rfl⟩).1 M) P
  choose cc hcc using hO
  obtain ⟨c₀, hc⟩ : ∃ c₀, x c₀ ≠ 0 := ⟨_, hcc none⟩
  let A := F.embed2 (co M) c₀ '' {y ∈ lieLocus 𝔥 T | co M y c₀ ≠ 0}
  have mv : ∀ P, P ∈ vanishingIdeal ℂ A ↔ ∀ y ∈ lieLocus 𝔥 T, co M y c₀ ≠ 0 → eval (F.embed2 (co M) c₀ y) P = 0 := fun P =>
    ⟨fun h y a b => h _ ⟨y, ⟨a, b⟩, rfl⟩, fun h _ ⟨y, a, e⟩ => e ▸ h y a.1 a.2⟩
  have hVanishEval : ∀ P ∈ vanishingIdeal ℂ A, eval (fun i => x i / x c₀) P = 0 := fun P h =>
    let ⟨n, Q, cartanForm_map_one, complement_mul_add⟩ := exists_homogenization13 P c₀
    (complement_mul_add x).1 (hx n Q cartanForm_map_one fun y a => (complement_mul_add _).2 ((mv P).1 h y a)) hc
  have pr : (vanishingIdeal ℂ A).IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using hVanishEval 1 h, fun {P P'} h => by
    obtain ⟨n, Q, -, q⟩ := exists_homogenization13 P c₀
    obtain ⟨n', Q', -, q'⟩ := exists_homogenization13 P' c₀
    refine ((G.f.hTranscDerivations _ D _ op hOpen17 (hAnalytic2 Q).differentiableOn).2 _ (hAnalytic2 Q').differentiableOn fun w hw => ?_).imp
      (fun e => (mv _).2 fun y a => ?_) fun e => (mv _).2 fun y a => ?_
    · rw [mul_eq_zero, q, q', ← imp_or]
      exact fun n => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((mv _).1 h _ (im.le ⟨w, hw, rfl⟩) n))
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q _).1 (e w hw)
    · obtain ⟨w, hw, rfl⟩ := im.ge a; exact (q' _).1 (e w hw)⟩
  have hh : ∀ y : PreservesUpper g r M → ℂ, eval y ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) ≠ 0 ↔
      (∀ i ∈ U, y (none, i) ≠ 0) ∧ ∀ o, y (o, cc o) ≠ 0 := fun y => by
    simp only [map_mul, map_prod, eval_X, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]
  obtain ⟨y, hy, e⟩ := G.f.hMonomialLift _ _ ((∏ i ∈ U, X (none, i)) * ∏ o, X (o, cc o)) (hFinMod 𝔥 T) A pr rfl
    (exists_nonzero_aeval_mem_prime pr fun j => by
      by_contra! n
      have c0 : co M x₀ c₀ ≠ 0 := fun e => pr.1 ((Ideal.eq_top_iff_one _).2 ((mv 1).2 fun y a b =>
        ((compare_vanishing_transfer (sub a) b).1 e).elim))
      have := ((k.hRK _ _ K _ _ x0 x0).1 c₀ c0 _).2 ⟨j, algebraic_independent_iff_eval_eq_zero.2 fun P o e => by_contra fun p => n P p
        ((mv _).2 fun y a b => (eval_rename j (F.embed2 (co M) c₀ y) P).trans (eval_ratio_vanish_transfer (sub a) b j o e))⟩
      have := r1 _ m₀
      omega)
    (fun y hy h0 => by
      obtain ⟨K, K1, K2, hKSub⟩ := local_compact_nhds ((MvPolynomial.continuous_eval _).continuousAt.eventually_ne h0)
      obtain ⟨K', s1, s2, hProper⟩ := b.proper K hKSub fun y h =>
        ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 ((hh y).1 (K2 h)).1⟩, fun o => ⟨_, ((hh y).1 (K2 h)).2 o⟩⟩
      have : ∀ y, ∃ p, y ∈ K ∩ A → p ∈ K' ∧ p ∈ orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T) ∧ ∀ i, co M p i = y i * co M p c₀ := fun y => by
        by_cases h : y ∈ K ∩ A
        swap
        · exact ⟨T, fun a => (h a).elim⟩
        obtain ⟨h, p, hp, rfl⟩ := h
        obtain ⟨γ, hγ, p', hp', rfl⟩ := hProper p hp.1.1 (co M p c₀)⁻¹ (by
          convert h using 1; funext i; exact (div_eq_inv_mul _ _).symm)
        obtain ⟨s, s0, hScalar4⟩ := ((b.mem γ).1 hγ).2 p' (s1 hp')
        refine ⟨p', fun _ => ⟨hp', ⟨γ⁻¹, inv_mem hγ, _, hp.1, (arithmetic_action_inv_apply2 G l (fixes_low_of_mem_level_group l hγ) (s1 hp')).symm⟩, fun i => ?_⟩⟩
        rw [F.embed2, ratio_eq_of_proportional ⟨s, s0, hScalar4⟩, div_mul_cancel₀ _ (right_ne_zero_of_mul (congrFun hScalar4 c₀ ▸ hp.2))]
      choose p hp using this
      have := mem_closure_iff_nhdsWithin_neBot.1 hy
      have u := Ultrafilter.of_le (𝓝[A] y)
      have ev := Eventually.mono (f := Ultrafilter.of (𝓝[A] y)) (p := (· ∈ K ∩ A))
        (u (inter_mem (nhdsWithin_le_nhds K1) self_mem_nhdsWithin)) hp
      obtain ⟨q, hq, t⟩ := s2.ultrafilter_le_nhds ((Ultrafilter.of (𝓝[A] y)).map p)
        (le_principal_iff.2 (ev.mono fun _ h => h.1))
      have hTendsto := fun i => (continuousOn_coordinate b1 M i q (s1 hq)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨t, ev.mono fun _ h => s1 h.1⟩)
      have e : ∀ i, co M q i = y i * co M q c₀ := fun i => tendsto_nhds_unique (hTendsto i)
        (((((continuous_apply i).tendsto y).mono_left (u.trans nhdsWithin_le_nhds)).mul (hTendsto c₀)).congr'
          (ev.mono fun _ h => (h.2.2 i).symm))
      have q0 : co M q c₀ ≠ 0 := fun n => co_ne_zero b (s1 hq) (funext fun i => by rw [e, n, mul_zero]; rfl)
      obtain ⟨γ, hγ, q', hq', rfl⟩ := mem_of_mem_closure2 G l a q (s1 hq)
        (mem_closure_of_tendsto t (ev.mono fun _ h => h.2.1))
      obtain ⟨s, s0, hScalar4⟩ := ((b.mem γ).1 hγ).2 q' hq'.1
      exact ⟨q', ⟨hq', right_ne_zero_of_mul (congrFun hScalar4 c₀ ▸ q0)⟩, funext fun i => by
        rw [F.embed2, ← ratio_eq_of_proportional ⟨s, s0, hScalar4⟩, e i, mul_div_cancel_right₀ _ q0]⟩)
    (by
      rintro _ ⟨y, hy, rfl⟩ -
      obtain ⟨n1, hN1Mem, hN1Spec⟩ := (l.hPartitionInput g r 𝔥 T a).2.1 y hy.1
      have := hSegment l b1 b n1 hy.2 hN1Spec
      rwa [hN1Mem] at this)
    _ hVanishEval ((hh _).2 ⟨fun i h => div_ne_zero (Finset.prod_ne_zero_iff.1 xU i h) hc, fun o => div_ne_zero (hcc o) hc⟩)
  refine ⟨y, hy.1, x c₀ / co M y c₀, div_ne_zero hc hy.2, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show co M y i / co M y c₀ = _ from congrFun e i, div_mul_cancel₀ _ hc]


theorem transcendence_degree_le_orbit_dim (gc : GaloisTransportExists) (hg : Good g M c 𝒯) {𝔮 ambientLie : Lie (g + r)} {𝔲 uPrime2 : Sub r} {a' : CoordinateFamily (g + r)} (sl : AdmissibleLieDecomposition 𝔮 𝔥 ambientLie uPrime2)
    (u : modular_uniform_below_budget g 𝔲 ≤ 𝔥) (q : IsAdmissibleExtension 𝔮 T) (w : a' ∈ lieLocus 𝔥 T) (q' : IsAdmissibleExtension ambientLie a') {𝒬 : Finset (MvPolynomial (PreservesUpper g r M × PreservesUpper g r M) ℂ)}
    (h1 : ∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.AlgNumbers) ∧ ∃ n, P.IsHomogeneous n)
    (h2 : ∀ p ∈ siegelBlockMatrices g r, ∀ p' ∈ siegelBlockMatrices g r, (∀ P ∈ 𝒬, eval (fun i => co M p i.1 * co M p' i.2) P = 0) ↔
      ∃ γ ∈ degree_closure_realization g r M, ∃ γ' ∈ degree_closure_realization g r M, IsAdmissibleExtension 𝔮 (act2 γ.1 p) ∧ IsAdmissibleExtension ambientLie (act2 γ'.1 p') ∧ act2 γ'.1 p' ∈ lieLocus 𝔥 (act2 γ.1 p)) :
    ∀ x ∈ lieLocus 𝔥 T, growthRate (kerFixedField F.AlgNumbers (co M a')) (co M x) ≤ hFinMod 𝔥 T := by
  intro x hx
  have x0 := co_ne_zero b hx.1
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have hRank := countable_ratioField F.AlgNumbers (co M a')
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (kerFixedField F.AlgNumbers (co M a')) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  refine k.chartLift _ _ _ ((fun δ : SubFamily (g + r) => (fun y i => co M y (j i) / co M y c₀) ''
    {y ∈ lieLocus 𝔥 (act2 δ.1 a') | co M y c₀ ≠ 0}) '' {δ | IsAdmissibleExtension ambientLie (act2 δ.1 a')}) hRank ((Set.to_countable _).image _) ?_ fun t ht => ?_
  · rintro _ ⟨δ, (z : IsAdmissibleExtension ambientLie (act2 δ.1 a')), rfl⟩
    have hUp := z.up sl.le.2.2.1 q.2.1
    obtain ⟨D, Φ, Ξ, h⟩ := l.dataExists g r 𝔥 _ ((((l.hMatrixInput g r).2.2 _ z.1).2.2.2.1 𝔥 a.2.1).2 ((hUp.partner_le l).trans sl.le.2.1))
    have im := h.op.2.2.2.2
    have e1 := (l.indepBound g r 𝔮 𝔥 ambientLie 𝔲 uPrime2 _ _ sl u hUp (mem_own_lie_domain _ z.1) z).2.1
    have e2 := (l.indepBound g r 𝔮 𝔥 ambientLie 𝔲 uPrime2 _ _ sl u q w q').2.1
    have hMixedDim := q.mixed_dim_eq_kernel_add_projected l hUp
    have hMixedDimQ := q'.mixed_dim_eq_kernel_add_projected l z
    refine ⟨hFinMod 𝔥 (act2 δ.1 a'), by omega, {w ∈ D | co M (Φ w) c₀ ≠ 0}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (analytic_at_co_comp b1 (fun a b => h.hAnalytic2 a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _).div
        (analytic_at_co_comp b1 (fun a b => h.hAnalytic2 a b w hw.1) (im.le ⟨w, hw.1, rfl⟩).1 M _) hw.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := im.ge hy.1
      exact ⟨w, ⟨hw, hy.2⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, ⟨im.le ⟨w, hw.1, rfl⟩, hw.2⟩, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.hFieldTower _ hRank).1 _ _ t hj ht
    have hFixAlg : ∀ t ∈ F.AlgNumbers, σ t = t := fun t h => fx t ((le_sup_left : F.AlgNumbers ≤ _) h)
    obtain ⟨p, -, -, -, hp, par⟩ := gc g r M hg.grading_rep.1 hg.is_galois_of_algebraic_alg_closed σ (hFixAlg _ (exp_inv_two_sq_mem_algebraic_numbers hg.grading_rep.1)) x hx.1
    obtain ⟨γ, hγ, δ, -, a1, a2, a3⟩ := (h2 p hp a' w.1).1 fun P m => by
      have := congrArg σ ((h2 x hx.1 a' w.1).2 ⟨1, one_mem _, 1, one_mem _, by
        simp only [arithmeticAction_one_apply]
        exact ⟨q.mem_lie_domain_iff_admissible.1 (locus_mono sl.le.1 T hx), q', ((l.hPartitionInput g r 𝔥 T a).2.1 x hx).2.1.ge w⟩⟩ P m)
      obtain ⟨n, hP⟩ := (h1 P m).2
      obtain ⟨s, -, e⟩ := par
      obtain ⟨s', -, e'⟩ := projectively_equivalent_symm (proportional_of_fixing_ratio_field (co_ne_zero b w.1) fx)
      have z : eval (fun i : PreservesUpper g r M × PreservesUpper g r M => σ (co M x i.1) * σ (co M a' i.2)) P = 0 := by
        simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, hFixAlg _ ((h1 P m).1 _)] at this ⊢
        exact this
      rw [← mul_eq_zero_of_right ((s * s') ^ n) z, ← toFiltration_smul2 hP]
      exact congrArg (eval · P) (funext fun i => (congrArg₂ (· * ·) (congrFun e i.1) (congrFun e' i.2)).trans
        (mul_mul_mul_comm _ _ _ _))
    have pr := projectively_equivalent_trans par (((b.mem γ).1 hγ).2 p hp)
    refine ⟨_, ⟨δ, a2, rfl⟩, act2 γ.1 p, ⟨⟨a1.1, by simpa using neg_mem a3.2⟩, ?_⟩, funext fun i => by
      rw [← hσ, map_div₀]; exact ratio_eq_of_proportional pr _ _⟩
    obtain ⟨s, s0, e⟩ := pr
    rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)

end MixedShimura2.periodMatrix3.WeakSpecialGeneric
