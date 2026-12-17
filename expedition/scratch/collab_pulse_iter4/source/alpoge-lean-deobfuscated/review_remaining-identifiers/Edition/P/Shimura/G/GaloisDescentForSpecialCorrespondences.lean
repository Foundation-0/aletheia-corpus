/- Reading edition
Collects Galois-theoretic facts for mixed Shimura settings, including a single algebraic
number whose stabilizer fixes a finite algebraic set, finite coset representatives, tensor
proportionality splitting, and transport of tagged slice data under the modular action.
-/

import P.Shimura.C.CompatibleLociAndBoundedEnlargement

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open PureShimura2 PureShimura2.L MixedDatum Siegel2.F SpecialPointSystem MvPolynomial Module
open Siegel2 (NonzeroScalarProportional)
open MixedShimura2 (EventuallyOnPositiveMultiples.mono EventuallyOnPositiveMultiples.conj2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exists_algebraic_fixing {t : Set ℂ} (ht : t.Finite) (h : t ⊆ AlgNumbers) : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ t, σ a = a := by
  obtain ⟨E, e1, e2, e3⟩ := MixedShimura2.exists_number_field_of_finite_subset ht h
  obtain ⟨ζ, z⟩ := Field.exists_primitive_element ℚ E
  refine ⟨ζ, MixedShimura2.mem_algebraic_numbers_iff.1 (e3 ζ.2), fun σ s a u => ?_⟩
  have : ∀ b ∈ IntermediateField.adjoin ℚ {ζ}, σ (b : E) = b := fun b hb => by
    induction hb using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx]; exact s
    | algebraMap q => simp
    | add _ _ _ _ a b => simp [a, b]
    | inv _ _ a => simp [a]
    | mul _ _ _ _ a b => simp [a, b]
  exact this ⟨a, e2 u⟩ (z.ge trivial)
theorem exists_finite_galois_invariance {S S' : SpecialPointSystem} {R : S.A → S'.A → Prop} (cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, MixedShimura2.Over AlgNumbers f) ∧
    ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')) :
    ∃ t : Set ℂ, t.Finite ∧ t ⊆ AlgNumbers ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ t, σ a = a) →
    ∀ p p' p₁ p₁', R p p' → GaloisRelated S.X S.θ σ p p₁ → GaloisRelated S'.X S'.θ σ p' p₁' → R p₁ p₁' := by
  obtain ⟨𝓡, r1, r2⟩ := cl
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝓡).1 (IsNoetherian.noetherian (Ideal.span 𝓡))
  refine ⟨⋃ f ∈ s, (fun m => f.coeff m) '' f.support, s.finite_toSet.biUnion fun f _ => f.support.finite_toSet.image _, ?_, ?_⟩
  · exact Set.iUnion₂_subset fun f u => Set.image_subset_iff.2 fun m _ => r1 f (s1 u) m
  rintro σ hσ p p' p₁ p₁' h ⟨a1, a2, c, c0, e⟩ ⟨b1, b2, c', hCAuxZeroCond, e'⟩
  refine (r2 p₁ a2 p₁' b2 _ _ (inv_ne_zero c0) (inv_ne_zero hCAuxZeroCond)).1 fun f hf => ?_
  rw [e, e', inv_smul_smul₀ c0, inv_smul_smul₀ hCAuxZeroCond]
  refine (show Submodule.span _ (s : Set _) ≤ RingHom.ker (eval _) from Submodule.span_le.2 fun f u => ?_) (s2.le (Submodule.subset_span hf))
  have := congrArg σ ((r2 p a1 p' b1 1 1 one_ne_zero one_ne_zero).2 h f (s1 u))
  rw [eval_eq, map_sum, map_zero] at this
  refine (eval_eq _ _).trans (Eq.trans (Finset.sum_congr rfl fun m v => ?_) this)
  rw [map_mul, hσ _ (Set.mem_biUnion u ⟨m, v, rfl⟩), map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rcases i with i | i <;> simp
theorem exists_finite_coset_reps {G : Type} [Group G] {H K G₁ : Subgroup G} (h : K ≤ G₁) (f : (H.subgroupOf G₁).FiniteIndex) :
    ∃ T : Set G, T.Finite ∧ ∀ δ ∈ K, ∃ δ' ∈ T, δ' ∈ K ∧ δ'⁻¹ * δ ∈ H := by
  let φ : K → G₁ ⧸ H.subgroupOf G₁ := fun δ => (⟨δ.1, h δ.2⟩ : G₁)
  refine ⟨_, Set.finite_range fun q => (Function.invFun φ q).1, fun δ u => ⟨_, ⟨φ ⟨δ, u⟩, rfl⟩, Subtype.prop _, ?_⟩⟩
  exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (Function.invFun_eq (f := φ) ⟨⟨δ, u⟩, rfl⟩))
theorem orthogonal_of_tensor {κ κ' : Type} {u u' : κ → ℂ} {v v' : κ' → ℂ} (h : NonzeroScalarProportional (fun i : κ × κ' => u i.1 * v i.2) fun i => u' i.1 * v' i.2)
    (a : u' ≠ 0) (b : v' ≠ 0) : NonzeroScalarProportional u u' ∧ NonzeroScalarProportional v v' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 a
  obtain ⟨j, hj⟩ := Function.ne_iff.1 b
  have e : ∀ i j, u' i * v' j = s * (u i * v j) := fun i j => congrFun e (i, j)
  have z := mul_ne_zero_iff.1 (right_ne_zero_of_mul ((e i j).symm.trans_ne (mul_ne_zero hi hj)))
  exact ⟨⟨s * v j / v' j, div_ne_zero (mul_ne_zero s0 z.2) hj, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, e]; ring⟩,
    ⟨s * u i / u' i, div_ne_zero (mul_ne_zero s0 z.1) hi, funext fun k => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm, e]; ring⟩⟩

variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}
def TaggedIndex (𝔲 : MixedShimura2.Sub r) (n : ℕ) (l : B.L r) (x : B.P r) : Prop := TorsionMatrixCompatibility l x ∧ MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 ∧ MixedShimura2.lieLocus l.1 x.1 ⊆ MixedShimura2.lieLocus (MixedShimura2.specialHull 𝔲 x.1) x.1 ∧
  B.E.subspaceSlice l.2 (B.flipFirstBlock x) ⊆ B.E.subspaceSlice (B.E.partner (B.flipFirstBlock x)) (B.flipFirstBlock x) ∧ MixedShimura2.hFinMod l.1 x.1 + B.E.hFinMod l.2 (B.flipFirstBlock x) = n
variable (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (trace_mul_neg : frameTransportUnderBasisChange)
include a x₀ trace_mul_neg
theorem action_preserves {γ : Siegel2.SubFamily (g + r)} (i : MixedShimura2.FixesLowVectors γ) {δ : IntGL B.D.n} (d : δ ∈ B.D.level2 3) :
    (∀ x ∈ B.X r, modularAction γ δ x ∈ B.X r ∧ B.E.sd (B.flipFirstBlock (modularAction γ δ x)) = B.E.sd (B.flipFirstBlock x)) ∧
    ∀ l : B.L r, ∃ l' : B.L r, (∀ N, SizeAtMost2 l N → SizeAtMost2 l' N) ∧ ∀ n, ∀ x ∈ B.X r, TaggedIndex 𝔲 n l x → TaggedIndex 𝔲 n l' (modularAction γ δ x) := by
  obtain ⟨η, e, -, t1, t2⟩ := (trace_mul_neg g r B).1 γ i δ d
  refine ⟨fun x h => ⟨(t1 x h).1, by rw [(t1 x h).2]; exact sd_arithmetic_action x₀ e ((B.levelPowerOperator_prod.2.1 _ _).2 ⟨B.sum_single_mul_eq.2.2.2.2.1.1 h.1.2, h.2⟩)⟩, fun l => ?_⟩
  obtain ⟨l', c1, c2, hLAuxCondition, hLAuxSpec⟩ := t2 l
  refine ⟨l', hLAuxCondition, fun n x h ⟨g1, g2, hComp10, hComp11, hDecomp25⟩ => ?_⟩
  obtain ⟨-, u1, hLeMul3⟩ := MixedShimura2.eq_zero_of_posDef_adjoint_trace a.G a.l i c1
  obtain ⟨-, -, hUCondition, u4⟩ := hLeMul3 _ h.1
  have hOptimalCondition := ((MixedShimura2.eq_zero_of_posDef_adjoint_trace a.G a.l i (MixedShimura2.conj_transport_special_hull a.G a.l i 𝔲 h.1)).2.2 _ h.1).2.2.1
  obtain ⟨-, v1, v2, v3, -⟩ := arithmetic_action_preserves_geometry x₀ e g1.2
  have hBasePointCondition := (arithmetic_action_preserves_geometry x₀ e (compatible_of_admissible (admissible_minimal_subspace g1.2.1))).2.1
  refine ⟨(hLAuxSpec x g1).1, u1 _ g2, hUCondition.ge.trans ((Set.image_mono hComp10).trans hOptimalCondition.le), ?_, ?_⟩
  · rw [(t1 x h).2, c2, v3, ← v1, ← hBasePointCondition]; exact Set.image_mono hComp11
  · rw [(t1 x h).2, c2, v2, ← hDecomp25]; exact congrArg (· + _) u4
theorem lift_condition_of_analytic_inputs (gatherAt : FundamentalSetCover) (hFinite39 : BoundedComplexityFiniteness) {𝒯} (blockSumEmbedding : MixedShimura2.ThetaFamilyStructure g r M 𝒯) (M0 : 0 < M) (N : ℕ) : ∃ 𝒩 : Set (B.L r), 𝒩.Finite ∧
    ∀ n l, ∀ x ∈ B.X r, TaggedIndex 𝔲 n l x → SizeAtMost2 l N → ∃ l' ∈ 𝒩, ∃ z ∈ levelOrbit M {x}, TaggedIndex 𝔲 n l' z := by
  obtain ⟨c, F, c0, f, hr⟩ := gatherAt g r B
  choose 𝒩 n1 neg_one_zpow_mul_self3 using fun p : IntGL B.E.n × B.D.NilpotentConeData => (hFinite39 g r B).2 p.1 p.2 c N c0
  obtain ⟨G, hG⟩ := blockSumEmbedding.fin
  obtain ⟨T, t1, t2⟩ := exists_finite_coset_reps (roundedWeight_le_scaled x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  choose! τ _ hτ using fun (γ : Siegel2.SubFamily (g + r)) (i : MixedShimura2.FixesLowVectors γ) δ d => (action_preserves (𝔲 := 𝔲) (B := B) (δ := δ) a x₀ trace_mul_neg i d).2
  refine ⟨_, ((G.finite_toSet.prod t1).prod (f.biUnion fun p _ => n1 p)).image fun q => τ q.1.1⁻¹ q.1.2⁻¹ q.2, fun n l x h hPointCondition sz => ?_⟩
  obtain ⟨γ, i, δ, d, p, m, re⟩ := hr x h
  obtain ⟨u1, hLeMul3⟩ := action_preserves (𝔲 := 𝔲) a x₀ trace_mul_neg i d
  obtain ⟨l₁, s1, s2⟩ := hLeMul3 l
  obtain ⟨g1, g2, hComp10, hComp11, hDecomp25⟩ := s2 n x h hPointCondition
  obtain ⟨l₂, rho_inv_mul_rho, b1, b2, first_index_card_le_two_pow_T, hNormPowBound2, hLConclusion⟩ := (neg_one_zpow_mul_self3 p _ _ re (s1 N sz)).2 g1
  obtain ⟨γ', hGammaAuxCondition, hGammaAuxRelation, hGammaAuxSpec⟩ := (hG γ i).2
  obtain ⟨δ', hDeltaAuxCondition, hDeltaAuxRelation, hDeltaAuxSpec⟩ := t2 δ d
  have i' := MixedShimura2.fixes_low_inv a.l hGammaAuxRelation
  refine ⟨_, ⟨((γ', δ'), l₂), ⟨⟨hGammaAuxCondition, hDeltaAuxCondition⟩, Set.mem_biUnion m rho_inv_mul_rho⟩, rfl⟩, _, ⟨_, hGammaAuxSpec, _, hDeltaAuxSpec, x, rfl, (actOn_mul a i i' _ _ h).symm⟩,
    hτ _ i' _ (inv_mem hDeltaAuxRelation) l₂ n _ (u1 x h).1 ⟨first_index_card_le_two_pow_T, hLConclusion _ g2, hNormPowBound2.le.trans hComp10, by rw [b2]; exact hComp11, ?_⟩⟩
  rw [b2, ← hDecomp25, le_antisymm (MixedShimura2.locus_dim_mono b1 _) ((MixedShimura2.dim_le_inf_of_subset a.l g1.1 first_index_card_le_two_pow_T.1 hNormPowBound2.ge).trans (MixedShimura2.locus_dim_mono inf_le_right _))]

omit trace_mul_neg in
set_option maxHeartbeats 800000 in
theorem input_of_height_bound (exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization) (consequence_of_common_and_shared : FinitenessEstimates.BoundedInvariantProjector) : SpecialLiftAssembly := by
  classical
  intro hSigmaCondition trace_mul_neg gatherAt l1 hFinite39 hPointComparison al mk sl S g
  refine EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (al g) (mk S g)) (EventuallyOnPositiveMultiples.conj2 (sl S g) (EventuallyOnPositiveMultiples.conj2 (a.b.frobBase g) (a.b.frobStep g)))) ?_
  rintro M M0 ⟨⟨al, mk⟩, sl, ⟨c₀, 𝒯, hg⟩, am⟩ h3 f b
  have bs := fun D => (S.C D).base M M0 h3
  have L := (l1 g b.r b.B).2
  have ad := fun (b : LayeredIndex g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have hSdAddFinrank : ∀ (b : LayeredIndex g M), ∀ x ∈ b.B.X b.r, (f b).toFamily2.sd x + finrank ℚ b.𝔲 = hFinMod (specialHull b.𝔲 x) x := fun b x hx =>
    (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _).1 _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  have inv : ∀ (b : LayeredIndex g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ levelOrbit M {p}, x ∈ b.B.X b.r ∧ hFinMod (specialHull b.𝔲 x) x = hFinMod (specialHull b.𝔲 p) p ∧
      MixedShimura2.hFinMod (MixedShimura2.specialHull b.𝔲 x.1) x.1 = MixedShimura2.hFinMod (MixedShimura2.specialHull b.𝔲 p.1) p.1 ∧ b.B.E.sd (b.B.flipFirstBlock x) = b.B.E.sd (b.B.flipFirstBlock p) ∧
      b.B.D.sd x.2 = b.B.D.sd p.2 ∧ ∀ c, b.IsSpecial c p → b.IsSpecial c x := by
    rintro b p hp _ ⟨γ, u, δ, v, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    have i := MixedShimura2.fixes_low_of_mem_level_group a.l u
    have d := roundedWeight_le_scaled x₀.lv _ h3 v
    have t := (action_preserves (𝔲 := b.𝔲) a x₀ trace_mul_neg i d).1 p hp
    exact ⟨t.1, (modular_action_preserves_canonical trace_mul_neg l1 b.𝒟.symm i d hp).2.2, ((MixedShimura2.eq_zero_of_posDef_adjoint_trace a.G a.l i (MixedShimura2.conj_transport_special_hull a.G a.l i _ hp.1)).2.2 _ hp.1).2.2.2, t.2,
      sd_arithmetic_action x₀ (((x₀.lv _ 3).1 δ).1 d).1 hp.2, fun c => Or.imp (bounded_witness_arithmetic_action a b.𝒟.symm i) (small_preserved_level_three x₀ consequence_of_common_and_shared d)⟩
  have hSigmaTransport : ∀ (b : LayeredIndex g M) (σ : ℂ ≃+* ℂ) p p₁, σ (Siegel2.ex (1 / (2 * M ^ 2))) = Siegel2.ex (1 / (2 * M ^ 2)) → σ ((S.C b.B.D).ζ M) = (S.C b.B.D).ζ M →
      GaloisRelated (b.B.X b.r) (b.θ S) σ p p₁ → MixedShimura2.hFinMod (MixedShimura2.specialHull b.𝔲 p₁.1) p₁.1 = MixedShimura2.hFinMod (MixedShimura2.specialHull b.𝔲 p.1) p.1 ∧ b.B.D.sd p₁.2 = b.B.D.sd p.2 := by
    rintro b σ p p₁ hOneLeZ2 dvd_of_hat_eq_zero ⟨h1, h2, h⟩
    obtain ⟨u, v⟩ := orthogonal_of_tensor (u := fun i => σ (b.𝒟.θ p.1 i)) (v := fun i => σ ((S.C b.B.D).θ M p.2 i))
      (by simp only [stateAt, map_mul] at h; exact h) (b.𝒟.discriminant_ne_zero_of_adjoint h2.1) ((bs _).1.model.ne _ h2.2)
    have e1 := (((a.G.f.hDyadicTheta _ _ _ _ _ _ _ _ _ b.𝒟.model (am _ _ b.𝒟).1).2.2 σ hOneLeZ2).2 _ _ ⟨h1.1, h2.1, u⟩).1
    have e2 := MixedShimura2.AsympMonotone.fiber_dim_add_finrank_eq a.l (D := b.𝒟) (am _ _ _) h1.1
    have e3 := MixedShimura2.AsympMonotone.fiber_dim_add_finrank_eq a.l (D := b.𝒟) (am _ _ _) h2.1
    obtain ⟨x1, hZetaAux⟩ := (S.C b.B.D).ex M σ M0 h3 dvd_of_hat_eq_zero
    obtain ⟨y, w, m1, rho_inv_mul_rho⟩ := x1 _ h1.2
    obtain ⟨-, theta_mem_projective_cone, s, s0, y2⟩ := hZetaAux _ _ _ m1 rho_inv_mul_rho
    obtain ⟨s', hSAuxNeZero, hDimSplit⟩ := v
    obtain ⟨δ, d, e⟩ := ((bs _).1.sep y theta_mem_projective_cone _ h2.2).1 ⟨s' * s⁻¹, mul_ne_zero hSAuxNeZero (inv_ne_zero s0), by
      rw [y2, hDimSplit, mul_smul, inv_smul_smul₀ s0]⟩
    exact ⟨e3.symm.trans ((congrArg (· + _) e1).trans e2), by rw [e, sd_arithmetic_action x₀ (((x₀.lv _ M).1 δ).1 d).1 theta_mem_projective_cone, (hSigmaCondition S _ σ _ _ _ m1).1]⟩
  let J := {l : b.B.L b.r × ℕ // ∃ x, TaggedIndex b.𝔲 l.2 l.1 x}
  choose x₁ hx₁ using fun j : J => j.2
  choose 𝔮 ambientLie uPrime2 hAsymp t E' e' h s1 s2 R mulVec_eq_zero_of_det_ne_zero hIterAux5 using fun j : J => sl h3 f b _ _ (hx₁ j).1 (hx₁ j).2.1
  let G := fun (j : J) (p : b.B.P b.r) (p' : (b.B.up (h j)).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up (h j)).X b.r ∧
    ∃ x ∈ levelOrbit M {p}, ∃ x' ∈ levelOrbit (B := b.B.up (h j)) M {p'}, BoxRow j.1.1 (ambientLie j) (t j) x x' ∧ TaggedIndex b.𝔲 j.1.2 j.1.1 x
  have exists_simple_killing_factor : ∀ (j : J), ∀ p ∈ b.B.X b.r, ∀ x ∈ levelOrbit M {p}, TaggedIndex b.𝔲 j.1.2 j.1.1 x → ∃ p', G j p p' := fun j p hp x u v =>
    let ⟨x', w⟩ := (s2 j x v.1).2.2
    ⟨x', hp, ⟨w.2.1.1, w.2.2.2.1.1⟩, x, u, x', mem_orbit_hull rfl, w, v⟩
  have hTaggedIndex : ∀ p ∈ b.B.X b.r, TaggedIndex b.𝔲 (finrank ℚ b.𝔲) (MixedShimura2.modular_uniform_below_budget g b.𝔲, ⊥) p := fun p hp => by
    have n := ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm p hp).2.1
    have e := finrank_inf_pp_eq_two_mul n.2
    have z : finrank ℝ ↥(project2 (⊥ : RationalSubspace b.B.E.n) ⊓ b.B.E.pp (b.B.flipFirstBlock p)) ≤ 0 :=
      (Submodule.finrank_mono inf_le_left).trans (finrank_realSpan.trans (finrank_bot _ _)).le
    have m := (((a.l.hMatrixInput g b.r).2.2 _ hp.1).2.2.2.2.2 _ b.𝒟.symm).2.2.1
    exact ⟨n, le_rfl, MixedShimura2.locus_mono le_sup_right _, locus_mono2 bot_le, by dsimp only at e ⊢; omega⟩
  obtain ⟨p₀, hp₀⟩ := ((f b).spec.sub _ (f b).spec.top).1.2.1
  refine ⟨J, _, R, G, fun j => j.1.2, finrank ℂ (Siegel2.CoordinateFamily (g + b.r)) + finrank ℝ (Vec2 b.B.E.n ℝ),
    ⟨⟨(_, _), p₀, hTaggedIndex p₀ hp₀⟩, fun p hp => exists_simple_killing_factor _ p hp p (mem_orbit_hull rfl) (hTaggedIndex p hp)⟩, fun j => ⟨?_, ?_, ?_, fun c => ?_⟩⟩
  · exact (hx₁ j).2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _) ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))
  · rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, hComp10, hComp11, -⟩
    refine ⟨(hIterAux5 j p hp p' hp').2 ⟨x, u, x', v, w⟩, ?_⟩
    obtain ⟨hyPos, theta_mem_projective_cone, -⟩ := inv b p hp x u
    have y2 : hFinMod (specialHull (uPrime2 j) x') x' = hFinMod (specialHull (uPrime2 j) p') p' := (inv ⟨_, _, hAsymp j, b.B.up (h j)⟩ p' hp' x' v).2.1
    have hDimSplit : _ + finrank ℚ (uPrime2 j) = hFinMod (specialHull (uPrime2 j) p') p' := hSdAddFinrank ⟨_, _, hAsymp j, b.B.up (h j)⟩ p' hp'
    have hBasePointSpec := hSdAddFinrank b p hp
    have hPointRelation := (hPointComparison g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).1
    have hLocalConclusion := (((L _ x).2 g1).2.2.2 _ ((L _ x).1 (ad b x hyPos)).1).2.2.2.1 fun z q => ⟨hComp10 q.1, hComp11 q.2⟩
    have hXCondition := (s2 j x g1).2.1
    have hIndexSpec := mulVec_eq_zero_of_det_ne_zero j
    show (f ⟨_, _, hAsymp j, b.B.up (h j)⟩).toFamily2.sd p' + (R j).lam ≤ (f b).toFamily2.sd p
    omega
  · obtain ⟨t₁, t1, t2, hClosureSpec⟩ := exists_finite_galois_invariance (R j).cl
    obtain ⟨ζ, hOneLeZ2, dvd_of_hat_eq_zero⟩ := mk b.r b.𝔲 b.𝒟 h3 b.B
    obtain ⟨ξ, hXiCondition, hXiSpec⟩ := exists_algebraic_fixing ((((t1.insert ζ).insert (Siegel2.ex (1 / (2 * M ^ 2)))).insert ((S.C b.B.D).ζ M)).insert ((S.C b.B.E).ζ M))
      (Set.insert_subset (MixedShimura2.mem_algebraic_numbers_iff.2 (bs _).2) (Set.insert_subset (MixedShimura2.mem_algebraic_numbers_iff.2 (bs _).2)
        (Set.insert_subset (MixedShimura2.exp_inv_two_sq_mem_algebraic_numbers M0) (Set.insert_subset (MixedShimura2.mem_algebraic_numbers_iff.2 hOneLeZ2) t2))))
    refine ⟨ξ, hXiCondition, ?_⟩
    rintro σ hσ p p' p₁ p₁' ⟨hp, hp', x, u, x', v, w, g1, g2, hComp10, hComp11, hDecomp25⟩ c1 c2
    have hDerivVals := hXiSpec σ hσ
    simp only [Set.forall_mem_insert] at hDerivVals
    obtain ⟨auxWitness, hAuxCondition, hAuxRelation, hAuxSpec, hDerivVals⟩ := hDerivVals
    obtain ⟨y, u', y', v', w'⟩ := (hIterAux5 j _ c1.2.1 _ c2.2.1).1 (hClosureSpec σ hDerivVals _ _ _ _ ((hIterAux5 j p hp p' hp').2 ⟨x, u, x', v, w⟩) c1 c2)
    refine ⟨c1.2.1, c2.2.1, y, u', y', v', w', w'.1, g2, ?_⟩
    obtain ⟨a0, -, a1, a2, -⟩ := inv b p hp x u
    obtain ⟨hInvEq, -, b1, b2, -⟩ := inv b p₁ c1.2.1 y u'
    obtain ⟨-, -, a3 : MixedShimura2.hFinMod (MixedShimura2.specialHull (uPrime2 j) x'.1) x'.1 = MixedShimura2.hFinMod (MixedShimura2.specialHull (uPrime2 j) p'.1) p'.1, -, hMulLeftLe : b.B.E.sd x'.2 = b.B.E.sd p'.2, -⟩ :=
      inv ⟨_, _, hAsymp j, b.B.up (h j)⟩ p' hp' x' v
    obtain ⟨-, -, first_index_card_le_two_pow_T : MixedShimura2.hFinMod (MixedShimura2.specialHull (uPrime2 j) y'.1) y'.1 = MixedShimura2.hFinMod (MixedShimura2.specialHull (uPrime2 j) p₁'.1) p₁'.1, -, hNormPowBound2 : b.B.E.sd y'.2 = b.B.E.sd p₁'.2, -⟩ :=
      inv ⟨_, _, hAsymp j, b.B.up (h j)⟩ p₁' c2.2.1 y' v'
    have d1 := (hSigmaTransport b σ _ _ hAuxRelation hAuxCondition c1).1
    obtain ⟨d2 : MixedShimura2.hFinMod (MixedShimura2.specialHull (uPrime2 j) p₁'.1) p₁'.1 = MixedShimura2.hFinMod (MixedShimura2.specialHull (uPrime2 j) p'.1) p'.1, d3 : b.B.E.sd p₁'.2 = b.B.E.sd p'.2⟩ :=
      hSigmaTransport ⟨_, _, hAsymp j, b.B.up (h j)⟩ σ _ _ hAuxRelation auxWitness c2
    obtain ⟨m, hm⟩ := (dvd_of_hat_eq_zero σ hAuxSpec p hp).2 _ c1
    have hSigmaSpec := (hSigmaCondition S _ σ _ _ _ hm).1
    obtain ⟨e1, e2, -⟩ := a.l.indepBound g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j x g1).1 w.2.1 w.2.2.1
    obtain ⟨e3, hYRelation, -⟩ := a.l.indepBound g b.r _ _ _ b.𝔲 _ _ _ (s1 j) g2 (s2 j y w'.1).1 w'.2.1 w'.2.2.1
    have hXYCompat := (s2 j x g1).1.mixed_dim_eq_kernel_add_projected a.l (s2 j y w'.1).1
    have hMixedDimAux := w.2.2.1.mixed_dim_eq_kernel_add_projected a.l w'.2.2.1
    have hInterDimLower : _ ≤ MixedShimura2.hFinMod (_ ⊓ MixedShimura2.specialHull b.𝔲 x.1) x.1 := MixedShimura2.dim_le_inf_of_subset a.l g1.1 ((ad b x a0).1.left_combined_of_linear_input a.l) hComp10
    have f1 := (hPointComparison g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ x x' (s1 j) g2 (s2 j x g1).1 w).2.1
    have f2 := (hPointComparison g b.r b.B _ _ (h j) _ _ _ b.𝔲 _ _ y y' (s1 j) g2 (s2 j y w'.1).1 w').2.1
    have hBasePointAux := dim_le_inf_dim_of_locus_subset x₀ g1.2 (compatible_of_admissible (admissible_minimal_subspace g1.2.1)) hComp11
    have hForwardComparison := periodCoordinate_le_of_compatible g1.2 w'.1.2.1
    have hReverseComparison := periodCoordinate_le_of_compatible w'.1.2 g1.2.1
    exact ⟨((a.l.hPartitionInput g b.r _ _ w'.1.1).2.2.2.1 (MixedShimura2.specialHull b.𝔲 y.1) ((ad b y hInvEq).1.left_combined_of_linear_input a.l)).2.2.2.1.2 (by omega),
      locus_subset_of_dim_le_inf_dim x₀ w'.1.2 (compatible_of_admissible (admissible_minimal_subspace w'.1.2.1)) (by omega), by omega⟩
  · obtain ⟨N, n1, neg_one_zpow_mul_self3⟩ := (hFinite39 g b.r b.B).1 _ _ (hx₁ j).1
    obtain ⟨N₁, h1⟩ := exists_bounded_lie_enlargement a g b.r N c
    obtain ⟨N₂, h2⟩ := exists_bounded_larger_dimension x₀ consequence_of_common_and_shared exists_iterated_contraction b.B.E N c
    obtain ⟨𝒩, f1, f2⟩ := lift_condition_of_analytic_inputs (𝔲 := b.𝔲) (B := b.B) a x₀ trace_mul_neg gatherAt hFinite39 (a.b.hMLeB2 g b.r M c₀ 𝒯 hg) M0 (N + N₁ + N₂)
    have hBoundedIndicesFinite : {j : J | j.1 ∈ 𝒩 ×ˢ Set.Iic (finrank ℂ (Siegel2.CoordinateFamily (g + b.r)) + finrank ℝ (Vec2 b.B.E.n ℝ))}.Finite :=
      (f1.prod (Set.finite_Iic _)).preimage Subtype.val_injective.injOn
    refine ⟨hBoundedIndicesFinite.toFinset, ?_⟩
    rintro p p' ⟨hp, hp', x, u, x', v, w, g1, g2, hComp10, hComp11, hDecomp25⟩ id
    obtain ⟨n, l, hIndexLtN, hNLAtX, hLSize⟩ : ∃ n l, j.1.2 < n ∧ TaggedIndex b.𝔲 n l x ∧ SizeAtMost2 l (N + N₁ + N₂) := by
      rcases (inv ⟨_, _, hAsymp j, b.B.up (h j)⟩ p' hp' x' v).2.2.2.2.2 c id with i | i
      · obtain ⟨𝔪, m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData, hMConclusion⟩ := h1 _ _ _ _ _ _ _ b.𝒟.symm (hAsymp j).symm (s1 j) g2 (s2 j x g1).1 g1.1 w.2.1 w.2.2.1 hComp10 n1 i
        exact ⟨_, (𝔪, j.1.1.2), by dsimp only; omega, ⟨⟨m1, g1.2⟩, rho_inv_mul_rho, base_ad_cube_mul_vec, hComp11, rfl⟩, MixedShimura2.budget_mono2 hMConclusion (by omega),
          neg_one_zpow_mul_self3.imp fun _ q => ⟨by omega, q.2⟩⟩
      · obtain ⟨V, m1, rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData⟩ := h2 _ _ _ _ g1.2 hComp11 w.2.2.2.1 w.2.2.2.2 neg_one_zpow_mul_self3 i
        exact ⟨_, (j.1.1.1, V), by dsimp only; omega, ⟨⟨g1.1, m1⟩, g2, hComp10, rho_inv_mul_rho, rfl⟩, MixedShimura2.budget_mono2 n1 (by omega),
          hPullData.imp fun _ q => ⟨by omega, q.2⟩⟩
    obtain ⟨l', m1, z, rho_inv_mul_rho, base_ad_cube_mul_vec⟩ := f2 n l x (inv b p hp x u).1 hNLAtX hLSize
    exact ⟨⟨(l', n), z, base_ad_cube_mul_vec⟩, hBoundedIndicesFinite.mem_toFinset.2 ⟨m1, base_ad_cube_mul_vec.2.2.2.2.ge.trans (add_le_add (Submodule.finrank_le _)
      ((Nat.div_le_self _ _).trans (Submodule.finrank_le _)))⟩, hIndexLtN, exists_simple_killing_factor ⟨(l', n), z, base_ad_cube_mul_vec⟩ p hp z
        (orbit_is_invariant_family a (Set.singleton_subset_iff.2 hp) (orbit_hull_mono (Set.singleton_subset_iff.2 u) rho_inv_mul_rho)) base_ad_cube_mul_vec⟩
end MixedShimura3
