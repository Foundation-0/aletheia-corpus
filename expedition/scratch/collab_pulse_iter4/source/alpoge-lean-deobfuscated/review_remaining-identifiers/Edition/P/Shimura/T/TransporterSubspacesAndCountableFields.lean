/- Reading edition
Defines the subspace of elements whose adjoint maps one subspace into another,
characterizes its real span, builds pulled-back subalgebras, shows paired points are
injective, and proves countability of fixed fields over algebraic numbers.
-/

import P.Shimura.O.OrbitClosureOfAdmissibleSlices
import P.Shimura.G.GaloisDescentForSpecialCorrespondences
import P.Shimura.L.LieBlockProjectionsAndLocusDimensions

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open PureShimura2 PureShimura2.L MixedShimura3.L MixedDatum Siegel2.F SpecialPointSystem MvPolynomial Module Matrix
open Siegel2 (NonzeroScalarProportional)
open MixedShimura2 (EventuallyOnPositiveMultiples.mono EventuallyOnPositiveMultiples.conj2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def norm2 (D : Datum2) (U W : RationalSubspace D.n) : RationalSubspace D.n where
  carrier := {a | ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ W}
  add_mem' := fun a b x u => by rw [ad_add, add_mulVec]; exact add_mem (a x u) (b x u)
  zero_mem' := fun x _ => by rw [ad_zero, zero_mulVec]; exact zero_mem _
  smul_mem' := fun c _ a x u => by rw [ad_smul, smul_mulVec]; exact W.smul_mem c (a x u)
theorem mem_realSpan_transporter_iff {D : Datum2} {U W : RationalSubspace D.n} {y : Vec2 D.n ℝ} : y ∈ project2 (norm2 D U W) ↔ ∀ x ∈ U, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x ∈ project2 W := by
  simp only [mem_real_span_iff_rho_add_central, functional_comp_ad_mulVec]
  exact ⟨fun h x u φ => h φ x u, fun h φ x u => h x u φ⟩
theorem transporter_sub_of_le {D : Datum2} {U W : RationalSubspace D.n} (h : W ≤ U) : D.Sub (norm2 D U W) := fun a u b v x w => by
  rw [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (u _ (h (v x w))) (v _ (h (u x w)))
theorem exists_sub_pullback_condition {E E₂ : Datum2} {f f' : Fin E.n → Fin E₂.n} (i : L.LayeredIndex E₂ E f) (i' : L.LayeredIndex E₂ E f') {U : RationalSubspace E.n} (s : E.Sub U) (t : Vec2 E.n ℤ) :
    ∃ G, E₂.Sub G ∧ ∀ z, z ∈ project2 G ↔ (∀ x ∈ U, ad E.L ℝ (z ∘ f) *ᵥ countable_algebraicClosure_rat x ∈ project2 U) ∧ z ∘ f' - z ∘ f ∈ project2 U ∧
      ∀ a ∈ U, ad E.L ℚ a *ᵥ matrixCentralizer t = 0 → LinearGroup.IsKilledByAd E (z ∘ f') a := by
  let C := U ⊓ norm2 E (Submodule.span ℚ {matrixCentralizer t}) ⊥
  have hC : ∀ a, a ∈ C ↔ a ∈ U ∧ ad E.L ℚ a *ᵥ matrixCentralizer t = 0 := fun a => and_congr_right fun _ =>
    ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x u => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
      rw [mulVec_smul, h, smul_zero]; exact zero_mem _⟩
  refine ⟨scaledBoxBudget f (norm2 E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ f' - LinearMap.funLeft ℚ ℚ f) ⊓ scaledBoxBudget f' (norm2 E C ⊥),
    fun a u b v => ⟨⟨i.sub2 (transporter_sub_of_le le_rfl) a u.1.1 b v.1.1, ?_⟩, i'.sub2 (transporter_sub_of_le bot_le) a u.2 b v.2⟩, fun z => ?_⟩
  · have u1 : a ∘ f' - a ∘ f ∈ U := u.1.2
    have v1 : b ∘ f' - b ∘ f ∈ U := v.1.2
    show (ad E₂.L ℚ a *ᵥ b) ∘ f' - (ad E₂.L ℚ a *ᵥ b) ∘ f ∈ U
    rw [i, i']
    convert add_mem (s _ u1 _ v1) (sub_mem (u.1.1 _ v1) (v.1.1 _ u1)) using 1
    show _ = _ + (ad E.L ℚ (a ∘ f) *ᵥ _ - ad E.L ℚ (b ∘ f) *ᵥ _)
    rw [ad_mul_vec_antisymm (b ∘ f)]
    simp only [ad_sub, sub_mulVec, mulVec_sub]; abel
  · rw [realSpan_inf, realSpan_inf, Submodule.mem_inf, Submodule.mem_inf, mem_real_coordinate_comap_iff, mem_real_coordinate_comap_iff, mem_realSpan_transporter_iff, mem_realSpan_transporter_iff, real_span_bot, and_assoc]
    refine and_congr_right fun _ => and_congr ?_ ⟨fun h a u v => h a ((hC a).2 ⟨u, v⟩), fun h a u => h a ((hC a).1 u).1 ((hC a).1 u).2⟩
    simp only [mem_real_span_iff_rho_add_central]
    refine forall_congr' fun φ => Iff.of_eq (congrArg (· ∈ U) (funext fun k => ?_))
    simp [LinearMap.funLeft_apply]
theorem pair_injective {g r : ℕ} {a b c d : Siegel2.CoordinateFamily (g + r)} (h : MixedShimura2.reindexedBlockDiagonal a b = MixedShimura2.reindexedBlockDiagonal c d) : a = c ∧ b = d := by
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  exact ⟨this.1, this.2.2.2⟩
theorem projectively_equivalent_trans {κ : Type} {x y z : κ → ℂ} (h : NonzeroScalarProportional x y) (h' : NonzeroScalarProportional x z) (i j : κ) : y i / y j = z i / z j := by
  obtain ⟨s, a, rfl⟩ := h
  obtain ⟨s', a', rfl⟩ := h'
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ a, mul_div_mul_left _ _ a']
theorem countable_kerFixedField {κ : Type} [Fintype κ] (x : κ → ℂ) : Countable (MixedShimura2.kerFixedField AlgNumbers x) := by
  rw [MixedShimura2.kerFixedField, ← Subfield.closure_eq AlgNumbers, ← Subfield.closure_union, ← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.Countable.le_aleph0 (MixedShimura2.algebraic_numbers_countable.union ?_)) le_rfl)
  exact (Set.countable_range fun p : κ × κ => x p.2 / x p.1).mono (by rintro _ ⟨a, b, e⟩; exact ⟨(a, b), e.symm⟩)

theorem refinement_of_inputs (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (y₀ : AuxiliaryConstructionInputs) (heights_statement_holds : FormCharacterization) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (minorDet3 : LiftDimensionFormula) (sg : ProductModelCriterion) (normExponent : ProductModelAndOrbitCriterion) (isAlgebraic_of_galois_equivariant : SpecialThetaRatiosAlgebraic) (rel : ProductCorrespondenceClosedOverField)
    (w0 : FamilyCriterionAndCountableCover) (al : SliceSubvarietyAndDimension) : SliceCorrespondenceWithDimension := by
  intro S g
  refine EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (al g) (w0 g)) (EventuallyOnPositiveMultiples.conj2 (normExponent g) (EventuallyOnPositiveMultiples.conj2 (rel g) (a.b.stabilizer2 g)))) ?_
  rintro M M0 ⟨⟨al, w0⟩, normExponent, rel, mu⟩ h3 f b l x₁ n₁ u
  have bs := fun D => ((S.C D).base M M0 h3).1
  have L := (l1 g b.r b.B).2
  obtain ⟨𝔭, p1, p2⟩ := (a.l.hMatrixInput g b.r).2.1
  have hIff : ∀ T, MixedShimura2.TorsionMatrixCompatibility l.1 T ↔ MixedShimura2.IsAdmissibleExtension (𝔭 ⊓ l.1.normalizer) T := fun T => ⟨fun h => (p2 T h.1).1.admissible_inf_normalizer a.l h, fun h =>
    (((a.l.hMatrixInput g b.r).2.2 T h.1).2.2.2.1 _ n₁.1.2.1).2 ((h.partner_le a.l).trans inf_le_right)⟩
  obtain ⟨subalgebra, hAmbient, -, s, -⟩ := a.l.minimalSubvarieties g b.r _ l.1 b.𝔲 _ ((hIff _).1 n₁.1) (le_inf (fun A h => (p1 A).2 (n₁.1.2.1 A h)) l.1.le_normalizer) inf_le_right u
  have u₁ := le_inf_iff.1 s.le.2.2.2
  obtain ⟨hNonempty⟩ := mu b.r hAmbient (MixedShimura2.symm_of_unipotentLie_le a.l u₁.2 n₁.1.2.1)
  obtain ⟨t₀, ht⟩ := y₀.exists_point5 b.B.E
  obtain ⟨N, hN⟩ := (x₀.overflow_le_bucket_capacity _ _ _ n₁.2).1
  obtain ⟨v, hVSpec⟩ := ((x₀.overflow_le_bucket_capacity _ _ _ n₁.2).2.1 N).1 hN
  obtain ⟨E', e', h⟩ := y₀.pd b.B.IsDirectSumDecomposition b.B.E
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd b.B.E E'
  have ex : ∀ x, TorsionMatrixCompatibility l x → ∃ x', BoxRow l subalgebra (v *ᵥ t₀) x x' := fun x n =>
    let ⟨T', a1, a2, _⟩ := s.ex _ ((hIff _).1 n.1)
    let ⟨y', b1, b2⟩ := y₀.t1 _ t₀ _ _ N v ht n.2 hVSpec
    ⟨(T', y'), n, a1, a2, b1, b2⟩
  have hConst : ∀ x, TorsionMatrixCompatibility l x → hFinMod l x = hFinMod l x₁ := fun x n => by
    obtain ⟨x', w⟩ := ex x n
    obtain ⟨x'', w'⟩ := ex x₁ n₁
    have e2 := (a.l.indepBound g b.r _ _ _ b.𝔲 _ _ _ s u ((hIff _).1 n.1) w.2.1 w.2.2.1).2.1
    have hDimEq := (a.l.indepBound g b.r _ _ _ b.𝔲 _ _ _ s u ((hIff _).1 n₁.1) w'.2.1 w'.2.2.1).2.1
    have hMixedDim := ((hIff _).1 n.1).mixed_dim_eq_kernel_add_projected a.l ((hIff _).1 n₁.1)
    have hMixedDim2 := w.2.2.1.mixed_dim_eq_kernel_add_projected a.l w'.2.2.1
    obtain ⟨c1, c2, -⟩ := projected_comap_dim_and_locus (B := b.B) a heights_statement_holds n.1
    obtain ⟨d1, d2, -⟩ := projected_comap_dim_and_locus (B := b.B) a heights_statement_holds n₁.1
    have finiteness_branch_of_auxiliary_results := periodCoordinate_le_of_compatible c1 d1.1
    have hDimFirst := periodCoordinate_le_of_compatible d1 c1.1
    have hRankLe := periodCoordinate_le_of_compatible (mixed_projection_maps_locus_onto a heights_statement_holds n).1 n₁.2.1
    have hRankLe2 := periodCoordinate_le_of_compatible (mixed_projection_maps_locus_onto a heights_statement_holds n₁).1 n.2.1
    rw [MixedShimura3.L.mixed_dim_eq_kernel_add_projected a n.1.2.1, MixedShimura3.L.mixed_dim_eq_kernel_add_projected a n.1.2.1]; omega
  let b' : LayeredIndex g M := ⟨b.r, hAmbient, hNonempty, b.B.up h⟩
  let R := fun (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ levelOrbit M {p}, ∃ x' ∈ levelOrbit (B := b.B.up h) M {p'}, BoxRow l subalgebra (v *ᵥ t₀) x x'
  have cl : Closed2 (b.B.X b.r ×ˢ (b.B.up h).X b.r) (formsOver (fun x (i : _ × _) => b.θ S x.1 i.1 * b'.θ S x.2 i.2) AlgNumbers) {p | R p.1 p.2} := by
    obtain ⟨𝔥, hCartan⟩ := (a.l.orbitEquiv g b.r g b.r).2.2.2 (𝔭 ⊓ l.1.normalizer) l.1 subalgebra (fun A h => (p1 A).1 h.1) s.le.1 s.le.2.1 s.le.2.2.1
    obtain ⟨G, g1, g2⟩ := exists_sub_pullback_condition (f' := (e₂ ∘ .inr) ∘ (e' ∘ .inr)) (left_projection_preserves_bracket h₂)
      (fun K _ c d => by rw [← Function.comp_assoc, right_projection_preserves_bracket h₂, right_projection_preserves_bracket h]; rfl) n₁.2.2.1 (v *ᵥ t₀)
    have := rel h3 b.r _ _ b.𝒟 hNonempty b.B (b.B.up h) E₂ e₂ 𝔥 G _ _ _ _ _ _ AlgNumbers h₂ (bs _) (bs _) le_rfl (fun y => isAlgebraic_of_galois_equivariant _ _ M y M0 h3)
      (fun y => isAlgebraic_of_galois_equivariant _ _ M y M0 h3) fun Y hY => by
        obtain ⟨T, T', e, a1, a2, a3⟩ := (hCartan Y).1 hY
        refine ⟨T, T', e, fun Z z Z' z' => (hCartan _).2 ⟨Z, Z', rfl, a1.mem_lie_domain_iff_admissible.1 (MixedShimura2.locus_mono (u.trans s.le.1) _ z),
          a2.mem_lie_domain_iff_admissible.1 (MixedShimura2.locus_mono u₁.1 _ z'), z'.1, ?_⟩⟩
        simpa using sub_mem (add_mem (MixedShimura2.complex_lie_span_mono u₁.2 z'.2) a3.2) (MixedShimura2.complex_lie_span_mono u z.2)
    have hIff2 : ∀ z z', ExplicitAbc b.B (b.B.up h) e₂ 𝔥 G z z' ↔ BoxRow l subalgebra (v *ᵥ t₀) z z' := fun z z' => by
      have cartanForm_map_one : LinearGroup.prob e₂ (b.B.flipFirstBlock z) ((b.B.up h).flipFirstBlock z') ∘ (e₂ ∘ .inl) = b.B.flipFirstBlock z := funext fun i => paired_vector_apply_left i
      have complement_mul_add : LinearGroup.prob e₂ (b.B.flipFirstBlock z) ((b.B.up h).flipFirstBlock z') ∘ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) = z'.2 := funext fun i => (paired_vector_apply_right _).trans (paired_vector_apply_right i)
      have hGSpec := g2 (LinearGroup.prob e₂ (b.B.flipFirstBlock z) ((b.B.up h).flipFirstBlock z'))
      rw [cartanForm_map_one, complement_mul_add] at hGSpec
      refine ⟨fun ⟨c1, c2, _, finiteness_branch_of_auxiliary_results⟩ => ?_, fun w => ⟨(hCartan _).2 ⟨_, _, rfl, (hIff _).1 w.1.1, w.2.2.1, w.2.1⟩,
        (h₂.2.1 _ _).2 ⟨w.1.2.1, paired_point_mem_domain (B := b.B.up h) ⟨w.2.1.1, w.2.2.2.1.1⟩⟩, g1, hGSpec.2 ⟨w.1.2.2.2, w.2.2.2.1.2, w.2.2.2.2.2⟩⟩⟩
      obtain ⟨T, T', e, a1, a2, a3⟩ := (hCartan _).1 c1
      obtain ⟨rfl, rfl⟩ := pair_injective e
      obtain ⟨m1, hMSpec⟩ := (h₂.2.1 _ _).1 c2
      obtain ⟨d1, d2, d3⟩ := hGSpec.1 finiteness_branch_of_auxiliary_results
      exact ⟨⟨(hIff _).2 a1, m1, n₁.2.2.1, d1⟩, a3, a2, ⟨((h.2.1 _ _).1 hMSpec).2, d2⟩, (hVSpec.2 t₀).1, d3⟩
    simp only [hIff2] at this
    convert this using 1
    exact Set.ext fun p => and_assoc.symm
  have hClosed := ((sg _ _ _ _ _ _ _ _ _ _ (f b).model (f b').model).2 AlgNumbers _ fun p q => ⟨q.1, q.2.1⟩).1 cl
  have ad := fun (b : LayeredIndex g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have hFiber : ∀ (b : LayeredIndex g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ levelOrbit M {p}, x ∈ b.B.X b.r ∧ (f b).toFamily2.sd p + finrank ℚ b.𝔲 = hFinMod (specialHull b.𝔲 x) x := by
    rintro b p hp _ ⟨γ, c, δ, d, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    obtain ⟨t1, -, t2⟩ := modular_action_preserves_canonical trace_mul_neg l1 b.𝒟.symm (MixedShimura2.fixes_low_of_mem_level_group a.l c) (roundedWeight_le_scaled x₀.lv _ h3 d) hp
    exact ⟨t1, (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _) _ p (((l1 g b.r b.B).2 _ p).1 (ad b p hp)).1 le_sup_right).2.trans t2.symm⟩
  have hBoxRowSdEq : ∀ p ∈ b.B.X b.r, ∀ p' ∈ (b.B.up h).X b.r, ∀ x ∈ levelOrbit M {p}, ∀ x' ∈ levelOrbit (B := b.B.up h) M {p'}, BoxRow l subalgebra (v *ᵥ t₀) x x' →
      (f b').toFamily2.sd p' + hFinMod (l ⊓ specialHull b.𝔲 x) x = (f b).toFamily2.sd p + finrank ℚ b.𝔲 := fun p hp p' hp' x c x' d w => by
    have theta_mem_projective_cone := (minorDet3 g b.r b.B _ _ h l _ _ b.𝔲 _ _ x x' s u ((hIff _).1 w.1.1) w).1
    have y2 := (hFiber b p hp x c).2
    have hDimSplit : (f b').toFamily2.sd p' + finrank ℚ hAmbient = hFinMod (specialHull hAmbient x') x' := (hFiber b' p' hp' x' d).2
    omega
  have hFinrankLe : finrank ℚ b.𝔲 ≤ hFinMod l x₁ := by
    obtain ⟨-, c1, c2, -⟩ := (l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x₁ (((L l x₁).2 n₁).2.1 ((L l x₁).2 n₁).1)
    have := (((L l x₁).2 n₁).2.2.2 _ c1).2.2.1
    rwa [inf_eq_right.2 (show (MixedShimura2.modular_uniform_below_budget g b.𝔲, ⊥) ≤ l from ⟨u, bot_le⟩), c2] at this
  refine ⟨_, subalgebra, hAmbient, hNonempty, _, E', e', h, s, fun x n => ⟨(hIff _).1 n.1, hConst x n, ex x n⟩,
    ⟨R, hFinMod l x₁ - finrank ℚ b.𝔲, fun p p' r => ⟨r.1, r.2.1, ?_, ?_, ?_⟩, hClosed⟩, Nat.sub_add_cancel hFinrankLe,
    fun p hp p' hp' => ⟨fun r => r.2.2, fun r => ⟨hp, hp', r⟩⟩⟩
  · intro c₀ c
    obtain ⟨t₁, -, t2, hTSpec⟩ := exists_finite_galois_invariance (S := (f b).toFamily2) (S' := (f b').toFamily2) (R := R) hClosed
    have sep := (normExponent b.r hAmbient hNonempty h3 (b.B.up h) _ _ _ (bs _)).2
    choose! φ hφ using ex
    refine (a.G.f.hFieldTower _ (countable_kerFixedField _)).2.1 _ ((Set.countable_range fun q : Siegel2.SubFamily (g + b.r) × IntGL b.B.D.n =>
      b'.θ S (φ (modularAction q.1 q.2 p)) c / b'.θ S (φ (modularAction q.1 q.2 p)) c₀).mono ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    have hq : ∀ z ∈ AlgNumbers, σ z = z := fun z q => hσ z (le_sup_left (a := AlgNumbers) q)
    obtain ⟨p₁, c1, -⟩ := (f b').spec.is_galois_of_algebraic_alg_closed σ (hq _ (MixedShimura2.mem_algebraic_numbers_iff.2 (f b').alg)) p' r.2.1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b).model.ne p r.1)
    have hSigmaNeZero : σ (b.θ S p k) ≠ 0 := (map_ne_zero σ).2 hk
    obtain ⟨-, -, _, ⟨γ, -, δ, -, p₀, e, rfl⟩, x', d, w⟩ := hTSpec σ (fun z q => hq z (t2 q)) p p' p p₁ r ⟨r.1, r.1, b.θ S p k / σ (b.θ S p k),
      div_ne_zero hk hSigmaNeZero, funext fun i => by
        have : σ (b.θ S p i / b.θ S p k) = b.θ S p i / b.θ S p k := hσ _ (le_sup_right (a := AlgNumbers) (Subfield.subset_closure ⟨k, i, rfl⟩))
        rw [map_div₀, div_eq_div_iff hSigmaNeZero hk] at this
        show b.θ S p i = b.θ S p k / σ (b.θ S p k) * σ (b.θ S p i)
        rw [div_mul_eq_mul_div, eq_div_iff hSigmaNeZero, ← this, mul_comm]⟩ c1
    rw [show p₀ = p from e] at w
    have w' := hφ _ w.1
    have hXMem : x' ∈ (b.B.up h).X b.r := ⟨w.2.1.1, w.2.2.2.1.1⟩
    obtain ⟨p₂, e₂', o, -⟩ := exists_mutual_orbit_mem a (Set.singleton_subset_iff.2 c1.2.1) d
    rw [show p₂ = p₁ from e₂'] at o
    have nu := ((l1 g b.r (b.B.up h)).1 hAmbient hNonempty.symm x' hXMem).2.1
    have hOneLeZ2 := (sep x' hXMem p₁ c1.2.1).2 (orbit_hull_mono (Set.singleton_subset_iff.2 (((l1 g b.r _).2 _ _).2 nu).1) o)
    have hLe := (a.l.indepBound g b.r _ _ _ b.𝔲 _ _ _ s u ((hIff _).1 w.1.1) w.2.1 w.2.2.1).2.2.le ⟨w'.2.1, w.2.2.1.mem_lie_domain_iff_admissible.2 w'.2.2.1⟩
    have e2 := (minorDet3 g b.r b.B _ _ h l _ _ b.𝔲 _ _ _ x' s u ((hIff _).1 w.1.1) w).2.2 _ w'
    have e1 := (projected_comap_dim_and_locus (B := b.B.up h) a heights_statement_holds nu.1).2.2 _ hLe
    have dvd_of_hat_eq_zero := (sep x' hXMem _ ⟨w'.2.1.1, w'.2.2.2.1.1⟩).2 (mem_orbit_hull ⟨hLe, by
      have hBotLe : toGeometricPoint3 (b.B.up h) (MixedShimura2.modular_uniform_below_budget g hAmbient) ≤ ⊥ := fun c hc => b.B.sum_single_mul_eq.1 (((LieSubalgebra.mem_bot _).1
        (project_lift_le a (block_projection_mono ((vertical_le_kernel_and_valid a nu.1.2.1).1.trans block_kernel_eq_lift_bot.le) hc))).trans (map_zero _).symm)
      have hEq := sub_eq_zero.1 (real_span_bot.le (realSpan_le_realSpan_iff.2 hBotLe e1.2))
      rw [show (b.B.up h).flipFirstBlock (φ _) = (b.B.up h).flipFirstBlock x' from congrArg₂ (LinearGroup.prob e') hEq e2]
      exact ⟨nu.2.1, by simp⟩⟩)
    refine ⟨(γ, δ), (projectively_equivalent_trans dvd_of_hat_eq_zero hOneLeZ2 c c₀).trans ?_⟩
    rw [map_div₀]
    exact projectively_equivalent_trans c1.2.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩ c c₀
  · obtain ⟨hp, hp', x, c, x', d, w⟩ := r
    have theta_mem_projective_cone := hBoxRowSdEq p hp p' hp' x c x' d w
    have y2 := (((L l x).2 w.1).2.2.2 _ ((L _ x).1 (ad b x (hFiber b p hp x c).1)).1).2.2.1
    have hDimSplit := hConst x w.1
    exact (by omega : ∀ s s' k u m m', s' + k = s + u → k ≤ m → m = m' → u ≤ m' → s ≤ s' + (m' - u)) _ _ _ _ _ _ theta_mem_projective_cone y2 hDimSplit hFinrankLe
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b').model.ne p' r.2.1)
    have := countable_kerFixedField (b'.θ S p')
    obtain ⟨K, K1, K2, hAlgebraic⟩ : ∃ K : Subfield ℂ, IsAlgClosed K ∧ MixedShimura2.kerFixedField AlgNumbers (b'.θ S p') ≤ K ∧ ∀ t ∈ K, IsAlgebraic (MixedShimura2.kerFixedField AlgNumbers (b'.θ S p')) t :=
      ⟨(algebraicClosure (MixedShimura2.kerFixedField AlgNumbers (b'.θ S p')) ℂ).toSubfield, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
        fun z q => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨z, q⟩ : MixedShimura2.kerFixedField AlgNumbers (b'.θ S p'))), fun _ q => mem_algebraicClosure_iff.1 q⟩
    have n0 := (f b).model.ne p r.1
    have s0 := locus_irreducible_of_algClosed (S := (f b).toFamily2) (K := K) a.G r.1
    have hLeK : AlgNumbers ≤ K := le_sup_left.trans K2
    have hRel : ∀ w ∈ (f b).toFamily2.projectiveLocus K p, R w p' := fun w hw => by
      obtain ⟨𝓕, f1, f2⟩ := cl
      refine (Set.ext_iff.1 f2 (w, p')).2 ⟨⟨hw.1, r.2.1⟩, fun F hF => ?_⟩
      have z := ((Set.ext_iff.1 f2 (p, p')).1 r).2 F hF
      obtain ⟨j, P, cartanForm_map_one, complement_mul_add, rfl⟩ := f1 hF
      have ev : ∀ w, eval (b.θ S w) (bind₁ (fun i => MvPolynomial.X i.1 * C (embed2 (b'.θ S) k p' i.2)) P) =
          (b'.θ S p' k)⁻¹ ^ j * eval (fun i => b.θ S w i.1 * b'.θ S p' i.2) P := fun w => by
        rw [MixedShimura2.eval_bind, ← MixedShimura2.toFiltration_smul2 cartanForm_map_one]
        congr 2; funext i; simp only [map_mul, eval_X, eval_C, embed2, Pi.smul_apply, smul_eq_mul]; ring
      have := hw.2 _ ⟨1 * j, _, cartanForm_map_one.aeval _ fun i => (isHomogeneous_X ℂ i.1).mul (isHomogeneous_C _ _),
        MixedShimura2.over_bind (fun m => hLeK (complement_mul_add m)) _ fun i => (MixedShimura2.over_X K _).mul (MixedShimura2.over_C (K2 (le_sup_right (a := AlgNumbers)
          (Subfield.subset_closure ⟨k, i.2, rfl⟩)))), rfl⟩ ((ev p).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev w).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hk))
    have hAl := al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
    have hCastVal := (w0 b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)).2
    have hSameFiber : ∀ x z x', BoxRow l subalgebra (v *ᵥ t₀) x x' → BoxRow l subalgebra (v *ᵥ t₀) z x' → z ∈ pairedLocus l x := fun x z x' c d =>
      ⟨⟨d.1.1.1, by simpa using sub_mem c.2.1.2 d.2.1.2⟩, d.1.2.1, by simpa using sub_mem c.2.2.2.1.2 d.2.2.2.1.2⟩
    obtain ⟨_, ⟨x', d, x, w, rfl⟩, hMem⟩ := hCastVal _ {Z | ∃ x' ∈ levelOrbit (B := b.B.up h) M {p'}, ∃ x, BoxRow l subalgebra (v *ᵥ t₀) x x' ∧ Z = levelOrbit M (pairedLocus l x)} s0
      ((Set.countable_range fun q : Siegel2.SubFamily (g + b.r) × IntGL b.B.E.n =>
        levelOrbit M {x | BoxRow l subalgebra (v *ᵥ t₀) x (modularAction (B := b.B.up h) q.1 q.2 p')}).mono (by
          rintro _ ⟨_, ⟨γ, -, δ, -, p₀, e, rfl⟩, x, w, rfl⟩
          rw [show p₀ = p' from e] at w
          exact ⟨(γ, δ), congrArg _ (Set.ext fun z => ⟨hSameFiber x z _ w, w.move l1⟩)⟩))
      (by rintro _ ⟨_, -, x, w, rfl⟩; exact (hAl l x w.1 u).1.1) fun w hw => by
        obtain ⟨c1, -, x, c, x', d, q⟩ := hRel w hw
        obtain ⟨w₀, e, o, -⟩ := exists_mutual_orbit_mem a (Set.singleton_subset_iff.2 c1) c
        rw [show w₀ = w from e] at o
        exact ⟨_, ⟨x', d, x, q, rfl⟩, orbit_hull_mono (Set.singleton_subset_iff.2 ((L l x).2 q.1).1) o⟩
    obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero, -, hScaled, hSpec⟩ := leftLeaf a x₀.lv trace_mul_neg l1 b.𝒟.symm h3 (fun l x u v => (hAl l x u v).1.1) (closed_set_dimension_axioms a.G (f b).toFamily2).empty hCastVal
      w.1 u r.1 s0 (MixedShimura2.mem_own_locus _ _ r.1) hMem (MixedShimura2.point_closure_subset_of_mem_closed (MixedShimura2.closed_of_coeff_set_subset hLeK (special_closure_closed (S := (f b).toFamily2) a.G r.1)) ((f b).spec.least p r.1).1.2)
    have theta_mem_projective_cone := hBoxRowSdEq p r.1 p' r.2.1 z dvd_of_hat_eq_zero x' d (w.move l1 hOneLeZ2)
    have y2 := (hAl _ z hScaled (le_inf u le_sup_right)).2
    have hDimSplit := mono (S := (f b).toFamily2) a.G hSpec
    have hTrans := (dim_locus_eq_trdeg (S := (f b).toFamily2) (K := K) a.G a.k r.1).trans (((a.k.hRK _ _ _ _ _ n0 n0).2.2.2 K K2).2 hAlgebraic)
    exact (by omega : ∀ s s' k u d o e, s' + k = s + u → d + u = k → o ≤ d → o = e → s' + e ≤ s) _ _ _ _ _ _ _ theta_mem_projective_cone y2 hDimSplit hTrans
end MixedShimura3
