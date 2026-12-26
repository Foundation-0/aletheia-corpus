/- Reading edition
Combines many structural inputs on period models, relations and level compatibility to
construct a bounded refinement for a layered index under a fixed admissible level
divisible by three.
-/

import P.SpecialSubvarieties.D.DescentTreeIngredients
import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.Shimura.T.TransporterSubspacesAndCountableFields

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds
open MixedShimura3 PureShimura2 PureShimura2.L MixedShimura3.L MixedShimura3.MixedDatum Siegel2.F MixedShimura3.SpecialPointSystem MvPolynomial Module Matrix
open Siegel2 (NonzeroScalarProportional)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem refinement_of_inputs (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (heights_statement_holds : FormCharacterization) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (minorDet3 : LiftDimensionFormula) (sg : ProductModelCriterion) (isAlgebraic_of_galois_equivariant : SpecialThetaRatiosAlgebraic) {k : ℕ} (normExponent : MixedCoordinateModels.ProductModelAndOrbitCriterion k)
    (rel : MixedCoordinateModels.ProductCorrespondenceClosedOverField k) (w0 : MixedCoordinateModels.FamilyCriterionAndCountableCover k) (al : MixedCoordinateModels.SliceSubvarietyAndDimension k) {S : Scheme2} {g M : ℕ} (lv : ZilberPink3.logT k g M) (h3 : 3 ∣ M) {b : LayeredIndex g M} {E' E₂ : Datum2} {e'}
    {h : LinearGroup.IsProductDatum (E := E') e'} {e₂} (h₂ : LinearGroup.IsProductDatum (E := E₂) e₂) {l : b.B.L b.r} {𝔮 ambientLie uPrime2} {hAsymp : MixedShimura2.AsympMonotone g b.r M uPrime2} {t c} (fb : QuasiperiodicLift S b)
    (hBaseData9 : QuasiperiodicLift S ⟨b.r, uPrime2, hAsymp, b.B.up h⟩) {x₁} (n₁ : TorsionMatrixCompatibility l x₁) (q₁ : MixedShimura2.IsAdmissibleExtension 𝔮 x₁.1) (u : MixedShimura2.modular_uniform_below_budget g b.𝔲 ≤ l.1) (sc : Sc h e₂ l 𝔮 ambientLie uPrime2 t c) :
    (∀ x, TorsionMatrixCompatibility l x → MixedShimura2.IsAdmissibleExtension 𝔮 x.1 → hFinMod l x = hFinMod l x₁ ∧ ∃ x', BoxRow l ambientLie t x x') ∧ ∃ R : fb.toFamily2.IsTranslationBound hBaseData9.toFamily2, R.lam + finrank ℚ b.𝔲 = hFinMod l x₁ ∧
      ∀ p p', R.R p p' ↔ p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧ ∃ x ∈ levelOrbit M {p}, ∃ x' ∈ levelOrbit (B := b.B.up h) M {p'},
        MixedShimura2.IsAdmissibleExtension 𝔮 x.1 ∧ BoxRow l ambientLie t x x' := by
  replace al := al g M lv
  replace w0 := w0 g M lv
  replace normExponent := normExponent g M lv
  replace rel := rel g M lv
  have M0 := lv.1
  have s := sc.sl
  have bs := fun D => ((S.C D).base M M0 h3).1
  have L := (l1 g b.r b.B).2
  have u₁ := le_inf_iff.1 s.le.2.2.2
  have ex : ∀ x, TorsionMatrixCompatibility l x → MixedShimura2.IsAdmissibleExtension 𝔮 x.1 → ∃ x', BoxRow l ambientLie t x x' := fun x n q =>
    let ⟨T', a1, a2, _⟩ := s.ex _ q
    let ⟨y', b1, b2⟩ := sc.fix_advice _ n.2
    ⟨(T', y'), n, a1, a2, b1, b2⟩
  have hConst : ∀ x, TorsionMatrixCompatibility l x → MixedShimura2.IsAdmissibleExtension 𝔮 x.1 → hFinMod l x = hFinMod l x₁ := fun x n q => by
    obtain ⟨x', w⟩ := ex x n q
    obtain ⟨x'', w'⟩ := ex x₁ n₁ q₁
    have e2 := (a.l.indepBound g b.r _ _ _ b.𝔲 _ _ _ s u q w.2.1 w.2.2.1).2.1
    have hApplied := (a.l.indepBound g b.r _ _ _ b.𝔲 _ _ _ s u q₁ w'.2.1 w'.2.2.1).2.1
    have hQProp := q.mixed_dim_eq_kernel_add_projected a.l q₁
    have hMixedDim := w.2.2.1.mixed_dim_eq_kernel_add_projected a.l w'.2.2.1
    obtain ⟨c1, c2, -⟩ := projected_comap_dim_and_locus (B := b.B) a heights_statement_holds n.1
    obtain ⟨d1, d2, -⟩ := projected_comap_dim_and_locus (B := b.B) a heights_statement_holds n₁.1
    have hC1D1 := periodCoordinate_le_of_compatible c1 d1.1
    have hDimFirst := periodCoordinate_le_of_compatible d1 c1.1
    have hRankLe := periodCoordinate_le_of_compatible (mixed_projection_maps_locus_onto a heights_statement_holds n).1 n₁.2.1
    have hRankLe2 := periodCoordinate_le_of_compatible (mixed_projection_maps_locus_onto a heights_statement_holds n₁).1 n.2.1
    rw [MixedShimura3.L.mixed_dim_eq_kernel_add_projected a n.1.2.1, MixedShimura3.L.mixed_dim_eq_kernel_add_projected a n.1.2.1]; omega
  let b' : LayeredIndex g M := ⟨b.r, uPrime2, hAsymp, b.B.up h⟩
  let R := fun (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ levelOrbit M {p}, ∃ x' ∈ levelOrbit (B := b.B.up h) M {p'}, MixedShimura2.IsAdmissibleExtension 𝔮 x.1 ∧ BoxRow l ambientLie t x x'
  have cl : Closed2 (b.B.X b.r ×ˢ (b.B.up h).X b.r) (formsOver (fun x (i : _ × _) => b.θ S x.1 i.1 * b'.θ S x.2 i.2) AlgNumbers) {p | R p.1 p.2} := by
    obtain ⟨𝔥, G, -, -, hFourth, hFifth2⟩ := sc.two
    have := rel h3 b.r _ _ b.𝒟 hAsymp b.B (b.B.up h) E₂ e₂ 𝔥 G _ _ _ _ _ _ AlgNumbers h₂ (bs _) (bs _) le_rfl (fun y => isAlgebraic_of_galois_equivariant _ _ M y M0 h3)
      (fun y => isAlgebraic_of_galois_equivariant _ _ M y M0 h3) fun Y hY => by
        obtain ⟨T, T', e, a1, a2, a3⟩ := (hFourth Y).1 hY
        refine ⟨T, T', e, fun Z z Z' z' => (hFourth _).2 ⟨Z, Z', rfl, a1.mem_lie_domain_iff_admissible.1 (MixedShimura2.locus_mono (u.trans s.le.1) _ z),
          a2.mem_lie_domain_iff_admissible.1 (MixedShimura2.locus_mono u₁.1 _ z'), z'.1, ?_⟩⟩
        simpa using sub_mem (add_mem (MixedShimura2.complex_lie_span_mono u₁.2 z'.2) a3.2) (MixedShimura2.complex_lie_span_mono u z.2)
    simp only [hFifth2] at this
    convert this using 1
    exact Set.ext fun p => and_assoc.symm
  have hClosed := ((sg _ _ _ _ _ _ _ _ _ _ fb.model hBaseData9.model).2 AlgNumbers _ fun p q => ⟨q.1, q.2.1⟩).1 cl
  have ad := fun (b : LayeredIndex g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have hFiberSpec : ∀ (b : LayeredIndex g M) (φ : QuasiperiodicLift S b), ∀ p ∈ b.B.X b.r, ∀ x ∈ levelOrbit M {p}, x ∈ b.B.X b.r ∧ φ.toFamily2.sd p + finrank ℚ b.𝔲 = hFinMod (specialHull b.𝔲 x) x := by
    rintro b φ p hp _ ⟨γ, c, δ, d, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    obtain ⟨t1, -, t2⟩ := modular_action_preserves_canonical trace_mul_neg l1 b.𝒟.symm (MixedShimura2.fixes_low_of_mem_level_group a.l c) (roundedWeight_le_scaled x₀.lv _ h3 d) hp
    exact ⟨t1, (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _) _ p (((l1 g b.r b.B).2 _ p).1 (ad b p hp)).1 le_sup_right).2.trans t2.symm⟩
  have hBoxRowSdEq : ∀ p ∈ b.B.X b.r, ∀ p' ∈ (b.B.up h).X b.r, ∀ x ∈ levelOrbit M {p}, ∀ x' ∈ levelOrbit (B := b.B.up h) M {p'}, MixedShimura2.IsAdmissibleExtension 𝔮 x.1 → BoxRow l ambientLie t x x' →
      hBaseData9.toFamily2.sd p' + hFinMod (l ⊓ specialHull b.𝔲 x) x = fb.toFamily2.sd p + finrank ℚ b.𝔲 := fun p hp p' hp' x c x' d q w => by
    have theta_mem_projective_cone := (minorDet3 g b.r b.B _ _ h l _ _ b.𝔲 _ _ x x' s u q w).1
    have y2 := (hFiberSpec b fb p hp x c).2
    have hDimSplit : hBaseData9.toFamily2.sd p' + finrank ℚ uPrime2 = hFinMod (specialHull uPrime2 x') x' := (hFiberSpec b' hBaseData9 p' hp' x' d).2
    omega
  have hFinrankLe : finrank ℚ b.𝔲 ≤ hFinMod l x₁ := by
    obtain ⟨-, c1, c2, -⟩ := (l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x₁ (((L l x₁).2 n₁).2.1 ((L l x₁).2 n₁).1)
    have := (((L l x₁).2 n₁).2.2.2 _ c1).2.2.1
    rwa [inf_eq_right.2 (show (MixedShimura2.modular_uniform_below_budget g b.𝔲, ⊥) ≤ l from ⟨u, bot_le⟩), c2] at this
  have hAdmissible : ∀ x z, MixedShimura2.IsAdmissibleExtension 𝔮 x.1 → z ∈ pairedLocus l x → MixedShimura2.IsAdmissibleExtension 𝔮 z.1 := fun x z q m => q.mem_lie_domain_iff_admissible.1 (MixedShimura2.locus_mono s.le.1 _ m.1)
  refine ⟨fun x n q => ⟨hConst x n q, ex x n q⟩,
    ⟨R, hFinMod l x₁ - finrank ℚ b.𝔲, fun p p' r => ⟨r.1, r.2.1, ?_, ?_, ?_⟩, hClosed⟩, Nat.sub_add_cancel hFinrankLe, fun _ _ => Iff.rfl⟩
  · intro c₀ c
    obtain ⟨t₁, -, t2, hT2⟩ := exists_finite_galois_invariance (S := fb.toFamily2) (S' := hBaseData9.toFamily2) (R := R) hClosed
    have sep := (normExponent b.r uPrime2 hAsymp h3 (b.B.up h) _ _ _ (bs _)).2
    choose! φ hφ using ex
    refine (a.G.f.hFieldTower _ (countable_kerFixedField _)).2.1 _ ((Set.countable_range fun q : Siegel2.SubFamily (g + b.r) × IntGL b.B.D.n =>
      b'.θ S (φ (modularAction q.1 q.2 p)) c / b'.θ S (φ (modularAction q.1 q.2 p)) c₀).mono ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    have hq : ∀ z ∈ AlgNumbers, σ z = z := fun z q => hσ z (le_sup_left (a := AlgNumbers) q)
    obtain ⟨p₁, c1, -⟩ := hBaseData9.spec.is_galois_of_algebraic_alg_closed σ (hq _ (MixedShimura2.mem_algebraic_numbers_iff.2 hBaseData9.alg)) p' r.2.1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 (fb.model.ne p r.1)
    have hSigmaNeZero : σ (b.θ S p k) ≠ 0 := (map_ne_zero σ).2 hk
    obtain ⟨-, -, _, ⟨γ, -, δ, -, p₀, e, rfl⟩, x', d, q, w⟩ := hT2 σ (fun z q => hq z (t2 q)) p p' p p₁ r ⟨r.1, r.1, b.θ S p k / σ (b.θ S p k),
      div_ne_zero hk hSigmaNeZero, funext fun i => by
        have : σ (b.θ S p i / b.θ S p k) = b.θ S p i / b.θ S p k := hσ _ (le_sup_right (a := AlgNumbers) (Subfield.subset_closure ⟨k, i, rfl⟩))
        rw [map_div₀, div_eq_div_iff hSigmaNeZero hk] at this
        show b.θ S p i = b.θ S p k / σ (b.θ S p k) * σ (b.θ S p i)
        rw [div_mul_eq_mul_div, eq_div_iff hSigmaNeZero, ← this, mul_comm]⟩ c1
    rw [show p₀ = p from e] at w q
    have w' := hφ _ w.1 q
    have hXMem : x' ∈ (b.B.up h).X b.r := ⟨w.2.1.1, w.2.2.2.1.1⟩
    obtain ⟨p₂, e₂', o, -⟩ := exists_mutual_orbit_mem a (Set.singleton_subset_iff.2 c1.2.1) d
    rw [show p₂ = p₁ from e₂'] at o
    have nu := ((l1 g b.r (b.B.up h)).1 uPrime2 hAsymp.symm x' hXMem).2.1
    have hOneLeZ2 := (sep x' hXMem p₁ c1.2.1).2 (orbit_hull_mono (Set.singleton_subset_iff.2 (((l1 g b.r _).2 _ _).2 nu).1) o)
    have hLe := (a.l.indepBound g b.r _ _ _ b.𝔲 _ _ _ s u q w.2.1 w.2.2.1).2.2.le ⟨w'.2.1, w.2.2.1.mem_lie_domain_iff_admissible.2 w'.2.2.1⟩
    have e2 := (minorDet3 g b.r b.B _ _ h l _ _ b.𝔲 _ _ _ x' s u q w).2.2 _ w'
    have e1 := (projected_comap_dim_and_locus (B := b.B.up h) a heights_statement_holds nu.1).2.2 _ hLe
    have dvd_of_hat_eq_zero := (sep x' hXMem _ ⟨w'.2.1.1, w'.2.2.2.1.1⟩).2 (mem_orbit_hull ⟨hLe, by
      have hBotLe : toGeometricPoint3 (b.B.up h) (MixedShimura2.modular_uniform_below_budget g uPrime2) ≤ ⊥ := fun c hc => b.B.sum_single_mul_eq.1 (((LieSubalgebra.mem_bot _).1
        (project_lift_le a (block_projection_mono ((vertical_le_kernel_and_valid a nu.1.2.1).1.trans block_kernel_eq_lift_bot.le) hc))).trans (map_zero _).symm)
      have hEq := sub_eq_zero.1 (real_span_bot.le (realSpan_le_realSpan_iff.2 hBotLe e1.2))
      rw [show (b.B.up h).flipFirstBlock (φ _) = (b.B.up h).flipFirstBlock x' from congrArg₂ (LinearGroup.prob e') hEq e2]
      exact ⟨nu.2.1, by simp⟩⟩)
    refine ⟨(γ, δ), (projectively_equivalent_trans dvd_of_hat_eq_zero hOneLeZ2 c c₀).trans ?_⟩
    rw [map_div₀]
    exact projectively_equivalent_trans c1.2.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩ c c₀
  · obtain ⟨hp, hp', x, c, x', d, q, w⟩ := r
    have theta_mem_projective_cone := hBoxRowSdEq p hp p' hp' x c x' d q w
    have y2 := (((L l x).2 w.1).2.2.2 _ ((L _ x).1 (ad b x (hFiberSpec b fb p hp x c).1)).1).2.2.1
    have hDimSplit := hConst x w.1 q
    exact (by omega : ∀ s s' k u m m', s' + k = s + u → k ≤ m → m = m' → u ≤ m' → s ≤ s' + (m' - u)) _ _ _ _ _ _ theta_mem_projective_cone y2 hDimSplit hFinrankLe
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 (hBaseData9.model.ne p' r.2.1)
    have := countable_kerFixedField (b'.θ S p')
    obtain ⟨K, K1, K2, hAlgebraic⟩ : ∃ K : Subfield ℂ, IsAlgClosed K ∧ MixedShimura2.kerFixedField AlgNumbers (b'.θ S p') ≤ K ∧ ∀ t ∈ K, IsAlgebraic (MixedShimura2.kerFixedField AlgNumbers (b'.θ S p')) t :=
      ⟨(algebraicClosure (MixedShimura2.kerFixedField AlgNumbers (b'.θ S p')) ℂ).toSubfield, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
        fun z q => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨z, q⟩ : MixedShimura2.kerFixedField AlgNumbers (b'.θ S p'))), fun _ q => mem_algebraicClosure_iff.1 q⟩
    have n0 := fb.model.ne p r.1
    have s0 := locus_irreducible_of_algClosed (S := fb.toFamily2) (K := K) a.G r.1
    have hLeK : AlgNumbers ≤ K := le_sup_left.trans K2
    have hRelAll : ∀ w ∈ fb.toFamily2.projectiveLocus K p, R w p' := fun w hw => by
      obtain ⟨𝓕, f1, f2⟩ := cl
      refine (Set.ext_iff.1 f2 (w, p')).2 ⟨⟨hw.1, r.2.1⟩, fun F hF => ?_⟩
      have z := ((Set.ext_iff.1 f2 (p, p')).1 r).2 F hF
      obtain ⟨j, P, hBounded, hFormula, rfl⟩ := f1 hF
      have ev : ∀ w, eval (b.θ S w) (bind₁ (fun i => MvPolynomial.X i.1 * C (embed2 (b'.θ S) k p' i.2)) P) =
          (b'.θ S p' k)⁻¹ ^ j * eval (fun i => b.θ S w i.1 * b'.θ S p' i.2) P := fun w => by
        rw [MixedShimura2.eval_bind, ← MixedShimura2.toFiltration_smul2 hBounded]
        congr 2; funext i; simp only [map_mul, eval_X, eval_C, embed2, Pi.smul_apply, smul_eq_mul]; ring
      have := hw.2 _ ⟨1 * j, _, hBounded.aeval _ fun i => (isHomogeneous_X ℂ i.1).mul (isHomogeneous_C _ _),
        MixedShimura2.over_bind (fun m => hLeK (hFormula m)) _ fun i => (MixedShimura2.over_X K _).mul (MixedShimura2.over_C (K2 (le_sup_right (a := AlgNumbers)
          (Subfield.subset_closure ⟨k, i.2, rfl⟩)))), rfl⟩ ((ev p).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev w).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hk))
    have hAl := al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
    have hCastVal := (w0 b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)).2
    have hMemOfRel : ∀ x z x', BoxRow l ambientLie t x x' → BoxRow l ambientLie t z x' → z ∈ pairedLocus l x := fun x z x' c d =>
      ⟨⟨d.1.1.1, by simpa using sub_mem c.2.1.2 d.2.1.2⟩, d.1.2.1, by simpa using sub_mem c.2.2.2.1.2 d.2.2.2.1.2⟩
    obtain ⟨_, ⟨x', d, x, ⟨q, w⟩, rfl⟩, hZEq⟩ := hCastVal _ {Z | ∃ x' ∈ levelOrbit (B := b.B.up h) M {p'}, ∃ x, (MixedShimura2.IsAdmissibleExtension 𝔮 x.1 ∧ BoxRow l ambientLie t x x') ∧ Z = levelOrbit M (pairedLocus l x)} s0
      ((Set.countable_range fun q : Siegel2.SubFamily (g + b.r) × IntGL b.B.E.n =>
        levelOrbit M {x | BoxRow l ambientLie t x (modularAction (B := b.B.up h) q.1 q.2 p')}).mono (by
          rintro _ ⟨_, ⟨γ, -, δ, -, p₀, e, rfl⟩, x, ⟨-, w⟩, rfl⟩
          rw [show p₀ = p' from e] at w
          exact ⟨(γ, δ), congrArg _ (Set.ext fun z => ⟨hMemOfRel x z _ w, w.move l1⟩)⟩))
      (by rintro _ ⟨_, -, x, w, rfl⟩; exact (hAl l x w.2.1 u).1.1) fun w hw => by
        obtain ⟨c1, -, x, c, x', d, q⟩ := hRelAll w hw
        obtain ⟨w₀, e, o, -⟩ := exists_mutual_orbit_mem a (Set.singleton_subset_iff.2 c1) c
        rw [show w₀ = w from e] at o
        exact ⟨_, ⟨x', d, x, q, rfl⟩, orbit_hull_mono (Set.singleton_subset_iff.2 ((L l x).2 q.2.1).1) o⟩
    obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero, -, hFifth, hZSpec⟩ := leftLeaf a x₀.lv trace_mul_neg l1 b.𝒟.symm h3 (fun l x u v => (hAl l x u v).1.1) (closed_set_dimension_axioms a.G fb.toFamily2).empty hCastVal
      w.1 u r.1 s0 (MixedShimura2.mem_own_locus _ _ r.1) hZEq (MixedShimura2.point_closure_subset_of_mem_closed (MixedShimura2.closed_of_coeff_set_subset hLeK (special_closure_closed (S := fb.toFamily2) a.G r.1)) (fb.spec.least p r.1).1.2)
    have theta_mem_projective_cone := hBoxRowSdEq p r.1 p' r.2.1 z dvd_of_hat_eq_zero x' d (hAdmissible _ _ q hOneLeZ2) (w.move l1 hOneLeZ2)
    have y2 := (hAl _ z hFifth (le_inf u le_sup_right)).2
    have hDimSplit := mono (S := fb.toFamily2) a.G hZSpec
    have hFamilyBound := (dim_locus_eq_trdeg (S := fb.toFamily2) (K := K) a.G a.k r.1).trans (((a.k.hRK _ _ _ _ _ n0 n0).2.2.2 K K2).2 hAlgebraic)
    exact (by omega : ∀ s s' k u d o e, s' + k = s + u → d + u = k → o ≤ d → o = e → s' + e ≤ s) _ _ _ _ _ _ _ theta_mem_projective_cone y2 hDimSplit hFamilyBound
end ShimuraComponentBounds
