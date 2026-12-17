/- Reading edition
Shows that the general type property descends from a larger field to a finitely generated
subfield along an embedding with matching transcendence degree, and assembles this into
the descent proposition from its inputs.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria
import P.AdditionalResults.P.PureTranscendentalGeneralTypeDescent
import P.AdditionalResults.A.AlgebraicExtensionJacobianComparison
import P.AdditionalResults.F.FinitelyGeneratedFieldDescent

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.LangFieldBounds
open IntermediateField Set Filter GT
open UniformBounds2.ValuationDescent2 (exists_transcendenceBasis2 vertexProduct)
variable {k F L K : Type} [Field k] [CharZero k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]

theorem fin (hDualDerivations : DualDerivationsAndJacobianChange) (hundred_le_lam : boundedCommonFieldExtension) (generalType_criterion_of_inputs : GeneralTypeOfHeightBounds) [FiniteDimensional k F] [Algebra K L] [IsScalarTower k K L] (f : FinitelyGeneratedExtension k K) (h : adjoin F (range (algebraMap K L)) = ⊤)
    (e : Algebra.trdeg F L = Algebra.trdeg k K) (g : GeneralType2 F L) : GeneralType2 k K := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨t, b⟩ := exists_transcendenceBasis2 f
  obtain ⟨D, hD, -⟩ := (hDualDerivations F L g.1 t _ (vertexProduct (j := IsScalarTower.toAlgHom k K L) h e b)).1
  obtain ⟨m, m0, a, a0, G⟩ := (hundred_le_lam F L g.1 t _ D hD t (algebraMap K L ∘ Subtype.val)).1 g
  obtain ⟨al, θ, χ, p, q⟩ := exists_primitive_integral_generator2 k h
  refine generalType_criterion_of_inputs k K L t Empty t (algebraMap K L ∘ Subtype.val) (fun i => (D i).restrictScalars k) Subtype.val m (fun _ => Empty.elim) a ⟨fg_top_of_finiteDimensional2 g.1, b.algebraMap_comp, hD.dual⟩
    b.isAlgebraic_field al m0 a0 (fun _ => ⟨θ, χ, p, fun O o _ => q O o⟩) fun O o => ?_
  have u : ht (algebraMap K L ∘ Empty.elim) O = 1 := max_eq_left (Finset.sup_le fun i _ => i.elim)
  simp only [u, Finset.prod_const_one, mul_one]
  exact G O ⟨o.1, algebraMap_mem_of_algebraic o.2⟩

theorem generalType_descends_of_frame (hDualDerivations : DualDerivationsAndJacobianChange) (hundred_le_lam : boundedCommonFieldExtension) (generalType_criterion_of_inputs : GeneralTypeOfHeightBounds) (general_type_pure_transcendental_descent : generalTypePureTranscendentalDescent) (j : K →ₐ[k] L) (hFinGenF2 : FinitelyGeneratedExtension k F) (f : FinitelyGeneratedExtension k K) (fr : GridBoundary F j) (g : GeneralType2 F L) : GeneralType2 k K := by
  obtain ⟨t, b⟩ := exists_transcendenceBasis2 hFinGenF2
  obtain ⟨F₁, n, s, s1, s2, _⟩ := embed2 hFinGenF2 b
  obtain ⟨u, c⟩ := exists_transcendenceBasis2 f
  obtain ⟨W, j₀, -, a1, a2, a3⟩ := sub2 j c (vertexProduct fr.1 fr.2 c).1 F₁
  have := charZero_of_injective_algebraMap (algebraMap k F₁).injective
  have h : adjoin F (range (algebraMap W L)) = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨j₀ a, a1 a⟩)))
  exact general_type_pure_transcendental_descent k F₁ W K j₀ n s s1 s2 f ⟨a2, a3⟩ (fin (k := F₁) (F := F) (L := L) (K := W) hDualDerivations hundred_le_lam generalType_criterion_of_inputs (fg_top_of_adjoin_range_eq_top a2 f) h (fr.2.trans a3.symm) g)

theorem descent_from_inputs_holds : UniformBounds2.GeneralTypeDescentReduction2 := by
  intro model cert left_supplement_of_base hundred_le_lam generalType_criterion_of_inputs general_type_pure_transcendental_descent k F L _ _ _ _ _ _ _ _ K _ _ j f fr g
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨u, c⟩ := exists_transcendenceBasis2 f
  have y := vertexProduct fr.1 fr.2 c
  obtain ⟨D, hD, -⟩ := (left_supplement_of_base F L g.1 u _ y).1
  obtain ⟨M, x, θ, e, N, hModel⟩ := model F L g.1 u _ D hD g
  obtain ⟨T, hT⟩ := id f
  obtain ⟨S, s1, s2, hSThird, hSFourth⟩ := ((eventually_all.2 fun i => eventually_mem_adjoin_finite k (a := x i) (fr.1.ge trivial)).and ((eventually_mem_adjoin_finite k (a := θ) (fr.1.ge trivial)).and
    (((eventually_all_finset T).2 fun t _ => eventually_mem_adjoin_finite k (a := j t) (hModel.top.ge trivial)).and (eventually_span_mul_le_over_finite k hModel.cert)))).exists
  have hAdjoin := fg_top_adjoin_finset (F := k) S
  generalize adjoin k (S : Set F) = F₀ at s1 s2 hSThird hSFourth hAdjoin
  obtain ⟨W, j₀, a0, a1, a2, a3⟩ := sub2 j c y.1 F₀
  obtain ⟨x, rfl⟩ : ∃ x₀ : Fin M → W, W.val ∘ x₀ = x := ⟨fun i => ⟨x i, a0.le (s1 i)⟩, rfl⟩
  obtain ⟨θ, rfl⟩ : ∃ wPoint2 : W, wPoint2.1 = θ := ⟨⟨θ, a0.le s2⟩, rfl⟩
  have := charZero_of_injective_algebraMap (algebraMap k F₀).injective
  have y₀ := vertexProduct a2 a3 c
  have f₀ := fg_top_of_adjoin_range_eq_top a2 f
  obtain ⟨D₀, h₀, -⟩ := (left_supplement_of_base F₀ W f₀ u _ y₀).1
  have r := AlgebraicExtensionComparison.upper_companion y₀ h₀.dual (D' := fun a => (D a).restrictScalars F₀) fun a b => (congrArg (D a) (a1 b)).trans (hD.dual a b)
  refine generalType_descends_of_frame (F := F₀) left_supplement_of_base hundred_le_lam generalType_criterion_of_inputs general_type_pure_transcendental_descent j₀ hAdjoin f ⟨a2, a3⟩ (cert F₀ W f₀ u _ D₀ h₀ M x θ e N ⟨fun a h => ?_,
    adjoin_range_restrict_eq_top W x (a0.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 (gen j hT _ hSThird)))), fun z => hModel.ne (congrArg Subtype.val z), hModel.pos, pull W hSFourth fun J => ?_⟩).1
  · obtain ⟨i, hi⟩ := hModel.mem (a := a.1) (h.imp (congrArg Subtype.val) fun ⟨i, hi⟩ => ⟨i, (a1 _).symm.trans (congrArg Subtype.val hi)⟩)
    exact ⟨i, Subtype.ext hi⟩
  · unfold wronskian9
    rw [AlgHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    cases a with
    | none => rfl
    | some a => exact (r a (x (J b))).symm
end UniformBounds2.LangFieldBounds
