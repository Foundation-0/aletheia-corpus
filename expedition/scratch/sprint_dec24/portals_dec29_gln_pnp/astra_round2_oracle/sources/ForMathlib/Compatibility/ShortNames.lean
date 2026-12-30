module

public import Mathlib
public import ForMathlib.Compatibility.Statements

public section

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.overlappingInstances false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

namespace MvPolynomial
export CompatibilityTheory.MvPolynomial (coeff_add coeff_zero)
end MvPolynomial

attribute [instance] Prop.linearOrder

attribute [simp] Finset.min_eq_top Nat.primeFactorsList_count_eq Representation.isTrivial_def
  mfderiv_eq_fderiv

@[expose] section
alias Action.actionPunitEquivalence := Action.actionPUnitEquivalence
alias Algebra.TensorProduct.mapOfCompatibleSMul' := Algebra.TensorProduct.mapOfCompatibleSMul
alias AlgebraicGeometry.IsEtale := AlgebraicGeometry.Etale
alias AlgebraicGeometry.IsSmooth := AlgebraicGeometry.Smooth
alias AlgebraicGeometry.IsSmoothOfRelativeDimension := AlgebraicGeometry.SmoothOfRelativeDimension
alias AlgebraicGeometry.Scheme.AffineZariskiSite.PreservesLocalization := CategoryTheory.NatTrans.Coequifibered
alias AlgebraicGeometry.Scheme.Cover.Hom.app := CategoryTheory.PreZeroHypercover.Hom.h₀
alias AlgebraicGeometry.Scheme.Cover.Hom.comp := CategoryTheory.PreZeroHypercover.Hom.comp
alias AlgebraicGeometry.Scheme.Cover.Hom.id := CategoryTheory.PreZeroHypercover.Hom.id
alias AlgebraicGeometry.Scheme.Cover.Hom.idx := CategoryTheory.PreZeroHypercover.Hom.s₀
alias AlgebraicGeometry.specPunitIsInitial := AlgebraicGeometry.specPUnitIsInitial
alias BilinForm.toMatrix := LinearMap.BilinForm.toMatrix
alias BilinForm.toMatrixAux := LinearMap.BilinForm.toMatrixAux
alias CategoryTheory.Functor.toPseudoFunctor := CategoryTheory.Functor.toPseudofunctor
alias CategoryTheory.Functor.toPseudoFunctor' := CategoryTheory.Functor.toPseudofunctor'
alias CategoryTheory.Limits.Fan.IsLimit.desc := CategoryTheory.Limits.Fan.IsLimit.lift
alias CategoryTheory.Limits.Types.isInitialPunit := CategoryTheory.Limits.Types.isInitialPEmpty
alias CategoryTheory.Limits.Types.isTerminalPunit := CategoryTheory.Limits.Types.isTerminalPUnit
alias CategoryTheory.asHom := TypeCat.ofHom
alias Complex.expPartialHomeomorph := Complex.expOpenPartialHomeomorph
alias ContinuousLinearMap.extendTo𝕜 := StrongDual.extendRCLike
alias ContinuousLinearMap.extendTo𝕜' := StrongDual.extendRCLike
alias ContinuousLinearMap.postcomp_uniformConvergenceCLM := ContinuousLinearMap.postcompUniformConvergenceCLM
alias ContinuousLinearMap.precomp_uniformConvergenceCLM := ContinuousLinearMap.precompUniformConvergenceCLM
alias EMetric.ball := Metric.eball
alias EMetric.hausdorffEdist := Metric.hausdorffEDist
alias EMetric.infEdist := Metric.infEDist
alias EisensteinSeries.eisensteinSeries_SIF := EisensteinSeries.eisensteinSeriesSIF
alias EmetricSpace.ofRiemannianMetric := EMetricSpace.ofRiemannianMetric
alias Finsupp.finsuppProdEquiv := Finsupp.curryEquiv
alias Finsupp.vaddAntidiagonal := Finset.VAddAntidiagonal
alias HomotopicalAlgebra.CofibrantObject.HoCat.toπCompToLocalizationIso := HomotopicalAlgebra.CofibrantObject.HoCat.toHoCatCompToLocalizationIso
alias Ideal.IsMinimalPrimaryDecomposition := Submodule.IsMinimalPrimaryDecomposition
alias IsContDiffImplicitAt.implicitFunction := ContDiffAt.implicitFunction
alias LinearMap.extendTo𝕜 := Module.Dual.extendRCLike
alias LinearMap.extendTo𝕜' := Module.Dual.extendRCLike
alias LinearOrderedField.inducedAddHom := ConditionallyCompleteLinearOrderedField.inducedAddHom
alias LinearOrderedField.inducedMap := ConditionallyCompleteLinearOrderedField.inducedMap
alias LinearOrderedField.inducedOrderRingHom := ConditionallyCompleteLinearOrderedField.inducedOrderRingHom
alias LinearOrderedField.inducedOrderRingIso := ConditionallyCompleteLinearOrderedField.inducedOrderRingIso
alias List.indexesOf := List.idxsOf
alias List.indexsValues := List.findIdxsValues
alias ModularForm.eisensteinSeries_MF := ModularForm.eisensteinSeriesMF
alias ModuleCat.Tilde.toOpen := AlgebraicGeometry.tilde.toOpen
alias ModuleCat.Tilde.toStalk := AlgebraicGeometry.tilde.toStalk
alias ModuleCat.tilde := AlgebraicGeometry.tilde
alias OreLocalization.oreSetOfCancelMonoidWithZero := OreLocalization.oreSetOfIsCancelMulZero
alias PrincipalSeg.pemptyToPunit := PrincipalSeg.pemptyToPUnit
alias PseudoEmetricSpace.ofEdistOfTopology := PseudoEMetricSpace.ofEDistOfTopology
alias PseudoEmetricSpace.ofRiemannianMetric := PseudoEMetricSpace.ofRiemannianMetric
alias RCLike.extendTo𝕜ₗ := StrongDual.extendRCLikeₗ
alias SchwartzMap.fourierTransformCLE := FourierTransform.fourierCLE
alias SimpleGraph.coloringOfIsEmpty := SimpleGraph.Coloring.ofIsEmpty
alias SimpleGraph.cycleGraph_EulerianCircuit := SimpleGraph.cycleGraph.cycle
alias TemperedDistribution.fourierTransformCLM := FourierTransform.fourierCLM
alias TemperedDistribution.fourierTransformInvCLM := FourierTransform.fourierInvCLM
alias TensorProduct.finsuppLeft' := TensorProduct.finsuppLeft
alias TensorProduct.finsuppScalarRight' := TensorProduct.finsuppScalarRight
alias TensorProduct.mapOfCompatibleSMul' := TensorProduct.mapOfCompatibleSMul
alias UniformEquiv.prodPunit := UniformEquiv.prodPUnit
alias freeCommRingPemptyEquivInt := freeCommRingPEmptyEquivInt
alias freeCommRingPunitEquivPolynomialInt := freeCommRingPUnitEquivPolynomialInt
alias freeRingPemptyEquivInt := freeRingPEmptyEquivInt
alias freeRingPunitEquivPolynomialInt := freeRingPUnitEquivPolynomialInt
alias postcomp_compactConvergenceCLM := ContinuousLinearMap.postcompCompactConvergenceCLM
alias precomp_compactConvergenceCLM := ContinuousLinearMap.precompCompactConvergenceCLM
end

theorem AbsolutelyContinuousOnInterval.uniformlyContinuousOn.{u_2} {F : Type u_2} [SeminormedAddCommGroup F] {a b : ℝ} {f : ℝ → F} (hf : AbsolutelyContinuousOnInterval f a b) : UniformContinuousOn f (Set.uIcc a b) := by
  apply _root_.AbsolutelyContinuousOnInterval.uniformContinuousOn <;> assumption

theorem AddCommGroup.modEq_iff_int_modEq {a b z : ℤ} : a ≡ b [PMOD z] ↔ a ≡ b [ZMOD z] := by
  apply _root_.AddCommGroup.modEq_iff_intModEq <;> assumption

protected theorem AddLeftCancelMonoid.add_eq_zero.{u} {α : Type u} [AddLeftCancelMonoid α] [Subsingleton (AddUnits α)] {a b : α} : a + b = (0 : α) ↔ a = (0 : α) ∧ b = (0 : α) := by
  intros; simpa using _root_.CharTwo.add_eq_zero ..

protected theorem AddLeftCancelMonoid.add_ne_zero.{u} {α : Type u} [AddLeftCancelMonoid α] [Subsingleton (AddUnits α)] {a b : α} : a + b ≠ (0 : α) ↔ a ≠ (0 : α) ∨ b ≠ (0 : α) := by
  apply _root_.add_ne_zero <;> assumption

protected theorem AddLeftCancelMonoid.eq_zero_of_add_left.{u} {α : Type u} [AddLeftCancelMonoid α] [Subsingleton (AddUnits α)] {a b : α} (h : a + b = (0 : α)) : b = (0 : α) := by
  intros; simp_all [_root_.IsFormallyReal.eq_zero_of_add_left]

protected theorem AddLeftCancelMonoid.eq_zero_of_add_right.{u} {α : Type u} [AddLeftCancelMonoid α] [Subsingleton (AddUnits α)] {a b : α} (h : a + b = (0 : α)) : a = (0 : α) := by
  intros; simp_all [_root_.IsFormallyReal.eq_zero_of_add_right]

theorem AddLeftCancelMonoid.to_faithfulVAdd_addOpposite.{u_3} {α : Type u_3} [AddLeftCancelMonoid α] : FaithfulVAdd αᵃᵒᵖ α := by
  infer_instance

protected theorem AddRightCancelMonoid.add_eq_zero.{u} {α : Type u} [AddRightCancelMonoid α] [Subsingleton (AddUnits α)] {a b : α} : a + b = (0 : α) ↔ a = (0 : α) ∧ b = (0 : α) := by
  intros; simpa using _root_.CharTwo.add_eq_zero ..

protected theorem AddRightCancelMonoid.add_ne_zero.{u} {α : Type u} [AddRightCancelMonoid α] [Subsingleton (AddUnits α)] {a b : α} : a + b ≠ (0 : α) ↔ a ≠ (0 : α) ∨ b ≠ (0 : α) := by
  apply _root_.add_ne_zero <;> assumption

protected theorem AddRightCancelMonoid.eq_zero_of_add_left.{u} {α : Type u} [AddRightCancelMonoid α] [Subsingleton (AddUnits α)] {a b : α} (h : a + b = (0 : α)) : b = (0 : α) := by
  intros; simp_all [_root_.IsFormallyReal.eq_zero_of_add_left]

protected theorem AddRightCancelMonoid.eq_zero_of_add_right.{u} {α : Type u} [AddRightCancelMonoid α] [Subsingleton (AddUnits α)] {a b : α} (h : a + b = (0 : α)) : a = (0 : α) := by
  intros; simp_all [_root_.IsFormallyReal.eq_zero_of_add_right]

theorem AddRightCancelMonoid.faithfulVAdd.{u_3} {α : Type u_3} [AddRightCancelMonoid α] : FaithfulVAdd α α := by
  infer_instance

protected theorem AddSemiconjBy.transitive.{u_1} {S : Type u_1} [AddSemigroup S] : IsTrans S fun (a b : S) => ∃ (c : S), AddSemiconjBy c a b := by
  apply _root_.AddSemiconjBy.isTrans <;> assumption

theorem AffineMap.vectorSpan_image_eq_submodule_map.{u_1, u_2, u_3, u_4, u_5} {k : Type u_1} {V₁ : Type u_2} {P₁ : Type u_3} {V₂ : Type u_4} {P₂ : Type u_5} [Ring k] [AddCommGroup V₁] [Module k V₁] [AddTorsor V₁ P₁] [AddCommGroup V₂] [Module k V₂] [AddTorsor V₂ P₂] (f : P₁ →ᵃ[k] P₂) {s : Set P₁} : Submodule.map (AffineMap.linear f) (vectorSpan k s) = vectorSpan k ((⇑f : P₁ → P₂) '' s) := by
  apply _root_.AffineMap.map_vectorSpan <;> assumption

theorem Algebra.instFormallyUnramifiedAtPrimeOfIsUnramifiedAtOfIsLiesOverAlgebra.{u_1, u_2} {R : Type u_1} {A : Type u_2} [CommRing R] [CommRing A] [Algebra R A] (p : Ideal R) [Ideal.IsPrime p] (q : Ideal A) [Ideal.IsPrime q] [Ideal.LiesOver q p] [Algebra.IsUnramifiedAt R q] [Algebra (Localization.AtPrime p) (Localization.AtPrime q)] [Localization.AtPrime.IsLiesOverAlgebra p q] : Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime q) := by
  intros; infer_instance

theorem AlgebraicGeometry.AffineSpace.instLocallyOfFinitePresentationOverSchemeInferInstanceOverClassOfFinite.{u} {n : Type u} (S : AlgebraicGeometry.Scheme) [Finite n] : AlgebraicGeometry.LocallyOfFinitePresentation (AlgebraicGeometry.AffineSpace n S ↘ S) := by
  intros; infer_instance

theorem AlgebraicGeometry.Flat.flat_of_affine_subset {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) [self : AlgebraicGeometry.Flat f] {U : AlgebraicGeometry.Scheme.Opens Y} : AlgebraicGeometry.IsAffineOpen U → ∀ {V : AlgebraicGeometry.Scheme.Opens X}, AlgebraicGeometry.IsAffineOpen V → ∀ (e : V ≤ CategoryTheory.Functor.obj (TopologicalSpace.Opens.map (AlgebraicGeometry.PresheafedSpace.Hom.base (AlgebraicGeometry.LocallyRingedSpace.Hom.toHom (AlgebraicGeometry.Scheme.Hom.toLRSHom' f)))) U), RingHom.Flat (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.appLE f U V e)) := by
  apply _root_.AlgebraicGeometry.Scheme.Hom.flat_appLE <;> assumption

theorem AlgebraicGeometry.FormallyUnramified.formallyUnramified_of_affine_subset {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) [self : AlgebraicGeometry.FormallyUnramified f] {U : AlgebraicGeometry.Scheme.Opens Y} : AlgebraicGeometry.IsAffineOpen U → ∀ {V : AlgebraicGeometry.Scheme.Opens X}, AlgebraicGeometry.IsAffineOpen V → ∀ (e : V ≤ CategoryTheory.Functor.obj (TopologicalSpace.Opens.map (AlgebraicGeometry.PresheafedSpace.Hom.base (AlgebraicGeometry.LocallyRingedSpace.Hom.toHom (AlgebraicGeometry.Scheme.Hom.toLRSHom' f)))) U), RingHom.FormallyUnramified (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.appLE f U V e)) := by
  apply _root_.AlgebraicGeometry.Scheme.Hom.formallyUnramified_appLE <;> assumption

theorem AlgebraicGeometry.IsClosedImmersion.base_closed {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) [self : AlgebraicGeometry.IsClosedImmersion f] : Topology.IsClosedEmbedding ⇑f := by
  apply _root_.AlgebraicGeometry.Scheme.Hom.isClosedEmbedding <;> assumption

theorem AlgebraicGeometry.IsLocallyArtinian.discreteTopology_of_isAffine {X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsLocallyArtinian X] : DiscreteTopology ↥X := by
  apply _root_.AlgebraicGeometry.IsLocallyArtinian.discreteTopology <;> assumption

theorem AlgebraicGeometry.IsPreimmersion.base_embedding {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) [self : AlgebraicGeometry.IsPreimmersion f] : Topology.IsEmbedding ⇑f := by
  apply _root_.AlgebraicGeometry.Scheme.Hom.isEmbedding <;> assumption

theorem AlgebraicGeometry.IsSeparated.diagonal_isClosedImmersion {X Y : AlgebraicGeometry.Scheme} {f : X ⟶ Y} [self : AlgebraicGeometry.IsSeparated f] : AlgebraicGeometry.IsClosedImmersion (CategoryTheory.Limits.pullback.diagonal f) := by
  intros; infer_instance

theorem AlgebraicGeometry.LocallyOfFinitePresentation.finitePresentation_of_affine_subset {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) [self : AlgebraicGeometry.LocallyOfFinitePresentation f] {U : AlgebraicGeometry.Scheme.Opens Y} : AlgebraicGeometry.IsAffineOpen U → ∀ {V : AlgebraicGeometry.Scheme.Opens X}, AlgebraicGeometry.IsAffineOpen V → ∀ (e : V ≤ CategoryTheory.Functor.obj (TopologicalSpace.Opens.map (AlgebraicGeometry.PresheafedSpace.Hom.base (AlgebraicGeometry.LocallyRingedSpace.Hom.toHom (AlgebraicGeometry.Scheme.Hom.toLRSHom' f)))) U), RingHom.FinitePresentation (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.appLE f U V e)) := by
  apply _root_.AlgebraicGeometry.Scheme.Hom.finitePresentation_appLE <;> assumption

theorem AlgebraicGeometry.LocallyOfFiniteType.finiteType_of_affine_subset {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) [self : AlgebraicGeometry.LocallyOfFiniteType f] {U : AlgebraicGeometry.Scheme.Opens Y} : AlgebraicGeometry.IsAffineOpen U → ∀ {V : AlgebraicGeometry.Scheme.Opens X}, AlgebraicGeometry.IsAffineOpen V → ∀ (e : V ≤ CategoryTheory.Functor.obj (TopologicalSpace.Opens.map (AlgebraicGeometry.PresheafedSpace.Hom.base (AlgebraicGeometry.LocallyRingedSpace.Hom.toHom (AlgebraicGeometry.Scheme.Hom.toLRSHom' f)))) U), RingHom.FiniteType (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.appLE f U V e)) := by
  apply _root_.AlgebraicGeometry.Scheme.Hom.finiteType_appLE <;> assumption

theorem AlgebraicGeometry.LocallyQuasiFinite.of_isFinite_fiberToSpecResidueField {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) (hf : ∀ (x : ↥Y), AlgebraicGeometry.LocallyQuasiFinite (AlgebraicGeometry.Scheme.Hom.fiberToSpecResidueField f x)) : AlgebraicGeometry.LocallyQuasiFinite f := by
  apply _root_.AlgebraicGeometry.LocallyQuasiFinite.of_fiberToSpecResidueField <;> assumption

theorem AlgebraicGeometry.QuasiCompact.isCompact_preimage_singleton {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) [AlgebraicGeometry.QuasiCompact f] (y : ↥Y) : IsCompact (⇑f ⁻¹' {y}) := by
  apply _root_.AlgebraicGeometry.Scheme.Hom.isCompact_preimage_singleton <;> assumption

theorem AlgebraicGeometry.Scheme.Cover.Hom.w.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {S : C} {E : CategoryTheory.PreZeroHypercover S} {F : CategoryTheory.PreZeroHypercover S} (self : CategoryTheory.PreZeroHypercover.Hom E F) (i : CategoryTheory.PreZeroHypercover.I₀ E) : CategoryTheory.CategoryStruct.comp (CategoryTheory.PreZeroHypercover.Hom.h₀ self i) (CategoryTheory.PreZeroHypercover.f F (CategoryTheory.PreZeroHypercover.Hom.s₀ self i)) = CategoryTheory.PreZeroHypercover.f E i := by
  apply _root_.CategoryTheory.PreZeroHypercover.Hom.w₀ <;> assumption

theorem AlgebraicGeometry.Scheme.Cover.id_app.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {S : C} (E : CategoryTheory.PreZeroHypercover S) (x__ : CategoryTheory.PreZeroHypercover.I₀ E) : CategoryTheory.PreZeroHypercover.Hom.h₀ (CategoryTheory.CategoryStruct.id E) x__ = CategoryTheory.CategoryStruct.id (CategoryTheory.PreZeroHypercover.X E x__) := by
  apply _root_.CategoryTheory.PreZeroHypercover.id_h₀ <;> assumption

theorem AlgebraicGeometry.Scheme.Cover.id_idx_apply.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {S : C} (E : CategoryTheory.PreZeroHypercover S) (a : CategoryTheory.PreZeroHypercover.I₀ E) : CategoryTheory.PreZeroHypercover.Hom.s₀ (CategoryTheory.CategoryStruct.id E) a = a := by
  apply _root_.CategoryTheory.PreZeroHypercover.id_s₀ <;> assumption

theorem AlgebraicGeometry.Scheme.Hom.preservesLocalization_normalizationDiagramMap {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiSeparated f] : CategoryTheory.NatTrans.Coequifibered (CategoryTheory.Functor.whiskerLeft (CategoryTheory.Functor.op (AlgebraicGeometry.Scheme.AffineZariskiSite.toOpensFunctor Y)) (AlgebraicGeometry.Scheme.Hom.normalizationDiagramMap f)) := by
  apply _root_.AlgebraicGeometry.Scheme.Hom.coequifibered_normalizationDiagramMap <;> assumption

theorem AlgebraicGeometry.Scheme.Spec_fromSpecStalk (R : CommRingCat) (x : ↥(AlgebraicGeometry.Spec R)) : AlgebraicGeometry.Scheme.fromSpecStalk (AlgebraicGeometry.Spec R) x = AlgebraicGeometry.Spec.map (CategoryTheory.CategoryStruct.comp (CategoryTheory.Iso.inv (AlgebraicGeometry.Scheme.ΓSpecIso R)) (TopCat.Presheaf.germ (AlgebraicGeometry.PresheafedSpace.presheaf (AlgebraicGeometry.SheafedSpace.toPresheafedSpace (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace (AlgebraicGeometry.Scheme.toLocallyRingedSpace (AlgebraicGeometry.Spec R))))) ⊤ x trivial)) := by
  apply _root_.AlgebraicGeometry.Spec.fromSpecStalk_eq <;> assumption

theorem AlgebraicGeometry.Scheme.Spec_fromSpecStalk'.{u_1} (R : CommRingCat) (x : ↥(AlgebraicGeometry.Spec R)) : AlgebraicGeometry.Scheme.fromSpecStalk (AlgebraicGeometry.Spec R) x = AlgebraicGeometry.Spec.map (AlgebraicGeometry.StructureSheaf.toStalk (↑R : Type u_1) x) := by
  apply _root_.AlgebraicGeometry.Spec.fromSpecStalk_eq' <;> assumption

theorem AlgebraicGeometry.Scheme.preservesLocalization_toOpensFunctor.{v_1, u_1, v_2, u_3} {J : Type u_1} {C : Type u_3} [CategoryTheory.Category.{v_1, u_1} J] [CategoryTheory.Category.{v_2, u_3} C] {F G : CategoryTheory.Functor J C} (α : F ⟶ G) [CategoryTheory.IsIso α] : CategoryTheory.NatTrans.Coequifibered α := by
  apply _root_.CategoryTheory.NatTrans.Coequifibered.of_isIso <;> assumption

theorem AlgebraicGeometry.StructureSheaf.toOpen_germ.{u} {R : Type u} [CommRing R] (U : TopologicalSpace.Opens (↑(AlgebraicGeometry.PrimeSpectrum.Top R) : Type u)) (x : (↑(AlgebraicGeometry.PrimeSpectrum.Top R) : Type u)) (hxU : x ∈ U) : CategoryTheory.CategoryStruct.comp (CommRingCat.ofHom (Algebra.algebraMap R (CategoryTheory.Functor.obj (CategoryTheory.ObjectProperty.FullSubcategory.obj (AlgebraicGeometry.structureSheafInType R R)) (Opposite.op U)))) (TopCat.Presheaf.germ (AlgebraicGeometry.structurePresheafInCommRingCat R) U x hxU) = AlgebraicGeometry.StructureSheaf.toStalk R x := by
  apply _root_.AlgebraicGeometry.StructureSheaf.algebraMap_germ <;> assumption

theorem AlgebraicGeometry.StructureSheaf.toOpen_res.{u} (R : Type u) [CommRing R] (U V : (TopologicalSpace.Opens (↑(AlgebraicGeometry.PrimeSpectrum.Top R) : Type u))ᵒᵖ) (i : V ⟶ U) : CategoryTheory.CategoryStruct.comp (CommRingCat.ofHom (Algebra.algebraMap R (CategoryTheory.Functor.obj (CategoryTheory.ObjectProperty.FullSubcategory.obj (AlgebraicGeometry.structureSheafInType R R)) V))) (CategoryTheory.Functor.map (CategoryTheory.ObjectProperty.FullSubcategory.obj (AlgebraicGeometry.Spec.structureSheaf R)) i) = CommRingCat.ofHom (Algebra.algebraMap R (CategoryTheory.Functor.obj (CategoryTheory.ObjectProperty.FullSubcategory.obj (AlgebraicGeometry.structureSheafInType R R)) U)) := by
  apply _root_.AlgebraicGeometry.StructureSheaf.algebraMap_self_map <;> assumption

theorem AlgebraicGeometry.SurjectiveOnStalks.surj_on_stalks.{u} {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) [self : AlgebraicGeometry.SurjectiveOnStalks f] (x : ↥X) : Function.Surjective (⇑(CategoryTheory.ConcreteCategory.hom (AlgebraicGeometry.Scheme.Hom.stalkMap f x)) : (↑(TopCat.Presheaf.stalk (AlgebraicGeometry.PresheafedSpace.presheaf (AlgebraicGeometry.SheafedSpace.toPresheafedSpace (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace (AlgebraicGeometry.Scheme.toLocallyRingedSpace Y)))) (f x)) : Type u) → (↑(TopCat.Presheaf.stalk (AlgebraicGeometry.PresheafedSpace.presheaf (AlgebraicGeometry.SheafedSpace.toPresheafedSpace (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace (AlgebraicGeometry.Scheme.toLocallyRingedSpace X)))) x) : Type u)) := by
  apply _root_.AlgebraicGeometry.Scheme.Hom.stalkMap_surjective <;> assumption

theorem AlgebraicGeometry.UniversallyClosed.out {X Y : AlgebraicGeometry.Scheme} {f : X ⟶ Y} [self : AlgebraicGeometry.UniversallyClosed f] : CategoryTheory.MorphismProperty.universally (AlgebraicGeometry.topologically @IsClosedMap) f := by
  apply _root_.AlgebraicGeometry.UniversallyClosed.universally_isClosedMap <;> assumption

theorem AlgebraicGeometry.UniversallyOpen.out {X Y : AlgebraicGeometry.Scheme} {f : X ⟶ Y} [self : AlgebraicGeometry.UniversallyOpen f] : CategoryTheory.MorphismProperty.universally (AlgebraicGeometry.topologically @IsOpenMap) f := by
  apply _root_.AlgebraicGeometry.UniversallyOpen.universally_isOpenMap <;> assumption

theorem AlgebraicGeometry.instAdditiveModuleCatCarrierModulesSpecOfFunctor {R : CommRingCat} : CategoryTheory.Functor.Additive (AlgebraicGeometry.tilde.functor R) := by
  intros; infer_instance

theorem AlgebraicGeometry.instFaithfulModuleCatCarrierModulesSpecOfFunctor {R : CommRingCat} : CategoryTheory.Functor.Faithful (AlgebraicGeometry.tilde.functor R) := by
  intros; infer_instance

theorem AlgebraicGeometry.instFullModuleCatCarrierModulesSpecOfFunctor {R : CommRingCat} : CategoryTheory.Functor.Full (AlgebraicGeometry.tilde.functor R) := by
  intros; infer_instance

theorem AlgebraicGeometry.instIsIsoModulesSpecOfCarrierFromTildeΓUnitOpensCarrierCarrierCommRingCatRingCatSheaf {R : CommRingCat} : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Modules.fromTildeΓ (SheafOfModules.unit (AlgebraicGeometry.Scheme.ringCatSheaf (AlgebraicGeometry.Spec R)))) := by
  intros; infer_instance

theorem AlgebraicGeometry.instIsLeftAdjointModuleCatCarrierModulesSpecOfFunctor {R : CommRingCat} : CategoryTheory.Functor.IsLeftAdjoint (AlgebraicGeometry.tilde.functor R) := by
  intros; infer_instance

theorem AlgebraicGeometry.isOpenImmersion_iff_stalk {X Y : AlgebraicGeometry.Scheme} {f : X ⟶ Y} : AlgebraicGeometry.IsOpenImmersion f ↔ Topology.IsOpenEmbedding ⇑f ∧ ∀ (x : ↥X), CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x) := by
  apply _root_.AlgebraicGeometry.IsOpenImmersion.iff_isIso_stalkMap <;> assumption

theorem AlgebraicGeometry.isSmoothOfRelativeDimension_isStableUnderBaseChange (n : ℕ) : CategoryTheory.MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.SmoothOfRelativeDimension n) := by
  apply _root_.AlgebraicGeometry.smoothOfRelativeDimension_isStableUnderBaseChange <;> assumption

theorem AlgebraicGeometry.isSmooth_isStableUnderBaseChange : CategoryTheory.MorphismProperty.IsStableUnderBaseChange @AlgebraicGeometry.Smooth := by
  apply _root_.AlgebraicGeometry.smooth_isStableUnderBaseChange <;> assumption

theorem AnalyticAt.comp'.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} {E : Type u_2} {F : Type u_3} {G : Type u_4} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {g : F → G} {f : E → F} {x : E} (hg : AnalyticAt 𝕜 g (f x)) (hf : AnalyticAt 𝕜 f x) : AnalyticAt 𝕜 (fun (x : E) => g (f x)) x := by
  apply _root_.AnalyticAt.fun_comp <;> assumption

theorem Array.eraseP_toArray.{u_1} {α : Type u_1} {as : List α} {p : α → Bool} : Array.eraseP (List.toArray as) p = List.toArray (List.eraseP p as) := by
  apply _root_.List.eraseP_toArray <;> assumption

theorem Array.erase_toArray.{u_1} {α : Type u_1} [BEq α] {as : List α} {a : α} : Array.erase (List.toArray as) a = List.toArray (List.erase as a) := by
  apply _root_.List.erase_toArray <;> assumption

theorem Array.pairwise_iff_get.{u_1} {α : Type u_1} {R : α → α → Prop} {as : Array α} : Array.Pairwise R as ↔ ∀ (i j : ℕ) (x : i < Array.size as) (x_1 : j < Array.size as), i < j → R as[i] as[j] := by
  apply _root_.Array.pairwise_iff_getElem <;> assumption

theorem Associated.instIsTrans.{u_1} {M : Type u_1} [Monoid M] : IsTrans M Associated := by
  intros; infer_instance

theorem Asymptotics.isBigOTVS.isBigO.{u_1, u_3, u_4, u_5} {α : Type u_1} {𝕜 : Type u_3} {E : Type u_4} {F : Type u_5} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] {f : α → E} {g : α → F} {l : Filter α} : f =O[𝕜; l] g → f =O[l] g := by
  apply _root_.Asymptotics.IsBigOTVS.isBigO <;> assumption

theorem Asymptotics.isEquivalent_of_tendsto_one'.{u_1, u_2} {α : Type u_1} {β : Type u_2} [NormedField β] {u v : α → β} {l : Filter α} (huv : Filter.Tendsto (u / v) l (nhds (1 : β))) : Asymptotics.IsEquivalent l u v := by
  apply _root_.Asymptotics.isEquivalent_of_tendsto_one <;> assumption

theorem BialgHom.End_toSemigroup_toMul_mul.{u_1, u_2} {R : Type u_1} {A : Type u_2} [CommSemiring R] [Semiring A] [Algebra R A] [CoalgebraStruct R A] (φ₁ φ₂ : A →ₐc[R] A) : φ₁ * φ₂ = BialgHom.comp φ₁ φ₂ := by
  intros; rfl

theorem BilinForm.apply_eq_dotProduct_toMatrix_mulVec.{u_1, u_2, u_5} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} [Fintype n] [DecidableEq n] (b : Module.Basis n R₁ M₁) (B : LinearMap.BilinForm R₁ M₁) (x y : M₁) : ((B : M₁ → M₁ →ₗ[R₁] R₁) x : M₁ → R₁) y = (⇑((Module.Basis.repr b : M₁ → n →₀ R₁) x) : n → R₁) ⬝ᵥ Matrix.mulVec ((LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) B) (⇑((Module.Basis.repr b : M₁ → n →₀ R₁) y) : n → R₁) := by
  apply _root_.LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec <;> assumption

theorem BilinForm.dotProduct_toMatrix_mulVec.{u_1, u_2, u_5} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} [Fintype n] [DecidableEq n] (b : Module.Basis n R₁ M₁) (B : LinearMap.BilinForm R₁ M₁) (x y : n → R₁) : x ⬝ᵥ Matrix.mulVec ((LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) B) y = ((B : M₁ → M₁ →ₗ[R₁] R₁) ((LinearEquiv.symm (Module.Basis.equivFun b) : (n → R₁) → M₁) x) : M₁ → R₁) ((LinearEquiv.symm (Module.Basis.equivFun b) : (n → R₁) → M₁) y) := by
  apply _root_.LinearMap.BilinForm.dotProduct_toMatrix_mulVec <;> assumption

theorem BilinForm.mul_toMatrix.{u_1, u_2, u_5} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} [Fintype n] [DecidableEq n] (b : Module.Basis n R₁ M₁) (B : LinearMap.BilinForm R₁ M₁) (M : Matrix n n R₁) : M * (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) B = (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) (LinearMap.BilinForm.compLeft B ((Matrix.toLin b b : Matrix n n R₁ → M₁ →ₗ[R₁] M₁) (Matrix.transpose M))) := by
  apply _root_.LinearMap.BilinForm.mul_toMatrix <;> assumption

theorem BilinForm.mul_toMatrix_mul.{u_1, u_2, u_5, u_6, u_7} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} {o : Type u_6} [Fintype n] [Fintype o] [DecidableEq n] (b : Module.Basis n R₁ M₁) {M₂' : Type u_7} [AddCommMonoid M₂'] [Module R₁ M₂'] (c : Module.Basis o R₁ M₂') [DecidableEq o] (B : LinearMap.BilinForm R₁ M₁) (M : Matrix o n R₁) (N : Matrix n o R₁) : M * (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) B * N = (LinearMap.BilinForm.toMatrix c : LinearMap.BilinForm R₁ M₂' → Matrix o o R₁) (LinearMap.BilinForm.comp B ((Matrix.toLin c b : Matrix n o R₁ → M₂' →ₗ[R₁] M₁) (Matrix.transpose M)) ((Matrix.toLin c b : Matrix n o R₁ → M₂' →ₗ[R₁] M₁) N)) := by
  apply _root_.LinearMap.BilinForm.mul_toMatrix_mul <;> assumption

theorem BilinForm.toMatrix_apply.{u_1, u_2, u_5} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} [Fintype n] [DecidableEq n] (b : Module.Basis n R₁ M₁) (B : LinearMap.BilinForm R₁ M₁) (i j : n) : (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) B i j = ((B : M₁ → M₁ →ₗ[R₁] R₁) ((b : n → M₁) i) : M₁ → R₁) ((b : n → M₁) j) := by
  apply _root_.LinearMap.BilinForm.toMatrix_apply <;> assumption

theorem BilinForm.toMatrix_basisFun.{u_1, u_5} {R₁ : Type u_1} [CommSemiring R₁] {n : Type u_5} [Fintype n] [DecidableEq n] : LinearMap.BilinForm.toMatrix (Pi.basisFun R₁ n) = LinearMap.BilinForm.toMatrix' := by
  apply _root_.LinearMap.BilinForm.toMatrix_basisFun <;> assumption

theorem BilinForm.toMatrix_comp.{u_1, u_2, u_5, u_6, u_7} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} {o : Type u_6} [Fintype n] [Fintype o] [DecidableEq n] (b : Module.Basis n R₁ M₁) {M₂' : Type u_7} [AddCommMonoid M₂'] [Module R₁ M₂'] (c : Module.Basis o R₁ M₂') [DecidableEq o] (B : LinearMap.BilinForm R₁ M₁) (l r : M₂' →ₗ[R₁] M₁) : (LinearMap.BilinForm.toMatrix c : LinearMap.BilinForm R₁ M₂' → Matrix o o R₁) (LinearMap.BilinForm.comp B l r) = Matrix.transpose ((LinearMap.toMatrix c b : (M₂' →ₗ[R₁] M₁) → Matrix n o R₁) l) * (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) B * (LinearMap.toMatrix c b : (M₂' →ₗ[R₁] M₁) → Matrix n o R₁) r := by
  apply _root_.LinearMap.BilinForm.toMatrix_comp <;> assumption

theorem BilinForm.toMatrix_compLeft.{u_1, u_2, u_5} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} [Fintype n] [DecidableEq n] (b : Module.Basis n R₁ M₁) (B : LinearMap.BilinForm R₁ M₁) (f : M₁ →ₗ[R₁] M₁) : (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) (LinearMap.BilinForm.compLeft B f) = Matrix.transpose ((LinearMap.toMatrix b b : (M₁ →ₗ[R₁] M₁) → Matrix n n R₁) f) * (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) B := by
  apply _root_.LinearMap.BilinForm.toMatrix_compLeft <;> assumption

theorem BilinForm.toMatrix_compRight.{u_1, u_2, u_5} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} [Fintype n] [DecidableEq n] (b : Module.Basis n R₁ M₁) (B : LinearMap.BilinForm R₁ M₁) (f : M₁ →ₗ[R₁] M₁) : (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) (LinearMap.BilinForm.compRight B f) = (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) B * (LinearMap.toMatrix b b : (M₁ →ₗ[R₁] M₁) → Matrix n n R₁) f := by
  apply _root_.LinearMap.BilinForm.toMatrix_compRight <;> assumption

theorem BilinForm.toMatrix_mul.{u_1, u_2, u_5} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} [Fintype n] [DecidableEq n] (b : Module.Basis n R₁ M₁) (B : LinearMap.BilinForm R₁ M₁) (M : Matrix n n R₁) : (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) B * M = (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) (LinearMap.BilinForm.compRight B ((Matrix.toLin b b : Matrix n n R₁ → M₁ →ₗ[R₁] M₁) M)) := by
  apply _root_.LinearMap.BilinForm.toMatrix_mul <;> assumption

theorem BilinForm.toMatrix_mul_basis_toMatrix.{u_1, u_2, u_5, u_6} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} {o : Type u_6} [Fintype n] [Fintype o] [DecidableEq n] (b : Module.Basis n R₁ M₁) [DecidableEq o] (c : Module.Basis o R₁ M₁) (B : LinearMap.BilinForm R₁ M₁) : Matrix.transpose (Module.Basis.toMatrix b (⇑c : o → M₁)) * (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) B * Module.Basis.toMatrix b (⇑c : o → M₁) = (LinearMap.BilinForm.toMatrix c : LinearMap.BilinForm R₁ M₁ → Matrix o o R₁) B := by
  apply _root_.LinearMap.BilinForm.toMatrix_mul_basis_toMatrix <;> assumption

theorem BilinForm.toMatrix_symm.{u_1, u_2, u_5} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} [Fintype n] [DecidableEq n] (b : Module.Basis n R₁ M₁) : LinearEquiv.symm (LinearMap.BilinForm.toMatrix b) = Matrix.toBilin b := by
  apply _root_.LinearMap.BilinForm.toMatrix_symm <;> assumption

theorem BilinForm.toMatrix_toBilin.{u_1, u_2, u_5} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} [Fintype n] [DecidableEq n] (b : Module.Basis n R₁ M₁) (M : Matrix n n R₁) : (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) ((Matrix.toBilin b : Matrix n n R₁ → LinearMap.BilinForm R₁ M₁) M) = M := by
  apply _root_.LinearMap.BilinForm.toMatrix_toBilin <;> assumption

theorem BilinearForm.toMatrixAux_eq.{u_1, u_2, u_5} {R₁ : Type u_1} {M₁ : Type u_2} [CommSemiring R₁] [AddCommMonoid M₁] [Module R₁ M₁] {n : Type u_5} [Fintype n] [DecidableEq n] (b : Module.Basis n R₁ M₁) (B : LinearMap.BilinForm R₁ M₁) : (LinearMap.BilinForm.toMatrixAux (⇑b : n → M₁) : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) B = (LinearMap.BilinForm.toMatrix b : LinearMap.BilinForm R₁ M₁ → Matrix n n R₁) B := by
  apply _root_.LinearMap.BilinForm.toMatrixAux_eq <;> assumption

theorem BitVec.getLsb'_ofFnBE {n : ℕ} (f : Fin n → Bool) (i : Fin n) : BitVec.getLsb (BitVec.ofFnBE f) i = f (Fin.rev i) := by
  apply _root_.BitVec.getLsb_ofFnBE <;> assumption

theorem BitVec.getLsb'_ofFnLE {n : ℕ} (f : Fin n → Bool) (i : Fin n) : BitVec.getLsb (BitVec.ofFnLE f) i = f i := by
  apply _root_.BitVec.getLsb_ofFnLE <;> assumption

theorem BitVec.getMsb'_ofFnBE {n : ℕ} (f : Fin n → Bool) (i : Fin n) : BitVec.getMsb (BitVec.ofFnBE f) i = f i := by
  apply _root_.BitVec.getMsb_ofFnBE <;> assumption

theorem BitVec.getMsb'_ofFnLE {n : ℕ} (f : Fin n → Bool) (i : Fin n) : BitVec.getMsb (BitVec.ofFnLE f) i = f (Fin.rev i) := by
  apply _root_.BitVec.getMsb_ofFnLE <;> assumption

theorem Bool.and'_eq_and (a b : Bool) : Bool.and' a b = (a && b) := by
  intros; rfl

theorem Bool.not'_eq_not (a : Bool) : Bool.not' a = !a := by
  intros; rfl

theorem Bool.or'_eq_or (a b : Bool) : Bool.or' a b = (a || b) := by
  intros; rfl

theorem Cardinal.instWellFoundedLT.{u} : WellFoundedLT Cardinal.{u} := by
  intros; infer_instance

theorem Cardinal.le_range_of_union_finset_eq_top.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Infinite β] (f : α → Finset β) (w : ⋃ (a : α), (↑(f a) : Set β) = Set.univ) : Cardinal.mk β ≤ Cardinal.mk (↑(Set.range f) : Type u_2) := by
  apply _root_.Cardinal.le_range_of_union_finset_eq_univ <;> assumption

theorem Cardinal.mk_emptyCollection_iff.{u} {α : Type u} {s : Set α} : Cardinal.mk (↑s : Type u) = (0 : Cardinal.{u}) ↔ s = ∅ := by
  apply _root_.Cardinal.mk_set_eq_zero_iff <;> assumption

theorem Cardinal.mk_iUnion_Ordinal_le_of_le.{u_1} {β : Type u_1} {o : Ordinal.{u_1}} {c : Cardinal.{u_1}} (ho : Ordinal.card o ≤ c) (hc : Cardinal.aleph0 ≤ c) (A : Ordinal.{u_1} → Set β) (hA : ∀ j < o, Cardinal.mk (↑(A j) : Type u_1) ≤ c) : Cardinal.mk (↑(⋃ (j : Ordinal.{u_1}), ⋃ (_ : j < o), A j) : Type u_1) ≤ c := by
  apply _root_.Cardinal.mk_biUnion_le_of_le <;> assumption

theorem Cardinal.mk_iUnion_Ordinal_lift_le_of_le.{u, v} {β : Type v} {o : Ordinal.{u}} {c : Cardinal.{v}} (ho : Cardinal.lift.{v, u} (Ordinal.card o) ≤ Cardinal.lift.{u, v} c) (hc : Cardinal.aleph0 ≤ c) (A : Ordinal.{u} → Set β) (hA : ∀ j < o, Cardinal.mk (↑(A j) : Type v) ≤ c) : Cardinal.mk (↑(⋃ (j : Ordinal.{u}), ⋃ (_ : j < o), A j) : Type v) ≤ c := by
  apply _root_.Cardinal.mk_biUnion_le_of_le_lift <;> assumption

theorem Cardinal.natCast_eq_toENat_iff.{u_3} {n : ℕ} {c : Cardinal.{u_3}} : (↑n : ℕ∞) = (Cardinal.toENat : Cardinal.{u_3} → ℕ∞) c ↔ (↑n : Cardinal.{u_3}) = c := by
  apply _root_.Cardinal.natCast_eq_toENat <;> assumption

theorem Cardinal.natCast_le_toENat_iff.{u_3} {n : ℕ} {c : Cardinal.{u_3}} : (↑n : ℕ∞) ≤ (Cardinal.toENat : Cardinal.{u_3} → ℕ∞) c ↔ (↑n : Cardinal.{u_3}) ≤ c := by
  apply _root_.Cardinal.natCast_le_toENat <;> assumption

theorem Cardinal.natCast_lt_toENat_iff.{u_3} {n : ℕ} {c : Cardinal.{u_3}} : (↑n : ℕ∞) < (Cardinal.toENat : Cardinal.{u_3} → ℕ∞) c ↔ (↑n : Cardinal.{u_3}) < c := by
  apply _root_.Cardinal.natCast_lt_toENat <;> assumption

theorem Cardinal.ord_nat.{u_1} (n : ℕ) : Cardinal.ord (↑n : Cardinal.{u_1}) = (↑n : Ordinal.{u_1}) := by
  apply _root_.Cardinal.ord_natCast <;> assumption

theorem Cardinal.three_le.{u_1} {α : Type u_1} (h : (3 : Cardinal.{u_1}) ≤ Cardinal.mk α) (x y : α) : ∃ (z : α), z ≠ x ∧ z ≠ y := by
  apply _root_.Cardinal.exists_ne_ne_of_three_le <;> assumption

theorem Cardinal.toENat_eq_nat.{u} {c : Cardinal.{u}} {n : ℕ} : (Cardinal.toENat : Cardinal.{u} → ℕ∞) c = (↑n : ℕ∞) ↔ c = (↑n : Cardinal.{u}) := by
  apply _root_.Cardinal.toENat_eq_natCast <;> assumption

theorem Cardinal.toENat_eq_natCast_iff.{u_3} {c : Cardinal.{u_3}} {n : ℕ} : (Cardinal.toENat : Cardinal.{u_3} → ℕ∞) c = (↑n : ℕ∞) ↔ c = (↑n : Cardinal.{u_3}) := by
  apply _root_.Cardinal.toENat_eq_natCast <;> assumption

theorem Cardinal.toENat_le_nat.{u} {c : Cardinal.{u}} {n : ℕ} : (Cardinal.toENat : Cardinal.{u} → ℕ∞) c ≤ (↑n : ℕ∞) ↔ c ≤ (↑n : Cardinal.{u}) := by
  apply _root_.Cardinal.toENat_le_natCast <;> assumption

theorem Cardinal.toENat_le_natCast_iff.{u_3} {c : Cardinal.{u_3}} {n : ℕ} : (Cardinal.toENat : Cardinal.{u_3} → ℕ∞) c ≤ (↑n : ℕ∞) ↔ c ≤ (↑n : Cardinal.{u_3}) := by
  apply _root_.Cardinal.toENat_le_natCast <;> assumption

theorem Cardinal.toENat_lt_natCast_iff.{u_3} {n : ℕ} {c : Cardinal.{u_3}} : (Cardinal.toENat : Cardinal.{u_3} → ℕ∞) c < (↑n : ℕ∞) ↔ c < (↑n : Cardinal.{u_3}) := by
  apply _root_.Cardinal.toENat_lt_natCast <;> assumption

theorem Cardinal.unbounded_of_unbounded_iUnion.{u_1} {α ι : Type u_1} [LinearOrder α] {s : ι → Set α} (h₁ : IsCofinal (⋃ (i : ι), s i)) (h₂ : Cardinal.mk ι < Order.cof α) : ∃ (i : ι), IsCofinal (s i) := by
  apply _root_.isCofinal_of_isCofinal_iUnion <;> assumption

theorem Cardinal.unbounded_of_unbounded_sUnion.{u_1} {α : Type u_1} [LinearOrder α] {s : Set (Set α)} (h₁ : IsCofinal (⋃₀ s)) (h₂ : Cardinal.mk (↑s : Type u_1) < Order.cof α) : ∃ x ∈ s, IsCofinal x := by
  apply _root_.isCofinal_of_isCofinal_sUnion <;> assumption

theorem CategoryTheory.CategoryOfElements.costructuredArrowULiftYonedaEquivalence_inverse_obj.{w, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor Cᵒᵖ (Type (max w v))) (X : CategoryTheory.CostructuredArrow CategoryTheory.uliftYoneda.{w, v, u} F) : CategoryTheory.Functor.obj (CategoryTheory.Equivalence.inverse (CategoryTheory.CategoryOfElements.costructuredArrowULiftYonedaEquivalence F)) X = Opposite.op (CategoryTheory.Functor.elementsMk F (Opposite.op (CategoryTheory.CostructuredArrow.left X)) ((CategoryTheory.uliftYonedaEquiv : (CategoryTheory.Functor.obj CategoryTheory.uliftYoneda.{w, v, u} (CategoryTheory.CostructuredArrow.left X) ⟶ F) → CategoryTheory.Functor.obj F (Opposite.op (CategoryTheory.CostructuredArrow.left X))) (CategoryTheory.CostructuredArrow.hom X))) := by
  apply _root_.CategoryTheory.Functor.Elements.costructuredArrowULiftYonedaEquivalence_inverse_obj <;> assumption

theorem CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalenceInverseπ_hom_app.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor Cᵒᵖ (Type v)) (X : CategoryTheory.CostructuredArrow CategoryTheory.yoneda F) : CategoryTheory.NatTrans.app (CategoryTheory.Iso.hom (CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalenceInverseπ F)) X = CategoryTheory.CategoryStruct.id (CategoryTheory.Comma.left X) := by
  apply _root_.CategoryTheory.Functor.Elements.costructuredArrowYonedaEquivalenceInverseπ_hom_app <;> assumption

theorem CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalenceInverseπ_inv_app.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor Cᵒᵖ (Type v)) (X : CategoryTheory.CostructuredArrow CategoryTheory.yoneda F) : CategoryTheory.NatTrans.app (CategoryTheory.Iso.inv (CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalenceInverseπ F)) X = CategoryTheory.CategoryStruct.id (CategoryTheory.Comma.left X) := by
  apply _root_.CategoryTheory.Functor.Elements.costructuredArrowYonedaEquivalenceInverseπ_inv_app <;> assumption

theorem CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalence_functor.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor Cᵒᵖ (Type v)) : CategoryTheory.Equivalence.functor (CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalence F) = CategoryTheory.CategoryOfElements.toCostructuredArrow F := by
  apply _root_.CategoryTheory.Functor.Elements.costructuredArrowYonedaEquivalence_functor <;> assumption

theorem CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalence_inverse.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor Cᵒᵖ (Type v)) : CategoryTheory.Equivalence.inverse (CategoryTheory.CategoryOfElements.costructuredArrowYonedaEquivalence F) = CategoryTheory.Functor.rightOp (CategoryTheory.CategoryOfElements.fromCostructuredArrow F) := by
  apply _root_.CategoryTheory.Functor.Elements.costructuredArrowYonedaEquivalence_inverse <;> assumption

theorem CategoryTheory.CategoryOfElements.instHasInitialElementsOfIsCorepresentable.{v, u, u_1} {C : Type u} [CategoryTheory.Category.{v, u} C] {F : CategoryTheory.Functor C (Type u_1)} [CategoryTheory.Functor.IsCorepresentable F] : CategoryTheory.Limits.HasInitial (CategoryTheory.Functor.Elements F) := by
  intros; infer_instance

theorem CategoryTheory.CategoryOfElements.instHasInitialElementsOppositeOfIsRepresentable.{v, u, u_1} {C : Type u} [CategoryTheory.Category.{v, u} C] {F : CategoryTheory.Functor Cᵒᵖ (Type u_1)} [CategoryTheory.Functor.IsRepresentable F] : CategoryTheory.Limits.HasInitial (CategoryTheory.Functor.Elements F) := by
  intros; infer_instance

theorem CategoryTheory.CategoryOfElements.instHasLimitsOfShapeElements.{w, v₁, v, u₁, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {A : CategoryTheory.Functor C (Type w)} {I : Type u₁} [CategoryTheory.Category.{v₁, u₁} I] [Small.{w, u₁} I] [CategoryTheory.Limits.HasLimitsOfShape I C] [CategoryTheory.Limits.PreservesLimitsOfShape I A] : CategoryTheory.Limits.HasLimitsOfShape I (CategoryTheory.Functor.Elements A) := by
  intros; infer_instance

theorem CategoryTheory.CategoryOfElements.instLocallySmallElements.{w, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.LocallySmall.{w, v, u} C] (F : CategoryTheory.Functor C (Type w)) : CategoryTheory.LocallySmall.{w, v, max u w} (CategoryTheory.Functor.Elements F) := by
  intros; infer_instance

theorem CategoryTheory.CategoryOfElements.structuredArrowEquivalence_counitIso.{w, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor C (Type w)) : CategoryTheory.Equivalence.counitIso (CategoryTheory.CategoryOfElements.structuredArrowEquivalence F) = CategoryTheory.Iso.refl (CategoryTheory.Functor.comp (CategoryTheory.CategoryOfElements.fromStructuredArrow F) (CategoryTheory.CategoryOfElements.toStructuredArrow F)) := by
  apply _root_.CategoryTheory.Functor.Elements.structuredArrowEquivalence_counitIso <;> assumption

theorem CategoryTheory.CategoryOfElements.structuredArrowEquivalence_functor.{w, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor C (Type w)) : CategoryTheory.Equivalence.functor (CategoryTheory.CategoryOfElements.structuredArrowEquivalence F) = CategoryTheory.CategoryOfElements.toStructuredArrow F := by
  apply _root_.CategoryTheory.Functor.Elements.structuredArrowEquivalence_functor <;> assumption

theorem CategoryTheory.CategoryOfElements.structuredArrowEquivalence_inverse.{w, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor C (Type w)) : CategoryTheory.Equivalence.inverse (CategoryTheory.CategoryOfElements.structuredArrowEquivalence F) = CategoryTheory.CategoryOfElements.fromStructuredArrow F := by
  apply _root_.CategoryTheory.Functor.Elements.structuredArrowEquivalence_inverse <;> assumption

theorem CategoryTheory.CategoryOfElements.structuredArrowEquivalence_unitIso.{w, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor C (Type w)) : CategoryTheory.Equivalence.unitIso (CategoryTheory.CategoryOfElements.structuredArrowEquivalence F) = CategoryTheory.Iso.refl (CategoryTheory.Functor.id (CategoryTheory.Functor.Elements F)) := by
  apply _root_.CategoryTheory.Functor.Elements.structuredArrowEquivalence_unitIso <;> assumption

theorem CategoryTheory.CosimplicialObject.Truncated.whiskering_map_app_app.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] {n : ℕ} (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] {X__ Y__ : CategoryTheory.Functor C D} (τ : X__ ⟶ Y__) (F : CategoryTheory.Functor (SimplexCategory.Truncated n) C) (c : SimplexCategory.Truncated n) : CategoryTheory.NatTrans.app (CategoryTheory.NatTrans.app (CategoryTheory.Functor.map (CategoryTheory.CosimplicialObject.Truncated.whiskering C D) τ) F) c = CategoryTheory.NatTrans.app τ (CategoryTheory.Functor.obj F c) := by
  intros; rfl

theorem CategoryTheory.CosimplicialObject.Truncated.whiskering_obj_map_app.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] {n : ℕ} (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] (H : CategoryTheory.Functor C D) {X__ Y__ : CategoryTheory.Functor (SimplexCategory.Truncated n) C} (α : X__ ⟶ Y__) (X : SimplexCategory.Truncated n) : CategoryTheory.NatTrans.app (CategoryTheory.Functor.map (CategoryTheory.Functor.obj (CategoryTheory.CosimplicialObject.Truncated.whiskering C D) H) α) X = CategoryTheory.Functor.map H (CategoryTheory.NatTrans.app α X) := by
  intros; rfl

theorem CategoryTheory.CosimplicialObject.id_app.{v, u} (C : Type u) [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor SimplexCategory C) (X : SimplexCategory) : CategoryTheory.NatTrans.app (CategoryTheory.CategoryStruct.id F) X = CategoryTheory.CategoryStruct.id (CategoryTheory.Functor.obj F X) := by
  intros; simpa using _root_.AlgebraicGeometry.Scheme.Hom.id_app ..

theorem CategoryTheory.CosimplicialObject.whiskering_map_app_app.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] {X__ Y__ : CategoryTheory.Functor C D} (τ : X__ ⟶ Y__) (F : CategoryTheory.Functor SimplexCategory C) (c : SimplexCategory) : CategoryTheory.NatTrans.app (CategoryTheory.NatTrans.app (CategoryTheory.Functor.map (CategoryTheory.CosimplicialObject.whiskering C D) τ) F) c = CategoryTheory.NatTrans.app τ (CategoryTheory.Functor.obj F c) := by
  intros; rfl

theorem CategoryTheory.CosimplicialObject.whiskering_obj_map_app.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] (H : CategoryTheory.Functor C D) {X__ Y__ : CategoryTheory.Functor SimplexCategory C} (α : X__ ⟶ Y__) (X : SimplexCategory) : CategoryTheory.NatTrans.app (CategoryTheory.Functor.map (CategoryTheory.Functor.obj (CategoryTheory.CosimplicialObject.whiskering C D) H) α) X = CategoryTheory.Functor.map H (CategoryTheory.NatTrans.app α X) := by
  intros; rfl

theorem CategoryTheory.CosimplicialObject.whiskering_obj_obj_map.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] (H : CategoryTheory.Functor C D) (F : CategoryTheory.Functor SimplexCategory C) {X__ Y__ : SimplexCategory} (f : X__ ⟶ Y__) : CategoryTheory.Functor.map (CategoryTheory.Functor.obj (CategoryTheory.Functor.obj (CategoryTheory.CosimplicialObject.whiskering C D) H) F) f = CategoryTheory.Functor.map H (CategoryTheory.Functor.map F f) := by
  intros; rfl

theorem CategoryTheory.CosimplicialObject.whiskering_obj_obj_obj.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] (H : CategoryTheory.Functor C D) (F : CategoryTheory.Functor SimplexCategory C) (X : SimplexCategory) : CategoryTheory.Functor.obj (CategoryTheory.Functor.obj (CategoryTheory.Functor.obj (CategoryTheory.CosimplicialObject.whiskering C D) H) F) X = CategoryTheory.Functor.obj H (CategoryTheory.Functor.obj F X) := by
  intros; rfl

theorem CategoryTheory.Functor.mapCochainComplexPlusCompι_hom_app_f.{v_1, u_1, v_2, u_2} {C : Type u_1} {D : Type u_2} [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Category.{v_2, u_2} D] (F : CategoryTheory.Functor C D) [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] [CategoryTheory.Functor.PreservesZeroMorphisms F] (X : CochainComplex.Plus C) (x__ : ℤ) : HomologicalComplex.Hom.f (CategoryTheory.NatTrans.app (CategoryTheory.Iso.hom (CategoryTheory.Functor.mapCochainComplexPlusCompι F)) X) x__ = CategoryTheory.CategoryStruct.id (CategoryTheory.Functor.obj F (HomologicalComplex.X (CategoryTheory.ObjectProperty.FullSubcategory.obj X) x__)) := by
  intros; rfl

theorem CategoryTheory.Functor.mapCochainComplexPlusCompι_inv_app_f.{v_1, u_1, v_2, u_2} {C : Type u_1} {D : Type u_2} [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Category.{v_2, u_2} D] (F : CategoryTheory.Functor C D) [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] [CategoryTheory.Functor.PreservesZeroMorphisms F] (X : CochainComplex.Plus C) (x__ : ℤ) : HomologicalComplex.Hom.f (CategoryTheory.NatTrans.app (CategoryTheory.Iso.inv (CategoryTheory.Functor.mapCochainComplexPlusCompι F)) X) x__ = CategoryTheory.CategoryStruct.id (CategoryTheory.Functor.obj F (HomologicalComplex.X (CategoryTheory.ObjectProperty.FullSubcategory.obj X) x__)) := by
  intros; rfl

protected theorem CategoryTheory.FunctorToTypes.eqToHom_map_comp_apply.{v, w, u} {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor C (Type w)) {X Y Z : C} (p : X = Y) (q : Y = Z) (x : CategoryTheory.Functor.obj F X) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map F (CategoryTheory.eqToHom q)) : (fun (X : Type w) => X) (CategoryTheory.Functor.obj F Y) → (fun (X : Type w) => X) (CategoryTheory.Functor.obj F Z)) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map F (CategoryTheory.eqToHom p)) : (fun (X : Type w) => X) (CategoryTheory.Functor.obj F X) → (fun (X : Type w) => X) (CategoryTheory.Functor.obj F Y)) x) = (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map F (CategoryTheory.eqToHom (Eq.trans p q))) : (fun (X : Type w) => X) (CategoryTheory.Functor.obj F X) → (fun (X : Type w) => X) (CategoryTheory.Functor.obj F Z)) x := by
  apply _root_.CategoryTheory.eqToHom_map_comp_apply <;> assumption

theorem CategoryTheory.FunctorToTypes.hcomp.{v, w, u, u'} {C : Type u} [CategoryTheory.Category.{v, u} C] (F G : CategoryTheory.Functor C (Type w)) (σ : F ⟶ G) {D : Type u'} [𝒟 : CategoryTheory.Category.{u', u'} D] (I J : CategoryTheory.Functor D C) (ρ : I ⟶ J) {W : D} (x : CategoryTheory.Functor.obj (CategoryTheory.Functor.comp I F) W) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.NatTrans.app (ρ ◫ σ) W) : (fun (X : Type w) => X) (CategoryTheory.Functor.obj (CategoryTheory.Functor.comp I F) W) → (fun (X : Type w) => X) (CategoryTheory.Functor.obj (CategoryTheory.Functor.comp J G) W)) x = (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map G (CategoryTheory.NatTrans.app ρ W)) : (fun (X : Type w) => X) (CategoryTheory.Functor.obj G (CategoryTheory.Functor.obj I W)) → (fun (X : Type w) => X) (CategoryTheory.Functor.obj G (CategoryTheory.Functor.obj J W))) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.NatTrans.app σ (CategoryTheory.Functor.obj I W)) : (fun (X : Type w) => X) (CategoryTheory.Functor.obj F (CategoryTheory.Functor.obj I W)) → (fun (X : Type w) => X) (CategoryTheory.Functor.obj G (CategoryTheory.Functor.obj I W))) x) := by
  intros; simpa using _root_.CategoryTheory.Bicategory.leftAdjointSquare.hcomp ..

theorem CategoryTheory.FunctorToTypes.hom_inv_id_app_apply.{uF, w, v₁, v₂, u₁, u₂} {C : Type u₁} [CategoryTheory.Category.{v₁, u₁} C] {D : Type u₂} [CategoryTheory.Category.{v₂, u₂} D] {F G : CategoryTheory.Functor C D} (α : F ≅ G) (X : C) {F__ : D → D → Type uF} {carrier : D → Type w} {instFunLike : (X Y : D) → FunLike (F__ X Y) (carrier X) (carrier Y)} [inst : CategoryTheory.ConcreteCategory D F__] (x : carrier (CategoryTheory.Functor.obj F X)) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.NatTrans.app (CategoryTheory.Iso.inv α) X) : carrier (CategoryTheory.Functor.obj G X) → carrier (CategoryTheory.Functor.obj F X)) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.NatTrans.app (CategoryTheory.Iso.hom α) X) : carrier (CategoryTheory.Functor.obj F X) → carrier (CategoryTheory.Functor.obj G X)) x) = x := by
  apply _root_.CategoryTheory.Iso.hom_inv_id_app_apply <;> assumption

theorem CategoryTheory.FunctorToTypes.inv_hom_id_app_apply.{uF, w, v₁, v₂, u₁, u₂} {C : Type u₁} [CategoryTheory.Category.{v₁, u₁} C] {D : Type u₂} [CategoryTheory.Category.{v₂, u₂} D] {F G : CategoryTheory.Functor C D} (α : F ≅ G) (X : C) {F__ : D → D → Type uF} {carrier : D → Type w} {instFunLike : (X Y : D) → FunLike (F__ X Y) (carrier X) (carrier Y)} [inst : CategoryTheory.ConcreteCategory D F__] (x : carrier (CategoryTheory.Functor.obj G X)) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.NatTrans.app (CategoryTheory.Iso.hom α) X) : carrier (CategoryTheory.Functor.obj F X) → carrier (CategoryTheory.Functor.obj G X)) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.NatTrans.app (CategoryTheory.Iso.inv α) X) : carrier (CategoryTheory.Functor.obj G X) → carrier (CategoryTheory.Functor.obj F X)) x) = x := by
  apply _root_.CategoryTheory.Iso.inv_hom_id_app_apply <;> assumption

theorem CategoryTheory.FunctorToTypes.map_hom_map_inv_apply.{uF, w, v, u, u₂, v₂} {C : Type u} [CategoryTheory.Category.{v, u} C] {D : Type u₂} [CategoryTheory.Category.{v₂, u₂} D] (F : CategoryTheory.Functor C D) {X Y : C} (f : Y ⟶ X) [CategoryTheory.IsIso f] {F__ : D → D → Type uF} {carrier : D → Type w} {instFunLike : (X Y : D) → FunLike (F__ X Y) (carrier X) (carrier Y)} [inst : CategoryTheory.ConcreteCategory D F__] (x : carrier (CategoryTheory.Functor.obj F X)) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map F f) : carrier (CategoryTheory.Functor.obj F Y) → carrier (CategoryTheory.Functor.obj F X)) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map F (CategoryTheory.inv f)) : carrier (CategoryTheory.Functor.obj F X) → carrier (CategoryTheory.Functor.obj F Y)) x) = x := by
  apply _root_.CategoryTheory.Functor.map_inv_hom_apply <;> assumption

theorem CategoryTheory.FunctorToTypes.map_inv_map_hom_apply.{uF, w, v, u, u₂, v₂} {C : Type u} [CategoryTheory.Category.{v, u} C] {D : Type u₂} [CategoryTheory.Category.{v₂, u₂} D] (F : CategoryTheory.Functor C D) {X Y : C} (f : X ⟶ Y) [CategoryTheory.IsIso f] {F__ : D → D → Type uF} {carrier : D → Type w} {instFunLike : (X Y : D) → FunLike (F__ X Y) (carrier X) (carrier Y)} [inst : CategoryTheory.ConcreteCategory D F__] (x : carrier (CategoryTheory.Functor.obj F X)) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map F (CategoryTheory.inv f)) : carrier (CategoryTheory.Functor.obj F Y) → carrier (CategoryTheory.Functor.obj F X)) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map F f) : carrier (CategoryTheory.Functor.obj F X) → carrier (CategoryTheory.Functor.obj F Y)) x) = x := by
  apply _root_.CategoryTheory.Functor.map_hom_inv_apply <;> assumption

theorem CategoryTheory.FunctorToTypes.naturality.{w, v, u, v_1, u_1, u_2} {C : Type u} [CategoryTheory.Category.{v, u} C] {D : Type u_1} [CategoryTheory.Category.{v_1, u_1} D] {FD : outParam (D → D → Type u_2)} {CD : outParam (D → Type w)} [outParam ((X Y : D) → FunLike (FD X Y) (CD X) (CD Y))] [CategoryTheory.ConcreteCategory D FD] {F G : CategoryTheory.Functor C D} (φ : F ⟶ G) {X Y : C} (f : X ⟶ Y) (x : CategoryTheory.ToType (CategoryTheory.Functor.obj F X)) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.NatTrans.app φ Y) : CD (CategoryTheory.Functor.obj F Y) → CD (CategoryTheory.Functor.obj G Y)) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map F f) : CD (CategoryTheory.Functor.obj F X) → CD (CategoryTheory.Functor.obj F Y)) x) = (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map G f) : CD (CategoryTheory.Functor.obj G X) → CD (CategoryTheory.Functor.obj G Y)) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.NatTrans.app φ X) : CD (CategoryTheory.Functor.obj F X) → CD (CategoryTheory.Functor.obj G X)) x) := by
  apply _root_.CategoryTheory.NatTrans.naturality_apply <;> assumption

theorem CategoryTheory.Limits.Cofan.isColimit_iff_isIso_sigmaDesc.{w, v, u} {β : Type w} {C : Type u} [CategoryTheory.Category.{v, u} C] {f : β → C} [CategoryTheory.Limits.HasCoproduct f] (c : CategoryTheory.Limits.Cofan f) : Nonempty (CategoryTheory.Limits.IsColimit c) ↔ CategoryTheory.IsIso (CategoryTheory.Limits.Sigma.desc (CategoryTheory.Limits.Cofan.inj c)) := by
  apply _root_.CategoryTheory.Limits.Cofan.nonempty_isColimit_iff_isIso_sigmaDesc <;> assumption

theorem CategoryTheory.Limits.CompleteLattice.instPreservesFiniteColimitsToFunctorToOrderHom.{u, v, u_1} {α : Type u} {β : Type v} {F : Type u_1} [FunLike F α β] (f : F) [SemilatticeSup α] [OrderBot α] [SemilatticeSup β] [OrderBot β] [SupBotHomClass F α β] : CategoryTheory.Limits.PreservesFiniteColimits (OrderHom.toFunctor (↑f : α →o β)) := by
  intros; infer_instance

theorem CategoryTheory.Limits.CompleteLattice.instPreservesFiniteLimitsToFunctorToOrderHom.{u, v, u_1} {α : Type u} {β : Type v} {F : Type u_1} [FunLike F α β] (f : F) [SemilatticeInf α] [OrderTop α] [SemilatticeInf β] [OrderTop β] [InfTopHomClass F α β] : CategoryTheory.Limits.PreservesFiniteLimits (OrderHom.toFunctor (↑f : α →o β)) := by
  intros; infer_instance

theorem CategoryTheory.Limits.Types.Limit.lift_π_apply.{v, u, w} {J : Type v} [CategoryTheory.Category.{w, v} J] (F : CategoryTheory.Functor J (Type u)) [CategoryTheory.Limits.HasLimit F] (s : CategoryTheory.Limits.Cone F) (j : J) (x : CategoryTheory.Limits.Cone.pt s) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limit.π F j) : (fun (X : Type u) => X) (CategoryTheory.Limits.limit F) → (fun (X : Type u) => X) (CategoryTheory.Functor.obj F j)) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limit.lift F s) : (fun (X : Type u) => X) (CategoryTheory.Limits.Cone.pt s) → (fun (X : Type u) => X) (CategoryTheory.Limits.limit F)) x) = (CategoryTheory.ConcreteCategory.hom (CategoryTheory.NatTrans.app (CategoryTheory.Limits.Cone.π s) j) : (fun (X : Type u) => X) (CategoryTheory.Functor.obj (CategoryTheory.Functor.obj (CategoryTheory.Functor.const J) (CategoryTheory.Limits.Cone.pt s)) j) → (fun (X : Type u) => X) (CategoryTheory.Functor.obj F j)) x := by
  apply _root_.CategoryTheory.Limits.limit.lift_π_apply <;> assumption

theorem CategoryTheory.Limits.Types.Limit.lift_π_apply'.{v, w} {J : Type v} [CategoryTheory.Category.{w, v} J] (F' : CategoryTheory.Functor J (Type v)) (s : CategoryTheory.Limits.Cone F') (j : J) (x : CategoryTheory.Limits.Cone.pt s) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limit.π F' j) : (fun (X : Type v) => X) (CategoryTheory.Limits.limit F') → (fun (X : Type v) => X) (CategoryTheory.Functor.obj F' j)) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limit.lift F' s) : (fun (X : Type v) => X) (CategoryTheory.Limits.Cone.pt s) → (fun (X : Type v) => X) (CategoryTheory.Limits.limit F')) x) = (CategoryTheory.ConcreteCategory.hom (CategoryTheory.NatTrans.app (CategoryTheory.Limits.Cone.π s) j) : (fun (X : Type v) => X) (CategoryTheory.Functor.obj (CategoryTheory.Functor.obj (CategoryTheory.Functor.const J) (CategoryTheory.Limits.Cone.pt s)) j) → (fun (X : Type v) => X) (CategoryTheory.Functor.obj F' j)) x := by
  apply _root_.CategoryTheory.Limits.limit.lift_π_apply <;> assumption

theorem CategoryTheory.Limits.Types.Limit.map_π_apply.{v, u, w} {J : Type v} [CategoryTheory.Category.{w, v} J] {F G : CategoryTheory.Functor J (Type u)} [CategoryTheory.Limits.HasLimit F] [CategoryTheory.Limits.HasLimit G] (α : F ⟶ G) (j : J) (x : CategoryTheory.Limits.limit F) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limit.π G j) : (fun (X : Type u) => X) (CategoryTheory.Limits.limit G) → (fun (X : Type u) => X) (CategoryTheory.Functor.obj G j)) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limMap α) : (fun (X : Type u) => X) (CategoryTheory.Limits.limit F) → (fun (X : Type u) => X) (CategoryTheory.Limits.limit G)) x) = (CategoryTheory.ConcreteCategory.hom (CategoryTheory.NatTrans.app α j) : (fun (X : Type u) => X) (CategoryTheory.Functor.obj F j) → (fun (X : Type u) => X) (CategoryTheory.Functor.obj G j)) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limit.π F j) : (fun (X : Type u) => X) (CategoryTheory.Limits.limit F) → (fun (X : Type u) => X) (CategoryTheory.Functor.obj F j)) x) := by
  apply _root_.CategoryTheory.Limits.limMap_π_apply <;> assumption

theorem CategoryTheory.Limits.Types.Limit.map_π_apply'.{v, w} {J : Type v} [CategoryTheory.Category.{w, v} J] {F' G' : CategoryTheory.Functor J (Type v)} (α : F' ⟶ G') (j : J) (x : CategoryTheory.Limits.limit F') : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limit.π G' j) : (fun (X : Type v) => X) (CategoryTheory.Limits.limit G') → (fun (X : Type v) => X) (CategoryTheory.Functor.obj G' j)) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limMap α) : (fun (X : Type v) => X) (CategoryTheory.Limits.limit F') → (fun (X : Type v) => X) (CategoryTheory.Limits.limit G')) x) = (CategoryTheory.ConcreteCategory.hom (CategoryTheory.NatTrans.app α j) : (fun (X : Type v) => X) (CategoryTheory.Functor.obj F' j) → (fun (X : Type v) => X) (CategoryTheory.Functor.obj G' j)) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limit.π F' j) : (fun (X : Type v) => X) (CategoryTheory.Limits.limit F') → (fun (X : Type v) => X) (CategoryTheory.Functor.obj F' j)) x) := by
  apply _root_.CategoryTheory.Limits.limMap_π_apply <;> assumption

theorem CategoryTheory.Limits.Types.Limit.w_apply.{v, u, w} {J : Type v} [CategoryTheory.Category.{w, v} J] {F : CategoryTheory.Functor J (Type u)} [CategoryTheory.Limits.HasLimit F] {j j' : J} {x : CategoryTheory.Limits.limit F} (f : j ⟶ j') : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map F f) : (fun (X : Type u) => X) (CategoryTheory.Functor.obj F j) → (fun (X : Type u) => X) (CategoryTheory.Functor.obj F j')) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limit.π F j) : (fun (X : Type u) => X) (CategoryTheory.Limits.limit F) → (fun (X : Type u) => X) (CategoryTheory.Functor.obj F j)) x) = (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limit.π F j') : (fun (X : Type u) => X) (CategoryTheory.Limits.limit F) → (fun (X : Type u) => X) (CategoryTheory.Functor.obj F j')) x := by
  apply _root_.CategoryTheory.Limits.limit.w_apply <;> assumption

theorem CategoryTheory.Limits.Types.Limit.w_apply'.{v, w} {J : Type v} [CategoryTheory.Category.{w, v} J] {F' : CategoryTheory.Functor J (Type v)} {j j' : J} {x : CategoryTheory.Limits.limit F'} (f : j ⟶ j') : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map F' f) : (fun (X : Type v) => X) (CategoryTheory.Functor.obj F' j) → (fun (X : Type v) => X) (CategoryTheory.Functor.obj F' j')) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limit.π F' j) : (fun (X : Type v) => X) (CategoryTheory.Limits.limit F') → (fun (X : Type v) => X) (CategoryTheory.Functor.obj F' j)) x) = (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Limits.limit.π F' j') : (fun (X : Type v) => X) (CategoryTheory.Limits.limit F') → (fun (X : Type v) => X) (CategoryTheory.Functor.obj F' j')) x := by
  apply _root_.CategoryTheory.Limits.limit.w_apply <;> assumption

theorem CategoryTheory.Limits.WeightedCone.coyoneda_pt.{v, u, v', u'} {J : Type u} [CategoryTheory.Category.{v, u} J] {C : Type u'} [CategoryTheory.Category.{v', u'} C] (F : CategoryTheory.Functor J C) (j : J) : CategoryTheory.Limits.Cone.pt (CategoryTheory.Limits.WeightedCone.coyoneda F j) = CategoryTheory.Functor.obj F j := by
  intros; rfl

theorem CategoryTheory.Limits.colimit.pre_desc_assoc.{v₁, u₁, v₂, u₂, v, u} {J : Type u₁} [CategoryTheory.Category.{v₁, u₁} J] {K : Type u₂} [CategoryTheory.Category.{v₂, u₂} K] {C : Type u} [CategoryTheory.Category.{v, u} C] (F : CategoryTheory.Functor J C) [CategoryTheory.Limits.HasColimit F] (E : CategoryTheory.Functor K J) [CategoryTheory.Limits.HasColimit (CategoryTheory.Functor.comp E F)] (c : CategoryTheory.Limits.Cocone F) {Z : C} (h : CategoryTheory.Limits.Cocone.pt c ⟶ Z) : CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.colimit.pre F E) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.colimit.desc F c) h) = CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.colimit.desc (CategoryTheory.Functor.comp E F) (CategoryTheory.Limits.Cocone.whisker E c)) h := by
  intros; ext; simp_all

theorem CategoryTheory.Limits.initial.to_comp_assoc.{v₁, u₁} {C : Type u₁} [CategoryTheory.Category.{v₁, u₁} C] [CategoryTheory.Limits.HasInitial C] {P Q : C} (f : P ⟶ Q) {Z : C} (h : Q ⟶ Z) : CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.initial.to P) (CategoryTheory.CategoryStruct.comp f h) = CategoryTheory.CategoryStruct.comp (CategoryTheory.Limits.initial.to Q) h := by
  intros; simp_all

theorem CategoryTheory.Limits.instHasCoproductSigmaFstSndOfSigmaObj.{v, u, u_1, u_2} {C : Type u} [CategoryTheory.Category.{v, u} C] {ι : Type u_1} (f : ι → Type u_2) (g : (i : ι) → f i → C) [∀ (i : ι), CategoryTheory.Limits.HasCoproduct (g i)] [CategoryTheory.Limits.HasCoproduct fun (i : ι) => ∐ g i] : CategoryTheory.Limits.HasCoproduct fun (p : (i : ι) × f i) => g (Sigma.fst p) (Sigma.snd p) := by
  intros; infer_instance

theorem CategoryTheory.MorphismProperty.isomorphisms_op.{v, u} (C : Type u) [CategoryTheory.Category.{v, u} C] : CategoryTheory.MorphismProperty.op (CategoryTheory.MorphismProperty.isomorphisms C) = CategoryTheory.MorphismProperty.isomorphisms Cᵒᵖ := by
  intros; simp_all

theorem CategoryTheory.NatTrans.Coequifibered_of_isIso.{v_1, u_1, v_2, u_3} {J : Type u_1} {C : Type u_3} [CategoryTheory.Category.{v_1, u_1} J] [CategoryTheory.Category.{v_2, u_3} C] {F G : CategoryTheory.Functor J C} (α : F ⟶ G) [CategoryTheory.IsIso α] : CategoryTheory.NatTrans.Coequifibered α := by
  apply _root_.CategoryTheory.NatTrans.Coequifibered.of_isIso <;> assumption

theorem CategoryTheory.NatTrans.equifibered_of_discrete.{v_2, u_3, u_5} {C : Type u_3} {ι : Type u_5} [CategoryTheory.Category.{v_2, u_3} C] {F G : CategoryTheory.Functor (CategoryTheory.Discrete ι) C} (α : F ⟶ G) : CategoryTheory.NatTrans.Equifibered α := by
  apply _root_.CategoryTheory.NatTrans.Equifibered.of_discrete <;> assumption

theorem CategoryTheory.NatTrans.equifibered_of_isIso.{v_1, u_1, v_2, u_3} {J : Type u_1} {C : Type u_3} [CategoryTheory.Category.{v_1, u_1} J] [CategoryTheory.Category.{v_2, u_3} C] {F G : CategoryTheory.Functor J C} (α : F ⟶ G) [CategoryTheory.IsIso α] : CategoryTheory.NatTrans.Equifibered α := by
  apply _root_.CategoryTheory.NatTrans.Equifibered.of_isIso <;> assumption

theorem CategoryTheory.ObjectProperty.instCommShiftHomFunctorLiftCompιIso.{v_1, u_1, u_2, v_2, u_3} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] (P : CategoryTheory.ObjectProperty C) {A : Type u_2} [AddMonoid A] [CategoryTheory.HasShift C A] {E : Type u_3} [CategoryTheory.Category.{v_2, u_3} E] [CategoryTheory.HasShift E A] [CategoryTheory.ObjectProperty.IsStableUnderShift P A] (F : CategoryTheory.Functor E C) (hF : ∀ (X : E), P (CategoryTheory.Functor.obj F X)) [CategoryTheory.Functor.CommShift F A] : CategoryTheory.NatTrans.CommShift (CategoryTheory.Iso.hom (CategoryTheory.ObjectProperty.liftCompιIso P F hF)) A := by
  intros; infer_instance

theorem CategoryTheory.Sheaf.isSheafFor_bind.{v₁, u₁, u_1} {C : Type u₁} [CategoryTheory.Category.{v₁, u₁} C] {X : C} (P : CategoryTheory.Functor Cᵒᵖ (Type u_1)) (U : CategoryTheory.Sieve X) (B : ⦃Y : C⦄ → ⦃f : Y ⟶ X⦄ → CategoryTheory.Sieve.arrows U f → CategoryTheory.Sieve Y) (hU : CategoryTheory.Presieve.IsSheafFor P (CategoryTheory.Sieve.arrows U)) (hB : ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄ (hf : CategoryTheory.Sieve.arrows U f), CategoryTheory.Presieve.IsSheafFor P (CategoryTheory.Sieve.arrows (B hf))) (hB' : ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄ (h : CategoryTheory.Sieve.arrows U f) ⦃Z : C⦄ (g : Z ⟶ Y), CategoryTheory.Presieve.IsSeparatedFor P (CategoryTheory.Sieve.arrows (CategoryTheory.Sieve.pullback g (B h)))) : CategoryTheory.Presieve.IsSheafFor P (CategoryTheory.Sieve.arrows (CategoryTheory.Sieve.bind (CategoryTheory.Sieve.arrows U) B)) := by
  apply _root_.CategoryTheory.Presieve.isSheafFor_bind <;> assumption

theorem CategoryTheory.Sheaf.isSheafFor_trans.{v₁, u₁, u_1} {C : Type u₁} [CategoryTheory.Category.{v₁, u₁} C] {X : C} (P : CategoryTheory.Functor Cᵒᵖ (Type u_1)) (R S : CategoryTheory.Sieve X) (hR : CategoryTheory.Presieve.IsSheafFor P (CategoryTheory.Sieve.arrows R)) (hR' : ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, CategoryTheory.Sieve.arrows S f → CategoryTheory.Presieve.IsSeparatedFor P (CategoryTheory.Sieve.arrows (CategoryTheory.Sieve.pullback f R))) (hS : ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, CategoryTheory.Sieve.arrows R f → CategoryTheory.Presieve.IsSheafFor P (CategoryTheory.Sieve.arrows (CategoryTheory.Sieve.pullback f S))) : CategoryTheory.Presieve.IsSheafFor P (CategoryTheory.Sieve.arrows S) := by
  apply _root_.CategoryTheory.Presieve.isSheafFor_trans <;> assumption

theorem CategoryTheory.SimplicialObject.Truncated.whiskering_map_app_app.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] {n : ℕ} (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] {X__ Y__ : CategoryTheory.Functor C D} (τ : X__ ⟶ Y__) (F : CategoryTheory.Functor (SimplexCategory.Truncated n)ᵒᵖ C) (c : (SimplexCategory.Truncated n)ᵒᵖ) : CategoryTheory.NatTrans.app (CategoryTheory.NatTrans.app (CategoryTheory.Functor.map (CategoryTheory.SimplicialObject.Truncated.whiskering C D) τ) F) c = CategoryTheory.NatTrans.app τ (CategoryTheory.Functor.obj F c) := by
  intros; rfl

theorem CategoryTheory.SimplicialObject.Truncated.whiskering_obj_map_app.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] {n : ℕ} (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] (H : CategoryTheory.Functor C D) {X__ Y__ : CategoryTheory.Functor (SimplexCategory.Truncated n)ᵒᵖ C} (α : X__ ⟶ Y__) (X : (SimplexCategory.Truncated n)ᵒᵖ) : CategoryTheory.NatTrans.app (CategoryTheory.Functor.map (CategoryTheory.Functor.obj (CategoryTheory.SimplicialObject.Truncated.whiskering C D) H) α) X = CategoryTheory.Functor.map H (CategoryTheory.NatTrans.app α X) := by
  intros; rfl

theorem CategoryTheory.SimplicialObject.Truncated.whiskering_obj_obj_map.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] {n : ℕ} (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] (H : CategoryTheory.Functor C D) (F : CategoryTheory.Functor (SimplexCategory.Truncated n)ᵒᵖ C) {X__ Y__ : (SimplexCategory.Truncated n)ᵒᵖ} (f : X__ ⟶ Y__) : CategoryTheory.Functor.map (CategoryTheory.Functor.obj (CategoryTheory.Functor.obj (CategoryTheory.SimplicialObject.Truncated.whiskering C D) H) F) f = CategoryTheory.Functor.map H (CategoryTheory.Functor.map F f) := by
  intros; rfl

theorem CategoryTheory.SimplicialObject.Truncated.whiskering_obj_obj_obj.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] {n : ℕ} (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] (H : CategoryTheory.Functor C D) (F : CategoryTheory.Functor (SimplexCategory.Truncated n)ᵒᵖ C) (X : (SimplexCategory.Truncated n)ᵒᵖ) : CategoryTheory.Functor.obj (CategoryTheory.Functor.obj (CategoryTheory.Functor.obj (CategoryTheory.SimplicialObject.Truncated.whiskering C D) H) F) X = CategoryTheory.Functor.obj H (CategoryTheory.Functor.obj F X) := by
  intros; rfl

theorem CategoryTheory.SimplicialObject.whiskering_map_app_app.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] {X__ Y__ : CategoryTheory.Functor C D} (τ : X__ ⟶ Y__) (F : CategoryTheory.Functor SimplexCategoryᵒᵖ C) (c : SimplexCategoryᵒᵖ) : CategoryTheory.NatTrans.app (CategoryTheory.NatTrans.app (CategoryTheory.Functor.map (CategoryTheory.SimplicialObject.whiskering C D) τ) F) c = CategoryTheory.NatTrans.app τ (CategoryTheory.Functor.obj F c) := by
  intros; rfl

theorem CategoryTheory.SimplicialObject.whiskering_obj_map_app.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] (H : CategoryTheory.Functor C D) {X__ Y__ : CategoryTheory.Functor SimplexCategoryᵒᵖ C} (α : X__ ⟶ Y__) (X : SimplexCategoryᵒᵖ) : CategoryTheory.NatTrans.app (CategoryTheory.Functor.map (CategoryTheory.Functor.obj (CategoryTheory.SimplicialObject.whiskering C D) H) α) X = CategoryTheory.Functor.map H (CategoryTheory.NatTrans.app α X) := by
  intros; rfl

theorem CategoryTheory.SimplicialObject.whiskering_obj_obj_map.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] (H : CategoryTheory.Functor C D) (F : CategoryTheory.Functor SimplexCategoryᵒᵖ C) {X__ Y__ : SimplexCategoryᵒᵖ} (f : X__ ⟶ Y__) : CategoryTheory.Functor.map (CategoryTheory.Functor.obj (CategoryTheory.Functor.obj (CategoryTheory.SimplicialObject.whiskering C D) H) F) f = CategoryTheory.Functor.map H (CategoryTheory.Functor.map F f) := by
  intros; rfl

theorem CategoryTheory.SimplicialObject.whiskering_obj_obj_obj.{v, u, v_1, u_1} (C : Type u) [CategoryTheory.Category.{v, u} C] (D : Type u_1) [CategoryTheory.Category.{v_1, u_1} D] (H : CategoryTheory.Functor C D) (F : CategoryTheory.Functor SimplexCategoryᵒᵖ C) (X : SimplexCategoryᵒᵖ) : CategoryTheory.Functor.obj (CategoryTheory.Functor.obj (CategoryTheory.Functor.obj (CategoryTheory.SimplicialObject.whiskering C D) H) F) X = CategoryTheory.Functor.obj H (CategoryTheory.Functor.obj F X) := by
  intros; rfl

theorem CategoryTheory.comp_apply'.{w, v, u, u_1} {C : Type u} [CategoryTheory.Category.{v, u} C] {FC : C → C → Type u_1} {CC : C → Type w} [(X Y : C) → FunLike (FC X Y) (CC X) (CC Y)] [CategoryTheory.ConcreteCategory C FC] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : CategoryTheory.ToType X) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.CategoryStruct.comp f g) : CC X → CC Z) x = (CategoryTheory.ConcreteCategory.hom g : CC Y → CC Z) ((CategoryTheory.ConcreteCategory.hom f : CC X → CC Y) x) := by
  apply _root_.CategoryTheory.comp_apply <;> assumption

theorem CategoryTheory.hom_inv_id_apply.{uF, w, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {X Y : C} (self : X ≅ Y) {F : C → C → Type uF} {carrier : C → Type w} {instFunLike : (X Y : C) → FunLike (F X Y) (carrier X) (carrier Y)} [inst : CategoryTheory.ConcreteCategory C F] (x : carrier X) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Iso.inv self) : carrier Y → carrier X) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Iso.hom self) : carrier X → carrier Y) x) = x := by
  apply _root_.CategoryTheory.Iso.hom_inv_id_apply <;> assumption

theorem CategoryTheory.inv_hom_id_apply.{uF, w, v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] {X Y : C} (self : X ≅ Y) {F : C → C → Type uF} {carrier : C → Type w} {instFunLike : (X Y : C) → FunLike (F X Y) (carrier X) (carrier Y)} [inst : CategoryTheory.ConcreteCategory C F] (x : carrier Y) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Iso.hom self) : carrier X → carrier Y) ((CategoryTheory.ConcreteCategory.hom (CategoryTheory.Iso.inv self) : carrier Y → carrier X) x) = x := by
  apply _root_.CategoryTheory.Iso.inv_hom_id_apply <;> assumption

theorem CategoryTheory.mapPair_equifibered.{v_2, u_3, u_5} {C : Type u_3} {ι : Type u_5} [CategoryTheory.Category.{v_2, u_3} C] {F G : CategoryTheory.Functor (CategoryTheory.Discrete ι) C} (α : F ⟶ G) : CategoryTheory.NatTrans.Equifibered α := by
  apply _root_.CategoryTheory.NatTrans.Equifibered.of_discrete <;> assumption

theorem CharP.pi.{u, v} (ι : Type u) [hi : Nonempty ι] (R : Type v) [Semiring R] (p : ℕ) [CharP R p] : CharP (ι → R) p := by
  intros; infer_instance

theorem CharP.pi'.{u, v} (ι : Type u) [Nonempty ι] (R : Type v) [CommRing R] (p : ℕ) [CharP R p] : CharP (ι → R) p := by
  intros; infer_instance

protected theorem CharTwo.CommRing.sq_inj.{u_1} {R : Type u_1} [CommRing R] [CharP R (2 : ℕ)] [NoZeroDivisors R] {x y : R} : x ^ (2 : ℕ) = y ^ (2 : ℕ) ↔ x = y := by
  apply _root_.CharTwo.sq_inj <;> assumption

protected theorem CharTwo.CommRing.sq_injective.{u_1} {R : Type u_1} [CommRing R] [CharP R (2 : ℕ)] [NoZeroDivisors R] : Function.Injective fun (x : R) => x ^ (2 : ℕ) := by
  apply _root_.CharTwo.sq_injective <;> assumption

theorem ClosedSubmodule.mem_orthogonal_iff.{u_4, u_5} {𝕜 : Type u_4} {E : Type u_5} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (K : ClosedSubmodule 𝕜 E) (v : E) : v ∈ (↑K : Submodule 𝕜 E)ᗮ ↔ v ∈ Kᗮ := by
  apply _root_.ClosedSubmodule.mem_orthogonal_toSubmodule_iff <;> assumption

theorem ClosedSubmodule.orthogonal_toSubmodule_eq.{u_4, u_5} {𝕜 : Type u_4} {E : Type u_5} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (K : ClosedSubmodule 𝕜 E) : (↑Kᗮ : Submodule 𝕜 E) = (↑K : Submodule 𝕜 E)ᗮ := by
  apply _root_.ClosedSubmodule.toSubmodule_orthogonal_eq <;> assumption

theorem CoalgHom.End_toSemigroup_toMul_mul.{u_1, u_2} {R : Type u_1} {A : Type u_2} [CommSemiring R] [AddCommMonoid A] [Module R A] [CoalgebraStruct R A] (φ₁ φ₂ : A →ₗc[R] A) : φ₁ * φ₂ = CoalgHom.comp φ₁ φ₂ := by
  intros; rfl

theorem CommGrpCat.forget_map.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Functor.map (CategoryTheory.forget C) f = TypeCat.ofHom (⇑(CategoryTheory.ConcreteCategory.hom f) : CC X → CC Y) := by
  apply _root_.CategoryTheory.ConcreteCategory.forget_map_eq_ofHom <;> assumption

theorem CommMonCat.forget_map.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Functor.map (CategoryTheory.forget C) f = TypeCat.ofHom (⇑(CategoryTheory.ConcreteCategory.hom f) : CC X → CC Y) := by
  apply _root_.CategoryTheory.ConcreteCategory.forget_map_eq_ofHom <;> assumption

theorem CommRingCat.epi_iff_tmul_eq_tmul.{u} {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] : CategoryTheory.Epi (CommRingCat.ofHom (Algebra.algebraMap R S)) ↔ Algebra.IsEpi R S := by
  apply _root_.CommRingCat.epi_iff_epi <;> assumption

theorem CommRingCat.forget_map.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Functor.map (CategoryTheory.forget C) f = TypeCat.ofHom (⇑(CategoryTheory.ConcreteCategory.hom f) : CC X → CC Y) := by
  apply _root_.CategoryTheory.ConcreteCategory.forget_map_eq_ofHom <;> assumption

theorem CommRingCat.forget_obj.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] (X : C) : CategoryTheory.Functor.obj (CategoryTheory.forget C) X = CategoryTheory.ToType X := by
  apply _root_.CategoryTheory.forget_obj <;> assumption

theorem CommSemiRingCat.forget_map.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Functor.map (CategoryTheory.forget C) f = TypeCat.ofHom (⇑(CategoryTheory.ConcreteCategory.hom f) : CC X → CC Y) := by
  apply _root_.CategoryTheory.ConcreteCategory.forget_map_eq_ofHom <;> assumption

theorem CommSemiRingCat.forget_obj.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] (X : C) : CategoryTheory.Functor.obj (CategoryTheory.forget C) X = CategoryTheory.ToType X := by
  apply _root_.CategoryTheory.forget_obj <;> assumption

theorem CompleteLattice.IsCompactElement.directed_sSup_lt_of_lt.{u_3} {α : Type u_3} [CompleteLattice α] {k : α} (hk : IsCompactElement k) {s : Set α} (hemp : Set.Nonempty s) (hdir : DirectedOn (fun (x1 x2 : α) => x1 ≤ x2) s) (hbelow : ∀ x ∈ s, x < k) : SupSet.sSup s < k := by
  apply _root_.IsCompactElement.directed_sSup_lt_of_lt <;> assumption

theorem CompleteLattice.IsSupClosedCompact.wellFoundedGT.{u_2} (α : Type u_2) [CompleteLattice α] (h : CompleteLattice.IsSupClosedCompact α) : WellFoundedGT α := by
  apply _root_.IsSupClosedCompact.wellFoundedGT <;> assumption

protected theorem CompleteLattice.isCompactElement_finsetSup.{u_3, u_4} {α : Type u_3} {β : Type u_4} [CompleteLattice α] {f : β → α} (s : Finset β) (h : ∀ x ∈ s, IsCompactElement (f x)) : IsCompactElement (Finset.sup s f) := by
  apply _root_.isCompactElement_finsetSup <;> assumption

protected theorem CompleteLattice.isCompactElement_iff_exists_le_iSup_of_le_iSup.{u} {α : Type u} [CompleteLattice α] (k : α) : IsCompactElement k ↔ ∀ (ι : Type u) (s : ι → α), k ≤ iSup s → ∃ (t : Finset ι), k ≤ Finset.sup t s := by
  apply _root_.isCompactElement_iff_exists_le_iSup_of_le_iSup <;> assumption

protected theorem CompleteLattice.isSupClosedCompact_iff_wellFoundedGT.{u_2} (α : Type u_2) [CompleteLattice α] : CompleteLattice.IsSupClosedCompact α ↔ WellFoundedGT α := by
  apply _root_.isSupClosedCompact_iff_wellFoundedGT <;> assumption

theorem Complex.LogDeriv_exp : logDeriv Complex.exp = (1 : ℂ → ℂ) := by
  apply _root_.Complex.logDeriv_exp <;> assumption

theorem Complex.UnitClosedDisc.coe_smul_closedBall (z : Complex.UnitClosedDisc) (w : Complex.UnitDisc) : (↑(z • w) : ℂ) = (↑z : ℂ) * (↑w : ℂ) := by
  apply _root_.Complex.UnitClosedDisc.coe_closedBall_smul <;> assumption

theorem Complex.UnitDisc.coe_conj (z : Complex.UnitDisc) : (↑(Star.star z) : ℂ) = (starRingEnd ℂ : ℂ → ℂ) (↑z : ℂ) := by
  apply _root_.Complex.UnitDisc.coe_star <;> assumption

theorem Complex.UnitDisc.coe_smul_circle (z : Circle) (w : Complex.UnitDisc) : (↑(z • w) : ℂ) = (↑z : ℂ) * (↑w : ℂ) := by
  apply _root_.Complex.UnitDisc.coe_circle_smul <;> assumption

protected theorem Complex.UnitDisc.conj_conj (z : Complex.UnitDisc) : Star.star (Star.star z) = z := by
  apply _root_.star_star <;> assumption

protected theorem Complex.UnitDisc.conj_mul (z w : Complex.UnitDisc) : Star.star (z * w) = Star.star z * Star.star w := by
  apply _root_.star_mul' <;> assumption

theorem Complex.UnitDisc.conj_neg (z : Complex.UnitDisc) : Star.star (-z) = -Star.star z := by
  apply _root_.Complex.UnitDisc.star_neg <;> assumption

theorem Complex.UnitDisc.im_conj (z : Complex.UnitDisc) : Complex.UnitDisc.im (Star.star z) = -Complex.UnitDisc.im z := by
  apply _root_.Complex.UnitDisc.im_star <;> assumption

theorem Complex.UnitDisc.re_conj (z : Complex.UnitDisc) : Complex.UnitDisc.re (Star.star z) = Complex.UnitDisc.re z := by
  apply _root_.Complex.UnitDisc.re_star <;> assumption

theorem Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] {R₁ R₂ : ℝ} {f : ℂ → E} {c z₀ : ℂ} [StrictConvexSpace ℝ E] (hd : DifferentiableOn ℂ f (Metric.ball c R₁)) (h_maps : Set.MapsTo f (Metric.ball c R₁) (Metric.closedBall (f c) R₂)) (h_z₀ : z₀ ∈ Metric.ball c R₁) (h_eq : ‖dslope f c z₀‖ = R₂ / R₁) : Set.EqOn f (fun (z : ℂ) => f c + (z - c) • dslope f c z₀) (Metric.ball c R₁) := by
  apply _root_.Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div <;> assumption

theorem Complex.dist_le_dist_of_mapsTo_ball_self.{u_1, u_2} {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {R : ℝ} {f : E → F} {c z : E} (hd : DifferentiableOn ℂ f (Metric.ball c R)) (h_maps : Set.MapsTo f (Metric.ball c R) (Metric.closedBall (f c) R)) (hz : z ∈ Metric.ball c R) : Dist.dist (f z) (f c) ≤ Dist.dist z c := by
  apply _root_.Complex.dist_le_dist_of_mapsTo_ball <;> assumption

theorem Complex.hasSum_taylorSeries_on_emetric_ball.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] ⦃f : ℂ → E⦄ ⦃c : ℂ⦄ ⦃r : ENNReal⦄ (hf : DifferentiableOn ℂ f (Metric.eball c r)) ⦃z : ℂ⦄ (hz : z ∈ Metric.eball c r) : HasSum (fun (n : ℕ) => (↑(Nat.factorial n) : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c) (f z) := by
  apply _root_.Complex.hasSum_taylorSeries_on_eball <;> assumption

theorem Complex.integerComplement.add_coe_int_mem {x : ℂ} (a : ℤ) : x + (↑a : ℂ) ∈ Complex.integerComplement ↔ x ∈ Complex.integerComplement := by
  apply _root_.Complex.add_intCast_mem_integerComplement <;> assumption

theorem Complex.integerComplement.mem_iff {x : ℂ} : x ∈ Complex.integerComplement ↔ ¬∃ (n : ℤ), (↑n : ℂ) = x := by
  apply _root_.Complex.mem_integerComplement_iff <;> assumption

theorem Complex.norm_le_norm_of_mapsTo_ball_self.{u_1, u_2} {E : Type u_1} {F : Type u_2} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {R : ℝ} {f : E → F} {z : E} (hd : DifferentiableOn ℂ f (Metric.ball (0 : E) R)) (h_maps : Set.MapsTo f (Metric.ball (0 : E) R) (Metric.closedBall (0 : F) R)) (h₀ : f (0 : E) = (0 : F)) (hz : ‖z‖ < R) : ‖f z‖ ≤ ‖z‖ := by
  apply _root_.Complex.norm_le_norm_of_mapsTo_ball <;> assumption

theorem Complex.taylorSeries_eq_on_emetric_ball.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] ⦃f : ℂ → E⦄ ⦃c : ℂ⦄ ⦃r : ENNReal⦄ (hf : DifferentiableOn ℂ f (Metric.eball c r)) ⦃z : ℂ⦄ (hz : z ∈ Metric.eball c r) : ∑' (n : ℕ), (↑(Nat.factorial n) : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c = f z := by
  apply _root_.Complex.taylorSeries_eq_on_eball <;> assumption

theorem Complex.taylorSeries_eq_on_emetric_ball' ⦃c : ℂ⦄ ⦃r : ENNReal⦄ ⦃z : ℂ⦄ (hz : z ∈ Metric.eball c r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.eball c r)) : ∑' (n : ℕ), (↑(Nat.factorial n) : ℂ)⁻¹ * iteratedDeriv n f c * (z - c) ^ n = f z := by
  apply _root_.Complex.taylorSeries_eq_on_eball' <;> assumption

theorem Complex.uniformlyContinuous_im : UniformContinuous Complex.im := by
  apply _root_.Complex.uniformContinuous_im <;> assumption

theorem Complex.uniformlyContinuous_re : UniformContinuous Complex.re := by
  apply _root_.Complex.uniformContinuous_re <;> assumption

theorem ContinuousLinearMap.norm_extendTo𝕜'_bound.{u_1, u_3} {𝕜 : Type u_1} {F : Type u_3} [RCLike 𝕜] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] (fr : StrongDual ℝ F) (x : F) : ‖(StrongDual.extendRCLike fr : F → 𝕜) x‖ ≤ ‖fr‖ * ‖x‖ := by
  apply _root_.StrongDual.norm_extendRCLike_bound <;> assumption

theorem ContinuousLinearMap.postcomp_uniformConvergenceCLM_apply.{u_6, u_7, u_8, u_9, u_10, u_11} {𝕜₁ : Type u_6} {𝕜₂ : Type u_7} {𝕜₃ : Type u_8} [NormedField 𝕜₁] [NormedField 𝕜₂] [NormedField 𝕜₃] {σ : 𝕜₁ →+* 𝕜₂} {τ : 𝕜₂ →+* 𝕜₃} {ρ : 𝕜₁ →+* 𝕜₃} [RingHomCompTriple σ τ ρ] {E : Type u_9} {F : Type u_10} {G : Type u_11} [AddCommGroup E] [Module 𝕜₁ E] [AddCommGroup F] [Module 𝕜₂ F] [AddCommGroup G] [Module 𝕜₃ G] [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G] (𝔖 : Set (Set E)) [IsTopologicalAddGroup F] [IsTopologicalAddGroup G] [ContinuousConstSMul 𝕜₃ G] [ContinuousConstSMul 𝕜₂ F] (L : F →SL[τ] G) (f : UniformConvergenceCLM σ F 𝔖) : (ContinuousLinearMap.postcompUniformConvergenceCLM 𝔖 L : UniformConvergenceCLM σ F 𝔖 → UniformConvergenceCLM ρ G 𝔖) f = L ∘SL f := by
  apply _root_.ContinuousLinearMap.postcompUniformConvergenceCLM_apply <;> assumption

theorem ContinuousLinearMap.precomp_uniformConvergenceCLM_apply.{u_6, u_7, u_8, u_9, u_10, u_11} {𝕜₁ : Type u_6} {𝕜₂ : Type u_7} {𝕜₃ : Type u_8} [NormedField 𝕜₁] [NormedField 𝕜₂] [NormedField 𝕜₃] {σ : 𝕜₁ →+* 𝕜₂} {τ : 𝕜₂ →+* 𝕜₃} {ρ : 𝕜₁ →+* 𝕜₃} [RingHomCompTriple σ τ ρ] {E : Type u_9} {F : Type u_10} (G : Type u_11) [AddCommGroup E] [Module 𝕜₁ E] [AddCommGroup F] [Module 𝕜₂ F] [AddCommGroup G] [Module 𝕜₃ G] [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G] (𝔖 : Set (Set E)) (𝔗 : Set (Set F)) [IsTopologicalAddGroup G] [ContinuousConstSMul 𝕜₃ G] (L : E →SL[σ] F) (hL : Set.MapsTo (fun (x : Set E) => (⇑L : E → F) '' x) 𝔖 𝔗) (f : UniformConvergenceCLM τ G 𝔗) : (ContinuousLinearMap.precompUniformConvergenceCLM G 𝔖 𝔗 L hL : UniformConvergenceCLM τ G 𝔗 → UniformConvergenceCLM ρ G 𝔖) f = f ∘SL L := by
  apply _root_.ContinuousLinearMap.precompUniformConvergenceCLM_apply <;> assumption

theorem ContinuousMapZero.continuous_comp_left.{u_1, u_2, u_3} {X : Type u_1} {Y : Type u_2} {R : Type u_3} [Zero X] [Zero Y] [Zero R] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace R] (f : ContinuousMapZero X Y) : Continuous fun (g : ContinuousMapZero Y R) => ContinuousMapZero.comp g f := by
  apply _root_.ContinuousMapZero.continuous_precomp <;> assumption

theorem ConvexBody.hausdorffEdist_coe.{u_1} {V : Type u_1} [SeminormedAddCommGroup V] [NormedSpace ℝ V] (K L : ConvexBody V) : Metric.hausdorffEDist (↑K : Set V) (↑L : Set V) = EDist.edist K L := by
  apply _root_.ConvexBody.hausdorffEDist_coe <;> assumption

theorem ConvexBody.hausdorffEdist_ne_top.{u_1} {V : Type u_1} [SeminormedAddCommGroup V] [NormedSpace ℝ V] {K L : ConvexBody V} : Metric.hausdorffEDist (↑K : Set V) (↑L : Set V) ≠ ⊤ := by
  apply _root_.ConvexBody.hausdorffEDist_ne_top <;> assumption

protected theorem CovBy.irrefl.{u_1} {α : Type u_1} [Preorder α] : Std.Irrefl fun (x1 x2 : α) => x1 ⋖ x2 := by
  intros; infer_instance

theorem Dilation.mapsTo_emetric_ball.{u_1, u_2, u_4} {α : Type u_1} {β : Type u_2} {F : Type u_4} [PseudoEMetricSpace α] [PseudoEMetricSpace β] [FunLike F α β] [DilationClass F α β] (f : F) (x : α) (r : ENNReal) : Set.MapsTo (⇑f : α → β) (Metric.eball x r) (Metric.eball ((f : α → β) x) ((↑(Dilation.ratio f) : ENNReal) * r)) := by
  apply _root_.Dilation.mapsTo_eball <;> assumption

theorem Dilation.mapsTo_emetric_closedBall.{u_1, u_2, u_4} {α : Type u_1} {β : Type u_2} {F : Type u_4} [PseudoEMetricSpace α] [PseudoEMetricSpace β] [FunLike F α β] [DilationClass F α β] (f : F) (x : α) (r' : ENNReal) : Set.MapsTo (⇑f : α → β) (Metric.closedEBall x r') (Metric.closedEBall ((f : α → β) x) ((↑(Dilation.ratio f) : ENNReal) * r')) := by
  apply _root_.Dilation.mapsTo_closedEBall <;> assumption

theorem DyckWord.semilength_eq_numNodes_equivTree (p : DyckWord) : BinaryTree.numNodes (DyckWord.toTree p) = DyckWord.semilength p := by
  apply _root_.DyckWord.numNodes_toTree <;> assumption

theorem EMetric.Closeds.edist_eq.{u_1} {α : Type u_1} [EMetricSpace α] {s t : TopologicalSpace.Closeds α} : EDist.edist s t = Metric.hausdorffEDist (↑s : Set α) (↑t : Set α) := by
  apply _root_.TopologicalSpace.Closeds.edist_eq <;> assumption

theorem EMetric.Closeds.lipschitz_sup.{u_1} {α : Type u_1} [EMetricSpace α] : LipschitzWith (1 : NNReal) fun (p : TopologicalSpace.Closeds α × TopologicalSpace.Closeds α) => Prod.fst p ⊔ Prod.snd p := by
  apply _root_.TopologicalSpace.Closeds.lipschitz_sup <;> assumption

theorem EMetric.NonemptyCompacts.lipschitz_prod.{u_1, u_2} {α : Type u_1} {β : Type u_2} [EMetricSpace α] [EMetricSpace β] : LipschitzWith (1 : NNReal) fun (p : TopologicalSpace.NonemptyCompacts α × TopologicalSpace.NonemptyCompacts β) => Prod.fst p ×ˢ Prod.snd p := by
  apply _root_.TopologicalSpace.NonemptyCompacts.lipschitz_prod <;> assumption

theorem EMetric.NonemptyCompacts.lipschitz_sup.{u_1} {α : Type u_1} [EMetricSpace α] : LipschitzWith (1 : NNReal) fun (p : TopologicalSpace.NonemptyCompacts α × TopologicalSpace.NonemptyCompacts α) => Prod.fst p ⊔ Prod.snd p := by
  apply _root_.TopologicalSpace.NonemptyCompacts.lipschitz_sup <;> assumption

theorem EMetric.ball_disjoint.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} {ε₁ ε₂ : ENNReal} (h : ε₁ + ε₂ ≤ EDist.edist x y) : Disjoint (Metric.eball x ε₁) (Metric.eball y ε₂) := by
  apply _root_.Metric.eball_disjoint <;> assumption

theorem EMetric.ball_eq_empty_iff.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {ε : ENNReal} : Metric.eball x ε = ∅ ↔ ε = (0 : ENNReal) := by
  apply _root_.Metric.eball_eq_empty_iff <;> assumption

theorem EMetric.ball_mem_nhds.{u} {α : Type u} [PseudoEMetricSpace α] (x : α) {ε : ENNReal} (ε0 : (0 : ENNReal) < ε) : Metric.eball x ε ∈ nhds x := by
  apply _root_.Metric.eball_mem_nhds <;> assumption

protected theorem EMetric.ball_prod_same.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] (x : α) (y : β) (r : ENNReal) : Metric.eball x r ×ˢ Metric.eball y r = Metric.eball (x, y) r := by
  apply _root_.Metric.eball_prod_same <;> assumption

theorem EMetric.ball_subset.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} {ε₁ ε₂ : ENNReal} (h : EDist.edist x y + ε₁ ≤ ε₂) (h' : EDist.edist x y ≠ ⊤) : Metric.eball x ε₁ ⊆ Metric.eball y ε₂ := by
  apply _root_.Metric.eball_subset <;> assumption

theorem EMetric.ball_subset_ball.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {ε₁ ε₂ : ENNReal} (h : ε₁ ≤ ε₂) : Metric.eball x ε₁ ⊆ Metric.eball x ε₂ := by
  apply _root_.Metric.eball_subset_eball <;> assumption

theorem EMetric.ball_subset_closedBall.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {ε : ENNReal} : Metric.eball x ε ⊆ Metric.closedEBall x ε := by
  apply _root_.Metric.eball_subset_closedEBall <;> assumption

theorem EMetric.ball_zero.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} : Metric.eball x (0 : ENNReal) = ∅ := by
  apply _root_.Metric.eball_zero <;> assumption

theorem EMetric.closedBall_mem_nhds.{u} {α : Type u} [PseudoEMetricSpace α] (x : α) {ε : ENNReal} (ε0 : (0 : ENNReal) < ε) : Metric.closedEBall x ε ∈ nhds x := by
  apply _root_.Metric.closedEBall_mem_nhds <;> assumption

protected theorem EMetric.closedBall_prod_same.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] (x : α) (y : β) (r : ENNReal) : Metric.closedEBall x r ×ˢ Metric.closedEBall y r = Metric.closedEBall (x, y) r := by
  apply _root_.Metric.closedEBall_prod_same <;> assumption

theorem EMetric.closedBall_subset_closedBall.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {ε₁ ε₂ : ENNReal} (h : ε₁ ≤ ε₂) : Metric.closedEBall x ε₁ ⊆ Metric.closedEBall x ε₂ := by
  apply _root_.Metric.closedEBall_subset_closedEBall <;> assumption

theorem EMetric.closedBall_top.{u} {α : Type u} [PseudoEMetricSpace α] (x : α) : Metric.closedEBall x ⊤ = Set.univ := by
  apply _root_.Metric.closedEBall_top <;> assumption

theorem EMetric.closedBall_zero.{w} {γ : Type w} [EMetricSpace γ] (x : γ) : Metric.closedEBall x (0 : ENNReal) = {x} := by
  apply _root_.Metric.closedEBall_zero <;> assumption

theorem EMetric.continuous_infEdist.{u} {α : Type u} [PseudoEMetricSpace α] {s : Set α} : Continuous fun (x : α) => Metric.infEDist x s := by
  apply _root_.Metric.continuous_infEDist <;> assumption

theorem EMetric.continuous_infEdist_hausdorffEdist.{u_1} {α : Type u_1} [EMetricSpace α] : Continuous fun (p : α × TopologicalSpace.Closeds α) => Metric.infEDist (Prod.fst p) (↑(Prod.snd p) : Set α) := by
  apply _root_.TopologicalSpace.Closeds.continuous_infEDist <;> assumption

theorem EMetric.diam_ball.{u_2} {X : Type u_2} {x : X} [PseudoEMetricSpace X] {r : ENNReal} : Metric.ediam (Metric.eball x r) ≤ (2 : ENNReal) * r := by
  apply _root_.Metric.ediam_eball_le <;> assumption

theorem EMetric.diam_closedBall.{u_2} {X : Type u_2} {x : X} [PseudoEMetricSpace X] {r : ENNReal} : Metric.ediam (Metric.closedEBall x r) ≤ (2 : ENNReal) * r := by
  apply _root_.Metric.ediam_closedEBall_le <;> assumption

theorem EMetric.diam_closure.{u_1} {α : Type u_1} [PseudoEMetricSpace α] (s : Set α) : Metric.ediam (closure s) = Metric.ediam s := by
  apply _root_.Metric.ediam_closure <;> assumption

theorem EMetric.diam_eq_sSup.{u_2} {X : Type u_2} [PseudoEMetricSpace X] (s : Set X) : Metric.ediam s = SupSet.sSup (Set.image2 EDist.edist s s) := by
  apply _root_.Metric.ediam_eq_sSup <;> assumption

theorem EMetric.diam_eq_zero_iff.{u_2} {X : Type u_2} {s : Set X} [EMetricSpace X] : Metric.ediam s = (0 : ENNReal) ↔ Set.Subsingleton s := by
  apply _root_.Metric.ediam_eq_zero_iff <;> assumption

theorem EMetric.diam_iUnion_mem_option.{u_2, u_3} {X : Type u_2} [PseudoEMetricSpace X] {ι : Type u_3} (o : Option ι) (s : ι → Set X) : Metric.ediam (⋃ i ∈ o, s i) = ⨆ i ∈ o, Metric.ediam (s i) := by
  apply _root_.Metric.ediam_iUnion_mem_option <;> assumption

theorem EMetric.diam_image_le_iff.{u_1, u_2} {α : Type u_1} {X : Type u_2} [PseudoEMetricSpace X] {d : ENNReal} {f : α → X} {s : Set α} : Metric.ediam (f '' s) ≤ d ↔ ∀ x ∈ s, ∀ y ∈ s, EDist.edist (f x) (f y) ≤ d := by
  apply _root_.Metric.ediam_image_le_iff <;> assumption

theorem EMetric.diam_insert.{u_2} {X : Type u_2} {s : Set X} {x : X} [PseudoEMetricSpace X] : Metric.ediam (Insert.insert x s) = Max.max (⨆ y ∈ s, EDist.edist x y) (Metric.ediam s) := by
  apply _root_.Metric.ediam_insert <;> assumption

theorem EMetric.diam_le.{u_2} {X : Type u_2} {s : Set X} [PseudoEMetricSpace X] {d : ENNReal} (h : ∀ x ∈ s, ∀ y ∈ s, EDist.edist x y ≤ d) : Metric.ediam s ≤ d := by
  apply _root_.Metric.ediam_le <;> assumption

theorem EMetric.diam_le_iff.{u_2} {X : Type u_2} {s : Set X} [PseudoEMetricSpace X] {d : ENNReal} : Metric.ediam s ≤ d ↔ ∀ x ∈ s, ∀ y ∈ s, EDist.edist x y ≤ d := by
  apply _root_.Metric.ediam_le_iff <;> assumption

theorem EMetric.diam_mono.{u_2} {X : Type u_2} {s t : Set X} [PseudoEMetricSpace X] (h : s ⊆ t) : Metric.ediam s ≤ Metric.ediam t := by
  apply _root_.Metric.ediam_mono <;> assumption

theorem EMetric.diam_pair.{u_2} {X : Type u_2} {x y : X} [PseudoEMetricSpace X] : Metric.ediam {x, y} = EDist.edist x y := by
  apply _root_.Metric.ediam_pair <;> assumption

theorem EMetric.diam_pi_le_of_le.{u_3, u_4} {ι : Type u_3} {X : ι → Type u_4} [Fintype ι] [(i : ι) → PseudoEMetricSpace (X i)] {s : (i : ι) → Set (X i)} {c : ENNReal} (h : ∀ (b : ι), Metric.ediam (s b) ≤ c) : Metric.ediam (Set.pi Set.univ s) ≤ c := by
  apply _root_.Metric.ediam_pi_le_of_le <;> assumption

theorem EMetric.diam_pos_iff.{u_2} {X : Type u_2} {s : Set X} [EMetricSpace X] : (0 : ENNReal) < Metric.ediam s ↔ Set.Nontrivial s := by
  apply _root_.Metric.ediam_pos_iff <;> assumption

theorem EMetric.diam_pos_iff'.{u_2} {X : Type u_2} {s : Set X} [EMetricSpace X] : (0 : ENNReal) < Metric.ediam s ↔ ∃ x ∈ s, ∃ y ∈ s, x ≠ y := by
  apply _root_.Metric.ediam_pos_iff' <;> assumption

theorem EMetric.diam_singleton.{u_2} {X : Type u_2} {x : X} [PseudoEMetricSpace X] : Metric.ediam {x} = (0 : ENNReal) := by
  apply _root_.Metric.ediam_singleton <;> assumption

theorem EMetric.diam_subsingleton.{u_2} {X : Type u_2} {s : Set X} [PseudoEMetricSpace X] (hs : Set.Subsingleton s) : Metric.ediam s = (0 : ENNReal) := by
  apply _root_.Metric.ediam_subsingleton <;> assumption

theorem EMetric.diam_triple.{u_2} {X : Type u_2} {x y z : X} [PseudoEMetricSpace X] : Metric.ediam {x, y, z} = Max.max (Max.max (EDist.edist x y) (EDist.edist x z)) (EDist.edist y z) := by
  apply _root_.Metric.ediam_triple <;> assumption

theorem EMetric.diam_union.{u_2} {X : Type u_2} {s t : Set X} {x y : X} [PseudoEMetricSpace X] (xs : x ∈ s) (yt : y ∈ t) : Metric.ediam (s ∪ t) ≤ Metric.ediam s + EDist.edist x y + Metric.ediam t := by
  apply _root_.Metric.ediam_union_le_add_edist <;> assumption

theorem EMetric.diam_union'.{u_2} {X : Type u_2} {s t : Set X} [PseudoEMetricSpace X] (h : Set.Nonempty (s ∩ t)) : Metric.ediam (s ∪ t) ≤ Metric.ediam s + Metric.ediam t := by
  apply _root_.Metric.ediam_union_le <;> assumption

theorem EMetric.disjoint_closedBall_of_lt_infEdist.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s : Set α} {r : ENNReal} (h : r < Metric.infEDist x s) : Disjoint (Metric.closedEBall x r) s := by
  apply _root_.Metric.disjoint_closedEBall_of_lt_infEDist <;> assumption

theorem EMetric.edist_le_diam_of_mem.{u_2} {X : Type u_2} {s : Set X} {x y : X} [PseudoEMetricSpace X] (hx : x ∈ s) (hy : y ∈ s) : EDist.edist x y ≤ Metric.ediam s := by
  apply _root_.Metric.edist_le_ediam_of_mem <;> assumption

theorem EMetric.edist_le_infEdist_add_ediam.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} {s : Set α} (hy : y ∈ s) : EDist.edist x y ≤ Metric.infEDist x s + Metric.ediam s := by
  apply _root_.Metric.edist_le_infEDist_add_ediam <;> assumption

theorem EMetric.edist_le_of_diam_le.{u_2} {X : Type u_2} {s : Set X} {x y : X} [PseudoEMetricSpace X] {d : ENNReal} (hx : x ∈ s) (hy : y ∈ s) (hd : Metric.ediam s ≤ d) : EDist.edist x y ≤ d := by
  apply _root_.Metric.edist_le_of_ediam_le <;> assumption

theorem EMetric.empty_or_nonempty_of_hausdorffEdist_ne_top.{u} {α : Type u} [PseudoEMetricSpace α] {s t : Set α} (fin : Metric.hausdorffEDist s t ≠ ⊤) : s = ∅ ∧ t = ∅ ∨ Set.Nonempty s ∧ Set.Nonempty t := by
  apply _root_.Metric.empty_or_nonempty_of_hausdorffEDist_ne_top <;> assumption

theorem EMetric.eventually_nhds_zero_forall_closedBall_subset.{u_1, u_2} {ι : Type u_1} {X : Type u_2} [EMetricSpace X] {K U : ι → Set X} (hK : ∀ (i : ι), IsClosed (K i)) (hU : ∀ (i : ι), IsOpen (U i)) (hKU : ∀ (i : ι), K i ⊆ U i) (hfin : LocallyFinite K) (x : X) : ∀ᶠ (p : ENNReal × X) in nhds (0 : ENNReal) ×ˢ nhds x, ∀ (i : ι), Prod.snd p ∈ K i → Metric.closedEBall (Prod.snd p) (Prod.fst p) ⊆ U i := by
  apply _root_.Metric.eventually_nhds_zero_forall_closedEBall_subset <;> assumption

theorem EMetric.exists_ball_subset_ball.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} {ε : ENNReal} (h : y ∈ Metric.eball x ε) : ∃ ε' > (0 : ENNReal), Metric.eball y ε' ⊆ Metric.eball x ε := by
  apply _root_.Metric.exists_eball_subset_eball <;> assumption

theorem EMetric.exists_continuous_eNNReal_forall_closedBall_subset.{u_1, u_2} {ι : Type u_1} {X : Type u_2} [EMetricSpace X] {K U : ι → Set X} (hK : ∀ (i : ι), IsClosed (K i)) (hU : ∀ (i : ι), IsOpen (U i)) (hKU : ∀ (i : ι), K i ⊆ U i) (hfin : LocallyFinite K) : ∃ (δ : C(X, ENNReal)), (∀ (x : X), (0 : ENNReal) < (δ : X → ENNReal) x) ∧ ∀ (i : ι), ∀ x ∈ K i, Metric.closedEBall x ((δ : X → ENNReal) x) ⊆ U i := by
  apply _root_.Metric.exists_continuous_ennreal_forall_closedEBall_subset <;> assumption

theorem EMetric.exists_continuous_nnreal_forall_closedBall_subset.{u_1, u_2} {ι : Type u_1} {X : Type u_2} [EMetricSpace X] {K U : ι → Set X} (hK : ∀ (i : ι), IsClosed (K i)) (hU : ∀ (i : ι), IsOpen (U i)) (hKU : ∀ (i : ι), K i ⊆ U i) (hfin : LocallyFinite K) : ∃ (δ : C(X, NNReal)), (∀ (x : X), (0 : NNReal) < (δ : X → NNReal) x) ∧ ∀ (i : ι), ∀ x ∈ K i, Metric.closedEBall x (↑((δ : X → NNReal) x) : ENNReal) ⊆ U i := by
  apply _root_.Metric.exists_continuous_nnreal_forall_closedEBall_subset <;> assumption

theorem EMetric.exists_continuous_real_forall_closedBall_subset.{u_1, u_2} {ι : Type u_1} {X : Type u_2} [EMetricSpace X] {K U : ι → Set X} (hK : ∀ (i : ι), IsClosed (K i)) (hU : ∀ (i : ι), IsOpen (U i)) (hKU : ∀ (i : ι), K i ⊆ U i) (hfin : LocallyFinite K) : ∃ (δ : C(X, ℝ)), (∀ (x : X), (0 : ℝ) < (δ : X → ℝ) x) ∧ ∀ (i : ι), ∀ x ∈ K i, Metric.closedEBall x (ENNReal.ofReal ((δ : X → ℝ) x)) ⊆ U i := by
  apply _root_.Metric.exists_continuous_real_forall_closedEBall_subset <;> assumption

theorem EMetric.exists_edist_lt_of_hausdorffEdist_lt.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s t : Set α} {r : ENNReal} (h : x ∈ s) (H : Metric.hausdorffEDist s t < r) : ∃ y ∈ t, EDist.edist x y < r := by
  apply _root_.Metric.exists_edist_lt_of_hausdorffEDist_lt <;> assumption

theorem EMetric.exists_forall_closedBall_subset_aux₁.{u_1, u_2} {ι : Type u_1} {X : Type u_2} [EMetricSpace X] {K U : ι → Set X} (hK : ∀ (i : ι), IsClosed (K i)) (hU : ∀ (i : ι), IsOpen (U i)) (hKU : ∀ (i : ι), K i ⊆ U i) (hfin : LocallyFinite K) (x : X) : ∃ (r : ℝ), ∀ᶠ (y : X) in nhds x, r ∈ Set.Ioi (0 : ℝ) ∩ ENNReal.ofReal ⁻¹' ⋂ (i : ι), ⋂ (_ : y ∈ K i), {r : ENNReal | Metric.closedEBall y r ⊆ U i} := by
  apply _root_.Metric.exists_forall_closedEBall_subset_aux₁ <;> assumption

theorem EMetric.exists_forall_closedBall_subset_aux₂.{u_1, u_2} {ι : Type u_1} {X : Type u_2} [EMetricSpace X] {K U : ι → Set X} (y : X) : Convex ℝ (Set.Ioi (0 : ℝ) ∩ ENNReal.ofReal ⁻¹' ⋂ (i : ι), ⋂ (_ : y ∈ K i), {r : ENNReal | Metric.closedEBall y r ⊆ U i}) := by
  apply _root_.Metric.exists_forall_closedEBall_subset_aux₂ <;> assumption

theorem EMetric.exists_pos_forall_lt_edist.{u} {α : Type u} [PseudoEMetricSpace α] {s t : Set α} (hs : IsCompact s) (ht : IsClosed t) (hst : Disjoint s t) : ∃ (r : NNReal), (0 : NNReal) < r ∧ ∀ x ∈ s, ∀ y ∈ t, (↑r : ENNReal) < EDist.edist x y := by
  apply _root_.Metric.exists_pos_forall_lt_edist <;> assumption

theorem EMetric.exists_real_pos_lt_infEdist_of_notMem_closure.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {E : Set α} (h : x ∉ closure E) : ∃ (ε : ℝ), (0 : ℝ) < ε ∧ ENNReal.ofReal ε < Metric.infEDist x E := by
  apply _root_.Metric.exists_real_pos_lt_infEDist_of_notMem_closure <;> assumption

theorem EMetric.hausdorffEdist_closure.{u} {α : Type u} [PseudoEMetricSpace α] {s t : Set α} : Metric.hausdorffEDist (closure s) (closure t) = Metric.hausdorffEDist s t := by
  apply _root_.Metric.hausdorffEDist_closure <;> assumption

theorem EMetric.hausdorffEdist_closure₁.{u} {α : Type u} [PseudoEMetricSpace α] {s t : Set α} : Metric.hausdorffEDist (closure s) t = Metric.hausdorffEDist s t := by
  apply _root_.Metric.hausdorffEDist_closure_left <;> assumption

theorem EMetric.hausdorffEdist_closure₂.{u} {α : Type u} [PseudoEMetricSpace α] {s t : Set α} : Metric.hausdorffEDist s (closure t) = Metric.hausdorffEDist s t := by
  apply _root_.Metric.hausdorffEDist_closure_right <;> assumption

theorem EMetric.hausdorffEdist_comm.{u} {α : Type u} [PseudoEMetricSpace α] {s t : Set α} : Metric.hausdorffEDist s t = Metric.hausdorffEDist t s := by
  apply _root_.Metric.hausdorffEDist_comm <;> assumption

theorem EMetric.hausdorffEdist_def.{u_2} {α : Type u_2} [PseudoEMetricSpace α] (s t : Set α) : Metric.hausdorffEDist s t = Max.max (⨆ x ∈ s, Metric.infEDist x t) (⨆ y ∈ t, Metric.infEDist y s) := by
  apply _root_.Metric.hausdorffEDist_def <;> assumption

theorem EMetric.hausdorffEdist_empty.{u} {α : Type u} [PseudoEMetricSpace α] {s : Set α} (ne : Set.Nonempty s) : Metric.hausdorffEDist s ∅ = ⊤ := by
  apply _root_.Metric.hausdorffEDist_empty <;> assumption

theorem EMetric.hausdorffEdist_iUnion_le.{u, u_2} {α : Type u} [PseudoEMetricSpace α] {ι : Sort u_2} {s t : ι → Set α} : Metric.hausdorffEDist (⋃ (i : ι), s i) (⋃ (i : ι), t i) ≤ ⨆ (i : ι), Metric.hausdorffEDist (s i) (t i) := by
  apply _root_.Metric.hausdorffEDist_iUnion_le <;> assumption

theorem EMetric.hausdorffEdist_image.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] {s t : Set α} {Φ : α → β} (h : Isometry Φ) : Metric.hausdorffEDist (Φ '' s) (Φ '' t) = Metric.hausdorffEDist s t := by
  apply _root_.Metric.hausdorffEDist_image <;> assumption

theorem EMetric.hausdorffEdist_le_ediam.{u} {α : Type u} [PseudoEMetricSpace α] {s t : Set α} (hs : Set.Nonempty s) (ht : Set.Nonempty t) : Metric.hausdorffEDist s t ≤ Metric.ediam (s ∪ t) := by
  apply _root_.Metric.hausdorffEDist_le_ediam <;> assumption

theorem EMetric.hausdorffEdist_le_of_infEdist.{u} {α : Type u} [PseudoEMetricSpace α] {s t : Set α} {r : ENNReal} (H1 : ∀ x ∈ s, Metric.infEDist x t ≤ r) (H2 : ∀ x ∈ t, Metric.infEDist x s ≤ r) : Metric.hausdorffEDist s t ≤ r := by
  apply _root_.Metric.hausdorffEDist_le_of_infEDist <;> assumption

theorem EMetric.hausdorffEdist_le_of_mem_edist.{u} {α : Type u} [PseudoEMetricSpace α] {s t : Set α} {r : ENNReal} (H1 : ∀ x ∈ s, ∃ y ∈ t, EDist.edist x y ≤ r) (H2 : ∀ x ∈ t, ∃ y ∈ s, EDist.edist x y ≤ r) : Metric.hausdorffEDist s t ≤ r := by
  apply _root_.Metric.hausdorffEDist_le_of_mem_edist <;> assumption

theorem EMetric.hausdorffEdist_le_of_mem_hausdorffEntourage.{u_1} {α : Type u_1} [PseudoEMetricSpace α] {s t : Set α} {δ : ENNReal} (h : (s, t) ∈ hausdorffEntourage {p : α × α | EDist.edist (Prod.fst p) (Prod.snd p) ≤ δ}) : Metric.hausdorffEDist s t ≤ δ := by
  apply _root_.Metric.hausdorffEDist_le_of_mem_hausdorffEntourage <;> assumption

theorem EMetric.hausdorffEdist_prod_le.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] {s₁ t₁ : Set α} {s₂ t₂ : Set β} : Metric.hausdorffEDist (s₁ ×ˢ s₂) (t₁ ×ˢ t₂) ≤ Max.max (Metric.hausdorffEDist s₁ t₁) (Metric.hausdorffEDist s₂ t₂) := by
  apply _root_.Metric.hausdorffEDist_prod_le <;> assumption

theorem EMetric.hausdorffEdist_self.{u} {α : Type u} [PseudoEMetricSpace α] {s : Set α} : Metric.hausdorffEDist s s = (0 : ENNReal) := by
  apply _root_.Metric.hausdorffEDist_self <;> assumption

theorem EMetric.hausdorffEdist_self_closure.{u} {α : Type u} [PseudoEMetricSpace α] {s : Set α} : Metric.hausdorffEDist s (closure s) = (0 : ENNReal) := by
  apply _root_.Metric.hausdorffEDist_self_closure <;> assumption

theorem EMetric.hausdorffEdist_singleton.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} : Metric.hausdorffEDist {x} {y} = EDist.edist x y := by
  apply _root_.Metric.hausdorffEDist_singleton <;> assumption

theorem EMetric.hausdorffEdist_triangle.{u} {α : Type u} [PseudoEMetricSpace α] {s t u : Set α} : Metric.hausdorffEDist s u ≤ Metric.hausdorffEDist s t + Metric.hausdorffEDist t u := by
  apply _root_.Metric.hausdorffEDist_triangle <;> assumption

theorem EMetric.hausdorffEdist_union_le.{u} {α : Type u} [PseudoEMetricSpace α] {s₁ s₂ t₁ t₂ : Set α} : Metric.hausdorffEDist (s₁ ∪ s₂) (t₁ ∪ t₂) ≤ Max.max (Metric.hausdorffEDist s₁ t₁) (Metric.hausdorffEDist s₂ t₂) := by
  apply _root_.Metric.hausdorffEDist_union_le <;> assumption

theorem EMetric.hausdorffEdist_zero_iff_closure_eq_closure.{u} {α : Type u} [PseudoEMetricSpace α] {s t : Set α} : Metric.hausdorffEDist s t = (0 : ENNReal) ↔ closure s = closure t := by
  apply _root_.Metric.hausdorffEDist_zero_iff_closure_eq_closure <;> assumption

theorem EMetric.hausdorffEdist_zero_iff_eq_of_closed.{u} {α : Type u} [PseudoEMetricSpace α] {s t : Set α} (hs : IsClosed s) (ht : IsClosed t) : Metric.hausdorffEDist s t = (0 : ENNReal) ↔ s = t := by
  apply _root_.IsClosed.hausdorffEDist_zero_iff <;> assumption

theorem EMetric.infEdist_anti.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s t : Set α} (h : s ⊆ t) : Metric.infEDist x t ≤ Metric.infEDist x s := by
  apply _root_.Metric.infEDist_anti <;> assumption

theorem EMetric.infEdist_biUnion.{u, u_2} {α : Type u} [PseudoEMetricSpace α] {ι : Type u_2} (f : ι → Set α) (I : Set ι) (x : α) : Metric.infEDist x (⋃ i ∈ I, f i) = ⨅ i ∈ I, Metric.infEDist x (f i) := by
  apply _root_.Metric.infEDist_biUnion <;> assumption

theorem EMetric.infEdist_closure.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s : Set α} : Metric.infEDist x (closure s) = Metric.infEDist x s := by
  apply _root_.Metric.infEDist_closure <;> assumption

theorem EMetric.infEdist_closure_pos_iff_notMem_closure.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {E : Set α} : (0 : ENNReal) < Metric.infEDist x (closure E) ↔ x ∉ closure E := by
  apply _root_.Metric.infEDist_closure_pos_iff_notMem_closure <;> assumption

theorem EMetric.infEdist_empty.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} : Metric.infEDist x ∅ = ⊤ := by
  apply _root_.Metric.infEDist_empty <;> assumption

theorem EMetric.infEdist_iUnion.{u, u_1} {ι : Sort u_1} {α : Type u} [PseudoEMetricSpace α] (f : ι → Set α) (x : α) : Metric.infEDist x (⋃ (i : ι), f i) = ⨅ (i : ι), Metric.infEDist x (f i) := by
  apply _root_.Metric.infEDist_iUnion <;> assumption

theorem EMetric.infEdist_image.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] {x : α} {t : Set α} {Φ : α → β} (hΦ : Isometry Φ) : Metric.infEDist (Φ x) (Φ '' t) = Metric.infEDist x t := by
  apply _root_.Metric.infEDist_image <;> assumption

theorem EMetric.infEdist_le_edist_add_infEdist.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} {s : Set α} : Metric.infEDist x s ≤ EDist.edist x y + Metric.infEDist y s := by
  apply _root_.Metric.infEDist_le_edist_add_infEDist <;> assumption

theorem EMetric.infEdist_le_edist_of_mem.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} {s : Set α} (h : y ∈ s) : Metric.infEDist x s ≤ EDist.edist x y := by
  apply _root_.Metric.infEDist_le_edist_of_mem <;> assumption

theorem EMetric.infEdist_le_hausdorffEdist_of_mem.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s t : Set α} (h : x ∈ s) : Metric.infEDist x t ≤ Metric.hausdorffEDist s t := by
  apply _root_.Metric.infEDist_le_hausdorffEDist_of_mem <;> assumption

theorem EMetric.infEdist_le_infEdist_add_edist.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} {s : Set α} : Metric.infEDist x s ≤ Metric.infEDist y s + EDist.edist x y := by
  apply _root_.Metric.infEDist_le_infEDist_add_edist <;> assumption

theorem EMetric.infEdist_le_infEdist_add_hausdorffEdist.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s t : Set α} : Metric.infEDist x t ≤ Metric.infEDist x s + Metric.hausdorffEDist s t := by
  apply _root_.Metric.infEDist_le_infEDist_add_hausdorffEDist <;> assumption

theorem EMetric.infEdist_lt_iff.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s : Set α} {r : ENNReal} : Metric.infEDist x s < r ↔ ∃ y ∈ s, EDist.edist x y < r := by
  apply _root_.Metric.infEDist_lt_iff <;> assumption

theorem EMetric.infEdist_pos_iff_notMem_closure.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {E : Set α} : (0 : ENNReal) < Metric.infEDist x E ↔ x ∉ closure E := by
  apply _root_.Metric.infEDist_pos_iff_notMem_closure <;> assumption

theorem EMetric.infEdist_prod.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] (x : α × β) (s : Set α) (t : Set β) : Metric.infEDist x (s ×ˢ t) = Max.max (Metric.infEDist (Prod.fst x) s) (Metric.infEDist (Prod.snd x) t) := by
  apply _root_.Metric.infEDist_prod <;> assumption

theorem EMetric.infEdist_singleton.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} : Metric.infEDist x {y} = EDist.edist x y := by
  apply _root_.Metric.infEDist_singleton <;> assumption

theorem EMetric.infEdist_union.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s t : Set α} : Metric.infEDist x (s ∪ t) = Min.min (Metric.infEDist x s) (Metric.infEDist x t) := by
  apply _root_.Metric.infEDist_union <;> assumption

theorem EMetric.infEdist_zero_of_mem.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s : Set α} (h : x ∈ s) : Metric.infEDist x s = (0 : ENNReal) := by
  apply _root_.Metric.infEDist_zero_of_mem <;> assumption

theorem EMetric.instNontrivialTopologyOfNontrivial.{u_2} {α : Type u_2} [EMetricSpace α] [Nontrivial α] : NontrivialTopology α := by
  intros; infer_instance

theorem EMetric.isClosed_ball_top.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} : IsClosed (Metric.eball x ⊤) := by
  apply _root_.Metric.isClosed_eball_top <;> assumption

theorem EMetric.isClosed_closedBall.{u_1} {α : Type u_1} [PseudoEMetricSpace α] {a : α} {r : ENNReal} : IsClosed (Metric.closedEBall a r) := by
  apply _root_.Metric.isClosed_closedEBall <;> assumption

theorem EMetric.isOpen_ball.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {ε : ENNReal} : IsOpen (Metric.eball x ε) := by
  apply _root_.Metric.isOpen_eball <;> assumption

theorem EMetric.le_infEdist.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s : Set α} {d : ENNReal} : d ≤ Metric.infEDist x s ↔ ∀ y ∈ s, d ≤ EDist.edist x y := by
  apply _root_.Metric.le_infEDist <;> assumption

theorem EMetric.measure_ball_pos.{u_1} {X : Type u_1} [PseudoEMetricSpace X] {m : MeasurableSpace X} (μ : MeasureTheory.Measure X) [MeasureTheory.Measure.IsOpenPosMeasure μ] (x : X) {r : ENNReal} (hr : r ≠ (0 : ENNReal)) : (0 : ENNReal) < (μ : Set X → ENNReal) (Metric.eball x r) := by
  apply _root_.Metric.measure_eball_pos <;> assumption

theorem EMetric.measure_closedBall_pos.{u_1} {X : Type u_1} [PseudoEMetricSpace X] {m : MeasurableSpace X} (μ : MeasureTheory.Measure X) [MeasureTheory.Measure.IsOpenPosMeasure μ] (x : X) {r : ENNReal} (hr : r ≠ (0 : ENNReal)) : (0 : ENNReal) < (μ : Set X → ENNReal) (Metric.closedEBall x r) := by
  apply _root_.Metric.measure_closedEBall_pos <;> assumption

theorem EMetric.mem_ball.{u} {α : Type u} [EDist α] {x y : α} {ε : ENNReal} : y ∈ Metric.eball x ε ↔ EDist.edist y x < ε := by
  apply _root_.Metric.mem_eball <;> assumption

theorem EMetric.mem_ball'.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} {ε : ENNReal} : y ∈ Metric.eball x ε ↔ EDist.edist x y < ε := by
  apply _root_.Metric.mem_eball' <;> assumption

theorem EMetric.mem_ball_comm.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} {ε : ENNReal} : x ∈ Metric.eball y ε ↔ y ∈ Metric.eball x ε := by
  apply _root_.Metric.mem_eball_comm <;> assumption

theorem EMetric.mem_ball_self.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {ε : ENNReal} (h : (0 : ENNReal) < ε) : x ∈ Metric.eball x ε := by
  apply _root_.Metric.mem_eball_self <;> assumption

theorem EMetric.mem_closedBall.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} {ε : ENNReal} : y ∈ Metric.closedEBall x ε ↔ EDist.edist y x ≤ ε := by
  apply _root_.Metric.mem_closedEBall <;> assumption

theorem EMetric.mem_closedBall'.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} {ε : ENNReal} : y ∈ Metric.closedEBall x ε ↔ EDist.edist x y ≤ ε := by
  apply _root_.Metric.mem_closedEBall' <;> assumption

theorem EMetric.mem_closedBall_comm.{u} {α : Type u} [PseudoEMetricSpace α] {x y : α} {ε : ENNReal} : x ∈ Metric.closedEBall y ε ↔ y ∈ Metric.closedEBall x ε := by
  apply _root_.Metric.mem_closedEBall_comm <;> assumption

theorem EMetric.mem_closedBall_self.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {ε : ENNReal} : x ∈ Metric.closedEBall x ε := by
  apply _root_.Metric.mem_closedEBall_self <;> assumption

theorem EMetric.mem_closure_iff_infEdist_zero.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s : Set α} : x ∈ closure s ↔ Metric.infEDist x s = (0 : ENNReal) := by
  apply _root_.Metric.mem_closure_iff_infEDist_zero <;> assumption

theorem EMetric.mem_hausdorffEntourage_of_hausdorffEdist_lt.{u_1} {α : Type u_1} [PseudoEMetricSpace α] {s t : Set α} {δ : ENNReal} (h : Metric.hausdorffEDist s t < δ) : (s, t) ∈ hausdorffEntourage {p : α × α | EDist.edist (Prod.fst p) (Prod.snd p) < δ} := by
  apply _root_.Metric.mem_hausdorffEntourage_of_hausdorffEDist_lt <;> assumption

theorem EMetric.mem_iff_infEdist_zero_of_closed.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s : Set α} (h : IsClosed s) : x ∈ s ↔ Metric.infEDist x s = (0 : ENNReal) := by
  apply _root_.Metric.mem_iff_infEDist_zero_of_closed <;> assumption

theorem EMetric.nhdsWithin_basis_closed_eball.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s : Set α} : Filter.HasBasis (nhdsWithin x s) (fun (ε : ENNReal) => (0 : ENNReal) < ε) fun (ε : ENNReal) => Metric.closedEBall x ε ∩ s := by
  apply _root_.Metric.nhdsWithin_basis_closedEBall <;> assumption

theorem EMetric.nhdsWithin_basis_eball.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} {s : Set α} : Filter.HasBasis (nhdsWithin x s) (fun (ε : ENNReal) => (0 : ENNReal) < ε) fun (ε : ENNReal) => Metric.eball x ε ∩ s := by
  apply _root_.Metric.nhdsWithin_basis_eball <;> assumption

theorem EMetric.nhds_basis_closed_eball.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} : Filter.HasBasis (nhds x) (fun (ε : ENNReal) => (0 : ENNReal) < ε) (Metric.closedEBall x) := by
  apply _root_.Metric.nhds_basis_closedEBall <;> assumption

protected theorem EMetric.nhds_basis_eball.{u} {α : Type u} [PseudoEMetricSpace α] {x : α} : Filter.HasBasis (nhds x) (fun (ε : ENNReal) => (0 : ENNReal) < ε) (Metric.eball x) := by
  apply _root_.Metric.nhds_basis_eball <;> assumption

theorem EMetric.nonempty_of_hausdorffEdist_ne_top.{u} {α : Type u} [PseudoEMetricSpace α] {s t : Set α} (hs : Set.Nonempty s) (fin : Metric.hausdorffEDist s t ≠ ⊤) : Set.Nonempty t := by
  apply _root_.Metric.nonempty_of_hausdorffEDist_ne_top <;> assumption

theorem EMetric.ordConnected_setOf_ball_subset.{u} {α : Type u} [PseudoEMetricSpace α] (x : α) (s : Set α) : Set.OrdConnected {r : ENNReal | Metric.eball x r ⊆ s} := by
  apply _root_.Metric.ordConnected_setOfPred_eball_subset <;> assumption

theorem EMetric.ordConnected_setOf_closedBall_subset.{u} {α : Type u} [PseudoEMetricSpace α] (x : α) (s : Set α) : Set.OrdConnected {r : ENNReal | Metric.closedEBall x r ⊆ s} := by
  apply _root_.Metric.ordConnected_setOfPred_closedEBall_subset <;> assumption

theorem EMetric.preimage_add_left_ball.{v} {G : Type v} [AddGroup G] [PseudoEMetricSpace G] [IsIsometricVAdd G G] (a b : G) (r : ENNReal) : (fun (x : G) => a + x) ⁻¹' Metric.eball b r = Metric.eball (-a + b) r := by
  apply _root_.Metric.preimage_add_left_eball <;> assumption

theorem EMetric.preimage_add_left_closedBall.{v} {G : Type v} [AddGroup G] [PseudoEMetricSpace G] [IsIsometricVAdd G G] (a b : G) (r : ENNReal) : (fun (x : G) => a + x) ⁻¹' Metric.closedEBall b r = Metric.closedEBall (-a + b) r := by
  apply _root_.Metric.preimage_add_left_closedEBall <;> assumption

theorem EMetric.preimage_add_right_ball.{v} {G : Type v} [AddGroup G] [PseudoEMetricSpace G] [IsIsometricVAdd Gᵃᵒᵖ G] (a b : G) (r : ENNReal) : (fun (x : G) => x + a) ⁻¹' Metric.eball b r = Metric.eball (b - a) r := by
  apply _root_.Metric.preimage_add_right_eball <;> assumption

theorem EMetric.preimage_add_right_closedBall.{v} {G : Type v} [AddGroup G] [PseudoEMetricSpace G] [IsIsometricVAdd Gᵃᵒᵖ G] (a b : G) (r : ENNReal) : (fun (x : G) => x + a) ⁻¹' Metric.closedEBall b r = Metric.closedEBall (b - a) r := by
  apply _root_.Metric.preimage_add_right_closedEBall <;> assumption

theorem EMetric.preimage_mul_left_ball.{v} {G : Type v} [Group G] [PseudoEMetricSpace G] [IsIsometricSMul G G] (a b : G) (r : ENNReal) : (fun (x : G) => a * x) ⁻¹' Metric.eball b r = Metric.eball (a⁻¹ * b) r := by
  apply _root_.Metric.preimage_mul_left_eball <;> assumption

theorem EMetric.preimage_mul_left_closedBall.{v} {G : Type v} [Group G] [PseudoEMetricSpace G] [IsIsometricSMul G G] (a b : G) (r : ENNReal) : (fun (x : G) => a * x) ⁻¹' Metric.closedEBall b r = Metric.closedEBall (a⁻¹ * b) r := by
  apply _root_.Metric.preimage_mul_left_closedEBall <;> assumption

theorem EMetric.preimage_mul_right_ball.{v} {G : Type v} [Group G] [PseudoEMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] (a b : G) (r : ENNReal) : (fun (x : G) => x * a) ⁻¹' Metric.eball b r = Metric.eball (b / a) r := by
  apply _root_.Metric.preimage_mul_right_eball <;> assumption

theorem EMetric.preimage_mul_right_closedBall.{v} {G : Type v} [Group G] [PseudoEMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G] (a b : G) (r : ENNReal) : (fun (x : G) => x * a) ⁻¹' Metric.closedEBall b r = Metric.closedEBall (b / a) r := by
  apply _root_.Metric.preimage_mul_right_closedEBall <;> assumption

theorem EMetric.preimage_smul_ball.{v, w} {G : Type v} {X : Type w} [PseudoEMetricSpace X] [Group G] [MulAction G X] [IsIsometricSMul G X] (c : G) (x : X) (r : ENNReal) : (fun (x : X) => c • x) ⁻¹' Metric.eball x r = Metric.eball (c⁻¹ • x) r := by
  apply _root_.Metric.preimage_smul_eball <;> assumption

theorem EMetric.preimage_smul_closedBall.{v, w} {G : Type v} {X : Type w} [PseudoEMetricSpace X] [Group G] [MulAction G X] [IsIsometricSMul G X] (c : G) (x : X) (r : ENNReal) : (fun (x : X) => c • x) ⁻¹' Metric.closedEBall x r = Metric.closedEBall (c⁻¹ • x) r := by
  apply _root_.Metric.preimage_smul_closedEBall <;> assumption

theorem EMetric.preimage_vadd_ball.{v, w} {G : Type v} {X : Type w} [PseudoEMetricSpace X] [AddGroup G] [AddAction G X] [IsIsometricVAdd G X] (c : G) (x : X) (r : ENNReal) : (fun (x : X) => c +ᵥ x) ⁻¹' Metric.eball x r = Metric.eball (-c +ᵥ x) r := by
  apply _root_.Metric.preimage_vadd_eball <;> assumption

theorem EMetric.preimage_vadd_closedBall.{v, w} {G : Type v} {X : Type w} [PseudoEMetricSpace X] [AddGroup G] [AddAction G X] [IsIsometricVAdd G X] (c : G) (x : X) (r : ENNReal) : (fun (x : X) => c +ᵥ x) ⁻¹' Metric.closedEBall x r = Metric.closedEBall (-c +ᵥ x) r := by
  apply _root_.Metric.preimage_vadd_closedEBall <;> assumption

theorem EMetric.t4Space.{u_1} {α : Type u_1} [EMetricSpace α] : T4Space α := by
  apply _root_.Metric.t4Space <;> assumption

protected theorem ENNReal.tendsto_inv_iff.{u, w} {G : Type w} {α : Type u} [TopologicalSpace G] [InvolutiveInv G] [ContinuousInv G] {l : Filter α} {m : α → G} {a : G} : Filter.Tendsto (fun (x : α) => (m x)⁻¹) l (nhds a⁻¹) ↔ Filter.Tendsto m l (nhds a) := by
  apply _root_.tendsto_inv_iff <;> assumption

theorem EisensteinSeries.eisensteinSeries_SIF_apply {N : ℕ} (a : Fin (2 : ℕ) → ZMod N) (k : ℤ) (z : UpperHalfPlane) : (EisensteinSeries.eisensteinSeriesSIF a k : UpperHalfPlane → ℂ) z = eisensteinSeries a k z := by
  apply _root_.EisensteinSeries.eisensteinSeriesSIF_apply <;> assumption

theorem EisensteinSeries.isBoundedAtImInfty_eisensteinSeries_SIF {N : ℕ} [NeZero N] (a : Fin (2 : ℕ) → ZMod N) {k : ℤ} (hk : (3 : ℤ) ≤ k) (A : Matrix.SpecialLinearGroup (Fin (2 : ℕ)) ℤ) : UpperHalfPlane.IsBoundedAtImInfty (SlashAction.map k A (⇑(EisensteinSeries.eisensteinSeriesSIF a k) : UpperHalfPlane → ℂ)) := by
  apply _root_.EisensteinSeries.isBoundedAtImInfty_eisensteinSeriesSIF <;> assumption

theorem Eq.subset'.{u_1} {α : Type u_1} [UsesSetNotationForOrder α] [Preorder α] {a b : α} (hab : a = b) : a ⊆ b := by
  apply _root_.Eq.subset <;> assumption

theorem Equivalence.transitive.{u_1} {α : Sort u_1} (r : α → α → Prop) (h : Equivalence r) : IsTrans α r := by
  apply _root_.Equivalence.isTrans <;> assumption

theorem EuclideanDomain.to_principal_ideal_domain.{u} {R : Type u} [EuclideanDomain R] : IsPrincipalIdealRing R := by
  intros; infer_instance

theorem Field.nonempty_algHom_of_exist_roots.{u_1, u_2, u_3} {F : Type u_1} {E : Type u_2} {K : Type u_3} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] [alg : Algebra.IsAlgebraic F E] (h : ∀ (x : E), ∃ (y : K), (Polynomial.aeval y : Polynomial F → K) (minpoly F x) = (0 : K)) : Nonempty (E →ₐ[F] K) := by
  apply _root_.Field.nonempty_algHom_of_exists_root <;> assumption

theorem Filter.tendsto_const_div_iff.{u, w} {G : Type w} {α : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (b : G) {c : G} {f : α → G} {l : Filter α} : Filter.Tendsto (fun (k : α) => b / f k) l (nhds (b / c)) ↔ Filter.Tendsto f l (nhds c) := by
  apply _root_.Filter.tendsto_const_div_iff' <;> assumption

theorem Fin.exists_of_findSome?_eq_some.{u_1} {n : ℕ} {α : Type u_1} {x : α} {f : Fin n → Option α} (h : Fin.findSome? f = Option.some x) : ∃ (i : Fin n), f i = Option.some x := by
  apply _root_.Fin.exists_eq_some_of_findSome?_eq_some <;> assumption

theorem Fin.find?_isNone_iff {n : ℕ} {p : Fin n → Bool} : Option.isNone (Fin.find? p) = Bool.true ↔ ∀ (i : Fin n), p i = Bool.false := by
  apply _root_.Fin.isNone_find?_iff <;> assumption

theorem Fin.find?_isSome_iff {n : ℕ} {p : Fin n → Bool} : Option.isSome (Fin.find? p) = Bool.true ↔ ∃ (i : Fin n), p i = Bool.true := by
  apply _root_.Fin.isSome_find?_iff <;> assumption

theorem Fin.findSome?_isNone_iff.{u_1} {n : ℕ} {α : Type u_1} {f : Fin n → Option α} : Option.isNone (Fin.findSome? f) = Bool.true ↔ ∀ (i : Fin n), Option.isNone (f i) = Bool.true := by
  apply _root_.Fin.isNone_findSome?_iff <;> assumption

theorem Fin.findSome?_isSome_iff.{u_1} {n : ℕ} {α : Type u_1} {f : Fin n → Option α} : Option.isSome (Fin.findSome? f) = Bool.true ↔ ∃ (i : Fin n), Option.isSome (f i) = Bool.true := by
  apply _root_.Fin.isSome_findSome?_iff <;> assumption

theorem Finsupp.finite_vaddAntidiagonal.{u_1, u_2} {G : Type u_1} {P : Type u_2} {s : Set G} [SMul G P] [IsLeftCancelSMul G P] (hs : Set.Finite s) (t : Set P) (p : P) : Set.Finite (Set.smulAntidiagonal s t p) := by
  apply _root_.Set.SMulAntidiagonal.finite_of_finite_fst <;> assumption

theorem Finsupp.finsuppProdLEquiv_symm_apply_apply.{u_9, u_10, u_11, u_12} {α : Type u_9} {β : Type u_10} {R : Type u_11} {M : Type u_12} [Semiring R] [AddCommMonoid M] [Module R M] (f : α →₀ β →₀ M) (xy : α × β) : ((LinearEquiv.symm (Finsupp.curryLinearEquiv R) : (α →₀ β →₀ M) → α × β →₀ M) f : α × β → M) xy = ((f : α → β →₀ M) (Prod.fst xy) : β → M) (Prod.snd xy) := by
  apply _root_.Finsupp.curryLinearEquiv_symm_apply_apply <;> assumption

theorem Finsupp.mem_vaddAntidiagonal_iff.{u_1, u_2} {G : Type u_1} {P : Type u_2} [VAdd G P] {s : Set G} {t : Set P} (a : P) (h : Set.Finite (Set.vaddAntidiagonal s t a)) {x : G × P} : x ∈ Finset.VAddAntidiagonal a h ↔ Prod.fst x ∈ s ∧ Prod.snd x ∈ t ∧ Prod.fst x +ᵥ Prod.snd x = a := by
  apply _root_.Finset.mem_vaddAntidiagonal <;> assumption

theorem Finsupp.mem_vaddAntidiagonal_of_addGroup.{u_1, u_2, u_3, u_4} {G : Type u_1} {P : Type u_2} {R : Type u_3} {V : Type u_4} [AddGroup G] [AddAction G P] [Semiring R] [Zero V] (f : AddMonoidAlgebra R G) (x : P → V) (p : P) (gh : G × P) : gh ∈ Finset.VAddAntidiagonal p (Set.VAddAntidiagonal.finite_of_finite (Finset.finite_toSet (Finsupp.support (AddMonoidAlgebra.coeff f))) (Function.support x) p) ↔ (AddMonoidAlgebra.coeff f : G → R) (Prod.fst gh) ≠ (0 : R) ∧ x (Prod.snd gh) ≠ (0 : V) ∧ Prod.snd gh = -Prod.fst gh +ᵥ p := by
  apply _root_.AddMonoidAlgebra.mem_vaddAntidiagonal_of_addGroup <;> assumption

theorem FirstOrder.Language.isEmpty_empty : IsEmpty (FirstOrder.Language.Symbols FirstOrder.Language.empty) := by
  intros; infer_instance

theorem GradedAlgHom.toSemigroup_toMul_mul.{u_1, u_6, u_10} {R : Type u_1} {A : Type u_6} {ι : Type u_10} [CommSemiring R] [Semiring A] [Algebra R A] [DecidableEq ι] [AddMonoid ι] {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜] (g f : 𝒜 →ₐᵍ[R] 𝒜) : g * f = GradedAlgHom.comp g f := by
  intros; rfl

theorem Group.instIsSolvable.{u_3} {G : Type u_3} [CommGroup G] : Group.IsSolvable G := by
  intros; infer_instance

theorem GrpCat.forget_map.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Functor.map (CategoryTheory.forget C) f = TypeCat.ofHom (⇑(CategoryTheory.ConcreteCategory.hom f) : CC X → CC Y) := by
  apply _root_.CategoryTheory.ConcreteCategory.forget_map_eq_ofHom <;> assumption

theorem HahnSeries.BddBelow_zero.{u_1, u_3} {Γ : Type u_1} {R : Type u_3} [Zero R] [LinearOrder Γ] [Nonempty Γ] : BddBelow (Function.support (0 : Γ → R)) := by
  intros; simpa using _root_.bddBelow_empty ..

theorem HahnSeries.leadingCoeff_mul_of_nonzero.{u_1, u_3} {Γ : Type u_1} {R : Type u_3} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [NonUnitalNonAssocSemiring R] {x y : HahnSeries Γ R} (h : HahnSeries.leadingCoeff x * HahnSeries.leadingCoeff y ≠ (0 : R)) : HahnSeries.leadingCoeff (x * y) = HahnSeries.leadingCoeff x * HahnSeries.leadingCoeff y := by
  apply _root_.HahnSeries.leadingCoeff_mul_of_ne_zero <;> assumption

theorem HahnSeries.orderTop_mul_of_nonzero.{u_1, u_3} {Γ : Type u_1} {R : Type u_3} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [NonUnitalNonAssocSemiring R] {x y : HahnSeries Γ R} (h : HahnSeries.leadingCoeff x * HahnSeries.leadingCoeff y ≠ (0 : R)) : HahnSeries.orderTop (x * y) = HahnSeries.orderTop x + HahnSeries.orderTop y := by
  apply _root_.HahnSeries.orderTop_mul_of_ne_zero <;> assumption

theorem HahnSeries.order_mul_of_nonzero.{u_1, u_3} {Γ : Type u_1} {R : Type u_3} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [NonUnitalNonAssocSemiring R] {x y : HahnSeries Γ R} (h : HahnSeries.leadingCoeff x * HahnSeries.leadingCoeff y ≠ (0 : R)) : HahnSeries.order (x * y) = HahnSeries.order x + HahnSeries.order y := by
  apply _root_.HahnSeries.order_mul_of_ne_zero <;> assumption

theorem HasSubset.Subset.iscofinalfor.{u_1} {α : Type u_1} [Preorder α] {s t : Set α} (hst : s ⊆ t) : IsCofinalFor s t := by
  apply _root_.LE.le.isCofinalFor <;> assumption

theorem HasSubset.Subset.iscoinitialfor.{u_1} {α : Type u_1} [Preorder α] {s t : Set α} (hst : s ⊆ t) : IsCoinitialFor s t := by
  apply _root_.LE.le.isCoinitialFor <;> assumption

theorem HereditarilyLindelof_LindelofSets.{u} {X : Type u} [TopologicalSpace X] [HereditarilyLindelofSpace X] (s : Set X) : IsLindelof s := by
  apply _root_.HereditarilyLindelofSpace.isLindelof <;> assumption

theorem Hyperreal.epsilon_lt_pos {r : ℝ} : (0 : ℝ) < r → Hyperreal.epsilon < (↑r : ℝ*) := by
  apply _root_.Hyperreal.epsilon_lt_of_pos <;> assumption

theorem Ideal.IsLasker.exists_isMinimalPrimaryDecomposition.{u_1, u_2} {R : Type u_1} {M : Type u_2} [CommSemiring R] [AddCommMonoid M] [Module R M] (h : IsLasker R M) (N : Submodule R M) : ∃ (t : Finset (Submodule R M)), Submodule.IsMinimalPrimaryDecomposition N t := by
  apply _root_.Submodule.IsLasker.exists_isMinimalPrimaryDecomposition <;> assumption

theorem Ideal.IsLasker.minimal.{u_1, u_2} {R : Type u_1} {M : Type u_2} [CommSemiring R] [AddCommMonoid M] [Module R M] (h : IsLasker R M) (N : Submodule R M) : ∃ (t : Finset (Submodule R M)), Submodule.IsMinimalPrimaryDecomposition N t := by
  apply _root_.Submodule.IsLasker.exists_isMinimalPrimaryDecomposition <;> assumption

theorem Ideal.decomposition_erase_inf.{u_1, u_2} {R : Type u_1} {M : Type u_2} [CommSemiring R] [AddCommMonoid M] [Module R M] {N : Submodule R M} {s : Finset (Submodule R M)} (hs : Finset.inf s id = N) : ∃ t ⊆ s, Finset.inf t id = N ∧ ∀ ⦃J : Submodule R M⦄, J ∈ t → ¬Finset.inf (Finset.erase t J) id ≤ J := by
  apply _root_.Submodule.decomposition_erase_inf <;> assumption

theorem Ideal.exists_minimal_isPrimary_decomposition_of_isPrimary_decomposition.{u_1, u_2} {R : Type u_1} {M : Type u_2} [CommSemiring R] [AddCommMonoid M] [Module R M] {N : Submodule R M} {s : Finset (Submodule R M)} (hs : Finset.inf s id = N) (hs' : ∀ ⦃J : Submodule R M⦄, J ∈ s → Submodule.IsPrimary J) : ∃ (t : Finset (Submodule R M)), Finset.inf t id = N ∧ (∀ ⦃J : Submodule R M⦄, J ∈ t → Submodule.IsPrimary J) ∧ Set.Pairwise (↑t : Set (Submodule R M)) (Function.onFun (fun (x1 x2 : Ideal R) => x1 ≠ x2) fun (J : Submodule R M) => Ideal.radical (Submodule.colon J Set.univ)) ∧ ∀ ⦃J : Submodule R M⦄, J ∈ t → ¬Finset.inf (Finset.erase t J) id ≤ J := by
  apply _root_.Submodule.exists_minimal_isPrimary_decomposition_of_isPrimary_decomposition <;> assumption

theorem Ideal.instIsLiesOverAlgebraFiber.{u_1, u_2} {R : Type u_1} {S : Type u_2} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) [Ideal.IsPrime p] (q : Ideal (Ideal.Fiber p S)) [Ideal.IsPrime q] : Localization.AtPrime.IsLiesOverAlgebra p q := by
  intros; infer_instance

theorem Ideal.isLasker.{u_1, u_2} (R : Type u_1) (M : Type u_2) [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M] : IsLasker R M := by
  apply _root_.Submodule.isLasker <;> assumption

theorem Ideal.isPrimary_decomposition_pairwise_ne_radical.{u_1, u_2} {R : Type u_1} {M : Type u_2} [CommSemiring R] [AddCommMonoid M] [Module R M] {N : Submodule R M} {s : Finset (Submodule R M)} (hs : Finset.inf s id = N) (hs' : ∀ ⦃J : Submodule R M⦄, J ∈ s → Submodule.IsPrimary J) : ∃ (t : Finset (Submodule R M)), Finset.inf t id = N ∧ (∀ ⦃J : Submodule R M⦄, J ∈ t → Submodule.IsPrimary J) ∧ Set.Pairwise (↑t : Set (Submodule R M)) (Function.onFun (fun (x1 x2 : Ideal R) => x1 ≠ x2) fun (J : Submodule R M) => Ideal.radical (Submodule.colon J Set.univ)) := by
  apply _root_.Submodule.isPrimary_decomposition_pairwise_ne_radical <;> assumption

theorem Ideal.isPrimary_finset_inf.{u_1, u_3} {R : Type u_1} [CommSemiring R] {ι : Type u_3} {s : Finset ι} {f : ι → Ideal R} {i : ι} (hi : i ∈ s) (hs : ∀ ⦃y : ι⦄, y ∈ s → Ideal.IsPrimary (f y)) (hs' : ∀ ⦃y : ι⦄, y ∈ s → Ideal.radical (f y) = Ideal.radical (f i)) : Ideal.IsPrimary (Finset.inf s f) := by
  apply _root_.Ideal.isPrimary_finsetInf <;> assumption

theorem ImplicitFunctionData.implicitFunction_hasStrictFDerivAt.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {G : Type u_4} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] (φ : ImplicitFunctionData 𝕜 E F G) (g'inv : G →L[𝕜] E) (hg'inv : ImplicitFunctionData.rightDeriv φ ∘SL g'inv = ContinuousLinearMap.id 𝕜 G) (hg'invf : ImplicitFunctionData.leftDeriv φ ∘SL g'inv = (0 : G →L[𝕜] F)) : HasStrictFDerivAt (ImplicitFunctionData.implicitFunction φ (ImplicitFunctionData.leftFun φ (ImplicitFunctionData.pt φ))) g'inv (ImplicitFunctionData.rightFun φ (ImplicitFunctionData.pt φ)) := by
  apply _root_.ImplicitFunctionData.hasStrictFDerivAt_implicitFunction <;> assumption

theorem ImplicitFunctionData.left_map_implicitFunction.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {G : Type u_4} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] (φ : ImplicitFunctionData 𝕜 E F G) : ∀ᶠ (p : F × G) in nhds (ImplicitFunctionData.prodFun φ (ImplicitFunctionData.pt φ)), ImplicitFunctionData.leftFun φ (ImplicitFunctionData.implicitFunction φ (Prod.fst p) (Prod.snd p)) = Prod.fst p := by
  apply _root_.ImplicitFunctionData.leftFun_implicitFunction <;> assumption

theorem ImplicitFunctionData.prod_map_implicitFunction.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {G : Type u_4} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] (φ : ImplicitFunctionData 𝕜 E F G) : ∀ᶠ (p : F × G) in nhds (ImplicitFunctionData.prodFun φ (ImplicitFunctionData.pt φ)), ImplicitFunctionData.prodFun φ (ImplicitFunctionData.implicitFunction φ (Prod.fst p) (Prod.snd p)) = p := by
  apply _root_.ImplicitFunctionData.prodFun_implicitFunction <;> assumption

theorem ImplicitFunctionData.right_map_implicitFunction.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {G : Type u_4} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G] (φ : ImplicitFunctionData 𝕜 E F G) : ∀ᶠ (p : F × G) in nhds (ImplicitFunctionData.prodFun φ (ImplicitFunctionData.pt φ)), ImplicitFunctionData.rightFun φ (ImplicitFunctionData.implicitFunction φ (Prod.fst p) (Prod.snd p)) = Prod.snd p := by
  apply _root_.ImplicitFunctionData.rightFun_implicitFunction <;> assumption

theorem Int.ModEq.instIsTrans {n : ℤ} : IsTrans ℤ (Int.ModEq n) := by
  intros; infer_instance

theorem Int.ModEq.instRefl {n : ℤ} : Std.Refl (Int.ModEq n) := by
  intros; infer_instance

theorem InvImage.irreflexive.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} (r : β → β → Prop) (f : α → β) [Std.Irrefl r] : Std.Irrefl (InvImage r f) := by
  apply _root_.InvImage.irrefl <;> assumption

theorem InvImage.isTrichotomous.{u, v} {α : Type u} {β : Type v} {r : α → α → Prop} [Std.Trichotomous r] {f : β → α} (h : Function.Injective f) : Std.Trichotomous (InvImage r f) := by
  apply _root_.InvImage.trichotomous <;> assumption

protected theorem InvImage.trans.{u_1, u_2} {α : Sort u_1} {β : Sort u_2} (r : β → β → Prop) (f : α → β) [IsTrans β r] : IsTrans α (InvImage r f) := by
  apply _root_.InvImage.isTrans <;> assumption

theorem IsAlgClosure.of_exist_roots.{u_1, u_2} {F : Type u_1} {E : Type u_2} [Field F] [Field E] [Algebra F E] [alg : Algebra.IsAlgebraic F E] (h : ∀ (p : Polynomial F), Polynomial.Monic p → Irreducible p → ∃ (x : E), (Polynomial.aeval x : Polynomial F → E) p = (0 : E)) : IsAlgClosure F E := by
  apply _root_.IsAlgClosure.of_exists_root <;> assumption

protected theorem IsAntichain.isAntisymm.{u_1} {α : Sort u_1} {r : α → α → Prop} {a b : α} [Std.Antisymm r] : r a b → r b a → a = b := by
  apply _root_.antisymm <;> assumption

protected theorem IsAsymm.isAntisymm.{u_1} {α : Sort u_1} (r : α → α → Prop) [Std.Asymm r] : Std.Antisymm r := by
  apply _root_.Std.Asymm.antisymm <;> assumption

protected theorem IsAsymm.isIrrefl.{u_1} {α : Sort u_1} {r : α → α → Prop} [Std.Asymm r] : Std.Irrefl r := by
  apply _root_.Std.Asymm.irrefl <;> assumption

theorem IsAsymm.swap.{u} {α : Type u} (r : α → α → Prop) [Std.Asymm r] : Std.Asymm (Function.swap r) := by
  apply _root_.Std.Asymm.swap <;> assumption

theorem IsChain.image_embedding.{u_1, u_2} {α : Type u_1} {β : Type u_2} {s : Set α} [LE α] [LE β] (hs : IsChain (fun (x1 x2 : α) => x1 ≤ x2) s) (φ : α ↪o β) : IsChain (fun (x1 x2 : β) => x1 ≤ x2) ((⇑φ : α → β) '' s) := by
  apply _root_.IsChain.image <;> assumption

theorem IsChain.image_iso.{u_1, u_2} {α : Type u_1} {β : Type u_2} {s : Set α} [LE α] [LE β] (hs : IsChain (fun (x1 x2 : α) => x1 ≤ x2) s) (φ : α ≃o β) : IsChain (fun (x1 x2 : β) => x1 ≤ x2) ((⇑φ : α → β) '' s) := by
  apply _root_.IsChain.image <;> assumption

theorem IsChain.image_relEmbedding.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : α → α → Prop} {r' : β → β → Prop} {s : Set α} (hs : IsChain r s) (φ : r ↪r r') : IsChain r' ((⇑φ : α → β) '' s) := by
  apply _root_.IsChain.image <;> assumption

theorem IsChain.image_relIso.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : α → α → Prop} {r' : β → β → Prop} {s : Set α} (hs : IsChain r s) (φ : r ≃r r') : IsChain r' ((⇑φ : α → β) '' s) := by
  apply _root_.IsChain.image <;> assumption

theorem IsCompact.exists_infEdist_eq_edist.{u} {α : Type u} [PseudoEMetricSpace α] {s : Set α} (hs : IsCompact s) (hne : Set.Nonempty s) (x : α) : ∃ y ∈ s, Metric.infEDist x s = EDist.edist x y := by
  apply _root_.IsCompact.exists_infEDist_eq_edist <;> assumption

theorem IsContDiffImplicitAt.apply_implicitFunction.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [RCLike 𝕜] {E₁ : Type u_2} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁] {E₂ : Type u_3} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂] {F : Type u_4} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {u : E₁ × E₂} {f : E₁ × E₂ → F} {n : WithTop ℕ∞} (cdf : ContDiffAt 𝕜 n f u) (pn : n ≠ (0 : WithTop ℕ∞)) (if₂ : ContinuousLinearMap.IsInvertible (fderiv 𝕜 f u ∘SL ContinuousLinearMap.inr 𝕜 E₁ E₂)) : ∀ᶠ (x : E₁) in nhds (Prod.fst u), f (x, ContDiffAt.implicitFunction cdf pn if₂ x) = f u := by
  apply _root_.ContDiffAt.eventually_apply_implicitFunction <;> assumption

theorem IsContDiffImplicitAt.contDiffAt_implicitFunction.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [RCLike 𝕜] {E₁ : Type u_2} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁] {E₂ : Type u_3} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂] {F : Type u_4} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {u : E₁ × E₂} {f : E₁ × E₂ → F} {n : WithTop ℕ∞} (cdf : ContDiffAt 𝕜 n f u) (pn : n ≠ (0 : WithTop ℕ∞)) (if₂ : ContinuousLinearMap.IsInvertible (fderiv 𝕜 f u ∘SL ContinuousLinearMap.inr 𝕜 E₁ E₂)) : ContDiffAt 𝕜 n (ContDiffAt.implicitFunction cdf pn if₂) (Prod.fst u) := by
  apply _root_.ContDiffAt.contDiffAt_implicitFunction <;> assumption

theorem IsContDiffImplicitAt.eventually_implicitFunction_apply_eq.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [RCLike 𝕜] {E₁ : Type u_2} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁] {E₂ : Type u_3} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂] {F : Type u_4} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {u : E₁ × E₂} {f : E₁ × E₂ → F} {n : WithTop ℕ∞} (cdf : ContDiffAt 𝕜 n f u) (pn : n ≠ (0 : WithTop ℕ∞)) (if₂ : ContinuousLinearMap.IsInvertible (fderiv 𝕜 f u ∘SL ContinuousLinearMap.inr 𝕜 E₁ E₂)) : ∀ᶠ (v : E₁ × E₂) in nhds u, f v = f u ↔ ContDiffAt.implicitFunction cdf pn if₂ (Prod.fst v) = Prod.snd v := by
  apply _root_.ContDiffAt.eventually_apply_eq_iff_implicitFunction <;> assumption

theorem IsContDiffImplicitAt.implicitFunction_def.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [RCLike 𝕜] {E₁ : Type u_2} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁] {E₂ : Type u_3} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂] {F : Type u_4} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {u : E₁ × E₂} {f : E₁ × E₂ → F} {n : WithTop ℕ∞} (cdf : ContDiffAt 𝕜 n f u) (pn : n ≠ (0 : WithTop ℕ∞)) (if₂ : ContinuousLinearMap.IsInvertible (fderiv 𝕜 f u ∘SL ContinuousLinearMap.inr 𝕜 E₁ E₂)) : ContDiffAt.implicitFunction cdf pn if₂ = HasStrictFDerivAt.implicitFunctionOfProdDomain (ContDiffAt.hasStrictFDerivAt cdf pn) if₂ := by
  apply _root_.ContDiffAt.implicitFunction_def <;> assumption

theorem IsDedekindDomainDvr.isIntegrallyClosed.{u_1} (A : Type u_1) [CommRing A] [IsDomain A] [h : IsDedekindDomainDvr A] : IsIntegrallyClosed A := by
  intros; infer_instance

theorem IsDedekindDomainDvr.ring_dimensionLEOne.{u_1} (A : Type u_1) [CommRing A] [IsDomain A] [h : IsDedekindDomainDvr A] : Ring.DimensionLEOne A := by
  intros; infer_instance

protected theorem IsEmpty.instSubsingleton.{u} {α : Sort u} [IsEmpty α] : Subsingleton α := by
  intros; infer_instance

theorem IsEquivalent.summable_iff.{u_1, u_2} {ι : Type u_1} {E : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f g : ι → E} (h : Asymptotics.IsEquivalent Filter.cofinite f g) : Summable f ↔ Summable g := by
  apply _root_.Asymptotics.IsEquivalent.summable_iff <;> assumption

theorem IsEquivalent.summable_iff_nat.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f g : ℕ → E} (h : Asymptotics.IsEquivalent Filter.atTop f g) : Summable f ↔ Summable g := by
  apply _root_.Asymptotics.IsEquivalent.summable_iff_nat <;> assumption

theorem IsLocalization.integerNormalization_map_to_map.{u_1, u_2} {R : Type u_1} [CommRing R] (M : Submonoid R) {S : Type u_2} [CommRing S] [Algebra R S] [IsLocalization M S] (p : Polynomial S) : ∃ (b : ↥M), Polynomial.map (Algebra.algebraMap R S) (IsLocalization.integerNormalization M p) = (↑b : R) • p := by
  intros; simpa using _root_.IsLocalization.integerNormalization_spec ..

theorem IsReduced.pow_eq_zero.{u_3} {R : Type u_3} {x : R} [Zero R] [Pow R ℕ] [IsReduced R] {n : ℕ} (h : x ^ n = (0 : R)) : x = (0 : R) := by
  apply _root_.eq_zero_of_pow_eq_zero <;> assumption

protected theorem IsReduced.pow_eq_zero_iff.{u_1} {M₀ : Type u_1} [MonoidWithZero M₀] {a : M₀} {n : ℕ} [IsReduced M₀] (hn : n ≠ (0 : ℕ)) : a ^ n = (0 : M₀) ↔ a = (0 : M₀) := by
  apply _root_.pow_eq_zero_iff <;> assumption

protected theorem IsReduced.pow_eq_zero_iff'.{u_1} {M₀ : Type u_1} [MonoidWithZero M₀] {a : M₀} {n : ℕ} [IsReduced M₀] [Nontrivial M₀] : a ^ n = (0 : M₀) ↔ a = (0 : M₀) ∧ n ≠ (0 : ℕ) := by
  apply _root_.pow_eq_zero_iff' <;> assumption

protected theorem IsReduced.pow_ne_zero.{u_1} {M₀ : Type u_1} [MonoidWithZero M₀] {a : M₀} [IsReduced M₀] (n : ℕ) (h : a ≠ (0 : M₀)) : a ^ n ≠ (0 : M₀) := by
  apply _root_.pow_ne_zero <;> assumption

protected theorem IsReduced.pow_ne_zero_iff.{u_1} {M₀ : Type u_1} [MonoidWithZero M₀] {a : M₀} {n : ℕ} [IsReduced M₀] (hn : n ≠ (0 : ℕ)) : a ^ n ≠ (0 : M₀) ↔ a ≠ (0 : M₀) := by
  apply _root_.pow_ne_zero_iff <;> assumption

theorem IsRefl.reflexive.{u_1} {α : Sort u_1} {r : α → α → Prop} [Std.Refl r] (a : α) : r a a := by
  apply _root_.refl <;> assumption

theorem IsRefl.swap.{u} {α : Type u} (r : α → α → Prop) [Std.Refl r] : Std.Refl (Function.swap r) := by
  apply _root_.Std.Refl.swap <;> assumption

theorem IsRightCancelMulZero.faithfulSMul.{u_1} {α : Type u_1} [MonoidWithZero α] [IsRightCancelMulZero α] : FaithfulSMul α α := by
  infer_instance

theorem IsTotal.compRel.{u_1} {α : Type u_1} {r : α → α → Prop} [Std.Total r] (a b : α) : Relation.SymmGen r a b := by
  apply _root_.Relation.symmGen_of_total <;> assumption

theorem IsTotal.not_incompRel.{u_1} {α : Type u_1} {r : α → α → Prop} [Std.Total r] (a b : α) : ¬IncompRel r a b := by
  apply _root_.not_incompRel_of_total <;> assumption

theorem IsTrichotomous.swap.{u} {α : Type u} (r : α → α → Prop) [Std.Trichotomous r] : Std.Trichotomous (Function.swap r) := by
  apply _root_.Std.Trichotomous.swap <;> assumption

theorem Isometry.mapsTo_emetric_ball.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] {f : α → β} (hf : Isometry f) (x : α) (r : ENNReal) : Set.MapsTo f (Metric.eball x r) (Metric.eball (f x) r) := by
  apply _root_.Isometry.mapsTo_eball <;> assumption

theorem Isometry.mapsTo_emetric_closedBall.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] {f : α → β} (hf : Isometry f) (x : α) (r : ENNReal) : Set.MapsTo f (Metric.closedEBall x r) (Metric.closedEBall (f x) r) := by
  apply _root_.Isometry.mapsTo_closedEBall <;> assumption

theorem Isometry.preimage_emetric_ball.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] {f : α → β} (h : Isometry f) (x : α) (r : ENNReal) : f ⁻¹' Metric.eball (f x) r = Metric.eball x r := by
  apply _root_.Isometry.preimage_eball <;> assumption

theorem Isometry.preimage_emetric_closedBall.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] {f : α → β} (h : Isometry f) (x : α) (r : ENNReal) : f ⁻¹' Metric.closedEBall (f x) r = Metric.closedEBall x r := by
  apply _root_.Isometry.preimage_closedEBall <;> assumption

theorem IsometryEquiv.image_emetric_ball.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] (h : α ≃ᵢ β) (x : α) (r : ENNReal) : (⇑h : α → β) '' Metric.eball x r = Metric.eball ((h : α → β) x) r := by
  apply _root_.IsometryEquiv.image_eball <;> assumption

theorem IsometryEquiv.image_emetric_closedBall.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] (h : α ≃ᵢ β) (x : α) (r : ENNReal) : (⇑h : α → β) '' Metric.closedEBall x r = Metric.closedEBall ((h : α → β) x) r := by
  apply _root_.IsometryEquiv.image_closedEBall <;> assumption

theorem IsometryEquiv.preimage_emetric_ball.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] (h : α ≃ᵢ β) (x : β) (r : ENNReal) : (⇑h : α → β) ⁻¹' Metric.eball x r = Metric.eball ((IsometryEquiv.symm h : β → α) x) r := by
  apply _root_.IsometryEquiv.preimage_eball <;> assumption

theorem IsometryEquiv.preimage_emetric_closedBall.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] (h : α ≃ᵢ β) (x : β) (r : ENNReal) : (⇑h : α → β) ⁻¹' Metric.closedEBall x r = Metric.closedEBall ((IsometryEquiv.symm h : β → α) x) r := by
  apply _root_.IsometryEquiv.preimage_closedEBall <;> assumption

theorem KaehlerDifferential.tensorKaehlerEquiv_tmul.{u_1, u_2, u_3, u_4} (R : Type u_1) (S : Type u_2) (A : Type u_3) (B : Type u_4) [CommRing R] [CommRing S] [Algebra R S] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra A B] [Algebra S B] [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B] (a : S) (b : Ω[A⁄R]) : (KaehlerDifferential.tensorKaehlerEquivBase R S A B : TensorProduct R S Ω[A⁄R] → Ω[B⁄S]) (a ⊗ₜ[R] b) = a • (KaehlerDifferential.map R S A B : Ω[A⁄R] → Ω[B⁄S]) b := by
  apply _root_.KaehlerDifferential.tensorKaehlerEquivBase_tmul <;> assumption

protected theorem LawfulFunctor.map_inj_right_of_nonempty.{u_1, u_2} {m : Type u_1 → Type u_2} {α β : Type u_1} [Functor m] [LawfulFunctor m] [Nonempty α] {f : α → β} (w : ∀ {x y : α}, f x = f y → x = y) {x y : m α} : f <$> x = f <$> y ↔ x = y := by
  apply _root_.map_inj_right_of_nonempty <;> assumption

protected theorem LawfulMonad.map_inj_right.{u_1, u_2} {m : Type u_1 → Type u_2} {α β : Type u_1} [Monad m] [LawfulMonad m] {f : α → β} (h : ∀ {x y : α}, f x = f y → x = y) {x y : m α} : f <$> x = f <$> y ↔ x = y := by
  apply _root_.map_inj_right <;> assumption

protected theorem LeftCancelMonoid.eq_one_of_mul_left.{u} {α : Type u} [LeftCancelMonoid α] [Subsingleton αˣ] {a b : α} (h : a * b = (1 : α)) : b = (1 : α) := by
  apply _root_.eq_one_of_mul_left <;> assumption

protected theorem LeftCancelMonoid.eq_one_of_mul_right.{u} {α : Type u} [LeftCancelMonoid α] [Subsingleton αˣ] {a b : α} (h : a * b = (1 : α)) : a = (1 : α) := by
  apply _root_.eq_one_of_mul_right <;> assumption

protected theorem LeftCancelMonoid.mul_eq_one.{u} {α : Type u} [LeftCancelMonoid α] [Subsingleton αˣ] {a b : α} : a * b = (1 : α) ↔ a = (1 : α) ∧ b = (1 : α) := by
  apply _root_.mul_eq_one <;> assumption

protected theorem LeftCancelMonoid.mul_ne_one.{u} {α : Type u} [LeftCancelMonoid α] [Subsingleton αˣ] {a b : α} : a * b ≠ (1 : α) ↔ a ≠ (1 : α) ∨ b ≠ (1 : α) := by
  apply _root_.mul_ne_one <;> assumption

theorem LeftCancelMonoid.to_faithfulSMul_mulOpposite.{u_3} {α : Type u_3} [LeftCancelMonoid α] : FaithfulSMul αᵐᵒᵖ α := by
  infer_instance

theorem LieSubmodule.instIsAtomicOfIsArtinian.{u, v, w} (R : Type u) (L : Type v) (M : Type w) [CommRing R] [LieRing L] [AddCommGroup M] [Module R M] [LieRingModule L M] [IsArtinian R M] : IsAtomic (LieSubmodule R L M) := by
  intros; infer_instance

theorem LinearMap.BilinForm.nonDegenerateFlip_iff.{u_1, u_2} {R : Type u_1} {M : Type u_2} [CommSemiring R] [AddCommMonoid M] [Module R M] {B : LinearMap.BilinForm R M} : LinearMap.BilinForm.Nondegenerate (LinearMap.BilinForm.flip B) ↔ LinearMap.BilinForm.Nondegenerate B := by
  apply _root_.LinearMap.BilinForm.nondegenerate_flip_iff <;> assumption

theorem LinearMap.extendTo𝕜'_apply_re.{u_1, u_2} {𝕜 : Type u_1} [RCLike 𝕜] {F : Type u_2} [AddCommGroup F] [Module ℝ F] [Module 𝕜 F] [IsScalarTower ℝ 𝕜 F] (fr : Module.Dual ℝ F) (x : F) : (RCLike.re : 𝕜 → ℝ) ((Module.Dual.extendRCLike fr : F → 𝕜) x) = (fr : F → ℝ) x := by
  apply _root_.Module.Dual.re_extendRCLike_apply <;> assumption

theorem LinearMap.lsmul_eq_DistribMulAction_toLinearMap.{u_2, u_5} {R : Type u_2} [CommSemiring R] (M : Type u_5) [AddCommMonoid M] [Module R M] (r : R) : (LinearMap.lsmul R M : R → M →ₗ[R] M) r = DistribSMul.toLinearMap R M r := by
  apply _root_.LinearMap.lsmul_eq_distribSMultoLinearMap <;> assumption

theorem LinearMap.norm_extendTo𝕜'_apply_sq.{u_1, u_2} {𝕜 : Type u_1} [RCLike 𝕜] {F : Type u_2} [AddCommGroup F] [Module ℝ F] [Module 𝕜 F] [IsScalarTower ℝ 𝕜 F] (fr : Module.Dual ℝ F) (x : F) : ‖(Module.Dual.extendRCLike fr : F → 𝕜) x‖ ^ (2 : ℕ) = (fr : F → ℝ) ((starRingEnd 𝕜 : 𝕜 → 𝕜) ((Module.Dual.extendRCLike fr : F → 𝕜) x) • x) := by
  apply _root_.Module.Dual.norm_extendRCLike_apply_sq <;> assumption

theorem LinearOrderedField.coe_inducedOrderRingIso.{u_3, u_4} (β : Type u_3) (γ : Type u_4) [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Field γ] [ConditionallyCompleteLinearOrder γ] [IsStrictOrderedRing γ] : (⇑(ConditionallyCompleteLinearOrderedField.inducedOrderRingIso β γ) : β → γ) = ConditionallyCompleteLinearOrderedField.inducedMap β γ := by
  apply _root_.ConditionallyCompleteLinearOrderedField.coe_inducedOrderRingIso <;> assumption

theorem LinearOrderedField.coe_lt_inducedMap_iff.{u_2, u_3} {α : Type u_2} {β : Type u_3} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Archimedean α] {a : α} {q : ℚ} : (↑q : β) < ConditionallyCompleteLinearOrderedField.inducedMap α β a ↔ (↑q : α) < a := by
  apply _root_.ConditionallyCompleteLinearOrderedField.coe_lt_inducedMap_iff <;> assumption

theorem LinearOrderedField.exists_mem_cutMap_mul_self_of_lt_inducedMap_mul_self.{u_2, u_3} {α : Type u_2} {β : Type u_3} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Archimedean α] {a : α} (ha : (0 : α) < a) (b : β) (hba : b < ConditionallyCompleteLinearOrderedField.inducedMap α β a * ConditionallyCompleteLinearOrderedField.inducedMap α β a) : ∃ c ∈ LinearOrderedField.cutMap β (a * a), b < c := by
  apply _root_.ConditionallyCompleteLinearOrderedField.exists_mem_cutMap_mul_self_of_lt_inducedMap_mul_self <;> assumption

theorem LinearOrderedField.inducedMap_add.{u_2, u_3} (α : Type u_2) (β : Type u_3) [Field α] [LinearOrder α] [IsStrictOrderedRing α] [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Archimedean α] (x y : α) : ConditionallyCompleteLinearOrderedField.inducedMap α β (x + y) = ConditionallyCompleteLinearOrderedField.inducedMap α β x + ConditionallyCompleteLinearOrderedField.inducedMap α β y := by
  apply _root_.ConditionallyCompleteLinearOrderedField.inducedMap_add <;> assumption

theorem LinearOrderedField.inducedMap_inducedMap.{u_2, u_3, u_4} (α : Type u_2) (β : Type u_3) (γ : Type u_4) [Field α] [LinearOrder α] [IsStrictOrderedRing α] [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Field γ] [ConditionallyCompleteLinearOrder γ] [IsStrictOrderedRing γ] [Archimedean α] (a : α) : ConditionallyCompleteLinearOrderedField.inducedMap β γ (ConditionallyCompleteLinearOrderedField.inducedMap α β a) = ConditionallyCompleteLinearOrderedField.inducedMap α γ a := by
  apply _root_.ConditionallyCompleteLinearOrderedField.inducedMap_inducedMap <;> assumption

theorem LinearOrderedField.inducedMap_inv_self.{u_3, u_4} (β : Type u_3) (γ : Type u_4) [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Field γ] [ConditionallyCompleteLinearOrder γ] [IsStrictOrderedRing γ] (b : β) : ConditionallyCompleteLinearOrderedField.inducedMap γ β (ConditionallyCompleteLinearOrderedField.inducedMap β γ b) = b := by
  apply _root_.ConditionallyCompleteLinearOrderedField.inducedMap_inv_self <;> assumption

theorem LinearOrderedField.inducedMap_mono.{u_2, u_3} (α : Type u_2) (β : Type u_3) [Field α] [LinearOrder α] [IsStrictOrderedRing α] [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Archimedean α] : Monotone (ConditionallyCompleteLinearOrderedField.inducedMap α β) := by
  apply _root_.ConditionallyCompleteLinearOrderedField.inducedMap_mono <;> assumption

theorem LinearOrderedField.inducedMap_nonneg.{u_2, u_3} {α : Type u_2} {β : Type u_3} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Archimedean α] {a : α} (ha : (0 : α) ≤ a) : (0 : β) ≤ ConditionallyCompleteLinearOrderedField.inducedMap α β a := by
  apply _root_.ConditionallyCompleteLinearOrderedField.inducedMap_nonneg <;> assumption

theorem LinearOrderedField.inducedMap_one.{u_2, u_3} (α : Type u_2) (β : Type u_3) [Field α] [LinearOrder α] [IsStrictOrderedRing α] [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Archimedean α] : ConditionallyCompleteLinearOrderedField.inducedMap α β (1 : α) = (1 : β) := by
  apply _root_.ConditionallyCompleteLinearOrderedField.inducedMap_one <;> assumption

theorem LinearOrderedField.inducedMap_rat.{u_2, u_3} (α : Type u_2) (β : Type u_3) [Field α] [LinearOrder α] [IsStrictOrderedRing α] [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Archimedean α] (q : ℚ) : ConditionallyCompleteLinearOrderedField.inducedMap α β (↑q : α) = (↑q : β) := by
  apply _root_.ConditionallyCompleteLinearOrderedField.inducedMap_rat <;> assumption

theorem LinearOrderedField.inducedMap_self.{u_3} {β : Type u_3} [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] (b : β) : ConditionallyCompleteLinearOrderedField.inducedMap β β b = b := by
  apply _root_.ConditionallyCompleteLinearOrderedField.inducedMap_self <;> assumption

theorem LinearOrderedField.inducedMap_zero.{u_2, u_3} (α : Type u_2) (β : Type u_3) [Field α] [LinearOrder α] [IsStrictOrderedRing α] [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Archimedean α] : ConditionallyCompleteLinearOrderedField.inducedMap α β (0 : α) = (0 : β) := by
  apply _root_.ConditionallyCompleteLinearOrderedField.inducedMap_zero <;> assumption

theorem LinearOrderedField.inducedOrderRingIso_self.{u_3} (β : Type u_3) [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] : ConditionallyCompleteLinearOrderedField.inducedOrderRingIso β β = OrderRingIso.refl β := by
  apply _root_.ConditionallyCompleteLinearOrderedField.inducedOrderRingIso_self <;> assumption

theorem LinearOrderedField.inducedOrderRingIso_symm.{u_3, u_4} (β : Type u_3) (γ : Type u_4) [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Field γ] [ConditionallyCompleteLinearOrder γ] [IsStrictOrderedRing γ] : OrderRingIso.symm (ConditionallyCompleteLinearOrderedField.inducedOrderRingIso β γ) = ConditionallyCompleteLinearOrderedField.inducedOrderRingIso γ β := by
  apply _root_.ConditionallyCompleteLinearOrderedField.inducedOrderRingIso_symm <;> assumption

theorem LinearOrderedField.le_inducedMap_mul_self_of_mem_cutMap.{u_2, u_3} {α : Type u_2} {β : Type u_3} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Archimedean α] {a : α} (ha : (0 : α) < a) (b : β) (hb : b ∈ LinearOrderedField.cutMap β (a * a)) : b ≤ ConditionallyCompleteLinearOrderedField.inducedMap α β a * ConditionallyCompleteLinearOrderedField.inducedMap α β a := by
  apply _root_.ConditionallyCompleteLinearOrderedField.le_inducedMap_mul_self_of_mem_cutMap <;> assumption

theorem LinearOrderedField.lt_inducedMap_iff.{u_2, u_3} {α : Type u_2} {β : Type u_3} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [Field β] [ConditionallyCompleteLinearOrder β] [IsStrictOrderedRing β] [Archimedean α] {a : α} {b : β} : b < ConditionallyCompleteLinearOrderedField.inducedMap α β a ↔ ∃ (q : ℚ), b < (↑q : β) ∧ (↑q : α) < a := by
  apply _root_.ConditionallyCompleteLinearOrderedField.lt_inducedMap_iff <;> assumption

theorem LipschitzWith.mapsTo_emetric_ball.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] {K : NNReal} {f : α → β} (h : LipschitzWith K f) (hK : K ≠ (0 : NNReal)) (x : α) (r : ENNReal) : Set.MapsTo f (Metric.eball x r) (Metric.eball (f x) ((↑K : ENNReal) * r)) := by
  apply _root_.LipschitzWith.mapsTo_eball <;> assumption

theorem LipschitzWith.mapsTo_emetric_closedBall.{u, v} {α : Type u} {β : Type v} [PseudoEMetricSpace α] [PseudoEMetricSpace β] {K : NNReal} {f : α → β} (h : LipschitzWith K f) (x : α) (r : ENNReal) : Set.MapsTo f (Metric.closedEBall x r) (Metric.closedEBall (f x) ((↑K : ENNReal) * r)) := by
  apply _root_.LipschitzWith.mapsTo_closedEBall <;> assumption

theorem List.Chain.imp.{u_1} {α : Type u_1} {R S : α → α → Prop} {l : List α} (H : ∀ ⦃a b : α⦄, R a b → S a b) (p : List.IsChain R l) : List.IsChain S l := by
  apply _root_.List.IsChain.imp <;> assumption

theorem List.Chain.imp'.{u_1} {α : Type u_1} {R S : α → α → Prop} {a : α} {l : List α} {b : α} (HRS : ∀ ⦃a b : α⦄, R a b → S a b) (Hab : ∀ ⦃c : α⦄, R a c → S b c) (h : List.IsChain R (a :: l)) : List.IsChain S (b :: l) := by
  apply _root_.List.IsChain.cons_of_imp_of_imp <;> assumption

protected theorem List.Pairwise.chain.{u_1} {α__ : Type u_1} {R : α__ → α__ → Prop} {l : List α__} (p : List.Pairwise R l) : List.IsChain R l := by
  apply _root_.List.Pairwise.isChain <;> assumption

theorem List.Vector.finite.{u_1} {α : Type u_1} [Finite α] {n : ℕ} : Finite (List.Vector α n) := by
  intros; infer_instance

theorem List.chain_cons.{u_1} {α__ : Type u_1} {R : α__ → α__ → Prop} {a b : α__} {l : List α__} : List.IsChain R (a :: b :: l) ↔ R a b ∧ List.IsChain R (b :: l) := by
  apply _root_.List.isChain_cons_cons <;> assumption

theorem List.chain_of_chain_cons.{u_1} {α__ : Type u_1} {R : α__ → α__ → Prop} {a b : α__} {l : List α__} : List.IsChain R (a :: b :: l) → List.IsChain R (b :: l) := by
  apply _root_.List.isChain_cons_of_isChain_cons_cons <;> assumption

theorem List.get?_set_of_lt.{u_1} {α : Type u_1} (a : α) {m n : ℕ} (l : List α) (h : n < List.length l) : (List.set l m a)[n]? = if m = n then Option.some a else l[n]? := by
  apply _root_.List.getElem?_set_of_lt <;> assumption

theorem List.get?_set_of_lt'.{u_1} {α : Type u_1} (a : α) {m n : ℕ} (l : List α) (h : m < List.length l) : (List.set l m a)[n]? = if m = n then Option.some a else l[n]? := by
  apply _root_.List.getElem?_set_of_lt' <;> assumption

theorem List.getElem_mk.{u_1} {α : Type u_1} {xs : List α} {i : ℕ} (h : i < List.length xs) : { toList := xs : Array α }[i] = xs[i] := by
  apply _root_.List.getElem_toArray <;> assumption

theorem List.getI_eq_iget_getElem?.{u} {α : Type u} (l : List α) [Inhabited α] (n : ℕ) : List.getI l n = Option.getD l[n]? Inhabited.default := by
  apply _root_.List.getI_eq_getElem?_getD <;> assumption

theorem List.getLastI_eq_getLast?.{u} {α : Type u} [Inhabited α] (l : List α) : List.getLastI l = Option.getD (List.getLast? l) Inhabited.default := by
  apply _root_.List.getLastI_eq_getLast?_getD <;> assumption

theorem List.getLast_flatten_of_getLast_ne_nil.{u_1} {α : Type u_1} {l : List (List α)} (hl : l ≠ []) (hl' : List.getLast l hl ≠ []) : List.getLast (List.getLast l hl) hl' = List.getLast (List.flatten l) (Iff.mpr List.flatten_ne_nil_iff (Exists.intro (List.getLast l hl) (⟨List.getLast_mem hl, hl'⟩ : List.getLast l hl ∈ l ∧ List.getLast l hl ≠ []))) := by
  apply _root_.List.getLast_getLast_eq_getLast_flatten <;> assumption

theorem List.head!_eq_head?.{u} {α : Type u} [Inhabited α] (l : List α) : List.head! l = Option.getD (List.head? l) Inhabited.default := by
  apply _root_.List.head!_eq_head?_getD <;> assumption

theorem List.idxOf_eq_idxOf?.{u_1} {α : Type u_1} [BEq α] (a : α) (l : List α) : List.idxOf a l = Option.getD (List.idxOf? a l) (List.length l) := by
  apply _root_.List.idxOf_eq_getD_idxOf? <;> assumption

theorem List.modify_eq_set_get?.{u_1} {α : Type u_1} (f : α → α) (n : ℕ) (l : List α) : List.modify l n f = Option.getD ((fun (a : α) => List.set l n (f a)) <$> l[n]?) l := by
  apply _root_.List.modify_eq_set_getElem? <;> assumption

theorem List.rel_of_chain_cons.{u_1} {α__ : Type u_1} {R : α__ → α__ → Prop} {a b : α__} {l : List α__} (p : List.IsChain R (a :: b :: l)) : R a b := by
  apply _root_.List.rel_of_isChain_cons_cons <;> assumption

theorem Localization.AtPrime.instIsScalarTowerOfIsLiesOverAlgebra.{u_1, u_4, u_5} {R : Type u_1} [CommSemiring R] {A : Type u_4} {B : Type u_5} [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] (p : Ideal A) [Ideal.IsPrime p] (P : Ideal B) [Ideal.IsPrime P] [Ideal.LiesOver P p] [Algebra (Localization.AtPrime p) (Localization.AtPrime P)] [Localization.AtPrime.IsLiesOverAlgebra p P] : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime P) := by
  intros; infer_instance

theorem Localization.AtPrime.instIsScalarTowerOfIsLiesOverAlgebra_1.{u_4, u_5, u_6} {A : Type u_4} {B : Type u_5} {C : Type u_6} [CommSemiring A] [CommSemiring B] [Algebra A B] [CommSemiring C] [Algebra A C] [Algebra B C] [IsScalarTower A B C] (p : Ideal A) [Ideal.IsPrime p] (P : Ideal B) [Ideal.IsPrime P] [Ideal.LiesOver P p] (Q : Ideal C) [Ideal.IsPrime Q] [Ideal.LiesOver Q P] [Ideal.LiesOver Q p] [Algebra (Localization.AtPrime p) (Localization.AtPrime P)] [Localization.AtPrime.IsLiesOverAlgebra p P] [Algebra (Localization.AtPrime P) (Localization.AtPrime Q)] [Localization.AtPrime.IsLiesOverAlgebra P Q] [Algebra (Localization.AtPrime p) (Localization.AtPrime Q)] [Localization.AtPrime.IsLiesOverAlgebra p Q] : IsScalarTower (Localization.AtPrime p) (Localization.AtPrime P) (Localization.AtPrime Q) := by
  intros; infer_instance

theorem MagmaCat.forget_map.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Functor.map (CategoryTheory.forget C) f = TypeCat.ofHom (⇑(CategoryTheory.ConcreteCategory.hom f) : CC X → CC Y) := by
  apply _root_.CategoryTheory.ConcreteCategory.forget_map_eq_ofHom <;> assumption

theorem Matrix.GeneralLinearGroup.center_eq_range_units.{u_1, u_2} {R : Type u_1} {n : Type u_2} [Fintype n] [DecidableEq n] [CommRing R] : Subgroup.center (GL n R) = MonoidHom.range (Matrix.GeneralLinearGroup.scalar n) := by
  apply _root_.Matrix.GeneralLinearGroup.center_eq_range_scalar <;> assumption

theorem Matrix.GeneralLinearGroup.mem_center_iff_val_eq_scalar.{u_1, u_2} {R : Type u_1} {n : Type u_2} [Fintype n] [DecidableEq n] [CommRing R] {g : GL n R} : g ∈ Subgroup.center (GL n R) ↔ (↑g : Matrix n n R) ∈ Set.range (⇑(Matrix.scalar n) : R → Matrix n n R) := by
  apply _root_.Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar <;> assumption

theorem Matrix.charP.{u_1, u_2} {n : Type u_1} {R : Type u_2} [AddMonoidWithOne R] [DecidableEq n] [Nonempty n] (p : ℕ) [CharP R p] : CharP (Matrix n n R) p := by
  intros; infer_instance

theorem Matrix.ofLp_toEuclideanLin_apply.{u_3, u_7, u_8} {𝕜 : Type u_3} [RCLike 𝕜] {m : Type u_7} {n : Type u_8} [Fintype n] [DecidableEq n] (M : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) : WithLp.ofLp (((Matrix.toEuclideanLin : Matrix m n 𝕜 → EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m) M : EuclideanSpace 𝕜 n → EuclideanSpace 𝕜 m) v) = Matrix.mulVec M (WithLp.ofLp v) := by
  apply _root_.Matrix.ofLp_toLpLin <;> assumption

theorem Matrix.piLp_ofLp_toEuclideanLin.{u_3, u_7, u_8} {𝕜 : Type u_3} [RCLike 𝕜] {m : Type u_7} {n : Type u_8} [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) : WithLp.ofLp (((Matrix.toEuclideanLin : Matrix m n 𝕜 → EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m) A : EuclideanSpace 𝕜 n → EuclideanSpace 𝕜 m) x) = ((Matrix.toLin' : Matrix m n 𝕜 → (n → 𝕜) →ₗ[𝕜] m → 𝕜) A : (n → 𝕜) → m → 𝕜) (WithLp.ofLp x) := by
  apply _root_.Matrix.ofLp_toLpLin <;> assumption

theorem Matrix.spectrum_toEuclideanLin.{u_1, u_2} {𝕜 : Type u_1} [RCLike 𝕜] {n : Type u_2} [Fintype n] {A : Matrix n n 𝕜} [DecidableEq n] : spectrum 𝕜 ((Matrix.toEuclideanLin : Matrix n n 𝕜 → EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) A) = spectrum 𝕜 A := by
  apply _root_.Matrix.spectrum_toLpLin <;> assumption

theorem Matrix.toEuclideanLin_apply.{u_3, u_7, u_8} {𝕜 : Type u_3} [RCLike 𝕜] {m : Type u_7} {n : Type u_8} [Fintype n] [DecidableEq n] (M : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) : ((Matrix.toEuclideanLin : Matrix m n 𝕜 → EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m) M : EuclideanSpace 𝕜 n → EuclideanSpace 𝕜 m) v = WithLp.toLp (2 : ENNReal) (Matrix.mulVec M (WithLp.ofLp v)) := by
  apply _root_.Matrix.toLpLin_apply <;> assumption

theorem Matrix.toEuclideanLin_apply_piLp_toLp.{u_3, u_7, u_8} {𝕜 : Type u_3} [RCLike 𝕜] {m : Type u_7} {n : Type u_8} [Fintype n] [DecidableEq n] (M : Matrix m n 𝕜) (v : n → 𝕜) : ((Matrix.toEuclideanLin : Matrix m n 𝕜 → EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m) M : EuclideanSpace 𝕜 n → EuclideanSpace 𝕜 m) (WithLp.toLp (2 : ENNReal) v) = WithLp.toLp (2 : ENNReal) (Matrix.mulVec M v) := by
  apply _root_.Matrix.toLpLin_toLp <;> assumption

theorem Matrix.toEuclideanLin_eq_toLin.{u_3, u_7, u_8} {𝕜 : Type u_3} [RCLike 𝕜] {m : Type u_7} {n : Type u_8} [Fintype n] [DecidableEq n] [Finite m] : Matrix.toEuclideanLin = Matrix.toLin (PiLp.basisFun (2 : ENNReal) 𝕜 n) (PiLp.basisFun (2 : ENNReal) 𝕜 m) := by
  apply _root_.Matrix.toLpLin_eq_toLin <;> assumption

theorem Matrix.toEuclideanLin_toLp.{u_3, u_7, u_8} {𝕜 : Type u_3} [RCLike 𝕜] {m : Type u_7} {n : Type u_8} [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (x : n → 𝕜) : ((Matrix.toEuclideanLin : Matrix m n 𝕜 → EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m) A : EuclideanSpace 𝕜 n → EuclideanSpace 𝕜 m) (WithLp.toLp (2 : ENNReal) x) = WithLp.toLp (2 : ENNReal) (((Matrix.toLin' : Matrix m n 𝕜 → (n → 𝕜) →ₗ[𝕜] m → 𝕜) A : (n → 𝕜) → m → 𝕜) x) := by
  apply _root_.Matrix.toLpLin_toLp <;> assumption

theorem Measurable.comp'.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3} {x__ : MeasurableSpace α} {x_1_ : MeasurableSpace β} {x_2_ : MeasurableSpace γ} {g : β → γ} {f : α → β} (hg : Measurable g) (hf : Measurable f) : Measurable fun (x : α) => g (f x) := by
  apply _root_.Measurable.fun_comp <;> assumption

theorem Measurable.infEdist.{u_1, u_2} {α : Type u_1} {β : Type u_2} [PseudoEMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableSpace β] {f : β → α} (hf : Measurable f) {s : Set α} : Measurable fun (x : β) => Metric.infEDist (f x) s := by
  apply _root_.Measurable.infEDist <;> assumption

theorem MeasureTheory.Measure.ae.neBot.{u_1} {α : Type u_1} {m0 : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NeZero μ] : Filter.NeBot (MeasureTheory.ae μ) := by
  intros; infer_instance

theorem MeasureTheory.Measure.cofinite.instIsMeasurablyGenerated.{u_1} {α : Type u_1} {m0 : MeasurableSpace α} {μ : MeasureTheory.Measure α} : Filter.IsMeasurablyGenerated (MeasureTheory.Measure.cofinite μ) := by
  intros; infer_instance

theorem MeasureTheory.Measure.instIsScalarTower.{u_1, u_6, u_7} {α : Type u_1} {R : Type u_6} {R' : Type u_7} [SMul R ENNReal] [IsScalarTower R ENNReal ENNReal] [SMul R' ENNReal] [IsScalarTower R' ENNReal ENNReal] [SMul R R'] [IsScalarTower R R' ENNReal] {x__ : MeasurableSpace α} : IsScalarTower R R' (MeasureTheory.Measure α) := by
  intros; infer_instance

theorem MeasureTheory.Measure.instModuleIsTorsionFree.{u_1, u_6} {α : Type u_1} {R : Type u_6} {m0 : MeasurableSpace α} [Semiring R] [Module R ENNReal] [IsScalarTower R ENNReal ENNReal] [Module.IsTorsionFree R ENNReal] : Module.IsTorsionFree R (MeasureTheory.Measure α) := by
  intros; infer_instance

protected theorem MeasureTheory.Measure.instSMulCommClass.{u_1, u_6, u_7} {α : Type u_1} {R : Type u_6} {R' : Type u_7} [SMul R ENNReal] [IsScalarTower R ENNReal ENNReal] [SMul R' ENNReal] [IsScalarTower R' ENNReal ENNReal] [SMulCommClass R R' ENNReal] {x__ : MeasurableSpace α} : SMulCommClass R R' (MeasureTheory.Measure α) := by
  intros; infer_instance

protected theorem MeasureTheory.Measure.instSubsingleton.{u_1} {α : Type u_1} [IsEmpty α] {m : MeasurableSpace α} : Subsingleton (MeasureTheory.Measure α) := by
  intros; infer_instance

theorem MeasureTheory.ae_isMeasurablyGenerated.{u_1} {α : Type u_1} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} : Filter.IsMeasurablyGenerated (MeasureTheory.ae μ) := by
  intros; infer_instance

theorem MeasureTheory.all_ae_ofReal_F_le_bound.{u_1, u_2} {α : Type u_1} {β : Type u_2} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {F : ℕ → α → β} {bound : α → ℝ} (h : ∀ (n : ℕ), ∀ᵐ (a : α) ∂μ, ‖F n a‖ ≤ bound a) (n : ℕ) : ∀ᵐ (a : α) ∂μ, ENNReal.ofReal ‖F n a‖ ≤ ENNReal.ofReal (bound a) := by
  apply _root_.MeasureTheory.all_ae_norm_ofReal_F_le_bound <;> assumption

theorem MeasureTheory.all_ae_ofReal_f_le_bound.{u_1, u_2} {α : Type u_1} {β : Type u_2} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {F : ℕ → α → β} {f : α → β} {bound : α → ℝ} (h_bound : ∀ (n : ℕ), ∀ᵐ (a : α) ∂μ, ‖F n a‖ ≤ bound a) (h_lim : ∀ᵐ (a : α) ∂μ, Filter.Tendsto (fun (n : ℕ) => F n a) Filter.atTop (nhds (f a))) : ∀ᵐ (a : α) ∂μ, ENNReal.ofReal ‖f a‖ ≤ ENNReal.ofReal (bound a) := by
  apply _root_.MeasureTheory.ae_norm_ofReal_f_le_bound <;> assumption

theorem MeasureTheory.all_ae_tendsto_ofReal_norm.{u_1, u_2} {α : Type u_1} {β : Type u_2} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {F : ℕ → α → β} {f : α → β} (h : ∀ᵐ (a : α) ∂μ, Filter.Tendsto (fun (n : ℕ) => F n a) Filter.atTop (nhds (f a))) : ∀ᵐ (a : α) ∂μ, Filter.Tendsto (fun (n : ℕ) => ENNReal.ofReal ‖F n a‖) Filter.atTop (nhds (ENNReal.ofReal ‖f a‖)) := by
  apply _root_.MeasureTheory.ae_tendsto_ofReal_norm <;> assumption

theorem MeasureTheory.hittingAfter_isStoppingTime.{u_1, u_2, u_3} {Ω : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrder ι] [WellFoundedLT ι] [Countable ι] {x__ : MeasurableSpace β} {f : MeasureTheory.Filtration ι m} {u : ι → Ω → β} {s : Set β} {n : ι} (hu : MeasureTheory.Adapted f u) (hs : MeasurableSet s) : MeasureTheory.IsStoppingTime f (MeasureTheory.hittingAfter u s n) := by
  apply _root_.MeasureTheory.Adapted.isStoppingTime_hittingAfter <;> assumption

theorem MeasureTheory.hittingBtwn_isStoppingTime.{u_1, u_2, u_3} {Ω : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrder ι] [WellFoundedLT ι] [Countable ι] {x__ : MeasurableSpace β} {f : MeasureTheory.Filtration ι m} {u : ι → Ω → β} {s : Set β} {n n' : ι} (hu : MeasureTheory.Adapted f u) (hs : MeasurableSet s) : MeasureTheory.IsStoppingTime f fun (ω : Ω) => (↑(MeasureTheory.hittingBtwn u s n n' ω) : WithTop ι) := by
  apply _root_.MeasureTheory.Adapted.isStoppingTime_hittingBtwn <;> assumption

theorem MeasureTheory.isProbabilityMeasure_map_up.{u_1} {α : Type u_1} {m0 : MeasurableSpace α} {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ] : MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.map ULift.up μ) := by
  intros; infer_instance

theorem MeasureTheory.isStoppingTime_hittingBtwn_isStoppingTime.{u_1, u_2, u_3} {Ω : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrder ι] [WellFoundedLT ι] [Countable ι] [TopologicalSpace ι] [OrderTopology ι] [FirstCountableTopology ι] [MeasurableSpace β] {f : MeasureTheory.Filtration ι m} {u : ι → Ω → β} {τ : Ω → WithTop ι} (hτ : MeasureTheory.IsStoppingTime f τ) {N : ι} (hτbdd : ∀ (x : Ω), τ x ≤ (↑N : WithTop ι)) {s : Set β} (hs : MeasurableSet s) (hf : MeasureTheory.Adapted f u) : MeasureTheory.IsStoppingTime f fun (x : Ω) => (↑(MeasureTheory.hittingBtwn u s (WithTop.untopA (τ x)) N x) : WithTop ι) := by
  apply _root_.MeasureTheory.Adapted.isStoppingTime_hittingBtwn_isStoppingTime <;> assumption

theorem Metric.Snowflaking.image_ofSnowflaking_emetricBall.{u_1} {X : Type u_1} {α : ℝ} {hα₀ : (0 : ℝ) < α} {hα₁ : α ≤ (1 : ℝ)} [PseudoEMetricSpace X] (x : Metric.Snowflaking X α hα₀ hα₁) (d : ENNReal) : (⇑Metric.Snowflaking.ofSnowflaking : Metric.Snowflaking X α hα₀ hα₁ → X) '' Metric.eball x d = Metric.eball ((Metric.Snowflaking.ofSnowflaking : Metric.Snowflaking X α hα₀ hα₁ → X) x) (d ^ α⁻¹) := by
  apply _root_.Metric.Snowflaking.image_ofSnowflaking_eball <;> assumption

theorem Metric.Snowflaking.image_ofSnowflaking_emetricClosedBall.{u_1} {X : Type u_1} {α : ℝ} {hα₀ : (0 : ℝ) < α} {hα₁ : α ≤ (1 : ℝ)} [PseudoEMetricSpace X] (x : Metric.Snowflaking X α hα₀ hα₁) (d : ENNReal) : (⇑Metric.Snowflaking.ofSnowflaking : Metric.Snowflaking X α hα₀ hα₁ → X) '' Metric.closedEBall x d = Metric.closedEBall ((Metric.Snowflaking.ofSnowflaking : Metric.Snowflaking X α hα₀ hα₁ → X) x) (d ^ α⁻¹) := by
  apply _root_.Metric.Snowflaking.image_ofSnowflaking_closedEBall <;> assumption

theorem Metric.Snowflaking.image_toSnowflaking_emetricBall.{u_1} {X : Type u_1} {α : ℝ} {hα₀ : (0 : ℝ) < α} {hα₁ : α ≤ (1 : ℝ)} [PseudoEMetricSpace X] (x : X) (r : ENNReal) : (⇑Metric.Snowflaking.toSnowflaking : X → Metric.Snowflaking X α hα₀ hα₁) '' Metric.eball x r = Metric.eball ((Metric.Snowflaking.toSnowflaking : X → Metric.Snowflaking X α hα₀ hα₁) x) (r ^ α) := by
  apply _root_.Metric.Snowflaking.image_toSnowflaking_eball <;> assumption

theorem Metric.Snowflaking.image_toSnowflaking_emetricClosedBall.{u_1} {X : Type u_1} {α : ℝ} {hα₀ : (0 : ℝ) < α} {hα₁ : α ≤ (1 : ℝ)} [PseudoEMetricSpace X] (x : X) (r : ENNReal) : (⇑Metric.Snowflaking.toSnowflaking : X → Metric.Snowflaking X α hα₀ hα₁) '' Metric.closedEBall x r = Metric.closedEBall ((Metric.Snowflaking.toSnowflaking : X → Metric.Snowflaking X α hα₀ hα₁) x) (r ^ α) := by
  apply _root_.Metric.Snowflaking.image_toSnowflaking_closedEBall <;> assumption

theorem Metric.Snowflaking.preimage_ofSnowflaking_emetricBall.{u_1} {X : Type u_1} {α : ℝ} {hα₀ : (0 : ℝ) < α} {hα₁ : α ≤ (1 : ℝ)} [PseudoEMetricSpace X] (x : X) (r : ENNReal) : (⇑Metric.Snowflaking.ofSnowflaking : Metric.Snowflaking X α hα₀ hα₁ → X) ⁻¹' Metric.eball x r = Metric.eball ((Metric.Snowflaking.toSnowflaking : X → Metric.Snowflaking X α hα₀ hα₁) x) (r ^ α) := by
  apply _root_.Metric.Snowflaking.preimage_ofSnowflaking_eball <;> assumption

theorem Metric.Snowflaking.preimage_ofSnowflaking_emetricClosedBall.{u_1} {X : Type u_1} {α : ℝ} {hα₀ : (0 : ℝ) < α} {hα₁ : α ≤ (1 : ℝ)} [PseudoEMetricSpace X] (x : X) (r : ENNReal) : (⇑Metric.Snowflaking.ofSnowflaking : Metric.Snowflaking X α hα₀ hα₁ → X) ⁻¹' Metric.closedEBall x r = Metric.closedEBall ((Metric.Snowflaking.toSnowflaking : X → Metric.Snowflaking X α hα₀ hα₁) x) (r ^ α) := by
  apply _root_.Metric.Snowflaking.preimage_ofSnowflaking_closedEBall <;> assumption

theorem Metric.Snowflaking.preimage_toSnowflaking_emetricBall.{u_1} {X : Type u_1} {α : ℝ} {hα₀ : (0 : ℝ) < α} {hα₁ : α ≤ (1 : ℝ)} [PseudoEMetricSpace X] (x : Metric.Snowflaking X α hα₀ hα₁) (d : ENNReal) : (⇑Metric.Snowflaking.toSnowflaking : X → Metric.Snowflaking X α hα₀ hα₁) ⁻¹' Metric.eball x d = Metric.eball ((Metric.Snowflaking.ofSnowflaking : Metric.Snowflaking X α hα₀ hα₁ → X) x) (d ^ α⁻¹) := by
  apply _root_.Metric.Snowflaking.preimage_toSnowflaking_eball <;> assumption

theorem Metric.Snowflaking.preimage_toSnowflaking_emetricClosedBall.{u_1} {X : Type u_1} {α : ℝ} {hα₀ : (0 : ℝ) < α} {hα₁ : α ≤ (1 : ℝ)} [PseudoEMetricSpace X] (x : Metric.Snowflaking X α hα₀ hα₁) (d : ENNReal) : (⇑Metric.Snowflaking.toSnowflaking : X → Metric.Snowflaking X α hα₀ hα₁) ⁻¹' Metric.closedEBall x d = Metric.closedEBall ((Metric.Snowflaking.ofSnowflaking : Metric.Snowflaking X α hα₀ hα₁ → X) x) (d ^ α⁻¹) := by
  apply _root_.Metric.Snowflaking.preimage_toSnowflaking_closedEBall <;> assumption

theorem Metric.ball_contractible.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r : ℝ} (hr : (0 : ℝ) < r) : ContractibleSpace (↑(Metric.ball x r) : Type u_1) := by
  apply _root_.Metric.contractibleSpace_ball <;> assumption

theorem Metric.cthickening_eq_preimage_infEdist.{u} {α : Type u} [PseudoEMetricSpace α] (δ : ℝ) (E : Set α) : Metric.cthickening δ E = (fun (x : α) => Metric.infEDist x E) ⁻¹' Set.Iic (ENNReal.ofReal δ) := by
  apply _root_.Metric.cthickening_eq_preimage_infEDist <;> assumption

theorem Metric.eball_contractible.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r : ENNReal} (hr : (0 : ENNReal) < r) : ContractibleSpace (↑(Metric.eball x r) : Type u_1) := by
  apply _root_.Metric.contractibleSpace_eball <;> assumption

theorem Metric.emetric_ball.{u} {α : Type u} [PseudoMetricSpace α] {x : α} {ε : ℝ} : Metric.eball x (ENNReal.ofReal ε) = Metric.ball x ε := by
  apply _root_.Metric.eball_ofReal <;> assumption

theorem Metric.emetric_ball_nnreal.{u} {α : Type u} [PseudoMetricSpace α] {x : α} {ε : NNReal} : Metric.eball x (↑ε : ENNReal) = Metric.ball x (↑ε : ℝ) := by
  apply _root_.Metric.eball_coe <;> assumption

theorem Metric.emetric_ball_top.{u} {α : Type u} [PseudoMetricSpace α] (x : α) : Metric.eball x ⊤ = Set.univ := by
  apply _root_.Metric.eball_top <;> assumption

theorem Metric.emetric_closedBall.{u} {α : Type u} [PseudoMetricSpace α] {x : α} {ε : ℝ} (h : (0 : ℝ) ≤ ε) : Metric.closedEBall x (ENNReal.ofReal ε) = Metric.closedBall x ε := by
  apply _root_.Metric.closedEBall_ofReal <;> assumption

theorem Metric.emetric_closedBall_nnreal.{u} {α : Type u} [PseudoMetricSpace α] {x : α} {ε : NNReal} : Metric.closedEBall x (↑ε : ENNReal) = Metric.closedBall x (↑ε : ℝ) := by
  apply _root_.Metric.closedEBall_coe <;> assumption

theorem Metric.eventually_notMem_cthickening_of_infEdist_pos.{u} {α : Type u} [PseudoEMetricSpace α] {E : Set α} {x : α} (h : x ∉ closure E) : ∀ᶠ (δ : ℝ) in nhds (0 : ℝ), x ∉ Metric.cthickening δ E := by
  apply _root_.Metric.eventually_notMem_cthickening_of_infEDist_pos <;> assumption

theorem Metric.eventually_notMem_thickening_of_infEdist_pos.{u} {α : Type u} [PseudoEMetricSpace α] {E : Set α} {x : α} (h : x ∉ closure E) : ∀ᶠ (δ : ℝ) in nhds (0 : ℝ), x ∉ Metric.thickening δ E := by
  apply _root_.Metric.eventually_notMem_thickening_of_infEDist_pos <;> assumption

theorem Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded.{u} {α : Type u} [PseudoMetricSpace α] {s t : Set α} (hs : Set.Nonempty s) (ht : Set.Nonempty t) (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t) : Metric.hausdorffEDist s t ≠ ⊤ := by
  apply _root_.Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded <;> assumption

theorem Metric.infEdist_eq_top_iff.{u} {α : Type u} [PseudoMetricSpace α] {s : Set α} {x : α} : Metric.infEDist x s = ⊤ ↔ s = ∅ := by
  apply _root_.Metric.infEDist_eq_top_iff <;> assumption

theorem Metric.infEdist_le_infEdist_cthickening_add.{u} {α : Type u} [PseudoEMetricSpace α] {δ : ℝ} {s : Set α} {x : α} : Metric.infEDist x s ≤ Metric.infEDist x (Metric.cthickening δ s) + ENNReal.ofReal δ := by
  apply _root_.Metric.infEDist_le_infEDist_cthickening_add <;> assumption

theorem Metric.infEdist_le_infEdist_thickening_add.{u} {α : Type u} [PseudoEMetricSpace α] {δ : ℝ} {s : Set α} {x : α} : Metric.infEDist x s ≤ Metric.infEDist x (Metric.thickening δ s) + ENNReal.ofReal δ := by
  apply _root_.Metric.infEDist_le_infEDist_thickening_add <;> assumption

theorem Metric.infEdist_ne_top.{u} {α : Type u} [PseudoMetricSpace α] {s : Set α} {x : α} (h : Set.Nonempty s) : Metric.infEDist x s ≠ ⊤ := by
  apply _root_.Metric.infEDist_ne_top <;> assumption

theorem Metric.mem_thickening_iff_infEdist_lt.{u} {α : Type u} [PseudoEMetricSpace α] {δ : ℝ} {s : Set α} {x : α} : x ∈ Metric.thickening δ s ↔ Metric.infEDist x s < ENNReal.ofReal δ := by
  apply _root_.Metric.mem_thickening_iff_infEDist_lt <;> assumption

theorem Metric.thickening_eq_preimage_infEdist.{u} {α : Type u} [PseudoEMetricSpace α] (δ : ℝ) (E : Set α) : Metric.thickening δ E = (fun (x : α) => Metric.infEDist x E) ⁻¹' Set.Iio (ENNReal.ofReal δ) := by
  apply _root_.Metric.thickening_eq_preimage_infEDist <;> assumption

theorem ModuleCat.Tilde.toOpen_res.{u} {R : CommRingCat} (M : ModuleCat (↑R : Type u)) (U V : TopologicalSpace.Opens (↑(AlgebraicGeometry.PrimeSpectrum.Top (↑R : Type u)) : Type u)) (i : V ⟶ U) : CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.tilde.toOpen M U) (CategoryTheory.Functor.map (TopCat.Sheaf.presheaf (CategoryTheory.Functor.obj AlgebraicGeometry.modulesSpecToSheaf (AlgebraicGeometry.tilde M))) (Quiver.Hom.op i)) = AlgebraicGeometry.tilde.toOpen M V := by
  apply _root_.AlgebraicGeometry.tilde.toOpen_res <;> assumption

theorem MvPowerSeries.eq_zero_iff_forall_coeff_eq_zero_and.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [Semiring R] {f : MvPowerSeries σ R} : f = (0 : MvPowerSeries σ R) ↔ ∀ (d : σ →₀ ℕ), (MvPowerSeries.coeff d : MvPowerSeries σ R → R) f = (0 : R) := by
  apply _root_.MvPowerSeries.eq_zero_iff_forall_coeff_zero <;> assumption

theorem MvPowerSeries.rescaleUnit.{u_2} {R : Type u_2} [CommRing R] (r : R) (f : PowerSeries R) : (PowerSeries.rescale r : PowerSeries R → PowerSeries R) f = (MvPowerSeries.rescale fun (x : Unit) => r : MvPowerSeries Unit R → MvPowerSeries Unit R) f := by
  apply _root_.PowerSeries.rescale_eq <;> assumption

theorem NE.ne.one_lt.{u_1} {α : Type u_1} {a : α} [PartialOrder α] [One α] [IsBotOneClass α] : a ≠ (1 : α) → (1 : α) < a := by
  apply _root_.Ne.one_lt <;> assumption

theorem NE.ne.pos.{u_1} {α : Type u_1} {a : α} [PartialOrder α] [Zero α] [IsBotZeroClass α] : a ≠ (0 : α) → (0 : α) < a := by
  apply _root_.Ne.pos <;> assumption

theorem NNReal.inner_le_Lp_mul_Lq_tsum'.{u} {ι : Type u} {f g : ι → NNReal} {p q : ℝ} (hpq : Real.HolderConjugate p q) (hf : Summable fun (i : ι) => f i ^ p) (hg : Summable fun (i : ι) => g i ^ q) : ∑' (i : ι), f i * g i ≤ (∑' (i : ι), f i ^ p) ^ ((1 : ℝ) / p) * (∑' (i : ι), g i ^ q) ^ ((1 : ℝ) / q) := by
  apply _root_.NNReal.inner_le_Lp_mul_Lq_tsum <;> assumption

theorem NONote.instWellFoundedLT : WellFoundedLT NONote := by
  intros; infer_instance

theorem Nat.ModEq.instRefl {n : ℕ} : Std.Refl (Nat.ModEq n) := by
  intros; infer_instance

theorem Nat.fast_fib_aux_bit_ff (n : ℕ) :
        Nat.fastFibAux (Nat.bit Bool.false n) =
          have p : ℕ × ℕ := Nat.fastFibAux n;
          (Prod.fst p * ((2 : ℕ) * Prod.snd p - Prod.fst p), Prod.snd p ^ (2 : ℕ) + Prod.fst p ^ (2 : ℕ)) := by
  apply _root_.Nat.fastFibAux_bit_false <;> assumption

theorem Nat.fast_fib_aux_bit_tt (n : ℕ) :
        Nat.fastFibAux (Nat.bit Bool.true n) =
          have p : ℕ × ℕ := Nat.fastFibAux n;
          (Prod.snd p ^ (2 : ℕ) + Prod.fst p ^ (2 : ℕ), Prod.snd p * ((2 : ℕ) * Prod.fst p + Prod.snd p)) := by
  apply _root_.Nat.fastFibAux_bit_true <;> assumption

theorem Nat.fast_fib_aux_eq (n : ℕ) : Nat.fastFibAux n = (Nat.fib n, Nat.fib (n + (1 : ℕ))) := by
  apply _root_.Nat.fastFibAux_eq <;> assumption

theorem Nat.fast_fib_eq (n : ℕ) : Nat.fastFib n = Nat.fib n := by
  apply _root_.Nat.fastFib_eq <;> assumption

theorem Nat.sum_append {l₁ l₂ : List ℕ} : List.sum (l₁ ++ l₂) = List.sum l₁ + List.sum l₂ := by
  apply _root_.List.sum_append_nat <;> assumption

theorem NoZeroSMulDivisors.iff_algebraMap_injective.{u_1, u_2} {R : Type u_1} {A : Type u_2} [CommRing R] [Ring A] [Algebra R A] [IsDomain R] [IsDomain A] : Module.IsTorsionFree R A ↔ Function.Injective (⇑(Algebra.algebraMap R A) : R → A) := by
  apply _root_.Module.isTorsionFree_iff_algebraMap_injective <;> assumption

theorem NoZeroSMulDivisors.iff_faithfulSMul.{u_1, u_2} {R : Type u_1} {A : Type u_2} [CommRing R] [Ring A] [Algebra R A] [IsDomain R] [IsDomain A] : Module.IsTorsionFree R A ↔ FaithfulSMul R A := by
  apply _root_.Module.isTorsionFree_iff_faithfulSMul <;> assumption

theorem NonUnitalAlgebra.to_subring_eq_top.{u_2, u_3} {R : Type u_2} {A : Type u_3} [CommRing R] [Ring A] [Algebra R A] {S : NonUnitalSubalgebra R A} : NonUnitalSubalgebra.toNonUnitalSubring S = ⊤ ↔ S = ⊤ := by
  apply _root_.NonUnitalAlgebra.toNonUnitalSubring_eq_top <;> assumption

theorem Nonneg.instIsCancelAddSubtypeLeOfNat.{u_1} {α : Type u_1} [AddZeroClass α] [Preorder α] [AddLeftMono α] [IsCancelAdd α] : IsCancelAdd { x : α // (0 : α) ≤ x } := by
  intros; infer_instance

theorem Nonneg.instIsLeftCancelAddSubtypeLeOfNat.{u_1} {α : Type u_1} [AddZeroClass α] [Preorder α] [AddLeftMono α] [IsLeftCancelAdd α] : IsLeftCancelAdd { x : α // (0 : α) ≤ x } := by
  intros; infer_instance

theorem Nonneg.instIsRightCancelAddSubtypeLeOfNat.{u_1} {α : Type u_1} [AddZeroClass α] [Preorder α] [AddLeftMono α] [IsRightCancelAdd α] : IsRightCancelAdd { x : α // (0 : α) ≤ x } := by
  intros; infer_instance

theorem Nonneg.instNontrivialSubtypeLeOfNatOfAddLeftMono.{u_1} {α : Type u_1} [Nontrivial α] [AddGroup α] [LinearOrder α] [AddLeftMono α] : Nontrivial { x : α // (0 : α) ≤ x } := by
  intros; infer_instance

theorem NormedAddCommGroup.nhds_zero_basis_norm_lt.{u_5} {E : Type u_5} [SeminormedAddGroup E] : Filter.HasBasis (nhds (0 : E)) (fun (ε : ℝ) => (0 : ℝ) < ε) fun (ε : ℝ) => {y : E | ‖y‖ < ε} := by
  apply _root_.NormedAddGroup.nhds_zero_basis_norm_lt <;> assumption

theorem NormedCommGroup.nhds_one_basis_norm_lt.{u_5} {E : Type u_5} [SeminormedGroup E] : Filter.HasBasis (nhds (1 : E)) (fun (ε : ℝ) => (0 : ℝ) < ε) fun (ε : ℝ) => {y : E | ‖y‖ < ε} := by
  apply _root_.NormedGroup.nhds_one_basis_norm_lt <;> assumption

theorem NormedCommGroup.tendsto_nhds_one.{u_2, u_5} {α : Type u_2} {E : Type u_5} [SeminormedGroup E] {f : α → E} {l : Filter α} : Filter.Tendsto f l (nhds (1 : E)) ↔ ∀ ε > (0 : ℝ), ∀ᶠ (x : α) in l, ‖f x‖ < ε := by
  apply _root_.NormedGroup.tendsto_nhds_one <;> assumption

theorem Order.Preimage.isAntisymm.{u, v} {α : Type u} {β : Type v} {r : α → α → Prop} [Std.Antisymm r] {f : β → α} (hf : Function.Injective f) : Std.Antisymm (f ⁻¹'o r) := by
  apply _root_.Order.Preimage.antisymm <;> assumption

theorem Order.le_cof.{u} {α : Type u} [Preorder α] {c : Cardinal.{u}} : c ≤ Order.cof α ↔ ∀ (s : Set α), IsCofinal s → c ≤ Cardinal.mk (↑s : Type u) := by
  apply _root_.Order.le_cof_iff <;> assumption

theorem Order.not_isPredLimit_of_not_isPredPrelimit.{u_1} {α : Type u_1} {a : α} [Preorder α] : ¬Order.IsPredPrelimit a → ¬Order.IsPredLimit a := by
  intros; aesop

theorem Ordinal.CNF.coeff_of_not_mem_CNF.{u_1} {b o e : Ordinal.{u_1}} (h : e ∉ List.map Prod.fst (Ordinal.CNF b o)) : (Ordinal.CNF.coeff b o : Ordinal.{u_1} → Ordinal.{u_1}) e = (0 : Ordinal.{u_1}) := by
  apply _root_.Ordinal.CNF.coeff_of_notMem_CNF <;> assumption

theorem Ordinal.CNF.lt_snd.{u} {b o : Ordinal.{u}} {x : Ordinal.{u} × Ordinal.{u}} : x ∈ Ordinal.CNF b o → (0 : Ordinal.{u}) < Prod.snd x := by
  apply _root_.Ordinal.CNF.snd_pos <;> assumption

theorem Ordinal.CNF.sorted.{u_1} (b o : Ordinal.{u_1}) : List.SortedGT (List.map Prod.fst (Ordinal.CNF b o)) := by
  apply _root_.Ordinal.CNF.sortedGT <;> assumption

theorem Ordinal.add_one_eq_succ.{u_1} (o : Ordinal.{u_1}) : o + (1 : Ordinal.{u_1}) = Order.succ o := by
  apply _root_.Order.succ_eq_add_one <;> assumption

theorem Ordinal.add_succ.{u_1} (o₁ o₂ : Ordinal.{u_1}) : o₁ + Order.succ o₂ = Order.succ (o₁ + o₂) := by
  intros; simp_all [_root_.add_assoc]

theorem Ordinal.card_succ.{u_1} (o : Ordinal.{u_1}) : Ordinal.card (Order.succ o) = Ordinal.card o + (1 : Cardinal.{u_1}) := by
  apply _root_.Ordinal.card_add_one <;> assumption

theorem Ordinal.cof_eq.{u} (α : Type u) [Preorder α] : ∃ (s : Set α), IsCofinal s ∧ Cardinal.mk (↑s : Type u) = Order.cof α := by
  apply _root_.Order.cof_eq <;> assumption

theorem Ordinal.cof_eq_cof_toType.{u_1} (o : Ordinal.{u_1}) : Order.cof (Ordinal.ToType o) = Ordinal.cof o := by
  apply _root_.Ordinal.cof_toType <;> assumption

theorem Ordinal.cof_eq_one_iff_is_succ.{u_1} {o : Ordinal.{u_1}} : Ordinal.cof o = (1 : Cardinal.{u_1}) ↔ o ∈ Set.range Order.succ := by
  apply _root_.Ordinal.cof_eq_one_iff <;> assumption

theorem Ordinal.cof_ne_zero.{u_1} {o : Ordinal.{u_1}} : Ordinal.cof o ≠ (0 : Cardinal.{u_1}) ↔ o ≠ (0 : Ordinal.{u_1}) := by
  intros; simpa using _root_.Ordinal.cof_eq_zero ..

theorem Ordinal.cof_type_le.{u} {α : Type u} [Preorder α] {s : Set α} (h : IsCofinal s) : Order.cof α ≤ Cardinal.mk (↑s : Type u) := by
  apply _root_.Order.cof_le <;> assumption

theorem Ordinal.cof_type_lt.{u_1} (α : Type u_1) [LinearOrder α] [WellFoundedLT α] : Ordinal.cof (Ordinal.type fun (x1 x2 : α) => x1 < x2) = Order.cof α := by
  apply _root_.Ordinal.cof_type <;> assumption

theorem Ordinal.epsilon0_eq_nfp.{u_1} : Ordinal.epsilon (0 : Ordinal.{u_1}) = Ordinal.nfp (fun (a : Ordinal.{u_1}) => Ordinal.omega0 ^ a) (0 : Ordinal.{u_1}) := by
  apply _root_.Ordinal.epsilon_zero_eq_nfp <;> assumption

theorem Ordinal.epsilon0_le_of_omega0_opow_le.{u} {o : Ordinal.{u}} (h : Ordinal.omega0 ^ o ≤ o) : Ordinal.epsilon (0 : Ordinal.{u}) ≤ o := by
  apply _root_.Ordinal.epsilon_zero_le_of_omega0_opow_le <;> assumption

theorem Ordinal.epsilon0_lt_gamma.{u_1} (o : Ordinal.{u_1}) : Ordinal.epsilon (0 : Ordinal.{u_1}) < Ordinal.gamma o := by
  apply _root_.Ordinal.epsilon_zero_lt_gamma <;> assumption

theorem Ordinal.gamma0_eq_nfp.{u_1} : Ordinal.gamma (0 : Ordinal.{u_1}) = Ordinal.nfp (fun (x : Ordinal.{u_1}) => Ordinal.veblen x (0 : Ordinal.{u_1})) (0 : Ordinal.{u_1}) := by
  apply _root_.Ordinal.gamma_zero_eq_nfp <;> assumption

theorem Ordinal.gamma0_le_of_veblen_le.{u} {o : Ordinal.{u}} (h : Ordinal.veblen o (0 : Ordinal.{u}) ≤ o) : Ordinal.gamma (0 : Ordinal.{u}) ≤ o := by
  apply _root_.Ordinal.gamma_zero_le_of_veblen_le <;> assumption

theorem Ordinal.induction.{u} {p : Ordinal.{u} → Prop} (i : Ordinal.{u}) (h : ∀ (j : Ordinal.{u}), (∀ k < j, p k) → p j) : p i := by
  apply _root_.WellFoundedLT.induction <;> assumption

theorem Ordinal.isOpen_iff.{u} {s : Set Ordinal.{u}} : IsOpen s ↔ ∀ o ∈ s, Order.IsSuccLimit o → ∃ a < o, Set.Ioo a o ⊆ s := by
  apply _root_.SuccOrder.isOpen_iff <;> assumption

theorem Ordinal.isOpen_singleton_iff.{u} {a : Ordinal.{u}} : IsOpen {a} ↔ ¬Order.IsSuccLimit a := by
  apply _root_.SuccOrder.isOpen_singleton_iff <;> assumption

theorem Ordinal.isSuccLimit_mul.{u_4} {a b : Ordinal.{u_4}} (a0 : (0 : Ordinal.{u_4}) < a) (l : Order.IsSuccLimit b) : Order.IsSuccLimit (a * b) := by
  apply _root_.Ordinal.isSuccLimit_mul_right <;> assumption

theorem Ordinal.isSuccLimit_of_mem_frontier.{u} {s : Set Ordinal.{u}} {a : Ordinal.{u}} (ha : a ∈ frontier s) : Order.IsSuccLimit a := by
  apply _root_.SuccOrder.isSuccLimit_of_mem_frontier <;> assumption

theorem Ordinal.iterate_omega0_opow_lt_epsilon0.{u_1} (n : ℕ) : (fun (a : Ordinal.{u_1}) => Ordinal.omega0 ^ a)^[n] (0 : Ordinal.{u_1}) < Ordinal.epsilon (0 : Ordinal.{u_1}) := by
  apply _root_.Ordinal.iterate_omega0_opow_lt_epsilon_zero <;> assumption

theorem Ordinal.iterate_veblen_lt_gamma0.{u_1} (n : ℕ) : (fun (a : Ordinal.{u_1}) => Ordinal.veblen a (0 : Ordinal.{u_1}))^[n] (0 : Ordinal.{u_1}) < Ordinal.gamma (0 : Ordinal.{u_1}) := by
  apply _root_.Ordinal.iterate_veblen_lt_gamma_zero <;> assumption

theorem Ordinal.le_cof_type.{u} {α : Type u} [Preorder α] {c : Cardinal.{u}} : c ≤ Order.cof α ↔ ∀ (s : Set α), IsCofinal s → c ≤ Cardinal.mk (↑s : Type u) := by
  apply _root_.Order.le_cof_iff <;> assumption

theorem Ordinal.lt_cof_type.{u} {α : Type u} [Preorder α] {s : Set α} (h : IsCofinal s) : Order.cof α ≤ Cardinal.mk (↑s : Type u) := by
  apply _root_.Order.cof_le <;> assumption

theorem Ordinal.lt_epsilon0.{u} {o : Ordinal.{u}} : o < Ordinal.epsilon (0 : Ordinal.{u}) ↔ ∃ (n : ℕ), o < (fun (a : Ordinal.{u}) => Ordinal.omega0 ^ a)^[n] (0 : Ordinal.{u}) := by
  apply _root_.Ordinal.lt_epsilon_zero <;> assumption

theorem Ordinal.lt_gamma0.{u} {o : Ordinal.{u}} : o < Ordinal.gamma (0 : Ordinal.{u}) ↔ ∃ (n : ℕ), o < (fun (a : Ordinal.{u}) => Ordinal.veblen a (0 : Ordinal.{u}))^[n] (0 : Ordinal.{u}) := by
  apply _root_.Ordinal.lt_gamma_zero <;> assumption

theorem Ordinal.natCast_opow.{u_1} (m n : ℕ) : (↑(m ^ n) : Ordinal.{u_1}) = (↑m : Ordinal.{u_1}) ^ (↑n : Ordinal.{u_1}) := by
  intros; simpa using _root_.Ordinal.natCast_pow ..

theorem Ordinal.nhds_eq_pure.{u} {a : Ordinal.{u}} : nhds a = Pure.pure a ↔ ¬Order.IsSuccLimit a := by
  apply _root_.SuccOrder.nhds_eq_pure <;> assumption

theorem Ordinal.succ_ne_zero.{u_1} (o : Ordinal.{u_1}) : Order.succ o ≠ (0 : Ordinal.{u_1}) := by
  intros; simpa using _root_.add_pos_of_right ..

theorem Ordinal.succ_one.{u_1} : Order.succ (1 : Ordinal.{u_1}) = (2 : Ordinal.{u_1}) := by
  apply _root_.one_add_one_eq_two <;> assumption

theorem Ordinal.succ_zero.{u_1} : Order.succ (0 : Ordinal.{u_1}) = (1 : Ordinal.{u_1}) := by
  apply _root_.zero_add <;> assumption

theorem Ordinal.toType_empty_iff_eq_zero.{u_1} {o : Ordinal.{u_1}} : IsEmpty (Ordinal.ToType o) ↔ o = (0 : Ordinal.{u_1}) := by
  apply _root_.Ordinal.isEmpty_toType_iff <;> assumption

theorem Ordinal.toType_nonempty_iff_ne_zero.{u_1} {o : Ordinal.{u_1}} : Nonempty (Ordinal.ToType o) ↔ o ≠ (0 : Ordinal.{u_1}) := by
  apply _root_.Ordinal.nonempty_toType_iff <;> assumption

theorem Ordinal.toZFSet_succ.{u_1} (o : Ordinal.{u_1}) : Ordinal.toZFSet (Order.succ o) = Insert.insert (Ordinal.toZFSet o) (Ordinal.toZFSet o) := by
  apply _root_.Ordinal.toZFSet_add_one <;> assumption

theorem Ordinal.type_uLift.{u, v} {α : Type u} (r : α → α → Prop) [IsWellOrder α r] : Ordinal.type (ULift.down ⁻¹'o r) = Ordinal.lift.{v, u} (Ordinal.type r) := by
  apply _root_.Ordinal.type_ulift <;> assumption

theorem Ordinal.veblenWith_succ.{u} {f : Ordinal.{u} → Ordinal.{u}} (hf : Order.IsNormal f) (o : Ordinal.{u}) : Ordinal.veblenWith f (Order.succ o) = Ordinal.deriv (Ordinal.veblenWith f o) := by
  apply _root_.Ordinal.veblenWith_add_one <;> assumption

theorem Ordinal.veblen_succ.{u_1} (o : Ordinal.{u_1}) : Ordinal.veblen (Order.succ o) = Ordinal.deriv (Ordinal.veblen o) := by
  apply _root_.Ordinal.veblen_add_one <;> assumption

theorem Ordinal.wellFoundedLT.{u_1} : WellFoundedLT Ordinal.{u_1} := by
  intros; infer_instance

theorem PartOrd.forget_map.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Functor.map (CategoryTheory.forget C) f = TypeCat.ofHom (⇑(CategoryTheory.ConcreteCategory.hom f) : CC X → CC Y) := by
  apply _root_.CategoryTheory.ConcreteCategory.forget_map_eq_ofHom <;> assumption

theorem Polynomial.abs_div_tendsto_atTop_of_degree_gt.{u_1} {𝕜 : Type u_1} [NormedField 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (P Q : Polynomial 𝕜) [OrderTopology 𝕜] (hdeg : Polynomial.degree Q < Polynomial.degree P) (hQ : Q ≠ (0 : Polynomial 𝕜)) : Filter.Tendsto (fun (x : 𝕜) => |Polynomial.eval x P / Polynomial.eval x Q|) Filter.atTop Filter.atTop := by
  apply _root_.Polynomial.abs_div_tendsto_atTop_atTop_of_degree_gt <;> assumption

theorem Polynomial.abs_isBoundedUnder_iff.{u_1} {𝕜 : Type u_1} [NormedField 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (P : Polynomial 𝕜) [OrderTopology 𝕜] : (Filter.IsBoundedUnder (fun (x1 x2 : 𝕜) => x1 ≤ x2) Filter.atTop fun (x : 𝕜) => |Polynomial.eval x P|) ↔ Polynomial.degree P ≤ (0 : WithBot ℕ) := by
  apply _root_.Polynomial.isBoundedUnder_abs_atTop_iff <;> assumption

theorem Polynomial.card_eq_of_natDegree_le_of_coeff_le (n : ℕ) (B₁ B₂ : Fin (n + (1 : ℕ)) → ℝ) : Set.ncard (Polynomial.boxPoly n B₁ B₂) = ∏ i : Fin (n + (1 : ℕ)), Int.toNat (⌊B₂ i⌋ - ⌈B₁ i⌉ + (1 : ℤ)) := by
  apply _root_.Polynomial.ncard_boxPoly <;> assumption

theorem Polynomial.div_tendsto_leadingCoeff_div_of_degree_eq.{u_1} {𝕜 : Type u_1} [NormedField 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (P Q : Polynomial 𝕜) [OrderTopology 𝕜] (hdeg : Polynomial.degree P = Polynomial.degree Q) : Filter.Tendsto (fun (x : 𝕜) => Polynomial.eval x P / Polynomial.eval x Q) Filter.atTop (nhds (Polynomial.leadingCoeff P / Polynomial.leadingCoeff Q)) := by
  apply _root_.Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq <;> assumption

theorem Polynomial.div_tendsto_zero_iff_degree_lt.{u_1} {𝕜 : Type u_1} [NormedField 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (P Q : Polynomial 𝕜) [OrderTopology 𝕜] (hQ : Q ≠ (0 : Polynomial 𝕜)) : Filter.Tendsto (fun (x : 𝕜) => Polynomial.eval x P / Polynomial.eval x Q) Filter.atTop (nhds (0 : 𝕜)) ↔ Polynomial.degree P < Polynomial.degree Q := by
  apply _root_.Polynomial.div_tendsto_atTop_zero_iff_degree_lt <;> assumption

theorem Polynomial.div_tendsto_zero_of_degree_lt.{u_1} {𝕜 : Type u_1} [NormedField 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (P Q : Polynomial 𝕜) [OrderTopology 𝕜] (hdeg : Polynomial.degree P < Polynomial.degree Q) : Filter.Tendsto (fun (x : 𝕜) => Polynomial.eval x P / Polynomial.eval x Q) Filter.atTop (nhds (0 : 𝕜)) := by
  apply _root_.Polynomial.div_tendsto_atTop_zero_of_degree_lt <;> assumption

theorem Polynomial.eventually_no_roots.{u_1} {𝕜 : Type u_1} [NormedField 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (P : Polynomial 𝕜) (hP : P ≠ (0 : Polynomial 𝕜)) : ∀ᶠ (x : 𝕜) in Filter.atTop, ¬Polynomial.IsRoot P x := by
  apply _root_.Polynomial.eventually_atTop_not_isRoot <;> assumption

theorem Polynomial.isBigO_of_degree_le.{u_1} {𝕜 : Type u_1} [NormedField 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (P Q : Polynomial 𝕜) [OrderTopology 𝕜] (h : Polynomial.degree P ≤ Polynomial.degree Q) : (fun (x : 𝕜) => Polynomial.eval x P) =O[Filter.atTop] fun (x : 𝕜) => Polynomial.eval x Q := by
  apply _root_.Polynomial.isBigO_atTop_of_degree_le <;> assumption

theorem Polynomial.leading_coeff_le_mahlerMeasure (p : Polynomial ℂ) : ‖Polynomial.leadingCoeff p‖ ≤ Polynomial.mahlerMeasure p := by
  apply _root_.Polynomial.leadingCoeff_le_mahlerMeasure <;> assumption

theorem Polynomial.mem_lifts_and_degree_eq.{u, v} {R : Type u} [Semiring R] {S : Type v} [Semiring S] {f : R →+* S} {p : Polynomial S} (hlifts : p ∈ Polynomial.lifts f) : ∃ (q : Polynomial R), Polynomial.map f q = p ∧ Polynomial.degree q = Polynomial.degree p := by
  apply _root_.Polynomial.exists_degree_eq_of_mem_lifts <;> assumption

theorem Polynomial.rootMultiplicity_eq_nat_find_of_nonzero.{u} {R : Type u} [Ring R] {p : Polynomial R} (p0 : p ≠ (0 : Polynomial R)) {a : R} [DecidablePred fun (n : ℕ) => ¬(Polynomial.X - (Polynomial.C : R → Polynomial R) a) ^ (n + (1 : ℕ)) ∣ p] : Polynomial.rootMultiplicity a p = Nat.find (Polynomial.finiteMultiplicity_X_sub_C a p0) := by
  apply _root_.Polynomial.rootMultiplicity_eq_natFind_of_ne_zero <;> assumption

theorem Preord.forget_map.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Functor.map (CategoryTheory.forget C) f = TypeCat.ofHom (⇑(CategoryTheory.ConcreteCategory.hom f) : CC X → CC Y) := by
  apply _root_.CategoryTheory.ConcreteCategory.forget_map_eq_ofHom <;> assumption

theorem ProbabilityTheory.HasSubgaussianMGF_add_of_HasCondSubgaussianMGF.{u_1} {Ω : Type u_1} {m mΩ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω} {X : Ω → ℝ} [StandardBorelSpace Ω] [MeasureTheory.IsFiniteMeasure μ] {Y : Ω → ℝ} {cX cY : NNReal} (hm : m ≤ mΩ) (hX : ProbabilityTheory.HasSubgaussianMGF X cX (MeasureTheory.Measure.trim μ hm)) (hY : ProbabilityTheory.HasCondSubgaussianMGF m hm Y cY μ) : ProbabilityTheory.HasSubgaussianMGF (X + Y) (cX + cY) μ := by
  apply _root_.ProbabilityTheory.HasSubgaussianMGF.add_of_hasCondSubgaussianMGF <;> assumption

theorem ProbabilityTheory.HasSubgaussianMGF_sum_of_HasCondSubgaussianMGF.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω} [StandardBorelSpace Ω] {Y : ℕ → Ω → ℝ} {cY : ℕ → NNReal} {ℱ : MeasureTheory.Filtration ℕ mΩ} [MeasureTheory.IsZeroOrProbabilityMeasure μ] (h_adapted : MeasureTheory.StronglyAdapted ℱ Y) (h0 : ProbabilityTheory.HasSubgaussianMGF (Y (0 : ℕ)) (cY (0 : ℕ)) μ) (n : ℕ) (h_subG : ∀ i < n - (1 : ℕ), ProbabilityTheory.HasCondSubgaussianMGF ((↑ℱ : ℕ → MeasurableSpace Ω) i) (MeasureTheory.Filtration.le ℱ i) (Y (i + (1 : ℕ))) (cY (i + (1 : ℕ))) μ) : ProbabilityTheory.HasSubgaussianMGF (fun (ω : Ω) => ∑ i ∈ Finset.range n, Y i ω) (∑ i ∈ Finset.range n, cY i) μ := by
  apply _root_.ProbabilityTheory.HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF <;> assumption

theorem ProbabilityTheory.measure_sum_ge_le_of_HasCondSubgaussianMGF.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω} [StandardBorelSpace Ω] {Y : ℕ → Ω → ℝ} {cY : ℕ → NNReal} {ℱ : MeasureTheory.Filtration ℕ mΩ} [MeasureTheory.IsZeroOrProbabilityMeasure μ] (h_adapted : MeasureTheory.StronglyAdapted ℱ Y) (h0 : ProbabilityTheory.HasSubgaussianMGF (Y (0 : ℕ)) (cY (0 : ℕ)) μ) (n : ℕ) (h_subG : ∀ i < n - (1 : ℕ), ProbabilityTheory.HasCondSubgaussianMGF ((↑ℱ : ℕ → MeasurableSpace Ω) i) (MeasureTheory.Filtration.le ℱ i) (Y (i + (1 : ℕ))) (cY (i + (1 : ℕ))) μ) {ε : ℝ} (hε : (0 : ℝ) ≤ ε) : MeasureTheory.Measure.real μ {ω : Ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω} ≤ Real.exp (-ε ^ (2 : ℕ) / ((2 : ℝ) * (↑(∑ i ∈ Finset.range n, cY i) : ℝ))) := by
  apply _root_.ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF <;> assumption

theorem ProbabilityTheory.uniformOn_isProbabilityMeasure.{u_1} {Ω : Type u_1} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {s : Set Ω} (hs : Set.Finite s) (hs' : Set.Nonempty s) : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.uniformOn s) := by
  apply _root_.ProbabilityTheory.isProbabilityMeasure_uniformOn <;> assumption

theorem Prod.wellFoundedGT'.{u, v} {α : Type u} {β : Type v} [Preorder α] [WellFoundedGT α] [Preorder β] [WellFoundedGT β] : WellFoundedGT (α × β) := by
  apply _root_.Prod.wellFoundedGT <;> assumption

theorem Prod.wellFoundedLT'.{u, v} {α : Type u} {β : Type v} [Preorder α] [WellFoundedLT α] [Preorder β] [WellFoundedLT β] : WellFoundedLT (α × β) := by
  apply _root_.Prod.wellFoundedLT <;> assumption

theorem ProfiniteGrp.topologicalGroup.{u} (self : ProfiniteGrp.{u}) : IsTopologicalGroup (↑(CompHausLike.toTop (ProfiniteGrp.toProfinite self)) : Type u) := by
  intros; infer_instance

theorem Quaternion.instFinite.{u_3} {R : Type u_3} [CommRing R] : Module.Finite R (Quaternion R) := by
  intros; infer_instance

theorem Quaternion.instFree.{u_3} {R : Type u_3} [CommRing R] : Module.Free R (Quaternion R) := by
  intros; infer_instance

theorem Quaternion.instIsScalarTower.{u_1, u_2, u_3} {S : Type u_1} {T : Type u_2} {R : Type u_3} [CommRing R] [SMul S T] [SMul S R] [SMul T R] [IsScalarTower S T R] : IsScalarTower S T (Quaternion R) := by
  intros; infer_instance

theorem Quaternion.instIsStarNormal.{u_3} {R : Type u_3} [CommRing R] (a : Quaternion R) : IsStarNormal a := by
  intros; infer_instance

theorem Quaternion.instNontrivial.{u_1} {R : Type u_1} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] : Nontrivial (Quaternion R) := by
  intros; infer_instance

protected theorem Quaternion.instSMulCommClass.{u_1, u_2, u_3} {S : Type u_1} {T : Type u_2} {R : Type u_3} [CommRing R] [SMul S R] [SMul T R] [SMulCommClass S T R] : SMulCommClass S T (Quaternion R) := by
  intros; infer_instance

protected theorem Quot.LindelofSpace.{u} {X : Type u} [TopologicalSpace X] {r : X → X → Prop} [LindelofSpace X] : LindelofSpace (Quot r) := by
  apply _root_.Quot.lindelofSpace <;> assumption

protected theorem Quotient.LindelofSpace.{u} {X : Type u} [TopologicalSpace X] {s : Setoid X} [LindelofSpace X] : LindelofSpace (Quotient s) := by
  apply _root_.Quotient.lindelofSpace <;> assumption

theorem RCLike.re_extendTo𝕜ₗ.{u_1, u_2} {𝕜 : Type u_1} [RCLike 𝕜] {F : Type u_2} [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F] [ContinuousConstSMul 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] (g : StrongDual ℝ F) (x : F) : (RCLike.re : 𝕜 → ℝ) ((StrongDual.extendRCLike g : F → 𝕜) x) = (g : F → ℝ) x := by
  apply _root_.StrongDual.re_extendRCLike_apply <;> assumption

theorem Rat.lt_one_iff_num_lt_denom {q : ℚ} : Rat.num q < (↑(Rat.den q) : ℤ) ↔ q < (1 : ℚ) := by
  apply _root_.Rat.num_lt_denom_iff <;> assumption

theorem Real.LogDeriv_exp : logDeriv Real.exp = (1 : ℝ → ℝ) := by
  apply _root_.Real.logDeriv_exp <;> assumption

theorem Real.inner_le_Lp_mul_Lq_of_nonneg'.{u} {ι : Type u} (s : Finset ι) {f g : ι → ℝ} {p q : ℝ} (hpq : Real.HolderConjugate p q) (hf : ∀ i ∈ s, (0 : ℝ) ≤ f i) (hg : ∀ i ∈ s, (0 : ℝ) ≤ g i) : ∑ i ∈ s, f i * g i ≤ (∑ i ∈ s, f i ^ p) ^ ((1 : ℝ) / p) * (∑ i ∈ s, g i ^ q) ^ ((1 : ℝ) / q) := by
  apply _root_.Real.inner_le_Lp_mul_Lq_of_nonneg <;> assumption

theorem Real.volume_emetric_ball (a : ℝ) (r : ENNReal) : (MeasureTheory.MeasureSpace.volume : Set ℝ → ENNReal) (Metric.eball a r) = (2 : ENNReal) * r := by
  apply _root_.Real.volume_eball <;> assumption

theorem Real.volume_emetric_closedBall (a : ℝ) (r : ENNReal) : (MeasureTheory.MeasureSpace.volume : Set ℝ → ENNReal) (Metric.closedEBall a r) = (2 : ENNReal) * r := by
  apply _root_.Real.volume_closedEBall <;> assumption

protected theorem RelEmbedding.isAntisymm.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : α → α → Prop} {s : β → β → Prop} : ∀ (x : r ↪r s) [Std.Antisymm s], Std.Antisymm r := by
  apply _root_.RelEmbedding.antisymm <;> assumption

protected theorem RelEmbedding.isTotal.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : α → α → Prop} {s : β → β → Prop} : ∀ (x : r ↪r s) [Std.Total s], Std.Total r := by
  apply _root_.RelEmbedding.total <;> assumption

protected theorem RelEmbedding.isTrichotomous.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : α → α → Prop} {s : β → β → Prop} : ∀ (x : r ↪r s) [Std.Trichotomous s], Std.Trichotomous r := by
  apply _root_.RelEmbedding.trichotomous <;> assumption

theorem RelIso.cof_eq.{u} {α γ : Type u} [Preorder α] [Preorder γ] (f : α ≃o γ) : Order.cof α = Order.cof γ := by
  apply _root_.OrderIso.cof_congr <;> assumption

theorem RelIso.cof_eq_lift.{u, v} {α : Type u} {β : Type v} [Preorder α] [Preorder β] (f : α ≃o β) : Cardinal.lift.{v, u} (Order.cof α) = Cardinal.lift.{u, v} (Order.cof β) := by
  apply _root_.OrderIso.lift_cof_congr <;> assumption

theorem Relation.map_transitive.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : α → α → Prop} [IsTrans α r] {f : α → β} (hf : ∀ (x y : α), f x = f y → r x y) : IsTrans β (Relation.Map r f f) := by
  apply _root_.Relation.isTrans_map <;> assumption

theorem Relation.reflTransGen_of_transitive_reflexive.{u_1} {α : Type u_1} {r r' : α → α → Prop} [Std.Refl r] [IsTrans α r] (h : r' ≤ r) : Relation.ReflTransGen r' ≤ r := by
  apply _root_.Relation.reflTransGen_le_of_le <;> assumption

theorem Relation.transitive_join.{u_1} {α : Type u_1} {r : α → α → Prop} [IsTrans α r] (h : ∀ (a b c : α), r a b → r a c → Relation.Join r b c) : IsTrans α (Relation.Join r) := by
  apply _root_.Relation.isTrans_join <;> assumption

theorem Relation.transitive_reflTransGen.{u_1} {α : Type u_1} {r : α → α → Prop} : IsTrans α (Relation.ReflTransGen r) := by
  apply _root_.inferInstance <;> assumption

theorem Relation.transitive_transGen.{u_1} {α : Type u_1} {r : α → α → Prop} : IsTrans α (Relation.TransGen r) := by
  apply _root_.inferInstance <;> assumption

protected theorem RightCancelMonoid.eq_one_of_mul_left.{u} {α : Type u} [RightCancelMonoid α] [Subsingleton αˣ] {a b : α} (h : a * b = (1 : α)) : b = (1 : α) := by
  apply _root_.eq_one_of_mul_left <;> assumption

protected theorem RightCancelMonoid.eq_one_of_mul_right.{u} {α : Type u} [RightCancelMonoid α] [Subsingleton αˣ] {a b : α} (h : a * b = (1 : α)) : a = (1 : α) := by
  apply _root_.eq_one_of_mul_right <;> assumption

theorem RightCancelMonoid.faithfulSMul.{u_3} {α : Type u_3} [RightCancelMonoid α] : FaithfulSMul α α := by
  infer_instance

protected theorem RightCancelMonoid.mul_eq_one.{u} {α : Type u} [RightCancelMonoid α] [Subsingleton αˣ] {a b : α} : a * b = (1 : α) ↔ a = (1 : α) ∧ b = (1 : α) := by
  apply _root_.mul_eq_one <;> assumption

protected theorem RightCancelMonoid.mul_ne_one.{u} {α : Type u} [RightCancelMonoid α] [Subsingleton αˣ] {a b : α} : a * b ≠ (1 : α) ↔ a ≠ (1 : α) ∨ b ≠ (1 : α) := by
  apply _root_.mul_ne_one <;> assumption

theorem RingCat.forget_map.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Functor.map (CategoryTheory.forget C) f = TypeCat.ofHom (⇑(CategoryTheory.ConcreteCategory.hom f) : CC X → CC Y) := by
  apply _root_.CategoryTheory.ConcreteCategory.forget_map_eq_ofHom <;> assumption

theorem RingCat.forget_obj.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] (X : C) : CategoryTheory.Functor.obj (CategoryTheory.forget C) X = CategoryTheory.ToType X := by
  apply _root_.CategoryTheory.forget_obj <;> assumption

theorem RingHom.locally_StableUnderCompositionWithLocalizationAwaySource.{u} {P : {R S : Type u} → [inst : CommRing R] → [inst_1 : CommRing S] → (R →+* S) → Prop} (hPa : RingHom.StableUnderCompositionWithLocalizationAwaySource fun {R S : Type u} [CommRing R] [CommRing S] => P) : RingHom.StableUnderCompositionWithLocalizationAwaySource fun {R S : Type u} [CommRing R] [CommRing S] => RingHom.Locally fun {R S : Type u} [CommRing R] [CommRing S] => P := by
  apply _root_.RingHom.locally_stableUnderCompositionWithLocalizationAwaySource <;> assumption

theorem RingHom.locally_StableUnderCompositionWithLocalizationAwayTarget.{u} {P : {R S : Type u} → [inst : CommRing R] → [inst_1 : CommRing S] → (R →+* S) → Prop} (hPa : RingHom.StableUnderCompositionWithLocalizationAwayTarget fun {R S : Type u} [CommRing R] [CommRing S] => P) : RingHom.StableUnderCompositionWithLocalizationAwayTarget fun {R S : Type u} [CommRing R] [CommRing S] => RingHom.Locally fun {R S : Type u} [CommRing R] [CommRing S] => P := by
  apply _root_.RingHom.locally_stableUnderCompositionWithLocalizationAwayTarget <;> assumption

theorem RingHom.surjective_of_tmul_eq_tmul_of_finite.{u_1, u_2} {R : Type u_1} {A : Type u_2} [CommRing R] [Ring A] [Algebra R A] [Module.Finite R A] : Algebra.IsEpi R A ↔ Function.Surjective (⇑(Algebra.algebraMap R A) : R → A) := by
  apply _root_.Algebra.isEpi_iff_surjective_algebraMap_of_finite <;> assumption

theorem SModEq.instRefl.{u_1, u_4} {R : Type u_1} [Ring R] {M : Type u_4} [AddCommGroup M] [Module R M] {U : Submodule R M} : Std.Refl (SModEq U) := by
  intros; infer_instance

theorem SSet.instIsDiscreteHomotopyCategoryObjTruncatedOfNatNatTruncationSimplexCategoryStdSimplexMk : CategoryTheory.IsDiscrete (SSet.Truncated.HomotopyCategory (CategoryTheory.Functor.obj (SSet.truncation (2 : ℕ)) (CategoryTheory.Functor.obj SSet.stdSimplex { len := (0 : ℕ) : SimplexCategory }))) := by
  intros; infer_instance

theorem SchwartzMap.fourierTransformCLE_apply.{u_5, u_6, u_7} {R : Type u_5} {E : Type u_6} {F : Type u_7} [Semiring R] [AddCommMonoid E] [AddCommMonoid F] [Module R E] [Module R F] [FourierTransform E F] [FourierAdd E F] [FourierSMul R E F] [FourierTransformInv F E] [FourierPair E F] [FourierInvPair F E] [TopologicalSpace E] [TopologicalSpace F] [ContinuousFourier E F] [ContinuousFourierInv F E] (f : E) : (FourierTransform.fourierCLE R E : E → F) f = FourierTransform.fourier f := by
  apply _root_.FourierTransform.fourierCLE_apply <;> assumption

theorem SchwartzMap.fourierTransformCLE_symm_apply.{u_5, u_6, u_7} {R : Type u_5} {E : Type u_6} {F : Type u_7} [Semiring R] [AddCommMonoid E] [AddCommMonoid F] [Module R E] [Module R F] [FourierTransform E F] [FourierAdd E F] [FourierSMul R E F] [FourierTransformInv F E] [FourierPair E F] [FourierInvPair F E] [TopologicalSpace E] [TopologicalSpace F] [ContinuousFourier E F] [ContinuousFourierInv F E] (f : F) : (ContinuousLinearEquiv.symm (FourierTransform.fourierCLE R E) : F → E) f = FourierTransformInv.fourierInv f := by
  apply _root_.FourierTransform.fourierCLE_symm_apply <;> assumption

theorem SemiRingCat.forget_map.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Functor.map (CategoryTheory.forget C) f = TypeCat.ofHom (⇑(CategoryTheory.ConcreteCategory.hom f) : CC X → CC Y) := by
  apply _root_.CategoryTheory.ConcreteCategory.forget_map_eq_ofHom <;> assumption

theorem SemiRingCat.forget_obj.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] (X : C) : CategoryTheory.Functor.obj (CategoryTheory.forget C) X = CategoryTheory.ToType X := by
  apply _root_.CategoryTheory.forget_obj <;> assumption

protected theorem SemiconjBy.transitive.{u_1} {S : Type u_1} [Semigroup S] : IsTrans S fun (a b : S) => ∃ (c : S), SemiconjBy c a b := by
  apply _root_.SemiconjBy.isTrans <;> assumption

theorem Semigrp.forget_map.{w, v_1, u_1, u_2} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {FC : outParam (C → C → Type u_2)} {CC : outParam (C → Type w)} [outParam ((X Y : C) → FunLike (FC X Y) (CC X) (CC Y))] [CategoryTheory.ConcreteCategory C FC] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Functor.map (CategoryTheory.forget C) f = TypeCat.ofHom (⇑(CategoryTheory.ConcreteCategory.hom f) : CC X → CC Y) := by
  apply _root_.CategoryTheory.ConcreteCategory.forget_map_eq_ofHom <;> assumption

theorem SemimoduleCat.forget_map.{v, u} (R : Type u) [Semiring R] {M N : SemimoduleCat R} (f : M ⟶ N) : (⇑(CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map (CategoryTheory.forget (SemimoduleCat R)) f)) : (fun (X : Type v) => X) (CategoryTheory.Functor.obj (CategoryTheory.forget (SemimoduleCat R)) M) → (fun (X : Type v) => X) (CategoryTheory.Functor.obj (CategoryTheory.forget (SemimoduleCat R)) N)) = (⇑(CategoryTheory.ConcreteCategory.hom f) : (↑M : Type v) → (↑N : Type v)) := by
  intros; rw [_root_.CategoryTheory.ConcreteCategory.forget_map_eq_ofHom] <;> first | assumption | rfl

theorem SemimoduleCat.hom_zsmul.{u} {R : Type u} [Semiring R] {M N : SemimoduleCat R} (n : ℕ) (f : M ⟶ N) : SemimoduleCat.Hom.hom (n • f) = n • SemimoduleCat.Hom.hom f := by
  apply _root_.SemimoduleCat.hom_nsmul <;> assumption

theorem Set.Icc_union_Ici'.{u_1} {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : c ≤ b) : Set.Icc a b ∪ Set.Ici c = Set.Ici (Min.min a c) := by
  intros; apply _root_.Set.Icc_union_Ici <;> (first | assumption | infer_instance | simp_all)

theorem Set.Ico_union_Ici'.{u_1} {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : c ≤ b) : Set.Ico a b ∪ Set.Ici c = Set.Ici (Min.min a c) := by
  intros; apply _root_.Set.Ico_union_Ici <;> (first | assumption | infer_instance | simp_all)

theorem Set.Iic_union_Icc'.{u_1} {α : Type u_1} [LinearOrder α] {b c d : α} (h₁ : c ≤ b) : Set.Iic b ∪ Set.Icc c d = Set.Iic (Max.max b d) := by
  intros; apply _root_.Set.Iic_union_Icc <;> (first | assumption | infer_instance | simp_all)

theorem Set.Iic_union_Ioc'.{u_1} {α : Type u_1} [LinearOrder α] {b c d : α} (h₁ : c < b) : Set.Iic b ∪ Set.Ioc c d = Set.Iic (Max.max b d) := by
  intros; apply _root_.Set.Iic_union_Ioc <;> (first | assumption | infer_instance | simp_all)

theorem Set.Iio_union_Ico'.{u_1} {α : Type u_1} [LinearOrder α] {b c d : α} (h₁ : c ≤ b) : Set.Iio b ∪ Set.Ico c d = Set.Iio (Max.max b d) := by
  intros; apply _root_.Set.Iio_union_Ico <;> (first | assumption | infer_instance | simp_all)

theorem Set.Iio_union_Ioo'.{u_1} {α : Type u_1} [LinearOrder α] {b c d : α} (h₁ : c < b) : Set.Iio b ∪ Set.Ioo c d = Set.Iio (Max.max b d) := by
  intros; apply _root_.Set.Iio_union_Ioo <;> (first | assumption | infer_instance | simp_all)

theorem Set.Ioc_union_Ioi'.{u_1} {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : c ≤ b) : Set.Ioc a b ∪ Set.Ioi c = Set.Ioi (Min.min a c) := by
  intros; apply _root_.Set.Ioc_union_Ioi <;> (first | assumption | infer_instance | simp_all)

theorem Set.Ioo_union_Ioi'.{u_1} {α : Type u_1} [LinearOrder α] {a b c : α} (h₁ : c < b) : Set.Ioo a b ∪ Set.Ioi c = Set.Ioi (Min.min a c) := by
  intros; apply _root_.Set.Ioo_union_Ioi <;> (first | assumption | infer_instance | simp_all)

theorem Set.finite_interval.{u_1} {α : Type u_1} [Lattice α] [LocallyFiniteOrder α] (a b : α) : Set.Finite (Set.uIcc a b) := by
  apply _root_.Set.finite_uIcc <;> assumption

protected theorem Set.iInf_iSup_of_antitone.{u_1, u_2, u_3} {ι : Type u_1} {ι' : Type u_2} {α : Type u_3} [Finite ι] [Preorder ι'] [Nonempty ι'] [IsDirectedOrder ι'] [Order.Coframe α] {f : ι → ι' → α} (hf : ∀ (i : ι), Antitone (f i)) : ⨅ (j : ι'), ⨆ (i : ι), f i j = ⨆ (i : ι), ⨅ (j : ι'), f i j := by
  apply _root_.iInf_iSup_of_antitone <;> assumption

protected theorem Set.iInf_iSup_of_monotone.{u_1, u_2, u_3} {ι : Type u_1} {ι' : Type u_2} {α : Type u_3} [Finite ι] [Preorder ι'] [Nonempty ι'] [IsCodirectedOrder ι'] [Order.Coframe α] {f : ι → ι' → α} (hf : ∀ (i : ι), Monotone (f i)) : ⨅ (j : ι'), ⨆ (i : ι), f i j = ⨆ (i : ι), ⨅ (j : ι'), f i j := by
  apply _root_.iInf_iSup_of_monotone <;> assumption

protected theorem Set.iSup_iInf_of_antitone.{u_1, u_2, u_3} {ι : Type u_1} {ι' : Type u_2} {α : Type u_3} [Finite ι] [Preorder ι'] [Nonempty ι'] [IsCodirectedOrder ι'] [Order.Frame α] {f : ι → ι' → α} (hf : ∀ (i : ι), Antitone (f i)) : ⨆ (j : ι'), ⨅ (i : ι), f i j = ⨅ (i : ι), ⨆ (j : ι'), f i j := by
  apply _root_.iSup_iInf_of_antitone <;> assumption

protected theorem Set.iSup_iInf_of_monotone.{u_1, u_2, u_3} {ι : Type u_1} {ι' : Type u_2} {α : Type u_3} [Finite ι] [Preorder ι'] [Nonempty ι'] [IsDirectedOrder ι'] [Order.Frame α] {f : ι → ι' → α} (hf : ∀ (i : ι), Monotone (f i)) : ⨆ (j : ι'), ⨅ (i : ι), f i j = ⨅ (i : ι), ⨆ (j : ι'), f i j := by
  apply _root_.iSup_iInf_of_monotone <;> assumption

theorem Set.mk'_mem_sym2_iff.{u_1} {α : Type u_1} {s : Set α} {x y : α} : s(x, y) ∈ Set.sym2 s ↔ x ∈ s ∧ y ∈ s := by
  apply _root_.Set.mk_mem_sym2_iff <;> assumption

theorem Set.notMem_Iio_self.{u_1} {α : Type u_1} [Preorder α] {a : α} : a ∉ Set.Iio a := by
  apply _root_.Set.self_notMem_Iio <;> assumption

theorem Set.notMem_Ioi_self.{u_1} {α : Type u_1} [Preorder α] {a : α} : a ∉ Set.Ioi a := by
  apply _root_.Set.self_notMem_Ioi <;> assumption

theorem Set.toFinset_off_diag.{u_1} {α : Type u_1} {s : Set α} [Fintype (↑s : Type u_1)] [Fintype (↑(Set.offDiag s) : Type u_1)] : Set.toFinset (Set.offDiag s) = Finset.offDiag (Set.toFinset s) := by
  apply _root_.Set.toFinset_offDiag <;> assumption

protected theorem SetLike.GCongr.mem_of_le_of_mem.{u_1, u_2} {A : Type u_1} {B : Type u_2} [SetLike A B] [LE A] [IsConcreteLE A B] {S T : A} : S ≤ T → ∀ ⦃x : B⦄, x ∈ S → x ∈ T := by
  apply _root_.mem_of_le_of_mem <;> assumption

theorem SimpleGraph.Coloring.color_classes_independent.{u, u_2} {V : Type u} {G : SimpleGraph V} {α : Type u_2} (C : SimpleGraph.Coloring G α) (c : α) : IsAntichain (SimpleGraph.Adj G) (SimpleGraph.Coloring.colorClass C c) := by
  apply _root_.SimpleGraph.Coloring.isIndepSet_colorClass <;> assumption

theorem SimpleGraph.colorableOfIsEmpty.{u} {V : Type u} {G : SimpleGraph V} [IsEmpty V] (n : ℕ) : SimpleGraph.Colorable G n := by
  apply _root_.SimpleGraph.Colorable.of_isEmpty <;> assumption

theorem SimpleGraph.cycleGraph_EulerianCircuit_length {n : ℕ} : SimpleGraph.Walk.length (SimpleGraph.cycleGraph.cycle n) = n + (3 : ℕ) := by
  apply _root_.SimpleGraph.cycleGraph.length_cycle <;> assumption

theorem SimpleGraph.not_cliqueFree_card_of_top_embedding.{u_1} {α : Type u_1} {G : SimpleGraph α} [Fintype α] (f : SimpleGraph.IsContained (SimpleGraph.completeGraph α) G) : ¬SimpleGraph.CliqueFree G (Fintype.card α) := by
  apply _root_.SimpleGraph.IsContained.not_cliqueFree_card <;> assumption

theorem SimpleGraph.not_cliqueFree_of_top_embedding.{u_1} {α : Type u_1} {G : SimpleGraph α} {n : ℕ} (h : SimpleGraph.IsContained (SimpleGraph.completeGraph (Fin n)) G) : ¬SimpleGraph.CliqueFree G n := by
  apply _root_.SimpleGraph.IsContained.not_cliqueFree <;> assumption

theorem SimpleGraph.one_add_adjMatrix_add_compl_adjMatrix_eq_allOnes.{u_1, u_2} (α : Type u_1) {V : Type u_2} (G : SimpleGraph V) [DecidableRel (SimpleGraph.Adj G)] [DecidableEq V] [DecidableEq α] [AddMonoid α] [One α] : (1 : Matrix V V α) + SimpleGraph.adjMatrix α G + Matrix.compl (SimpleGraph.adjMatrix α G) = (Matrix.of : (V → V → α) → Matrix V V α) (1 : V → V → α) := by
  apply _root_.SimpleGraph.one_add_adjMatrix_add_compl_adjMatrix_eq_of_one <;> assumption

protected theorem Std.Asymm.isAntisymm.{u_1} {α : Sort u_1} (r : α → α → Prop) [Std.Asymm r] : Std.Antisymm r := by
  apply _root_.Std.Asymm.antisymm <;> assumption

protected theorem Std.Asymm.isIrrefl.{u_1} {α : Sort u_1} {r : α → α → Prop} [Std.Asymm r] : Std.Irrefl r := by
  apply _root_.Std.Asymm.irrefl <;> assumption

theorem Std.Total.isTrichotomous.{u_1} {α : Sort u_1} (r : α → α → Prop) [Std.Total r] : Std.Trichotomous r := by
  apply _root_.Std.Total.trichotomous <;> assumption

theorem StrictMono.not_bddBelow_range_of_isSuccArchimedean.{u_1, u_2} {α : Type u_1} {β : Type u_2} [Preorder α] [Nonempty α] [Preorder β] {f : α → β} [NoMaxOrder α] [SuccOrder β] [IsSuccArchimedean β] (hf : StrictMono f) : ¬BddAbove (Set.range f) := by
  apply _root_.StrictMono.not_bddAbove_range_of_isSuccArchimedean <;> assumption

theorem Submodule.IsMinimalPrimaryDecomposition.mem_image_radical_colon_iff.{u_1, u_2} {R : Type u_1} {M : Type u_2} [CommSemiring R] [AddCommMonoid M] [Module R M] {N : Submodule R M} {t : Finset (Submodule R M)} (ht : Submodule.IsMinimalPrimaryDecomposition N t) : (fun (J : Submodule R M) => Ideal.radical (Submodule.colon J Set.univ)) '' (↑t : Set (Submodule R M)) = Submodule.associatedPrimes N := by
  apply _root_.Submodule.IsMinimalPrimaryDecomposition.image_radical_eq_associated_primes <;> assumption

theorem Submodule.colon_top.{u_1} {R : Type u_1} [Semiring R] {I : Ideal R} [Ideal.IsTwoSided I] : Submodule.colon I Set.univ = I := by
  apply _root_.Submodule.colon_univ <;> assumption

theorem Submodule.fg_restrictScalars.{u_4, u_5, u_6} {R : Type u_4} {A : Type u_5} {M : Type u_6} [Semiring A] [AddCommMonoid M] [Module A M] {S : Submodule A M} [CommSemiring R] [Algebra R A] [Module R M] [IsScalarTower R A M] (hS : Submodule.FG S) (h : Function.Surjective (⇑(Algebra.algebraMap R A) : R → A)) : Submodule.FG (Submodule.restrictScalars R S) := by
  apply _root_.Submodule.FG.restrictScalars_of_surjective <;> assumption

theorem Submodule.iInf_colon_iSup.{u_1, u_2, u_3, u_4} {R : Type u_1} {M : Type u_2} [Semiring R] [AddCommMonoid M] [Module R M] (ι₁ : Sort u_3) (f : ι₁ → Submodule R M) (ι₂ : Sort u_4) (g : ι₂ → Set M) : Submodule.colon (⨅ (i : ι₁), f i) (⋃ (j : ι₂), g j) = ⨅ (i : ι₁), ⨅ (j : ι₂), Submodule.colon (f i) (g j) := by
  apply _root_.Submodule.iInf_colon_iUnion <;> assumption

theorem Submodule.le_span_of_map_mkQ_le_map_mkQ_span_of_le_jacobson_bot.{u_1, u_2} {R : Type u_1} {M : Type u_2} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R} {N N' : Submodule R M} (hN : Submodule.FG N) (hIjac : I ≤ Ideal.jacobson ⊥) (hmaple : Submodule.map (Submodule.mkQ (I • N)) N ≤ Submodule.map (Submodule.mkQ (I • N)) N') : N ≤ N' := by
  apply _root_.Submodule.le_of_map_mkQ_le_map_mkQ_of_le_jacobson_bot <;> assumption

theorem Submodule.mem_colon'.{u_1, u_2} {R : Type u_1} {M : Type u_2} [CommSemiring R] [AddCommMonoid M] [Module R M] {N : Submodule R M} {S : Set M} {r : R} : r ∈ Submodule.colon N S ↔ S ⊆ (↑(Submodule.comap (r • LinearMap.id) N) : Set M) := by
  apply _root_.Submodule.mem_colon <;> assumption

theorem Subtype.image_emetricBall.{u} {α : Type u} [PseudoEMetricSpace α] {p : α → Prop} (a : { a : α // p a }) (r : ENNReal) : Subtype.val '' Metric.eball a r = Metric.eball (↑a : α) r ∩ {a : α | p a} := by
  apply _root_.Subtype.image_eball <;> assumption

theorem Subtype.image_emetricClosedBall.{u} {α : Type u} [PseudoEMetricSpace α] {p : α → Prop} (a : { a : α // p a }) (r : ENNReal) : Subtype.val '' Metric.closedEBall a r = Metric.closedEBall (↑a : α) r ∩ {a : α | p a} := by
  apply _root_.Subtype.image_closedEBall <;> assumption

theorem Subtype.preimage_emetricBall.{u} {α : Type u} [PseudoEMetricSpace α] {p : α → Prop} (a : { a : α // p a }) (r : ENNReal) : Subtype.val ⁻¹' Metric.eball (↑a : α) r = Metric.eball a r := by
  apply _root_.Subtype.preimage_eball <;> assumption

theorem Subtype.preimage_emetricClosedBall.{u} {α : Type u} [PseudoEMetricSpace α] {p : α → Prop} (a : { a : α // p a }) (r : ENNReal) : Subtype.val ⁻¹' Metric.closedEBall (↑a : α) r = Metric.closedEBall a r := by
  apply _root_.Subtype.preimage_closedEBall <;> assumption

theorem Summable_cotTerm {x : ℂ} (hz : x ∈ Complex.integerComplement) : Summable fun (n : ℕ) => cotTerm x n := by
  apply _root_.summable_cotTerm <;> assumption

theorem Sym2.fromRel_irreflexive.{u_1} {α : Type u_1} {r : α → α → Prop} {sym : Std.Symm r} : Std.Irrefl r ↔ ∀ {z : Sym2 α}, z ∈ Sym2.fromRel sym → ¬Sym2.IsDiag z := by
  apply _root_.Sym2.fromRel_irrefl <;> assumption

theorem Sym2.fromRel_proj_prop.{u_1} {α : Type u_1} {r : α → α → Prop} {sym : Std.Symm r} {a b : α} : s(a, b) ∈ Sym2.fromRel sym ↔ r a b := by
  apply _root_.Sym2.fromRel_prop <;> assumption

theorem Sym2.isDiag_iff_proj_eq.{u_1} {α : Type u_1} {x y : α} : Sym2.IsDiag s(x, y) ↔ x = y := by
  apply _root_.Sym2.mk_isDiag_iff <;> assumption

theorem Sym2.map_pair_eq.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → β) (a b : α) : Sym2.map f s(a, b) = s(f a, f b) := by
  apply _root_.Sym2.map_mk <;> assumption

theorem Sym2.mk_prod_swap_eq.{u_1} {α : Type u_1} {a b : α} : s(a, b) = s(b, a) := by
  apply _root_.Sym2.eq_swap <;> assumption

theorem TemperedDistribution.fourierTransformCLM_apply.{u_2, u_3, u_4} {R : Type u_2} {E : Type u_3} {F : Type u_4} [Semiring R] [AddCommMonoid E] [AddCommMonoid F] [Module R E] [Module R F] [FourierTransform E F] [FourierAdd E F] [FourierSMul R E F] [TopologicalSpace E] [TopologicalSpace F] [ContinuousFourier E F] (f : E) : (FourierTransform.fourierCLM R E : E → F) f = FourierTransform.fourier f := by
  apply _root_.FourierTransform.fourierCLM_apply <;> assumption

theorem TemperedDistribution.fourierTransformInvCLM_apply.{u_2, u_3, u_4} {R : Type u_2} {E : Type u_3} {F : Type u_4} [Semiring R] [AddCommMonoid E] [AddCommMonoid F] [Module R E] [Module R F] [FourierTransformInv E F] [FourierInvAdd E F] [FourierInvSMul R E F] [TopologicalSpace E] [TopologicalSpace F] [ContinuousFourierInv E F] (f : E) : (FourierTransform.fourierInvCLM R E : E → F) f = FourierTransformInv.fourierInv f := by
  apply _root_.FourierTransform.fourierInvCLM_apply <;> assumption

theorem TemperedDistribution.fourierTransformInv_apply.{u_3, u_4} {E : Type u_3} {F : Type u_4} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F] (f : TemperedDistribution E F) (g : SchwartzMap E ℂ) : (FourierTransformInv.fourierInv f : SchwartzMap E ℂ → F) g = (f : SchwartzMap E ℂ → F) (FourierTransformInv.fourierInv g) := by
  apply _root_.TemperedDistribution.fourierInv_apply <;> assumption

theorem TemperedDistribution.fourierTransformInv_toTemperedDistributionCLM_eq.{u_3, u_4} {E : Type u_3} {F : Type u_4} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (f : SchwartzMap E F) : FourierTransformInv.fourierInv ((SchwartzMap.toTemperedDistributionCLM E F MeasureTheory.MeasureSpace.volume : SchwartzMap E F → TemperedDistribution E F) f) = (SchwartzMap.toTemperedDistributionCLM E F MeasureTheory.MeasureSpace.volume : SchwartzMap E F → TemperedDistribution E F) (FourierTransformInv.fourierInv f) := by
  apply _root_.TemperedDistribution.fourierInv_toTemperedDistributionCLM_eq <;> assumption

theorem TemperedDistribution.fourierTransform_apply.{u_3, u_4} {E : Type u_3} {F : Type u_4} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F] (f : TemperedDistribution E F) (g : SchwartzMap E ℂ) : (FourierTransform.fourier f : SchwartzMap E ℂ → F) g = (f : SchwartzMap E ℂ → F) (FourierTransform.fourier g) := by
  apply _root_.TemperedDistribution.fourier_apply <;> assumption

theorem TemperedDistribution.fourierTransform_toTemperedDistributionCLM_eq.{u_3, u_4} {E : Type u_3} {F : Type u_4} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (f : SchwartzMap E F) : FourierTransform.fourier ((SchwartzMap.toTemperedDistributionCLM E F MeasureTheory.MeasureSpace.volume : SchwartzMap E F → TemperedDistribution E F) f) = (SchwartzMap.toTemperedDistributionCLM E F MeasureTheory.MeasureSpace.volume : SchwartzMap E F → TemperedDistribution E F) (FourierTransform.fourier f) := by
  apply _root_.TemperedDistribution.fourier_toTemperedDistributionCLM_eq <;> assumption

theorem TensorProduct.coe_finsuppScalarRight'.{u_1, u_2, u_3, u_5} {R : Type u_1} {S : Type u_2} [CommSemiring R] [Semiring S] [Algebra R S] {M : Type u_3} [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M] {ι : Type u_5} [DecidableEq ι] : (⇑(TensorProduct.finsuppScalarRight R S M ι) : TensorProduct R M (ι →₀ R) → ι →₀ M) = (⇑(TensorProduct.finsuppScalarRight R S M ι) : TensorProduct R M (ι →₀ R) → ι →₀ M) := by
  intros; rfl

theorem TensorProduct.finsuppLeft'_apply.{u_1, u_2, u_3, u_4, u_5} {R : Type u_1} {S : Type u_2} [CommSemiring R] [Semiring S] [Algebra R S] {M : Type u_3} [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M] {N : Type u_4} [AddCommMonoid N] [Module R N] {ι : Type u_5} [DecidableEq ι] (x : TensorProduct R (ι →₀ M) N) : (TensorProduct.finsuppLeft R S M N ι : TensorProduct R (ι →₀ M) N → ι →₀ TensorProduct R M N) x = (TensorProduct.finsuppLeft R S M N ι : TensorProduct R (ι →₀ M) N → ι →₀ TensorProduct R M N) x := by
  intros; rfl

protected theorem TopologicalSpace.IsCompletelyMetrizableSpace.MetrizableSpace.{u_1} {X : Type u_1} [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X] : TopologicalSpace.MetrizableSpace X := by
  intros; infer_instance

protected theorem TopologicalSpace.IsCompletelyPseudoMetrizableSpace.PseudoMetrizableSpace.{u_1} {X : Type u_1} [TopologicalSpace X] [TopologicalSpace.IsCompletelyPseudoMetrizableSpace X] : TopologicalSpace.PseudoMetrizableSpace X := by
  intros; infer_instance

theorem Transitive.comap.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : β → β → Prop} [IsTrans β r] (f : α → β) : IsTrans α (Function.onFun r f) := by
  apply _root_.IsTrans.comap <;> assumption

theorem UpperHalfPlane.coe_mk_subtype {z : ℂ} (hz : (0 : ℝ) < Complex.im z) : (↑{ coe := z, coe_im_pos := hz : UpperHalfPlane } : ℂ) = z := by
  apply _root_.UpperHalfPlane.coe_mk <;> assumption

theorem UpperHalfPlane.ext' {a b : UpperHalfPlane} (hre : UpperHalfPlane.re a = UpperHalfPlane.re b) (him : UpperHalfPlane.im a = UpperHalfPlane.im b) : a = b := by
  apply _root_.UpperHalfPlane.ext_re_im <;> assumption

theorem UpperHalfPlane.ext_iff' {a b : UpperHalfPlane} : (↑a : ℂ) = (↑b : ℂ) ↔ a = b := by
  apply _root_.UpperHalfPlane.coe_inj <;> assumption

theorem UpperHalfPlane.ne_int (z : UpperHalfPlane) (n : ℤ) : (↑z : ℂ) ≠ (↑n : ℂ) := by
  apply _root_.UpperHalfPlane.ne_intCast <;> assumption

theorem UpperHalfPlane.ne_nat (z : UpperHalfPlane) (n : ℕ) : (↑z : ℂ) ≠ (↑n : ℂ) := by
  apply _root_.UpperHalfPlane.ne_natCast <;> assumption

theorem Valuation.IsEquiv.uniformContinuous_equivWithVal.{u_4, u_5, u_6} {R : Type u_4} {Γ₀ : Type u_5} {Γ₀' : Type u_6} [Ring R] [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₀'] {v : Valuation R Γ₀} {w : Valuation R Γ₀'} (h : Valuation.IsEquiv v w) : UniformContinuous (⇑(WithVal.congr v w (RingEquiv.refl R)) : WithVal v → WithVal w) := by
  apply _root_.Valuation.IsEquiv.uniformContinuous_congr <;> assumption

theorem Valuation.instIsPrimeSuppOfNontrivialOfNoZeroDivisors.{u_3, u_4} {R : Type u_3} {Γ₀ : Type u_4} [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) [Nontrivial Γ₀] [NoZeroDivisors Γ₀] : Ideal.IsPrime (Valuation.supp v) := by
  intros; infer_instance

theorem ValuativeRel.vle_mul_left_iff.{u_1} {R : Type u_1} [Semiring R] [ValuativeRel R] {x y z : R} (hx : (0 : R) <ᵥ x) : x * y ≤ᵥ x * z ↔ y ≤ᵥ z := by
  apply _root_.ValuativeRel.mul_vle_mul_iff_right <;> assumption

theorem ValuativeRel.vle_mul_right.{u_1} {R : Type u_1} [Semiring R] [ValuativeRel R] {x y : R} (z : R) (h : x ≤ᵥ y) : x * z ≤ᵥ y * z := by
  apply _root_.ValuativeRel.mul_vle_mul_left <;> assumption

theorem ValuativeRel.vle_mul_right_iff.{u_1} {R : Type u_1} [Semiring R] [ValuativeRel R] {x y z : R} (hz : (0 : R) <ᵥ z) : x * z ≤ᵥ y * z ↔ x ≤ᵥ y := by
  apply _root_.ValuativeRel.mul_vle_mul_iff_left <;> assumption

theorem ValuativeRel.vlt_mul_left.{u_1} {R : Type u_1} [Semiring R] [ValuativeRel R] {x y z : R} (hx : (0 : R) <ᵥ x) : y <ᵥ z → x * y <ᵥ x * z := by
  apply _root_.ValuativeRel.mul_vlt_mul_right <;> assumption

theorem ValuativeRel.vlt_mul_left_iff.{u_1} {R : Type u_1} [Semiring R] [ValuativeRel R] {x y z : R} (hx : (0 : R) <ᵥ x) : x * y <ᵥ x * z ↔ y <ᵥ z := by
  apply _root_.ValuativeRel.mul_vlt_mul_iff_right <;> assumption

theorem ValuativeRel.vlt_mul_right.{u_1} {R : Type u_1} [Semiring R] [ValuativeRel R] {x y z : R} (hz : (0 : R) <ᵥ z) : x <ᵥ y → x * z <ᵥ y * z := by
  apply _root_.ValuativeRel.mul_vlt_mul_left <;> assumption

theorem ValuativeRel.vlt_mul_right_iff.{u_1} {R : Type u_1} [Semiring R] [ValuativeRel R] {x y z : R} (hz : (0 : R) <ᵥ z) : x * z <ᵥ y * z ↔ x <ᵥ y := by
  apply _root_.ValuativeRel.mul_vlt_mul_iff_left <;> assumption

theorem WCovBy.stdRefl.{u_1} {α : Type u_1} [Preorder α] : Std.Refl fun (x1 x2 : α) => x1 ⩿ x2 := by
  intros; infer_instance

theorem WCovBy.stdRefl'.{u_1} {α : Type u_1} [Preorder α] : Std.Refl fun (x1 x2 : α) => x2 ⩿ x1 := by
  intros; infer_instance

protected theorem WellFounded.isAsymm.{u_1} {α : Type u_1} {r : α → α → Prop} (h : WellFounded r) : Std.Asymm r := by
  apply _root_.WellFounded.asymm <;> assumption

protected theorem WellFounded.isIrrefl.{u_1} {α : Type u_1} {r : α → α → Prop} (h : WellFounded r) : Std.Irrefl r := by
  apply _root_.WellFounded.irrefl <;> assumption

theorem WithBot.isOrderedAddMonoid.{u} {α : Type u} [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α] : IsOrderedAddMonoid (WithBot α) := by
  intros; infer_instance

theorem WithTop.isOrderedAddMonoid.{u} {α : Type u} [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α] : IsOrderedAddMonoid (WithTop α) := by
  intros; infer_instance

theorem WithVal.equivWithVal_apply.{u_1, u_2, u_3} {R : Type u_1} {Γ₀ : Type u_2} [LinearOrderedCommGroupWithZero Γ₀] [Ring R] {Γ'₀ : Type u_3} [LinearOrderedCommGroupWithZero Γ'₀] (v : Valuation R Γ₀) (w : Valuation R Γ'₀) {x : WithVal v} : (WithVal.congr v w (RingEquiv.refl R) : WithVal v → WithVal w) x = (RingEquiv.symm (WithVal.equiv w) : R → WithVal w) ((WithVal.equiv v : WithVal v → R) x) := by
  intros; rfl

theorem WithVal.equivWithVal_symm.{u_1, u_2, u_3} {R : Type u_1} {Γ₀ : Type u_2} [LinearOrderedCommGroupWithZero Γ₀] [Ring R] {Γ'₀ : Type u_3} [LinearOrderedCommGroupWithZero Γ'₀] (v : Valuation R Γ₀) (w : Valuation R Γ'₀) : RingEquiv.symm (WithVal.congr v w (RingEquiv.refl R)) = WithVal.congr w v (RingEquiv.refl R) := by
  apply _root_.WithVal.congr_symm <;> assumption

theorem WithVal.equivWithVal_symm_apply.{u_1, u_2, u_3} {R : Type u_1} {Γ₀ : Type u_2} [LinearOrderedCommGroupWithZero Γ₀] [Ring R] {Γ'₀ : Type u_3} [LinearOrderedCommGroupWithZero Γ'₀] (v : Valuation R Γ₀) (w : Valuation R Γ'₀) {x : WithVal w} : (RingEquiv.symm (WithVal.congr v w (RingEquiv.refl R)) : WithVal w → WithVal v) x = (RingEquiv.symm (WithVal.equiv v) : R → WithVal v) ((WithVal.equiv w : WithVal w → R) x) := by
  intros; rfl

protected theorem ZFSet.IsOrdinal.isTrichotomous.{u} {x : ZFSet.{u}} (h : ZFSet.IsOrdinal x) : Std.Trichotomous (Subrel (fun (x1 x2 : ZFSet.{u}) => x1 ∈ x2) fun (x_1 : ZFSet.{u}) => x_1 ∈ x) := by
  apply _root_.ZFSet.IsOrdinal.trichotomous <;> assumption

theorem ZFSet.isOrdinal_iff_isTrichotomous.{u} {x : ZFSet.{u}} : ZFSet.IsOrdinal x ↔ ZFSet.IsTransitive x ∧ Std.Trichotomous (Subrel (fun (x1 x2 : ZFSet.{u}) => x1 ∈ x2) fun (x_1 : ZFSet.{u}) => x_1 ∈ x) := by
  apply _root_.ZFSet.isOrdinal_iff_trichotomous <;> assumption

protected theorem Zsqrtd.add_le_add_left {d : ℕ} (a b : ℤ√(↑d : ℤ)) (ab : a ≤ b) (c : ℤ√(↑d : ℤ)) : a + c ≤ b + c := by
  apply _root_.add_le_add_left <;> assumption

protected theorem Zsqrtd.add_lt_add_left {d : ℕ} [dnsq : Zsqrtd.Nonsquare d] (a b : ℤ√(↑d : ℤ)) (h : a < b) (c : ℤ√(↑d : ℤ)) : c + a < c + b := by
  intros; simp_all [_root_.add_lt_add_left]

protected theorem Zsqrtd.le_antisymm {d : ℕ} [dnsq : Zsqrtd.Nonsquare d] {a b : ℤ√(↑d : ℤ)} (ab : a ≤ b) (ba : b ≤ a) : a = b := by
  apply _root_.le_antisymm <;> assumption

protected theorem Zsqrtd.le_of_add_le_add_left {d : ℕ} [dnsq : Zsqrtd.Nonsquare d] (a b c : ℤ√(↑d : ℤ)) (h : c + a ≤ c + b) : a ≤ b := by
  apply _root_.le_of_add_le_add_left <;> assumption

theorem circleAverage_of_differentiable_on.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {R : ℝ} {c : ℂ} (hf : DiffContOnCl ℂ f (Metric.ball c |R|)) : Real.circleAverage f c R = f c := by
  apply _root_.DiffContOnCl.circleAverage <;> assumption

theorem circleAverage_sub_sub_inv_smul_of_differentiable_on.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {R : ℝ} {c w : ℂ} (hf : DiffContOnCl ℂ f (Metric.ball c |R|)) (hw : w ∈ Metric.ball c |R|) : Real.circleAverage (fun (z : ℂ) => ((z - c) / (z - w)) • f z) c R = f w := by
  apply _root_.DiffContOnCl.circleAverage_smul_div <;> assumption

theorem continouousOn_union_iff_of_isClosed.{u_1, u_2} {α : Type u_1} {β : Type u_2} [TopologicalSpace α] [TopologicalSpace β] {s t : Set α} {f : α → β} (hs : IsClosed s) (ht : IsClosed t) : ContinuousOn f (s ∪ t) ↔ ContinuousOn f s ∧ ContinuousOn f t := by
  apply _root_.continuousOn_union_iff_of_isClosed <;> assumption

theorem continouousOn_union_iff_of_isOpen.{u_1, u_2} {α : Type u_1} {β : Type u_2} [TopologicalSpace α] [TopologicalSpace β] {s t : Set α} {f : α → β} (hs : IsOpen s) (ht : IsOpen t) : ContinuousOn f (s ∪ t) ↔ ContinuousOn f s ∧ ContinuousOn f t := by
  apply _root_.continuousOn_union_iff_of_isOpen <;> assumption

theorem continuous_left_toIocMod.{u_1} {𝕜 : Type u_1} [AddCommGroup 𝕜] [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜] [Archimedean 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {p : 𝕜} (hp : (0 : 𝕜) < p) (a x : 𝕜) : ContinuousWithinAt (toIocMod hp a) (Set.Iic x) x := by
  apply _root_.continuousWithinAt_toIocMod_Iic <;> assumption

theorem continuous_right_toIcoMod.{u_1} {𝕜 : Type u_1} [AddCommGroup 𝕜] [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜] [Archimedean 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {p : 𝕜} (hp : (0 : 𝕜) < p) (a x : 𝕜) : ContinuousWithinAt (toIcoMod hp a) (Set.Ici x) x := by
  apply _root_.continuousWithinAt_toIcoMod_Ici <;> assumption

theorem derivWithin_const_smul'.{u, v, u_3} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {x : 𝕜} {s : Set 𝕜} {𝕝 : Type u_3} [DivisionSemiring 𝕝] [Module 𝕝 F] [SMulCommClass 𝕜 𝕝 F] [ContinuousConstSMul 𝕝 F] (c : 𝕝) (f : 𝕜 → F) : derivWithin (c • f) s x = c • derivWithin f s x := by
  apply _root_.derivWithin_const_smul_field <;> assumption

theorem derivWithin_fun_const_smul'.{u, v, u_3} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {x : 𝕜} {s : Set 𝕜} {𝕝 : Type u_3} [DivisionSemiring 𝕝] [Module 𝕝 F] [SMulCommClass 𝕜 𝕝 F] [ContinuousConstSMul 𝕝 F] (c : 𝕝) (f : 𝕜 → F) : derivWithin (fun (y : 𝕜) => c • f y) s x = c • derivWithin f s x := by
  apply _root_.derivWithin_fun_const_smul_field <;> assumption

theorem deriv_const_smul'.{u, v, u_3} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {x : 𝕜} {𝕝 : Type u_3} [DivisionSemiring 𝕝] [Module 𝕝 F] [SMulCommClass 𝕜 𝕝 F] [ContinuousConstSMul 𝕝 F] (c : 𝕝) (f : 𝕜 → F) : deriv (c • f) x = c • deriv f x := by
  apply _root_.deriv_const_smul_field <;> assumption

theorem deriv_fun_const_smul'.{u, v, u_3} {𝕜 : Type u} [NontriviallyNormedField 𝕜] {F : Type v} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {x : 𝕜} {𝕝 : Type u_3} [DivisionSemiring 𝕝] [Module 𝕝 F] [SMulCommClass 𝕜 𝕝 F] [ContinuousConstSMul 𝕝 F] (c : 𝕝) (f : 𝕜 → F) : deriv (fun (y : 𝕜) => c • f y) x = c • deriv f x := by
  apply _root_.deriv_fun_const_smul_field <;> assumption

theorem edist_one_eq_enorm.{u_5} {E : Type u_5} [SeminormedGroup E] (a : E) : EDist.edist a (1 : E) = ‖a‖ₑ := by
  apply _root_.edist_one_right <;> assumption

theorem edist_zero_eq_enorm.{u_5} {E : Type u_5} [SeminormedAddGroup E] (a : E) : EDist.edist a (0 : E) = ‖a‖ₑ := by
  apply _root_.edist_zero_right <;> assumption

theorem fderivWithin_const_smul_of_field.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {s : Set E} {R : Type u_4} [DivisionSemiring R] [Module R F] [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] (c : R) (hs : UniqueDiffWithinAt 𝕜 s x) : fderivWithin 𝕜 (c • f) s x = c • fderivWithin 𝕜 f s x := by
  apply _root_.fderivWithin_const_smul_field <;> assumption

theorem fderiv_const_smul_of_field.{u_1, u_2, u_3, u_4} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type u_2} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type u_3} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {R : Type u_4} [DivisionSemiring R] [Module R F] [SMulCommClass 𝕜 R F] [ContinuousConstSMul R F] (c : R) : fderiv 𝕜 (c • f) = c • fderiv 𝕜 f := by
  apply _root_.fderiv_const_smul_field <;> assumption

theorem finprod_cond_pos.{u_3, u_7} {ι : Type u_3} {M : Type u_7} [AddCommMonoid M] [PartialOrder M] [IsOrderedCancelAddMonoid M] {f : ι → M} {p : ι → Prop} (h : ∀ (i : ι), p i → (0 : M) ≤ f i) (h' : ∃ (i : ι), p i ∧ (0 : M) < f i) (hf : Set.Finite (Function.support f ∩ {i : ι | p i})) : (0 : M) < ∑ᶠ (i : ι) (_ : p i), f i := by
  apply _root_.finsum_cond_pos <;> assumption

theorem finsum_pos'.{u_3, u_7} {ι : Type u_3} {M : Type u_7} [AddCommMonoid M] [PartialOrder M] [IsOrderedCancelAddMonoid M] {f : ι → M} (h : ∀ (i : ι), (0 : M) ≤ f i) (h' : ∃ (i : ι), (0 : M) < f i) (hf : Function.HasFiniteSupport f) : (0 : M) < ∑ᶠ (i : ι), f i := by
  apply _root_.finsum_pos <;> assumption

theorem groupCohomology.H1InfRes_X₁.{u} {k G : Type u} [CommRing k] [Group G] (A : Rep.{u, u, u} k G) (S : Subgroup G) [Subgroup.Normal S] : CategoryTheory.ShortComplex.X₁ (groupCohomology.H1InfRes A S) = groupCohomology (Rep.quotientToInvariants A S) (1 : ℕ) := by
  intros; rfl

theorem groupCohomology.H1InfRes_X₂.{u} {k G : Type u} [CommRing k] [Group G] (A : Rep.{u, u, u} k G) (S : Subgroup G) [Subgroup.Normal S] : CategoryTheory.ShortComplex.X₂ (groupCohomology.H1InfRes A S) = groupCohomology A (1 : ℕ) := by
  intros; rfl

theorem groupCohomology.H1InfRes_X₃.{u} {k G : Type u} [CommRing k] [Group G] (A : Rep.{u, u, u} k G) (S : Subgroup G) [Subgroup.Normal S] : CategoryTheory.ShortComplex.X₃ (groupCohomology.H1InfRes A S) = groupCohomology (Rep.res (Subgroup.subtype S) A) (1 : ℕ) := by
  intros; rfl

theorem groupCohomology.H1InfRes_f.{u} {k G : Type u} [CommRing k] [Group G] (A : Rep.{u, u, u} k G) (S : Subgroup G) [Subgroup.Normal S] : CategoryTheory.ShortComplex.f (groupCohomology.H1InfRes A S) = groupCohomology.map (QuotientGroup.mk' S) (Rep.ofHom (Representation.quotientToInvariants_lift (Rep.ρ A) S)) (1 : ℕ) := by
  intros; rfl

theorem groupCohomology.H1InfRes_g.{u} {k G : Type u} [CommRing k] [Group G] (A : Rep.{u, u, u} k G) (S : Subgroup G) [Subgroup.Normal S] : CategoryTheory.ShortComplex.g (groupCohomology.H1InfRes A S) = groupCohomology.map (Subgroup.subtype S) (CategoryTheory.CategoryStruct.id (Rep.res (Subgroup.subtype S) A)) (1 : ℕ) := by
  intros; rfl

theorem iSupIndep_iff_supIndep_of_injOn.{u_2, u_3} {α : Type u_2} [CompleteLattice α] [IsCompactlyGenerated α] {ι : Type u_3} {f : ι → α} (hf : Set.InjOn f {i : ι | f i ≠ ⊥}) : iSupIndep f ↔ ∀ (s : Finset ι), Finset.SupIndep s f := by
  apply _root_.iSupIndep_iff_supIndep <;> assumption

theorem infEdist_cthickening.{u_2} {E : Type u_2} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ) (s : Set E) (x : E) : Metric.infEDist x (Metric.cthickening δ s) = Metric.infEDist x s - ENNReal.ofReal δ := by
  apply _root_.infEDist_cthickening <;> assumption

theorem infEdist_inv.{u_1} {E : Type u_1} [SeminormedCommGroup E] (x : E) (s : Set E) : Metric.infEDist x⁻¹ s = Metric.infEDist x s⁻¹ := by
  apply _root_.infEDist_inv <;> assumption

theorem infEdist_inv_inv.{u_1} {E : Type u_1} [SeminormedCommGroup E] (x : E) (s : Set E) : Metric.infEDist x⁻¹ s⁻¹ = Metric.infEDist x s := by
  apply _root_.infEDist_inv_inv <;> assumption

theorem infEdist_neg.{u_1} {E : Type u_1} [SeminormedAddCommGroup E] (x : E) (s : Set E) : Metric.infEDist (-x) s = Metric.infEDist x (-s) := by
  apply _root_.infEDist_neg <;> assumption

theorem infEdist_neg_neg.{u_1} {E : Type u_1} [SeminormedAddCommGroup E] (x : E) (s : Set E) : Metric.infEDist (-x) (-s) = Metric.infEDist x s := by
  apply _root_.infEDist_neg_neg <;> assumption

theorem infEdist_thickening.{u_2} {E : Type u_2} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {δ : ℝ} (hδ : (0 : ℝ) < δ) (s : Set E) (x : E) : Metric.infEDist x (Metric.thickening δ s) = Metric.infEDist x s - ENNReal.ofReal δ := by
  apply _root_.infEDist_thickening <;> assumption

theorem instContinuousConstSMulSubtypeLeOfNat.{u_1, u_2} {R : Type u_1} {α : Type u_2} [Semiring R] [PartialOrder R] [SMul R α] [TopologicalSpace α] [ContinuousConstSMul R α] : ContinuousConstSMul { r : R // (0 : R) ≤ r } α := by
  intros; infer_instance

theorem instContinuousSMulSubtypeLeOfNat.{u_1, u_2} {R : Type u_1} {α : Type u_2} [Semiring R] [PartialOrder R] [SMul R α] [TopologicalSpace α] [TopologicalSpace R] [ContinuousSMul R α] : ContinuousSMul { r : R // (0 : R) ≤ r } α := by
  intros; infer_instance

theorem instFiniteSym.{u_1} {α : Type u_1} [Finite α] {n : ℕ} : Finite (Sym α n) := by
  intros; infer_instance

theorem instFlatAtPrimeOfIsLiesOverAlgebra.{u_4, u_5} {A : Type u_4} {B : Type u_5} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] (p : Ideal A) [Ideal.IsPrime p] (P : Ideal B) [Ideal.IsPrime P] [Ideal.LiesOver P p] [Algebra (Localization.AtPrime p) (Localization.AtPrime P)] [Localization.AtPrime.IsLiesOverAlgebra p P] : Module.Flat (Localization.AtPrime p) (Localization.AtPrime P) := by
  intros; infer_instance

theorem instIsGaloisGroupSubtypeMemSubringRangeAlgebraMap.{u_1, u_2, u_3} (G : Type u_1) (A : Type u_2) (B : Type u_3) [Group G] [CommRing A] [CommRing B] [MulSemiringAction G B] [Algebra A B] [IsGaloisGroup G A B] : IsGaloisGroup G (↥(RingHom.range (Algebra.algebraMap A B))) B := by
  intros; infer_instance

theorem instNontrivialQuaternion.{u_1} {R : Type u_1} [Zero R] [One R] [Neg R] [Nontrivial R] : Nontrivial (Quaternion R) := by
  intros; infer_instance

theorem instReflDvd_mathlib.{u_1} {α : Type u_1} [Monoid α] : Std.Refl fun (x1 x2 : α) => x1 ∣ x2 := by
  intros; infer_instance

theorem instSubsingletonQuaternion.{u_1} {R : Type u_1} [Zero R] [One R] [Neg R] [Subsingleton R] : Subsingleton (Quaternion R) := by
  intros; infer_instance

theorem irreflexive_iff_subrelation_ne.{u_1} {α : Type u_1} {r : α → α → Prop} : Std.Irrefl r ↔ r ≤ Ne := by
  apply _root_.irrefl_iff_le_ne <;> assumption

theorem isLindelof_iff_LindelofSpace.{u} {X : Type u} [TopologicalSpace X] {s : Set X} : IsLindelof s ↔ LindelofSpace (↑s : Type u) := by
  apply _root_.isLindelof_iff_lindelofSpace <;> assumption

theorem isRegular_of_ne_zero.{u_1} {R : Type u_1} [MulZeroClass R] [IsCancelMulZero R] {a : R} (a0 : a ≠ (0 : R)) : IsRegular a := by
  apply _root_.IsRegular.of_ne_zero <;> assumption

theorem isRegular_of_ne_zero'.{u_1} {α : Type u_1} [NonUnitalNonAssocRing α] [NoZeroDivisors α] {k : α} (hk : k ≠ (0 : α)) : IsRegular k := by
  apply _root_.IsRegular.of_ne_zero' <;> assumption

theorem iteratedFDerivWithin_add_apply'.{uE, uF, u_1} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set E} {x : E} {i : ℕ} {f g : E → F} (hf : ContDiffWithinAt 𝕜 (↑i : WithTop ℕ∞) f s x) (hg : ContDiffWithinAt 𝕜 (↑i : WithTop ℕ∞) g s x) (hu : UniqueDiffOn 𝕜 s) (hx : x ∈ s) : iteratedFDerivWithin 𝕜 i (fun (i : E) => f i + g i) s x = iteratedFDerivWithin 𝕜 i f s x + iteratedFDerivWithin 𝕜 i g s x := by
  apply _root_.fun_iteratedFDerivWithin_add_apply <;> assumption

theorem iteratedFDeriv_add_apply'.{uE, uF, u_1} {𝕜 : Type u_1} [NontriviallyNormedField 𝕜] {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {x : E} {i : ℕ} {f g : E → F} (hf : ContDiffAt 𝕜 (↑i : WithTop ℕ∞) f x) (hg : ContDiffAt 𝕜 (↑i : WithTop ℕ∞) g x) : iteratedFDeriv 𝕜 i (fun (i : E) => f i + g i) x = iteratedFDeriv 𝕜 i f x + iteratedFDeriv 𝕜 i g x := by
  apply _root_.fun_iteratedFDeriv_add_apply <;> assumption

theorem le_glb_Ioi.{u_1} {α : Type u_1} [Preorder α] {b : α} (a : α) (hb : IsGLB (Set.Ioi a) b) : a ≤ b := by
  apply _root_.le_of_isGLB_Ioi <;> assumption

theorem localCohomology.hasColimitDiagram.{u, v} {R : Type (max u v)} [CommRing R] {D : Type v} [CategoryTheory.SmallCategory D] (I : CategoryTheory.Functor D (Ideal R)) (i : ℕ) : CategoryTheory.Limits.HasColimit (localCohomology.diagram I i) := by
  infer_instance

theorem lub_Iio_le.{u_1} {α : Type u_1} [Preorder α] {b : α} (a : α) (hb : IsLUB (Set.Iio a) b) : b ≤ a := by
  apply _root_.le_of_isLUB_Iio <;> assumption

theorem measurable_infEdist.{u_1} {α : Type u_1} [PseudoEMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] {s : Set α} : Measurable fun (x : α) => Metric.infEDist x s := by
  apply _root_.measurable_infEDist <;> assumption

theorem mem_emetric_ball_one_iff.{u_5} {E : Type u_5} [SeminormedGroup E] {a : E} {r : ENNReal} : a ∈ Metric.eball (1 : E) r ↔ ‖a‖ₑ < r := by
  apply _root_.mem_eball_one_iff <;> assumption

theorem mem_emetric_ball_zero_iff.{u_5} {E : Type u_5} [SeminormedAddGroup E] {a : E} {r : ENNReal} : a ∈ Metric.eball (0 : E) r ↔ ‖a‖ₑ < r := by
  apply _root_.mem_eball_zero_iff <;> assumption

theorem nat_abs_sum_le.{u_1} {ι : Type u_1} (s : Finset ι) (f : ι → ℤ) : Int.natAbs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Int.natAbs (f i) := by
  apply _root_.Int.natAbs_sum_le <;> assumption

theorem nhdsWithin_Iio_self_neBot'.{u_1} {α : Type u_1} [TopologicalSpace α] [LinearOrder α] [OrderTopology α] [DenselyOrdered α] {b : α} (H : ∃ (a : α), a < b) : Filter.NeBot (nhdsWithin b (Set.Iio b)) := by
  apply _root_.nhdsLT_neBot_of_exists_lt <;> assumption

theorem not_IntegrableOn_Ici_inv {a : ℝ} : ¬MeasureTheory.IntegrableOn (fun (x : ℝ) => x⁻¹) (Set.Ici a) MeasureTheory.MeasureSpace.volume := by
  apply _root_.not_integrableOn_Ici_inv <;> assumption

theorem not_IntegrableOn_Ioi_inv {a : ℝ} : ¬MeasureTheory.IntegrableOn (fun (x : ℝ) => x⁻¹) (Set.Ioi a) MeasureTheory.MeasureSpace.volume := by
  apply _root_.not_integrableOn_Ioi_inv <;> assumption

theorem one_lt_finprod'.{u_3, u_7} {ι : Type u_3} {M : Type u_7} [CommMonoid M] [PartialOrder M] [IsOrderedCancelMonoid M] {f : ι → M} (h : ∀ (i : ι), (1 : M) ≤ f i) (h' : ∃ (i : ι), (1 : M) < f i) (hf : Function.HasFiniteMulSupport f) : (1 : M) < ∏ᶠ (i : ι), f i := by
  apply _root_.one_lt_finprod <;> assumption

theorem postcomp_compactConvergenceCLM_apply.{u_1, u_2, u_3, u_4, u_5, u_6} {𝕜₁ : Type u_1} {𝕜₂ : Type u_2} {𝕜₃ : Type u_3} [NormedField 𝕜₁] [NormedField 𝕜₂] [NormedField 𝕜₃] {σ : 𝕜₁ →+* 𝕜₂} {τ : 𝕜₂ →+* 𝕜₃} {ρ : 𝕜₁ →+* 𝕜₃} [RingHomCompTriple σ τ ρ] (E : Type u_4) {F : Type u_5} {G : Type u_6} [AddCommGroup E] [Module 𝕜₁ E] [AddCommGroup F] [Module 𝕜₂ F] [AddCommGroup G] [Module 𝕜₃ G] [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G] [IsTopologicalAddGroup F] [IsTopologicalAddGroup G] [ContinuousConstSMul 𝕜₃ G] [ContinuousConstSMul 𝕜₂ F] (L : F →SL[τ] G) (f : UniformConvergenceCLM σ F {S : Set E | IsCompact S}) : (ContinuousLinearMap.postcompCompactConvergenceCLM E L : CompactConvergenceCLM σ E F → CompactConvergenceCLM ρ E G) f = L ∘SL f := by
  apply _root_.ContinuousLinearMap.postcompCompactConvergenceCLM_apply <;> assumption

theorem precomp_compactConvergenceCLM_apply.{u_1, u_2, u_3, u_4, u_5, u_6} {𝕜₁ : Type u_1} {𝕜₂ : Type u_2} {𝕜₃ : Type u_3} [NormedField 𝕜₁] [NormedField 𝕜₂] [NormedField 𝕜₃] {σ : 𝕜₁ →+* 𝕜₂} {τ : 𝕜₂ →+* 𝕜₃} {ρ : 𝕜₁ →+* 𝕜₃} [RingHomCompTriple σ τ ρ] {E : Type u_4} {F : Type u_5} (G : Type u_6) [AddCommGroup E] [Module 𝕜₁ E] [AddCommGroup F] [Module 𝕜₂ F] [AddCommGroup G] [Module 𝕜₃ G] [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousConstSMul 𝕜₃ G] (L : E →SL[σ] F) (f : UniformConvergenceCLM τ G {S : Set F | IsCompact S}) : (ContinuousLinearMap.precompCompactConvergenceCLM G L : CompactConvergenceCLM τ F G → CompactConvergenceCLM ρ E G) f = f ∘SL L := by
  apply _root_.ContinuousLinearMap.precompCompactConvergenceCLM_apply <;> assumption

theorem sInf_upperBounds_eq_csSup.{u_1} {α : Type u_1} [CompleteLattice α] (s : Set α) : InfSet.sInf (upperBounds s) = SupSet.sSup s := by
  apply _root_.sInf_upperBounds_eq_sSup <;> assumption

theorem seminormFromConst_isLimit.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) (x : R) : Filter.Tendsto (seminormFromConst_seq c f x) Filter.atTop (nhds (seminormFromConst' c f x)) := by
  apply _root_.tendsto_seminormFromConst_seq_atTop <;> assumption

theorem simply_connected_def.{u_3} (X : Type u_3) [TopologicalSpace X] : SimplyConnectedSpace X ↔ Nonempty (FundamentalGroupoid X ≌ CategoryTheory.Discrete Unit) := by
  apply _root_.simplyConnectedSpace_iff <;> assumption

theorem solvableByRad.isIntegral.{u_1, u_2} {F : Type u_1} {E : Type u_2} [Field F] [Field E] [Algebra F E] {x : E} (hx : x ∈ solvableByRad F E) : IsIntegral F x := by
  apply _root_.isIntegral_of_mem_solvableByRad <;> assumption

theorem solvableByRad.isSolvable.{u_1, u_2} {F : Type u_1} {E : Type u_2} [Field F] [Field E] [Algebra F E] {x : E} (hx : x ∈ solvableByRad F E) : Group.IsSolvable (Polynomial.Gal (minpoly F x)) := by
  apply _root_.isSolvable_gal_minpoly <;> assumption

theorem tendsto_of_antitone.{u_3, u_4} {ι : Type u_3} {α : Type u_4} [Preorder ι] [TopologicalSpace α] [ConditionallyCompleteLinearOrder α] [OrderTopology α] {f : ι → α} (h_mono : Antitone f) : Filter.Tendsto f Filter.atTop Filter.atBot ∨ ∃ (l : α), Filter.Tendsto f Filter.atTop (nhds l) := by
  apply _root_.tendsto_atTop_of_antitone <;> assumption

theorem tendsto_of_monotone.{u_3, u_4} {ι : Type u_3} {α : Type u_4} [Preorder ι] [TopologicalSpace α] [ConditionallyCompleteLinearOrder α] [OrderTopology α] {f : ι → α} (h_mono : Monotone f) : Filter.Tendsto f Filter.atTop Filter.atTop ∨ ∃ (l : α), Filter.Tendsto f Filter.atTop (nhds l) := by
  apply _root_.tendsto_atTop_of_monotone <;> assumption

theorem thickenedIndicatorAux_mono_infEdist.{u_1} {α : Type u_1} [PseudoEMetricSpace α] (δ : ℝ) {E : Set α} {x y : α} (h : Metric.infEDist x E ≤ Metric.infEDist y E) : thickenedIndicatorAux δ E y ≤ thickenedIndicatorAux δ E x := by
  apply _root_.thickenedIndicatorAux_mono_infEDist <;> assumption

theorem thickenedIndicator_mono_infEdist.{u_1} {α : Type u_1} [PseudoEMetricSpace α] {δ : ℝ} (δ_pos : (0 : ℝ) < δ) {E : Set α} {x y : α} (h : Metric.infEDist x E ≤ Metric.infEDist y E) : (thickenedIndicator δ_pos E : α → NNReal) y ≤ (thickenedIndicator δ_pos E : α → NNReal) x := by
  apply _root_.thickenedIndicator_mono_infEDist <;> assumption

theorem toMatrix_innerSL_apply.{u_3, u_4, u_7, u_8} {𝕜 : Type u_3} [RCLike 𝕜] {E : Type u_4} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {m : Type u_7} {n : Type u_8} [Fintype n] [DecidableEq n] [Fintype m] (b : OrthonormalBasis n 𝕜 E) (b₂ : OrthonormalBasis m 𝕜 𝕜) (x : E) : (LinearMap.toMatrix (OrthonormalBasis.toBasis b) (OrthonormalBasis.toBasis b₂) : (E →ₗ[𝕜] 𝕜) → Matrix m n 𝕜) ((innerₛₗ 𝕜 : E → E →ₗ[𝕜] 𝕜) x) = Matrix.vecMulVec (Star.star (⇑b₂ : m → 𝕜)) (Star.star (WithLp.ofLp ((OrthonormalBasis.repr b : E → EuclideanSpace 𝕜 n) x))) := by
  apply _root_.LinearMap.toMatrix_innerₛₗ_apply <;> assumption

theorem transitive_ge.{u} {α : Type u} [Preorder α] : IsTrans α fun (a a_1 : α) => a_1 ≤ a := by
  apply _root_.isTrans_ge <;> assumption

theorem transitive_gt.{u} {α : Type u} [Preorder α] : IsTrans α fun (a a_1 : α) => a_1 < a := by
  apply _root_.isTrans_gt <;> assumption

theorem transitive_le.{u} {α : Type u} [Preorder α] : IsTrans α LE.le := by
  apply _root_.isTrans_le <;> assumption

theorem transitive_lt.{u} {α : Type u} [Preorder α] : IsTrans α LT.lt := by
  apply _root_.isTrans_lt <;> assumption

theorem transitive_manyOneReducible.{u_1} {α : Type u_1} [Primcodable α] : IsTrans (α → Prop) ManyOneReducible := by
  apply _root_.isTrans_manyOneReducible <;> assumption

theorem transitive_oneOneReducible.{u_1} {α : Type u_1} [Primcodable α] : IsTrans (α → Prop) OneOneReducible := by
  apply _root_.isTrans_oneOneReducible <;> assumption

theorem wellFoundedLT_toType.{u_1} (o : Ordinal.{u_1}) : WellFoundedLT (Ordinal.ToType o) := by
  intros; infer_instance

theorem writtenInExtChart_prod.{u_1, u_2, u_3, u_4, u_5, u_6, u_7, u_8, u_9, u_10, u_11, u_12, u_13} {𝕜 : Type u_1} {E : Type u_2} {M : Type u_3} {H : Type u_4} {E' : Type u_5} {M' : Type u_6} {H' : Type u_7} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners 𝕜 E H} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H'] [TopologicalSpace M'] {I' : ModelWithCorners 𝕜 E' H'} [ChartedSpace H M] [ChartedSpace H' M'] {G : Type u_8} {G' : Type u_9} {F : Type u_10} {F' : Type u_11} {N : Type u_12} {N' : Type u_13} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [TopologicalSpace G] [TopologicalSpace N] [TopologicalSpace G'] [TopologicalSpace N'] {J : ModelWithCorners 𝕜 F G} {J' : ModelWithCorners 𝕜 F' G'} [ChartedSpace G N] [ChartedSpace G' N'] {f : M → N} {g : M' → N'} {x : M} {x' : M'} : writtenInExtChartAt (ModelWithCorners.prod I I') (ModelWithCorners.prod J J') (x, x') (Prod.map f g) = Prod.map (writtenInExtChartAt I J x f) (writtenInExtChartAt I' J' x' g) := by
  apply _root_.writtenInExtChartAt_prod <;> assumption

theorem zero_mem_tangentCone.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [AddCommGroup E] [Semiring 𝕜] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] {s : Set E} {x : E} (hx : x ∈ closure s) : (0 : E) ∈ tangentConeAt 𝕜 s x := by
  apply _root_.zero_mem_tangentConeAt <;> assumption

theorem zsmul_int_int (a b : ℤ) : a • b = a * b := by
  intros; rfl

theorem zsmul_int_one (n : ℤ) : n • (1 : ℤ) = n := by
  intros; simp_all

end
