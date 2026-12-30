module

public import Mathlib

public section

namespace MvPolynomial
universe u
variable {R : Type u} {σ : Type*} [CommSemiring R]

@[expose, reducible] def coeff (m : σ →₀ ℕ) (p : MvPolynomial σ R) : R :=
  @DFunLike.coe ((σ →₀ ℕ) →₀ R) _ _ _ (AddMonoidAlgebra.coeff p) m

end MvPolynomial

namespace MeasureTheory
variable {α β : Type*} {m0 : MeasurableSpace α} [MeasurableSpace β] {μ : Measure α}
variable [IsProbabilityMeasure μ]

set_option linter.unusedVariables false in
theorem Measure.isProbabilityMeasure_map {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (map f μ) := inferInstance

end MeasureTheory

@[deprecated (since := "2026-02-20")] alias continuous_add_left := continuous_const_add
@[deprecated (since := "2026-02-20")] alias continuous_add_right := continuous_add_const
@[to_additive existing, deprecated (since := "2026-02-20")]
alias continuous_mul_left := continuous_const_mul
@[to_additive existing, deprecated (since := "2026-02-20")]
alias continuous_mul_right := continuous_mul_const

namespace CompleteLattice
variable (α : Type*) [CompleteLattice α]

theorem isCompactElement_iff_le_of_directed_sSup_le (k : α) :
    IsCompactElement k ↔
      ∀ s : Set α, s.Nonempty → DirectedOn (· ≤ ·) s → k ≤ sSup s → ∃ x : α, x ∈ s ∧ k ≤ x :=
  _root_.isCompactElement_iff_le_of_directed_sSup_le k

theorem isCompactElement_iff_exists_le_sSup_of_le_sSup (k : α) :
    IsCompactElement k ↔ ∀ s : Set α, k ≤ sSup s → ∃ t : Finset α, ↑t ⊆ s ∧ k ≤ t.sup id :=
  _root_.isCompactElement_iff_exists_le_sSup_of_le_sSup k

theorem IsCompactElement.exists_finset_of_le_iSup {k : α} (hk : IsCompactElement k) {ι : Type*}
    (f : ι → α) (h : k ≤ ⨆ i, f i) : ∃ s : Finset ι, k ≤ ⨆ i ∈ s, f i :=
  _root_.IsCompactElement.exists_finset_of_le_iSup hk f h

@[expose] def IsSupClosedCompact : Prop :=
  ∀ (s : Set α) (_ : s.Nonempty), SupClosed s → sSup s ∈ s

theorem WellFoundedGT.isSupClosedCompact : WellFoundedGT α → IsSupClosedCompact α :=
  fun h => _root_.WellFoundedGT.isSupClosedCompact h

end CompleteLattice

section
variable {M : Type*} (A : Type*) [Monoid M] [AddMonoid A] [DistribMulAction M A]

@[expose, simps!, deprecated DistribSMul.toAddMonoidHom (since := "2026-01-07")]
def DistribMulAction.toAddMonoidHom (x : M) : A →+ A :=
  DistribSMul.toAddMonoidHom A x

end

namespace Ideal
universe u
variable {α : Type u} [Semiring α]

@[deprecated isPrime_bot (since := "2026-01-10")]
theorem bot_prime [Nontrivial α] [NoZeroDivisors α] : (⊥ : Ideal α).IsPrime := isPrime_bot

end Ideal

@[deprecated Std.Irrefl (since := "2026-01-07")]
abbrev IsIrrefl (α : Sort*) (r : α → α → Prop) : Prop := Std.Irrefl r

@[deprecated Std.Refl (since := "2026-01-08")]
abbrev IsRefl (α : Sort*) (r : α → α → Prop) : Prop := Std.Refl r

section
variable {α : Sort*} (r : α → α → Prop)

@[expose, deprecated Std.Total (since := "2026-02-10")]
def Total := ∀ x y, r x y ∨ r y x

end

namespace Nat
@[deprecated (since := "2025-08-04")]
alias Coprime.mul := Coprime.mul_left
end Nat

namespace Set
@[deprecated (since := "2026-01-30")] alias ncard_image_of_injOn := InjOn.ncard_image
end Set

section
open scoped ComplexOrder
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [LinearOrder n] [WellFoundedLT n] [LocallyFiniteOrderBot n]
variable {S : Matrix n n 𝕜} [Fintype n] (hS : S.PosDef)

theorem LDL.lowerInv_triangular {i j : n} (hij : i < j) : LDL.lowerInv hS i j = 0 :=
  LDL.isLowerTriangular_lowerInv hS (i := i) (j := j) (by simpa using hij)

end

section
open IsLocalRing
variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

@[deprecated ringKrullDim_le_ringKrullDim_quotient_add_card (since := "2026-01-12")]
lemma ringKrullDim_le_ringKrullDim_add_card {S : Finset R}
    (hS : (S : Set R) ⊆ maximalIdeal R) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span (SetLike.coe S)) + S.card := by
  apply ringKrullDim_le_ringKrullDim_quotient_add_card
  rwa [IsLocalRing.ringJacobson_eq_maximalIdeal]

end

namespace Cardinal
universe u
@[deprecated natCast_lt_aleph0 (since := "2026-01-21")]
theorem nat_lt_aleph0 (n : ℕ) : (n : Cardinal.{u}) < ℵ₀ := natCast_lt_aleph0
end Cardinal

@[expose] section
@[deprecated (since := "2026-01-07")] alias DistribMulAction.toLinearMap := DistribSMul.toLinearMap

namespace Finsupp
@[deprecated (since := "2026-01-03")] alias finsuppProdLEquiv := curryLinearEquiv
end Finsupp
end

@[deprecated (since := "2026-02-17")]
alias NormedAddCommGroup.tendsto_nhds_zero := NormedAddGroup.tendsto_nhds_zero

namespace AlgebraicGeometry
@[deprecated (since := "2026-02-05")]
alias IsFinite.finite_preimage_singleton := Scheme.Hom.finite_preimage_singleton
end AlgebraicGeometry

namespace Module
@[deprecated (since := "2026-02-14")] alias Projective.of_ringEquiv := Projective.of_equiv
end Module

section
variable (A : Type*) [CommRing A] [IsDomain A]

class IsDedekindDomainDvr : Prop extends IsNoetherian A A where
  is_dvr_at_nonzero_prime : ∀ P ≠ (⊥ : Ideal A), ∀ _ : P.IsPrime,
    IsDiscreteValuationRing (Localization.AtPrime P)

set_option linter.overlappingInstances false in
instance IsDedekindDomain.isDedekindDomainDvr [IsDedekindDomain A] : IsDedekindDomainDvr A where
  is_dvr_at_nonzero_prime := fun _ hP _ =>
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hP _

instance IsDedekindDomainDvr.isDedekindDomain [h : IsDedekindDomainDvr A] : IsDedekindDomain A :=
  isDedekindDomain_iff_isDiscreteValuationRing_atPrime.2
    ⟨h.toIsNoetherian, h.is_dvr_at_nonzero_prime⟩

end

namespace AlgHom
universe u v
variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]

theorem End_toSemigroup_toMul_mul (φ₁ φ₂ : A →ₐ[R] A) : φ₁ * φ₂ = φ₁.comp φ₂ := rfl

end AlgHom

section
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

instance wellFoundedGT [h : IsNoetherian R M] : WellFoundedGT (Submodule R M) :=
  IsNoetherian.wellFoundedGT

end

namespace Ordinal
@[deprecated mul_le_iff_le_div (since := "2026-02-27")]
theorem le_div {a b c : Ordinal} (c0 : c ≠ 0) : a ≤ b / c ↔ c * a ≤ b :=
  (mul_le_iff_le_div c0).symm
end Ordinal

section
open CategoryTheory MonoidalCategory
universe v u v₁ v₂ u₁ u₂

section
variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

instance instCommRingCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrier (X : Cᵒᵖ) :
    CommRing ((R ⋙ forget₂ _ RingCat).obj X) :=
  inferInstanceAs (CommRing (R.obj X))

namespace PresheafOfModules

namespace Monoidal

variable (M₁ M₂ M₃ M₄ : PresheafOfModules.{u} (R ⋙ forget₂ _ _))

set_option backward.isDefEq.respectTransparency false in
@[expose, reducible] noncomputable def tensorObjMap {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    M₁.obj X ⊗ M₂.obj X ⟶
      (ModuleCat.restrictScalars (R.map f).hom).obj (M₁.obj Y ⊗ M₂.obj Y) :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObjMap M₁ M₂ f

@[expose, reducible] noncomputable def tensorObj : PresheafOfModules (R ⋙ forget₂ _ _) :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj M₁ M₂

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma tensorObj_obj (X : Cᵒᵖ) : (tensorObj M₁ M₂).obj X = M₁.obj X ⊗ M₂.obj X := rfl

variable {M₁ M₂ M₃ M₄}

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma tensorObj_map_tmul {X Y : Cᵒᵖ} (f : X ⟶ Y) (m₁ : M₁.obj X) (m₂ : M₂.obj X) :
    DFunLike.coe (α := (M₁.obj X ⊗ M₂.obj X :))
      (β := fun _ ↦ (ModuleCat.restrictScalars (R.map f).hom).obj (M₁.obj Y ⊗ M₂.obj Y))
      (ModuleCat.Hom.hom (R := ↑(R.obj X)) ((tensorObj M₁ M₂).map f)) (m₁ ⊗ₜ[R.obj X] m₂) =
    M₁.map f m₁ ⊗ₜ[R.obj Y] M₂.map f m₂ := rfl

@[expose, reducible] noncomputable def tensorHom (f : M₁ ⟶ M₂) (g : M₃ ⟶ M₄) :
    tensorObj M₁ M₃ ⟶ tensorObj M₂ M₄ :=
  PresheafOfModulesOfCommRing.Monoidal.tensorHom f g

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma tensorHom_app (f : M₁ ⟶ M₂) (g : M₃ ⟶ M₄) (X : Cᵒᵖ) :
    (tensorHom f g).app X = f.app X ⊗ₘ g.app X := rfl

end Monoidal

@[expose, reducible] noncomputable def monoidalCategoryStruct :
    MonoidalCategoryStruct (PresheafOfModules.{u} (R ⋙ forget₂ _ _)) :=
  PresheafOfModulesOfCommRing.monoidalCategoryStruct

@[expose, reducible] noncomputable def monoidalCategory :
    MonoidalCategory (PresheafOfModules.{u} (R ⋙ forget₂ _ _)) :=
  PresheafOfModulesOfCommRing.monoidalCategory

@[expose, reducible] noncomputable def symmetricCategory :
    SymmetricCategory (PresheafOfModules.{u} (R ⋙ forget₂ _ _)) :=
  PresheafOfModulesOfCommRing.symmetricCategory

section
open BraidedCategory Monoidal
variable (M₁ M₂ M₃ M₄ : PresheafOfModules.{u} (R ⋙ forget₂ _ _))

lemma tensorObj_obj (X : Cᵒᵖ) :
    (M₁ ⊗ M₂).obj X =
      MonoidalCategory.tensorObj (C := ModuleCat (R.obj X)) (M₁.obj X) (M₂.obj X) := rfl

attribute [local simp] PresheafOfModules.tensorObj_obj

variable {M₂ M₃} in
@[simp]
lemma whiskerLeft_app (f : M₂ ⟶ M₃) (X : Cᵒᵖ) :
    dsimp% (M₁ ◁ f).app X = whiskerLeft (C := ModuleCat (R.obj X)) (M₁.obj X) (f.app X) :=
  rfl

variable {M₁ M₂} in
@[simp]
lemma whiskerRight_app (f : M₁ ⟶ M₂) (M₃ : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (X : Cᵒᵖ) :
    dsimp% (f ▷ M₃).app X = whiskerRight (C := ModuleCat (R.obj X)) (f.app X) (M₃.obj X) := rfl

variable {M₁ M₂ M₃ M₄} in
@[simp]
lemma tensorHom_app (f : M₁ ⟶ M₂) (g : M₃ ⟶ M₄) (X : Cᵒᵖ) :
    dsimp% (f ⊗ₘ g).app X =
      MonoidalCategory.tensorHom (C := ModuleCat (R.obj X)) (f.app X) (g.app X) := rfl

@[simp]
lemma leftUnitor_hom_app (X : Cᵒᵖ) :
    dsimp% (λ_ M₁).hom.app X = (leftUnitor (C := ModuleCat (R.obj X)) (M₁.obj X)).hom :=
  rfl

@[simp]
lemma leftUnitor_inv_app (X : Cᵒᵖ) :
    dsimp% (λ_ M₁).inv.app X = (leftUnitor (C := ModuleCat (R.obj X)) (M₁.obj X)).inv := by
  rfl

@[simp]
lemma rightUnitor_hom_app (X : Cᵒᵖ) :
    dsimp% (ρ_ M₁).hom.app X = (rightUnitor (C := ModuleCat (R.obj X)) (M₁.obj X)).hom :=
  rfl

@[simp]
lemma rightUnitor_inv_app (X : Cᵒᵖ) :
    dsimp% (ρ_ M₁).inv.app X = (rightUnitor (C := ModuleCat (R.obj X)) (M₁.obj X)).inv :=
  rfl

@[simp]
lemma associator_hom_app (X : Cᵒᵖ) :
    (α_ M₁ M₂ M₃).hom.app X =
      (associator (C := ModuleCat (R.obj X)) (M₁.obj X) (M₂.obj X) (M₃.obj X)).hom :=
  rfl

@[simp]
lemma associator_inv_app (X : Cᵒᵖ) :
    (α_ M₁ M₂ M₃).inv.app X =
      (associator (C := ModuleCat (R.obj X)) (M₁.obj X) (M₂.obj X) (M₃.obj X)).inv :=
  rfl

@[simp]
lemma braiding_hom_app (X : Cᵒᵖ) :
    dsimp% (braiding M₁ M₂).hom.app X =
      (braiding (C := ModuleCat (R.obj X)) (M₁.obj X) (M₂.obj X)).hom := by
  rfl

@[simp]
lemma braiding_inv_app (X : Cᵒᵖ) :
    dsimp% (braiding M₁ M₂).inv.app X =
      (braiding (C := ModuleCat (R.obj X)) (M₁.obj X) (M₂.obj X)).inv := rfl

end

end PresheafOfModules
end

namespace PresheafOfModules.DifferentialsConstruction
variable {D : Type u₂} [Category.{v₂} D] {S' R : Dᵒᵖ ⥤ CommRingCat.{u}} (φ' : S' ⟶ R)

@[expose, reducible] noncomputable def relativeDifferentials' :
    PresheafOfModules.{u} (R ⋙ forget₂ _ _) :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ'

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma relativeDifferentials'_map_d {X Y : Dᵒᵖ} (f : X ⟶ Y) (x : R.obj X) :
    DFunLike.coe (α := CommRingCat.KaehlerDifferential (φ'.app X))
      (β := fun _ ↦ CommRingCat.KaehlerDifferential (φ'.app Y))
      (ModuleCat.Hom.hom (R := ↑(R.obj X)) ((relativeDifferentials' φ').map f))
        (CommRingCat.KaehlerDifferential.d x) =
        CommRingCat.KaehlerDifferential.d (R.map f x) :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d φ' f x

end PresheafOfModules.DifferentialsConstruction
end

@[expose] section
namespace PresheafOfModules
@[reducible] alias Derivation := PresheafOfModulesOfCommRing.Derivation
@[reducible] alias Derivation' := PresheafOfModulesOfCommRing.Derivation'
@[reducible] alias HasDifferentials := PresheafOfModulesOfCommRing.HasDifferentials
@[reducible] alias Derivation.Universal := PresheafOfModulesOfCommRing.Derivation.Universal
@[reducible] alias Derivation.d := PresheafOfModulesOfCommRing.Derivation.d
@[reducible] alias Derivation.mk := PresheafOfModulesOfCommRing.Derivation.mk
@[reducible] alias Derivation.postcomp := PresheafOfModulesOfCommRing.Derivation.postcomp
@[reducible] alias Derivation.Universal.mk := PresheafOfModulesOfCommRing.Derivation.Universal.mk
@[reducible] alias Derivation.Universal.desc := PresheafOfModulesOfCommRing.Derivation.Universal.desc
@[reducible] alias Derivation'.mk := PresheafOfModulesOfCommRing.Derivation'.mk
@[reducible] alias Derivation'.app := PresheafOfModulesOfCommRing.Derivation'.app
@[reducible] alias Derivation'.Universal.mk := PresheafOfModulesOfCommRing.Derivation'.Universal.mk
@[reducible] alias DifferentialsConstruction.derivation' := PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
@[reducible] alias DifferentialsConstruction.isUniversal' := PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
alias Derivation.d_map :=
  PresheafOfModulesOfCommRing.Derivation.d_map
alias Derivation.d_one :=
  PresheafOfModulesOfCommRing.Derivation.d_one
alias Derivation.congr_d :=
  PresheafOfModulesOfCommRing.Derivation.congr_d
alias Derivation.d_mul :=
  PresheafOfModulesOfCommRing.Derivation.d_mul
alias Derivation.d_app :=
  PresheafOfModulesOfCommRing.Derivation.d_app
alias Derivation.ext :=
  PresheafOfModulesOfCommRing.Derivation.ext
alias Derivation.ext_iff :=
  PresheafOfModulesOfCommRing.Derivation.ext_iff
alias Derivation.postcomp_d_apply :=
  PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply
alias Derivation.Universal.fac :=
  PresheafOfModulesOfCommRing.Derivation.Universal.fac
alias Derivation.Universal.postcomp_injective :=
  PresheafOfModulesOfCommRing.Derivation.Universal.postcomp_injective
alias Derivation'.app_apply :=
  PresheafOfModulesOfCommRing.Derivation'.app_apply
alias Derivation'.mk_app :=
  PresheafOfModulesOfCommRing.Derivation'.mk_app
alias Derivation'.d_app :=
  PresheafOfModulesOfCommRing.Derivation'.d_app
alias HasDifferentials.mk :=
  PresheafOfModulesOfCommRing.HasDifferentials.mk
alias HasDifferentials.exists_universal_derivation :=
  PresheafOfModulesOfCommRing.HasDifferentials.exists_universal_derivation
alias DifferentialsConstruction.relativeDifferentials'_obj :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_obj
alias DifferentialsConstruction.relativeDifferentials'_map :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map
end PresheafOfModules
end

namespace CompatibilityTheory

section GoingUp
open _root_.Ideal
variable {R : Type*} [CommRing R]
variable {S : Type*} [CommRing S] {f : R →+* S} {I J : Ideal S}

theorem Ideal.comap_lt_comap_of_integral_mem_sdiff [Algebra R S] [hI : I.IsPrime] (hIJ : I ≤ J)
    {x : S} (mem : x ∈ (J : Set S) \ I) (integral : IsIntegral R x) :
    I.comap (algebraMap R S) < J.comap (algebraMap R S) :=
  under_lt_under_of_integral_mem_sdiff hIJ mem integral

theorem Ideal.isMaximal_of_isIntegral_of_isMaximal_comap [Algebra R S] [Algebra.IsIntegral R S]
    (I : Ideal S) [I.IsPrime] (hI : IsMaximal (I.comap (algebraMap R S))) : IsMaximal I :=
  isMaximal_of_isIntegral_of_isMaximal_under I hI

variable [Algebra R S]

theorem Ideal.comap_ne_bot_of_algebraic_mem [IsDomain S] {x : S} (x_ne_zero : x ≠ 0)
    (x_mem : x ∈ I) (hx : IsAlgebraic R x) : I.comap (algebraMap R S) ≠ ⊥ :=
  under_ne_bot_of_algebraic_mem x_ne_zero x_mem hx

theorem Ideal.comap_ne_bot_of_integral_mem [Nontrivial R] [IsDomain S] {x : S} (x_ne_zero : x ≠ 0)
    (x_mem : x ∈ I) (hx : IsIntegral R x) : I.comap (algebraMap R S) ≠ ⊥ :=
  under_ne_bot_of_integral_mem x_ne_zero x_mem hx

theorem Ideal.eq_bot_of_comap_eq_bot [Nontrivial R] [IsDomain S] [Algebra.IsIntegral R S]
    (hI : I.comap (algebraMap R S) = ⊥) : I = ⊥ :=
  eq_bot_of_under_eq_bot hI

theorem Ideal.isMaximal_comap_of_isIntegral_of_isMaximal [Algebra.IsIntegral R S] (I : Ideal S)
    [hI : I.IsMaximal] : IsMaximal (I.comap (algebraMap R S)) :=
  isMaximal_under_of_isIntegral_of_isMaximal I

section
variable {A : Type*} [CommRing A] [Algebra R A] [Algebra.IsIntegral R A]

theorem Ideal.IsIntegral.comap_lt_comap {I J : Ideal A} [I.IsPrime] (I_lt_J : I < J) :
    I.comap (algebraMap R A) < J.comap (algebraMap R A) :=
  _root_.Ideal.IsIntegral.under_lt_under I_lt_J

theorem Ideal.IsIntegral.isMaximal_of_isMaximal_comap (I : Ideal A) [I.IsPrime]
    (hI : IsMaximal (I.comap (algebraMap R A))) : IsMaximal I :=
  _root_.Ideal.IsIntegral.isMaximal_of_isMaximal_under I hI

variable [IsDomain A]

variable (R) in
theorem Ideal.IsIntegral.comap_ne_bot [Nontrivial R] {I : Ideal A} (I_ne_bot : I ≠ ⊥) :
    I.comap (algebraMap R A) ≠ ⊥ :=
  _root_.Ideal.IsIntegral.under_ne_bot R I_ne_bot

variable (R) in
theorem Ideal.IsIntegral.eq_bot_of_comap_eq_bot [Nontrivial R] {I : Ideal A} :
    I.comap (algebraMap R A) = ⊥ → I = ⊥ :=
  _root_.Ideal.IsIntegral.eq_bot_of_under_eq_bot R

end

theorem Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain [IsDomain S]
    [Algebra.IsIntegral R S] (P : Ideal R)
    [IsPrime P] (hP : RingHom.ker (algebraMap R S) ≤ P) :
    ∃ Q : Ideal S, IsPrime Q ∧ Q.comap (algebraMap R S) = P :=
  _root_.Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P hP

theorem Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
    [Algebra.IsIntegral R S] (P : Ideal R) [IsPrime P]
    (I : Ideal S) [IsPrime I] (hIP : I.comap (algebraMap R S) ≤ P) :
    ∃ Q ≥ I, IsPrime Q ∧ Q.comap (algebraMap R S) = P :=
  _root_.Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime P I hIP

theorem Ideal.exists_ideal_over_prime_of_isIntegral [Algebra.IsIntegral R S] (P : Ideal R)
    [IsPrime P] (I : Ideal S) (hIP : I.comap (algebraMap R S) ≤ P) :
    ∃ Q ≥ I, IsPrime Q ∧ Q.comap (algebraMap R S) = P :=
  _root_.Ideal.exists_ideal_over_prime_of_isIntegral P I hIP

theorem Ideal.exists_ideal_over_maximal_of_isIntegral [Algebra.IsIntegral R S]
    (P : Ideal R) [P_max : IsMaximal P] (hP : RingHom.ker (algebraMap R S) ≤ P) :
    ∃ Q : Ideal S, IsMaximal Q ∧ Q.comap (algebraMap R S) = P :=
  _root_.Ideal.exists_ideal_over_maximal_of_isIntegral P hP

end GoingUp

section
variable {α δ : Type*} {X : δ → Type*} [MeasurableSpace α] [∀ a, MeasurableSpace (X a)]

theorem measurable_pi_lambda (f : α → ∀ a, X a) (hf : ∀ a, Measurable fun c => f c a) :
    Measurable f :=
  measurable_pi_iff.mpr hf

end

section
open _root_.DoubleCoset
variable {G : Type*} [Group G]

lemma DoubleCoset.eq'' {a b : G} (H K : Subgroup G) : mk H K a = mk H K b ↔ setoid H K a b :=
  _root_.DoubleCoset.eq''

lemma DoubleCoset.eq (H K : Subgroup G) (a b : G) :
    mk H K a = mk H K b ↔ ∃ h ∈ H, ∃ k ∈ K, b = h * a * k :=
  _root_.DoubleCoset.eq

lemma DoubleCoset.out_eq' (H K : Subgroup G) (q : _root_.DoubleCoset.Quotient ↑H ↑K) :
    mk H K q.out = q :=
  _root_.DoubleCoset.out_eq' q

lemma DoubleCoset.mk_out_eq_mul (H K : Subgroup G) (g : G) :
    ∃ h k : G, h ∈ H ∧ k ∈ K ∧
      (mk H K g : _root_.DoubleCoset.Quotient ↑H ↑K).out = h * g * k := by
  obtain ⟨h, hh, k, hk, e⟩ := _root_.DoubleCoset.mk_out_eq_mul H K g
  exact ⟨h, k, hh, hk, e⟩

end

section
variable {σ : Type*} (R : Type*) [CommSemiring R]

@[expose, reducible] noncomputable def MvPowerSeries.pderiv (i : σ) :
    Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
  _root_.MvPowerSeries.pderiv i

end

section
variable {R A B : Type*} [CommRing R] [CommRing A] [Ring B] [Algebra R A] [Algebra R B]

theorem isIntegral_algebraMap_iff [Algebra A B] [IsScalarTower R A B] {x : A}
    (hAB : Function.Injective (algebraMap A B)) :
    IsIntegral R (algebraMap A B x) ↔ IsIntegral R x :=
  isIntegral_algHom_iff (IsScalarTower.toAlgHom R A B) hAB

end

section
variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜']

theorem logDeriv_mul {f g : 𝕜 → 𝕜'} (x : 𝕜) (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hdf : DifferentiableAt 𝕜 f x) (hdg : DifferentiableAt 𝕜 g x) :
      logDeriv (fun z => f z * g z) x = logDeriv f x + logDeriv g x :=
  logDeriv_fun_mul x hf hg hdf hdg

theorem logDeriv_div {f g : 𝕜 → 𝕜'} (x : 𝕜) (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hdf : DifferentiableAt 𝕜 f x) (hdg : DifferentiableAt 𝕜 g x) :
    logDeriv (fun z => f z / g z) x = logDeriv f x - logDeriv g x :=
  logDeriv_fun_div x hf hg hdf hdg

theorem logDeriv_prod {ι : Type*} {s : Finset ι} {f : ι → 𝕜 → 𝕜'} {x : 𝕜}
    (hf : ∀ i ∈ s, f i x ≠ 0) (hd : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) x) :
    logDeriv (∏ i ∈ s, f i ·) x = ∑ i ∈ s, logDeriv (f i) x :=
  logDeriv_fun_prod hf hd

end

section
open scoped _root_.TensorProduct
variable {R : Type*} [CommSemiring R] {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

set_option linter.unusedVariables false in
@[elab_as_elim, induction_eliminator]
protected theorem TensorProduct.induction_on {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (zero : motive 0)
    (tmul : ∀ x y, motive <| x ⊗ₜ[R] y)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  _root_.TensorProduct.inductionOn z tmul add

end

section
open _root_.CategoryTheory _root_.CategoryTheory.Limits
universe w v u
variable {C : Type u} [Category.{v} C]

theorem CategoryTheory.Limits.zero_comp [HasZeroMorphisms C] {X : C} {Y Z : C} {f : Y ⟶ Z} :
    (0 : X ⟶ Y) ≫ f = (0 : X ⟶ Z) :=
  HasZeroMorphisms.zero_comp X f

@[reassoc]
theorem CategoryTheory.Limits.Sigma.ι_desc {β : Type w} {f : β → C} [HasCoproduct f] {P : C}
    (p : ∀ b, f b ⟶ P) (b : β) : Sigma.ι f b ≫ Sigma.desc p = p b :=
  Sigma.ι_comp_desc p b

@[reassoc]
theorem CategoryTheory.Limits.Pi.lift_π {β : Type w} {f : β → C} [HasProduct f] {P : C}
    (p : ∀ b, P ⟶ f b) (b : β) : Pi.lift p ≫ Pi.π f b = p b :=
  Pi.lift_comp_π p b

end

instance (priority := 50) infinite_of_isDedekindDomain_of_free {S : Type*} [CommRing S]
    [IsDedekindDomain S] [Module.Free ℤ S] : Infinite S :=
  Module.Free.infinite ℤ S

section
open _root_.Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Ideal R) (q : Ideal S)

theorem Ideal.absNorm_pow_inertiaDeg [Module.Finite R S] [q.IsPrime] [q.LiesOver p]
    [IsDedekindDomain R] [IsDedekindDomain S] [Module.Free ℤ R] [Module.Free ℤ S] :
    p.absNorm ^ q.inertiaDeg R = q.absNorm :=
  _root_.Ideal.absNorm_pow_inertiaDeg p q

theorem Ideal.natAbs_pow_inertiaDeg [IsDedekindDomain R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (p : ℤ) (P : Ideal R) [P.IsPrime] [P.LiesOver (span {p})] :
    p.natAbs ^ P.inertiaDeg ℤ = absNorm P :=
  _root_.Ideal.natAbs_pow_inertiaDeg p P

theorem Ideal.pow_inertiaDeg [IsDedekindDomain R] [Module.Free ℤ R] [Module.Finite ℤ R] (p : ℕ)
    (P : Ideal R) [P.IsPrime] [P.LiesOver (span {(p : ℤ)})] :
    p ^ P.inertiaDeg ℤ = absNorm P :=
  _root_.Ideal.pow_inertiaDeg p P

end

end CompatibilityTheory

namespace CompatibilityTheory

@[expose, reducible] noncomputable def PowerSeries.derivative (R : Type*) [CommSemiring R] :
    Derivation R (PowerSeries R) (PowerSeries R) :=
  _root_.PowerSeries.derivative

@[expose, reducible] noncomputable def AdicCompletion.map {R : Type*} [CommRing R] (I : Ideal R)
    {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : AdicCompletion I M →ₗ[AdicCompletion I R] AdicCompletion I N :=
  _root_.AdicCompletion.map I f

@[expose, reducible] noncomputable def LinearMap.reduceModIdeal {R : Type*} [CommRing R]
    (I : Ideal R) {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N]
    [Module R N] (f : M →ₗ[R] N) :
    (M ⧸ (I • ⊤ : Submodule R M)) →ₗ[R ⧸ I] N ⧸ (I • ⊤ : Submodule R N) :=
  _root_.LinearMap.reduceModIdeal I f

@[expose, simps! apply symm_apply]
def Equiv.setCongr {α : Type*} {s t : Set α} (h : s = t) : s ≃ t :=
  Equiv.subtypeEquivProp <| h ▸ rfl

set_option linter.unusedVariables false in
@[expose, reducible, nolint unusedArguments] noncomputable def seminormFromConst {R : Type*}
    [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : f 1 ≤ 1) (hc : f c ≠ 0) (hpm : IsPowMul f) :
    RingSeminorm R :=
  _root_.seminormFromConst hc hpm

theorem List.TFAE.out {l : List Prop} (h : List.TFAE l) (n₁ n₂ : Nat) {a b : Prop}
    (h₁ : l[n₁]? = some a := by rfl) (h₂ : l[n₂]? = some b := by rfl) : a ↔ b :=
  h _ (List.mem_of_getElem? h₁) _ (List.mem_of_getElem? h₂)

end CompatibilityTheory

section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.overlappingInstances false

theorem CompatibilityTheory.Finset.prod_le_prod.{u_1, u_2} {ι : Type u_1} {R : Type u_2} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R] {f g : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, (0 : R) ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  apply _root_.Finset.prod_le_prod₀ <;> assumption

theorem CompatibilityTheory.mul_le_one'.{u_1} {α : Type u_1} [MulOneClass α] [Preorder α] [MulLeftMono α] {a b : α} (ha : a ≤ (1 : α)) (hb : b ≤ (1 : α)) : a * b ≤ (1 : α) := by
  apply _root_.mul_le_one' <;> assumption

theorem CompatibilityTheory.Finset.prod_le_one.{u_1, u_2} {ι : Type u_1} {R : Type u_2} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R] {f : ι → R} {s : Finset ι} (h0 : ∀ i ∈ s, (0 : R) ≤ f i) (h1 : ∀ i ∈ s, f i ≤ (1 : R)) : ∏ i ∈ s, f i ≤ (1 : R) := by
  apply _root_.Finset.prod_le_one₀ <;> assumption

theorem CompatibilityTheory.dite_true.{u} {α : Sort u} {t : True → α} {e : ¬True → α} : dite True t e = t True.intro := by
  apply _root_.dite_true <;> assumption

theorem CompatibilityTheory.lt_add_of_pos_right.{u_1} {α : Type u_1} [AddZeroClass α] [LT α] [AddLeftStrictMono α] (a : α) {b : α} (h : (0 : α) < b) : a < a + b := by
  apply _root_.lt_add_of_pos_right <;> assumption

theorem CompatibilityTheory.dite_false.{u} {α : Sort u} {t : False → α} {e : ¬False → α} : dite False t e = e not_false := by
  apply _root_.dite_false <;> assumption

theorem CompatibilityTheory.Finsupp.mapDomain_apply.{u_1, u_2, u_5} {α : Type u_1} {β : Type u_2} {M : Type u_5} [AddCommMonoid M] {f : α → β} (hf : Function.Injective f) (x : α →₀ M) (a : α) : (Finsupp.mapDomain f x : β → M) (f a) = (x : α → M) a := by
  intros; simp_all [_root_.Finsupp.mapDomain_apply]

theorem CompatibilityTheory.add_pos.{u_1} {α : Type u_1} [AddZeroClass α] [Preorder α] [AddLeftStrictMono α] {a b : α} (ha : (0 : α) < a) (hb : (0 : α) < b) : (0 : α) < a + b := by
  apply _root_.add_pos <;> assumption

theorem CompatibilityTheory.mul_lt_one_of_lt_of_le.{u_1} {α : Type u_1} [MulOneClass α] [Preorder α] [MulLeftMono α] {a b : α} (ha : a < (1 : α)) (hb : b ≤ (1 : α)) : a * b < (1 : α) := by
  apply _root_.mul_lt_one_of_lt_of_le <;> assumption

theorem CompatibilityTheory.add_pos_of_pos_of_nonneg.{u_1} {α : Type u_1} [AddZeroClass α] [Preorder α] [AddLeftMono α] {a b : α} (ha : (0 : α) < a) (hb : (0 : α) ≤ b) : (0 : α) < a + b := by
  apply _root_.add_pos_of_pos_of_nonneg <;> assumption

theorem CompatibilityTheory.ite_true.{u_1} {α : Sort u_1} (a b : α) : (if True then a else b) = a := by
  apply _root_.ite_true <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_zero.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) : MvPolynomial.coeff m (0 : MvPolynomial σ R) = (0 : R) := by
  intros; rfl

theorem CompatibilityTheory.add_pos_of_nonneg_of_pos.{u_1} {α : Type u_1} [AddZeroClass α] [Preorder α] [AddLeftStrictMono α] {a b : α} (ha : (0 : α) ≤ a) (hb : (0 : α) < b) : (0 : α) < a + b := by
  apply _root_.add_pos_of_nonneg_of_pos <;> assumption

theorem CompatibilityTheory.ite_false.{u_1} {α : Sort u_1} (a b : α) : (if False then a else b) = b := by
  apply _root_.ite_false <;> assumption

theorem CompatibilityTheory.add_le_add_iff_right.{u_1} {α : Type u_1} [Add α] [LE α] [AddRightMono α] [AddRightReflectLE α] (a : α) {b c : α} : b + a ≤ c + a ↔ b ≤ c := by
  apply _root_.add_le_add_iff_right <;> assumption

theorem CompatibilityTheory.Finset.prod_le_prod_of_subset_of_one_le.{u_1, u_2} {ι : Type u_1} {R : Type u_2} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R] {f : ι → R} {s t : Finset ι} (h : s ⊆ t) (hf0 : ∀ i ∈ s, (0 : R) ≤ f i) (hf : ∀ i ∈ t, i ∉ s → (1 : R) ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  apply _root_.Finset.prod_le_prod_of_subset_of_one_le₀ <;> assumption

theorem CompatibilityTheory.finprod_le_finprod.{u_1, u_7} {α : Type u_1} {M : Type u_7} [CommMonoidWithZero M] [PartialOrder M] [ZeroLEOneClass M] [PosMulMono M] {f g : α → M} (hf : Function.HasFiniteMulSupport f) (hf₀ : ∀ (a : α), (0 : M) ≤ f a) (hg : Function.HasFiniteMulSupport g) (h : f ≤ g) : ∏ᶠ (a : α), f a ≤ ∏ᶠ (a : α), g a := by
  apply _root_.finprod_le_finprod₀ <;> assumption

theorem CompatibilityTheory.add_nonpos.{u_1} {α : Type u_1} [AddZeroClass α] [Preorder α] [AddLeftMono α] {a b : α} (ha : a ≤ (0 : α)) (hb : b ≤ (0 : α)) : a + b ≤ (0 : α) := by
  apply _root_.add_nonpos <;> assumption

theorem CompatibilityTheory.MeasureTheory.Measure.sum_apply.{u_1, u_5} {α : Type u_1} {ι : Type u_5} {m0 : MeasurableSpace α} (f : ι → MeasureTheory.Measure α) {s : Set α} (hs : MeasurableSet s) : (MeasureTheory.Measure.sum f : Set α → ENNReal) s = ∑' (i : ι), (f i : Set α → ENNReal) s := by
  apply _root_.MeasureTheory.Measure.sum_apply <;> assumption

theorem CompatibilityTheory.Finset.prod_lt_prod_of_nonempty.{u_1, u_2} {ι : Type u_1} {R : Type u_2} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R] [PosMulStrictMono R] [Nontrivial R] {f g : ι → R} {s : Finset ι} (hf : ∀ i ∈ s, (0 : R) < f i) (hfg : ∀ i ∈ s, f i < g i) (h_ne : Finset.Nonempty s) : ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  apply _root_.Finset.prod_lt_prod_of_nonempty₀ <;> assumption

theorem CompatibilityTheory.le_add_iff_nonneg_right.{u_1} {α : Type u_1} [AddZeroClass α] [LE α] [AddLeftMono α] [AddLeftReflectLE α] (a : α) {b : α} : a ≤ a + b ↔ (0 : α) ≤ b := by
  apply _root_.le_add_iff_nonneg_right <;> assumption

theorem CompatibilityTheory.Finset.prod_lt_prod.{u_1, u_2} {ι : Type u_1} {R : Type u_2} [CommMonoidWithZero R] [PartialOrder R] [ZeroLEOneClass R] [PosMulStrictMono R] [Nontrivial R] {f g : ι → R} {s : Finset ι} (hf : ∀ i ∈ s, (0 : R) < f i) (hfg : ∀ i ∈ s, f i ≤ g i) (hlt : ∃ i ∈ s, f i < g i) : ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  apply _root_.Finset.prod_lt_prod₀ <;> assumption

theorem CompatibilityTheory.add_lt_add_iff_left.{u_1} {α : Type u_1} [Add α] [LT α] [AddLeftStrictMono α] [AddLeftReflectLT α] (a : α) {b c : α} : a + b < a + c ↔ b < c := by
  apply _root_.add_lt_add_iff_left <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_sum_le.{u_1, u_4, u_5} {α : Type u_1} {ε' : Type u_4} {m : MeasurableSpace α} [TopologicalSpace ε'] [ESeminormedAddCommMonoid ε'] {p : ENNReal} {μ : MeasureTheory.Measure α} [ContinuousAdd ε'] {ι : Type u_5} {f : ι → α → ε'} {s : Finset ι} (hfs : ∀ i ∈ s, MeasureTheory.AEStronglyMeasurable (f i) μ) (hp1 : (1 : ENNReal) ≤ p) : MeasureTheory.eLpNorm (∑ i ∈ s, f i) p μ ≤ ∑ i ∈ s, MeasureTheory.eLpNorm (f i) p μ := by
  apply _root_.MeasureTheory.eLpNorm_sum_le <;> assumption

theorem CompatibilityTheory.add_lt_add_iff_right.{u_1} {α : Type u_1} [Add α] [LT α] [AddRightStrictMono α] [AddRightReflectLT α] (a : α) {b c : α} : b + a < c + a ↔ b < c := by
  apply _root_.add_lt_add_iff_right <;> assumption

theorem CompatibilityTheory.lt_add_of_pos_left.{u_1} {α : Type u_1} [AddZeroClass α] [LT α] [AddRightStrictMono α] (a : α) {b : α} (h : (0 : α) < b) : a < b + a := by
  apply _root_.lt_add_of_pos_left <;> assumption

theorem CompatibilityTheory.Finset.prod_le_prod_of_subset_of_le_one.{u_1, u_2} {ι : Type u_1} {R : Type u_2} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R] {f : ι → R} {s t : Finset ι} (h : s ⊆ t) (hf0 : ∀ i ∈ t, (0 : R) ≤ f i) (hf : ∀ i ∈ t, i ∉ s → f i ≤ (1 : R)) : ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  apply _root_.Finset.prod_le_prod_of_subset_of_le_one₀ <;> assumption

theorem CompatibilityTheory.IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace.{u_3} {G : Type u_3} [AddGroup G] [UniformSpace G] [IsRightUniformAddGroup G] [WeaklyLocallyCompactSpace G] : CompleteSpace G := by
  apply _root_.IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_sub_le.{u_1, u_2} {α : Type u_1} {E : Type u_2} {m : MeasurableSpace α} [NormedAddCommGroup E] {p : ENNReal} {μ : MeasureTheory.Measure α} {f g : α → E} (hf : MeasureTheory.AEStronglyMeasurable f μ) (hg : MeasureTheory.AEStronglyMeasurable g μ) (hp : (1 : ENNReal) ≤ p) : MeasureTheory.eLpNorm (f - g) p μ ≤ MeasureTheory.eLpNorm f p μ + MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_sub_le <;> assumption

theorem CompatibilityTheory.rescale_to_shell.{u_3, u_10} {𝕜 : Type u_3} {F : Type u_10} [NormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {c : 𝕜} (hc : (1 : ℝ) < ‖c‖) {ε : ℝ} (εpos : (0 : ℝ) < ε) {x : F} (hx : x ≠ (0 : F)) : ∃ (d : 𝕜), d ≠ (0 : 𝕜) ∧ ‖d • x‖ < ε ∧ ε / ‖c‖ ≤ ‖d • x‖ ∧ ‖d‖⁻¹ ≤ ε⁻¹ * ‖c‖ * ‖x‖ := by
  apply _root_.rescale_to_shell <;> assumption

theorem CompatibilityTheory.le_add_iff_nonneg_left.{u_1} {α : Type u_1} [AddZeroClass α] [LE α] [AddRightMono α] [AddRightReflectLE α] (a : α) {b : α} : a ≤ b + a ↔ (0 : α) ≤ b := by
  apply _root_.le_add_iff_nonneg_left <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_eq_zero_iff.{u_1, u_7} {α : Type u_1} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} {ε : Type u_7} [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε} (hf : MeasureTheory.AEStronglyMeasurable f μ) (h0 : p ≠ (0 : ENNReal)) : MeasureTheory.eLpNorm f p μ = (0 : ENNReal) ↔ f =ᵐ[μ] (0 : α → ε) := by
  apply _root_.MeasureTheory.eLpNorm_eq_zero_iff <;> assumption

theorem CompatibilityTheory.ContinuousLinearMap.nonneg_iff_isPositive.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (f : E →L[𝕜] E) : (0 : E →L[𝕜] E) ≤ f ↔ ContinuousLinearMap.IsPositive f := by
  apply _root_.ContinuousLinearMap.nonneg_iff_isPositive <;> assumption

theorem CompatibilityTheory.Right.mul_lt_one_of_le_of_lt.{u_1} {α : Type u_1} [MulOneClass α] [Preorder α] [MulRightMono α] {a b : α} (ha : a ≤ (1 : α)) (hb : b < (1 : α)) : a * b < (1 : α) := by
  apply _root_.Right.mul_lt_one_of_le_of_lt <;> assumption

theorem CompatibilityTheory.Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq.{u_4, u_5} {A : Type u_4} {B : Type u_5} {inst__ : CommSemiring A} {inst_1_ : CommSemiring B} {inst_2_ : Algebra A B} {p : Ideal A} {inst_3_ : Ideal.IsPrime p} {P : Ideal B} {inst_4_ : Ideal.IsPrime P} {inst_5_ : Ideal.LiesOver P p} {inst_6_ : Algebra (Localization.AtPrime p) (Localization.AtPrime P)} [self : Localization.AtPrime.IsLiesOverAlgebra p P] : Algebra.algebraMap (Localization.AtPrime p) (Localization.AtPrime P) = Localization.localRingHom p P (Algebra.algebraMap A B) Ideal.LiesOver.over := by
  apply _root_.Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le.{u_1, u_2} {α : Type u_1} {ε : Type u_2} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {f : α → ε} [TopologicalSpace ε] [ContinuousENorm ε] {p q : ENNReal} (hpq : p ≤ q) [MeasureTheory.IsProbabilityMeasure μ] (hf : MeasureTheory.AEStronglyMeasurable f μ) : MeasureTheory.eLpNorm f p μ ≤ MeasureTheory.eLpNorm f q μ := by
  apply _root_.MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le <;> assumption

theorem CompatibilityTheory.lt_add_iff_pos_right.{u_1} {α : Type u_1} [AddZeroClass α] [LT α] [AddLeftStrictMono α] [AddLeftReflectLT α] (a : α) {b : α} : a < a + b ↔ (0 : α) < b := by
  apply _root_.lt_add_iff_pos_right <;> assumption

theorem CompatibilityTheory.LE.le.eventuallyLE.{u_1} {α : Type u_1} {l : Filter α} {s t : Set α} (h : s ⊆ t) : s ≤ᶠ[l] t := by
  apply _root_.LE.le.eventuallyLE <;> assumption

theorem CompatibilityTheory.MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm.{u_1, u_2, u_4} {α : Type u_1} {ι : Type u_2} {E : Type u_4} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {p : ENNReal} {f : ι → α → E} {g : α → E} [NormedAddCommGroup E] {l : Filter ι} (hp_ne_zero : p ≠ (0 : ENNReal)) (hf : ∀ (n : ι), MeasureTheory.AEStronglyMeasurable (f n) μ) (hg : MeasureTheory.AEStronglyMeasurable g μ) (hfg : Filter.Tendsto (fun (n : ι) => MeasureTheory.eLpNorm (f n - g) p μ) l (nhds (0 : ENNReal))) : MeasureTheory.TendstoInMeasure μ f l g := by
  apply _root_.MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_smul_le_mul_eLpNorm.{u_1, u_2, u_3} {𝕜 : Type u_1} {α : Type u_2} {E : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedRing 𝕜] [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E] {p q r : ENNReal} {f : α → E} (hf : MeasureTheory.AEStronglyMeasurable f μ) {φ : α → 𝕜} (hφ : MeasureTheory.AEStronglyMeasurable φ μ) [hpqr : ENNReal.HolderTriple p q r] : MeasureTheory.eLpNorm (φ • f) r μ ≤ MeasureTheory.eLpNorm φ p μ * MeasureTheory.eLpNorm f q μ := by
  apply _root_.MeasureTheory.eLpNorm_smul_le_mul_eLpNorm <;> assumption

theorem CompatibilityTheory.IsNonarchimedean.add_eq_left_of_lt.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] {F : Type u_2} {α : Type u_3} [AddGroup α] [FunLike F α R] [AddGroupSeminormClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) {x y : α} (h_lt : (f : α → R) y < (f : α → R) x) : (f : α → R) (x + y) = (f : α → R) x := by
  intros; apply _root_.IsNonarchimedean.add_eq_left_of_lt <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.add_le_iff_nonpos_right.{u_1} {α : Type u_1} [AddZeroClass α] [LE α] [AddLeftMono α] [AddLeftReflectLE α] (a : α) {b : α} : a + b ≤ a ↔ b ≤ (0 : α) := by
  apply _root_.add_le_iff_nonpos_right <;> assumption

theorem CompatibilityTheory.add_neg.{u_1} {α : Type u_1} [AddZeroClass α] [Preorder α] [AddLeftStrictMono α] {a b : α} (ha : a < (0 : α)) (hb : b < (0 : α)) : a + b < (0 : α) := by
  apply _root_.add_neg <;> assumption

theorem CompatibilityTheory.IsNonarchimedean.apply_intCast_le_one.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {F : Type u_2} {α : Type u_3} [AddGroupWithOne α] [FunLike F α R] [AddGroupSeminormClass F α R] [OneHomClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) {n : ℤ} : (f : α → R) (↑n : α) ≤ (1 : R) := by
  intros; apply _root_.IsNonarchimedean.apply_intCast_le_one <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.aemeasurable_pi_lambda.{u_1, u_6, u_7} {α : Type u_1} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {δ : Type u_6} {X : δ → Type u_7} {mX : (a : δ) → MeasurableSpace (X a)} [Countable δ] (f : α → (a : δ) → X a) (hf : ∀ (a : δ), AEMeasurable (fun (c : α) => f c a) μ) : AEMeasurable f μ := by
  apply _root_.aemeasurable_pi_lambda <;> assumption

theorem CompatibilityTheory.MeasureTheory.Measure.ae_smul_measure_iff.{u_1, u_8} {α : Type u_1} {m0 : MeasurableSpace α} {R : Type u_8} [Semiring R] [IsDomain R] [Module R ENNReal] [IsScalarTower R ENNReal ENNReal] [Module.IsTorsionFree R ENNReal] {c : R} {p : α → Prop} (hc : c ≠ (0 : R)) {μ : MeasureTheory.Measure α} : (∀ᵐ (x : α) ∂c • μ, p x) ↔ ∀ᵐ (x : α) ∂μ, p x := by
  apply _root_.MeasureTheory.Measure.ae_smul_measure_iff <;> assumption

theorem CompatibilityTheory.birkhoffSum_succ'.{u_1, u_2} {α : Type u_1} {M : Type u_2} [AddCommMonoid M] (f : α → α) (g : α → M) (n : ℕ) (x : α) : birkhoffSum f g (n + (1 : ℕ)) x = g x + birkhoffSum f g n (f x) := by
  intros; rw [_root_.birkhoffSum_succ'] <;> first | assumption | rfl

theorem CompatibilityTheory.birkhoffSum_succ.{u_1, u_2} {α : Type u_1} {M : Type u_2} [AddCommMonoid M] (f : α → α) (g : α → M) (n : ℕ) (x : α) : birkhoffSum f g (n + (1 : ℕ)) x = birkhoffSum f g n x + g (f^[n] x) := by
  intros; rw [_root_.birkhoffSum_succ] <;> first | assumption | rfl

theorem CompatibilityTheory.add_lt_of_neg_right.{u_1} {α : Type u_1} [AddZeroClass α] [LT α] [AddLeftStrictMono α] (a : α) {b : α} (h : b < (0 : α)) : a + b < a := by
  apply _root_.add_lt_of_neg_right <;> assumption

theorem CompatibilityTheory.multiplicity_of_one_right.{u_1} {α : Type u_1} [CommMonoid α] {a : α} (ha : ¬IsUnit a) : multiplicity a (1 : α) = (0 : ℕ) := by
  apply _root_.multiplicity_of_one_right <;> assumption

theorem CompatibilityTheory.one_lt_mul_of_lt_of_le'.{u_1} {α : Type u_1} [MulOneClass α] [Preorder α] [MulLeftMono α] {a b : α} (ha : (1 : α) < a) (hb : (1 : α) ≤ b) : (1 : α) < a * b := by
  apply _root_.one_lt_mul_of_lt_of_le' <;> assumption

theorem CompatibilityTheory.add_lt_iff_neg_left.{u_1} {α : Type u_1} [AddZeroClass α] [LT α] [AddLeftStrictMono α] [AddLeftReflectLT α] {a b : α} : a + b < a ↔ b < (0 : α) := by
  apply _root_.add_lt_iff_neg_left <;> assumption

theorem CompatibilityTheory.mul_lt_one'.{u_1} {α : Type u_1} [MulOneClass α] [Preorder α] [MulLeftMono α] {a b : α} (ha : a < (1 : α)) (hb : b < (1 : α)) : a * b < (1 : α) := by
  apply _root_.mul_lt_one' <;> assumption

theorem CompatibilityTheory.Right.one_le_mul.{u_1} {α : Type u_1} [MulOneClass α] [Preorder α] [MulRightMono α] {a b : α} (ha : (1 : α) ≤ a) (hb : (1 : α) ≤ b) : (1 : α) ≤ a * b := by
  apply _root_.Right.one_le_mul <;> assumption

theorem CompatibilityTheory.rescale_to_shell_zpow.{u_3, u_10} {𝕜 : Type u_3} {F : Type u_10} [NormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {c : 𝕜} (hc : (1 : ℝ) < ‖c‖) {ε : ℝ} (εpos : (0 : ℝ) < ε) {x : F} (hx : x ≠ (0 : F)) : ∃ (n : ℤ), c ^ n ≠ (0 : 𝕜) ∧ ‖c ^ n • x‖ < ε ∧ ε / ‖c‖ ≤ ‖c ^ n • x‖ ∧ ‖c ^ n‖⁻¹ ≤ ε⁻¹ * ‖c‖ * ‖x‖ := by
  apply _root_.rescale_to_shell_zpow <;> assumption

theorem CompatibilityTheory.Pi.Lex.wellFounded.{u_1, u_2} {ι : Type u_1} {α : ι → Type u_2} (r : ι → ι → Prop) {s : (i : ι) → α i → α i → Prop} [IsStrictTotalOrder ι r] [Finite ι] (hs : ∀ (i : ι), WellFounded (s i)) : WellFounded (Pi.Lex r fun {i : ι} => s i) := by
  apply _root_.Pi.Lex.wellFounded <;> assumption

theorem CompatibilityTheory.IsNonarchimedean.add_eq_right_of_lt.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] {F : Type u_2} {α : Type u_3} [AddGroup α] [FunLike F α R] [AddGroupSeminormClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) {x y : α} (h_lt : (f : α → R) x < (f : α → R) y) : (f : α → R) (x + y) = (f : α → R) y := by
  intros; apply _root_.IsNonarchimedean.add_eq_right_of_lt <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.seminormFromConst_isNonarchimedean.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) (hna : IsNonarchimedean (⇑f : R → ℝ)) : IsNonarchimedean (seminormFromConst' c f) := by
  apply _root_.seminormFromConst_isNonarchimedean <;> assumption

theorem CompatibilityTheory.seminormFromConst_const_mul.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) (x : R) : seminormFromConst' c f (c * x) = seminormFromConst' c f c * seminormFromConst' c f x := by
  apply _root_.seminormFromConst_const_mul <;> assumption

theorem CompatibilityTheory.seminormFromConst_le_seminorm.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) (x : R) : seminormFromConst' c f x ≤ (f : R → ℝ) x := by
  apply _root_.seminormFromConst_le_seminorm <;> assumption

theorem CompatibilityTheory.seminormFromConst_one.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) : seminormFromConst' c f (1 : R) = (1 : ℝ) := by
  apply _root_.seminormFromConst_one <;> assumption

theorem CompatibilityTheory.MeasureTheory.ae_eq_comp.{u_2, u_3, u_4} {α : Type u_2} {β : Type u_3} {δ : Type u_4} {m0 : MeasurableSpace α} [MeasurableSpace β] {μ : MeasureTheory.Measure α} {f : α → β} {g g' : β → δ} (hf : AEMeasurable f μ) (h : g =ᵐ[MeasureTheory.Measure.map f μ] g') : g ∘ f =ᵐ[μ] g' ∘ f := by
  apply _root_.MeasureTheory.ae_eq_comp <;> assumption

theorem CompatibilityTheory.AddEquiv.linearEquiv_apply.{u_2, u_3, u_4} {α : Type u_2} {β : Type u_3} (A : Type u_4) [Semiring A] [AddCommMonoid α] [AddCommMonoid β] [Module A β] (e : α ≃+ β) (a__ : α) : (AddEquiv.linearEquiv A e : α → β) a__ = Equiv.toFun (AddEquiv.toEquiv e) a__ := by
  apply _root_.AddEquiv.linearEquiv_apply <;> assumption

theorem CompatibilityTheory.AddEquiv.linearEquiv_symm_apply.{u_2, u_3, u_4} {α : Type u_2} {β : Type u_3} (A : Type u_4) [Semiring A] [AddCommMonoid α] [AddCommMonoid β] [Module A β] (e : α ≃+ β) (a__ : β) : (LinearEquiv.symm (AddEquiv.linearEquiv A e) : β → α) a__ = Equiv.invFun (AddEquiv.toEquiv e) a__ := by
  apply _root_.AddEquiv.linearEquiv_symm_apply <;> assumption

theorem CompatibilityTheory.multiplicity_of_isUnit_right.{u_1} {α : Type u_1} [CommMonoid α] {a b : α} (ha : ¬IsUnit a) (hb : IsUnit b) : multiplicity a b = (0 : ℕ) := by
  apply _root_.multiplicity_of_isUnit_right <;> assumption

theorem CompatibilityTheory.multiplicity_of_unit_right.{u_1} {α : Type u_1} [CommMonoid α] {a : α} (ha : ¬IsUnit a) (u : αˣ) : multiplicity a (↑u : α) = (0 : ℕ) := by
  apply _root_.multiplicity_of_unit_right <;> assumption

theorem CompatibilityTheory.FiniteMultiplicity.one_right.{u_1} {α : Type u_1} [Monoid α] {a : α} (ha : FiniteMultiplicity a (1 : α)) : multiplicity a (1 : α) = (0 : ℕ) := by
  apply _root_.FiniteMultiplicity.one_right <;> assumption

theorem CompatibilityTheory.multiplicity_zero_eq_zero_of_ne_zero.{u_1} {α : Type u_1} [MonoidWithZero α] (a : α) (ha : a ≠ (0 : α)) : multiplicity (0 : α) a = (0 : ℕ) := by
  apply _root_.multiplicity_zero_eq_zero_of_ne_zero <;> assumption

theorem CompatibilityTheory.lTensorHomEquivHomLTensor_toLinearMap.{u_2, u_3, u_5, u_6} (R : Type u_2) (M : Type u_3) (P : Type u_5) (Q : Type u_6) [CommSemiring R] [AddCommMonoid M] [AddCommMonoid P] [AddCommMonoid Q] [Module R M] [Module R P] [Module R Q] [Module.Projective R M] [Module.Finite R M] : (↑(lTensorHomEquivHomLTensor R M P Q) : TensorProduct R P (M →ₗ[R] Q) →ₗ[R] M →ₗ[R] TensorProduct R P Q) = TensorProduct.lTensorHomToHomLTensor (RingHom.id R) M P Q := by
  apply _root_.lTensorHomEquivHomLTensor_toLinearMap <;> assumption

theorem CompatibilityTheory.homTensorHomEquiv_toLinearMap.{u_2, u_3, u_4, u_5, u_6} (R : Type u_2) (M : Type u_3) (N : Type u_4) (P : Type u_5) (Q : Type u_6) [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [AddCommMonoid Q] [Module R M] [Module R N] [Module R P] [Module R Q] [Module.Projective R M] [Module.Finite R M] [Module.Projective R N] [Module.Finite R N] : (↑(homTensorHomEquiv R M N P Q) : TensorProduct R (M →ₗ[R] P) (N →ₗ[R] Q) →ₗ[R] TensorProduct R M N →ₗ[R] TensorProduct R P Q) = TensorProduct.homTensorHomMap (RingHom.id R) M N P Q := by
  apply _root_.homTensorHomEquiv_toLinearMap <;> assumption

theorem CompatibilityTheory.rTensorHomEquivHomRTensor_toLinearMap.{u_2, u_3, u_5, u_6} (R : Type u_2) (M : Type u_3) (P : Type u_5) (Q : Type u_6) [CommSemiring R] [AddCommMonoid M] [AddCommMonoid P] [AddCommMonoid Q] [Module R M] [Module R P] [Module R Q] [Module.Projective R M] [Module.Finite R M] : (↑(rTensorHomEquivHomRTensor R M P Q) : TensorProduct R (M →ₗ[R] P) Q →ₗ[R] M →ₗ[R] TensorProduct R P Q) = TensorProduct.rTensorHomToHomRTensor (RingHom.id R) M P Q := by
  apply _root_.rTensorHomEquivHomRTensor_toLinearMap <;> assumption

theorem CompatibilityTheory.CompleteSpace.mulOpposite.{u} {α : Type u} [uniformSpace : UniformSpace α] [CompleteSpace α] : CompleteSpace αᵐᵒᵖ := by
  apply _root_.CompleteSpace.mulOpposite <;> assumption

theorem CompatibilityTheory.CompleteSpace.addOpposite.{u} {α : Type u} [uniformSpace : UniformSpace α] [CompleteSpace α] : CompleteSpace αᵃᵒᵖ := by
  apply _root_.CompleteSpace.addOpposite <;> assumption

theorem CompatibilityTheory.CategoryTheory.Functor.homologySequenceδ_naturality.{v_1, u_1, v_3, u_3} {C : Type u_1} {A : Type u_3} [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Category.{v_3, u_3} A] (F : CategoryTheory.Functor C A) [CategoryTheory.Functor.ShiftSequence F ℤ] (T T' : CategoryTheory.Pretriangulated.Triangle C) (φ : T ⟶ T') (n₀ n₁ : ℤ) (h : n₀ + (1 : ℤ) = n₁) : CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.map (CategoryTheory.Functor.shift F n₀) (CategoryTheory.Pretriangulated.TriangleMorphism.hom₃ φ)) (CategoryTheory.Functor.homologySequenceδ F T' n₀ n₁ h) = CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.homologySequenceδ F T n₀ n₁ h) (CategoryTheory.Functor.map (CategoryTheory.Functor.shift F n₁) (CategoryTheory.Pretriangulated.TriangleMorphism.hom₁ φ)) := by
  apply _root_.CategoryTheory.Functor.homologySequenceδ_naturality <;> assumption

theorem CompatibilityTheory.CategoryTheory.Functor.homologySequenceδ_naturality_assoc.{v_1, u_1, v_3, u_3} {C : Type u_1} {A : Type u_3} [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Category.{v_3, u_3} A] (F : CategoryTheory.Functor C A) [CategoryTheory.Functor.ShiftSequence F ℤ] (T T' : CategoryTheory.Pretriangulated.Triangle C) (φ : T ⟶ T') (n₀ n₁ : ℤ) (h : n₀ + (1 : ℤ) = n₁) {Z : A} (h__ : CategoryTheory.Functor.obj (CategoryTheory.Functor.shift F n₁) (CategoryTheory.Pretriangulated.Triangle.obj₁ T') ⟶ Z) : CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.map (CategoryTheory.Functor.shift F n₀) (CategoryTheory.Pretriangulated.TriangleMorphism.hom₃ φ)) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.homologySequenceδ F T' n₀ n₁ h) h__) = CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.homologySequenceδ F T n₀ n₁ h) (CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.map (CategoryTheory.Functor.shift F n₁) (CategoryTheory.Pretriangulated.TriangleMorphism.hom₁ φ)) h__) := by
  apply _root_.CategoryTheory.Functor.homologySequenceδ_naturality_assoc <;> assumption

theorem CompatibilityTheory.CategoryTheory.Functor.IsAccessible.exists_cardinal.{w, v₁, v₂, u₁, u₂} {C : Type u₁} {inst__ : CategoryTheory.Category.{v₁, u₁} C} {D : Type u₂} {inst_1_ : CategoryTheory.Category.{v₂, u₂} D} {F : CategoryTheory.Functor C D} [self : CategoryTheory.Functor.IsAccessible.{w, v₁, v₂, u₁, u₂} F] : ∃ (κ : Cardinal.{w}) (x : Fact (Cardinal.IsRegular κ)), CategoryTheory.Functor.IsCardinalAccessible F κ := by
  apply _root_.CategoryTheory.Functor.IsAccessible.exists_cardinal <;> assumption

theorem CompatibilityTheory.LinearMap.index_comp.{u_1, u_2, u_3, u_4} {M : Type u_1} {N : Type u_2} [AddCommGroup M] [AddCommGroup N] {k : Type u_3} [DivisionRing k] [Module k M] [Module k N] {f : M →ₗ[k] N} {P : Type u_4} [AddCommGroup P] [Module k P] (g : N →ₗ[k] P) [FiniteDimensional k ↥(LinearMap.ker f)] [FiniteDimensional k ↥(LinearMap.ker g)] [FiniteDimensional k (N ⧸ LinearMap.range f)] [FiniteDimensional k (P ⧸ LinearMap.range g)] : LinearMap.index (g ∘ₗ f) = LinearMap.index g + LinearMap.index f := by
  apply _root_.LinearMap.index_comp <;> assumption

theorem CompatibilityTheory.LinearGrowth.linearGrowthInf_monotone {u v : ℕ → EReal} (h : u ≤ v) : LinearGrowth.linearGrowthInf u ≤ LinearGrowth.linearGrowthInf v := by
  apply _root_.LinearGrowth.linearGrowthInf_monotone <;> assumption

theorem CompatibilityTheory.LinearGrowth.linearGrowthSup_monotone {u v : ℕ → EReal} (h : u ≤ v) : LinearGrowth.linearGrowthSup u ≤ LinearGrowth.linearGrowthSup v := by
  apply _root_.LinearGrowth.linearGrowthSup_monotone <;> assumption

theorem CompatibilityTheory.BoundedVariationOn.tendsto_eVariationOn_Icc_zero_right.{u_1, u_2} {α : Type u_1} [LinearOrder α] {E : Type u_2} [PseudoEMetricSpace E] [TopologicalSpace α] [OrderTopology α] {f : α → E} {s : Set α} (hf : BoundedVariationOn f s) (x : α) (h : ContinuousWithinAt f (s ∩ Set.Ici x) x) : Filter.Tendsto (fun (y : α) => eVariationOn f (s ∩ Set.Icc x y)) (nhdsWithin x s) (nhds (0 : ENNReal)) := by
  apply _root_.BoundedVariationOn.tendsto_eVariationOn_Icc_zero_right <;> assumption

theorem CompatibilityTheory.seminormFromConst_one_le.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) : seminormFromConst' c f (1 : R) ≤ (1 : ℝ) := by
  apply _root_.seminormFromConst_one_le <;> assumption

theorem CompatibilityTheory.seminormFromConst_isPowMul.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) : IsPowMul (seminormFromConst' c f) := by
  apply _root_.seminormFromConst_isPowMul <;> assumption

theorem CompatibilityTheory.seminormFromConst_seq_antitone.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) (x : R) : Antitone (seminormFromConst_seq c f x) := by
  apply _root_.seminormFromConst_seq_antitone <;> assumption

theorem CompatibilityTheory.seminormFromConst_apply_of_isMul.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) {x : R} (hx : ∀ (y : R), (f : R → ℝ) (x * y) = (f : R → ℝ) x * (f : R → ℝ) y) : seminormFromConst' c f x = (f : R → ℝ) x := by
  apply _root_.seminormFromConst_apply_of_isMul <;> assumption

theorem CompatibilityTheory.seminormFromConst_def.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) (x : R) : (seminormFromConst hf1 hc hpm : R → ℝ) x = seminormFromConst' c f x := by
  apply _root_.seminormFromConst_def <;> assumption

theorem CompatibilityTheory.seminormFromConst_apply_c.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) : seminormFromConst' c f c = (f : R → ℝ) c := by
  apply _root_.seminormFromConst_apply_c <;> assumption

theorem CompatibilityTheory.seminormFromConst_isMul_of_isMul.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) {x : R} (hx : ∀ (y : R), (f : R → ℝ) (x * y) = (f : R → ℝ) x * (f : R → ℝ) y) (y : R) : seminormFromConst' c f (x * y) = seminormFromConst' c f x * seminormFromConst' c f y := by
  apply _root_.seminormFromConst_isMul_of_isMul <;> assumption

theorem CompatibilityTheory.tendsto_seminormFromConst_seq_atTop.{u_1} {R : Type u_1} [CommRing R] {c : R} {f : RingSeminorm R} (hf1 : (f : R → ℝ) (1 : R) ≤ (1 : ℝ)) (hc : (f : R → ℝ) c ≠ (0 : ℝ)) (hpm : IsPowMul (⇑f : R → ℝ)) (x : R) : Filter.Tendsto (seminormFromConst_seq c f x) Filter.atTop (nhds (seminormFromConst' c f x)) := by
  apply _root_.tendsto_seminormFromConst_seq_atTop <;> assumption

theorem CompatibilityTheory.SimpleGraph.map_le_iff_le_comap.{u_1, u_2} {V : Type u_1} {W : Type u_2} (f : V ↪ W) (G : SimpleGraph V) (G' : SimpleGraph W) : SimpleGraph.map (⇑f : V → W) G ≤ G' ↔ G ≤ SimpleGraph.comap (⇑f : V → W) G' := by
  apply _root_.SimpleGraph.map_le_iff_le_comap <;> assumption

theorem CompatibilityTheory.SimpleGraph.det_lapMatrix_eq_zero.{u_1} {V : Type u_1} [Fintype V] (G : SimpleGraph V) [DecidableRel (SimpleGraph.Adj G)] [DecidableEq V] [h : Nonempty V] : Matrix.det (SimpleGraph.lapMatrix ℝ G) = (0 : ℝ) := by
  apply _root_.SimpleGraph.det_lapMatrix_eq_zero <;> assumption

theorem CompatibilityTheory.SimpleGraph.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable.{u_1} {V : Type u_1} [Fintype V] (G : SimpleGraph V) [DecidableRel (SimpleGraph.Adj G)] [DecidableEq V] (x : V → ℝ) : (((Matrix.toLinearMap₂' ℝ : Matrix V V ℝ → (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ) (SimpleGraph.lapMatrix ℝ G) : (V → ℝ) → (V → ℝ) →ₗ[ℝ] ℝ) x : (V → ℝ) → ℝ) x = (0 : ℝ) ↔ ∀ (i j : V), SimpleGraph.Reachable G i j → x i = x j := by
  apply _root_.SimpleGraph.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable <;> assumption

theorem CompatibilityTheory.Affine.Simplex.dist_circumcenter_sq_eq_sq_sub_circumradius.{u_1, u_2} {V : Type u_1} {P : Type u_2} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] {n : ℕ} {r : ℝ} (s : Affine.Simplex ℝ P n) {p₁ : P} (h₁ : ∀ (i : Fin (n + (1 : ℕ))), Dist.dist (Affine.Simplex.points s i) p₁ = r) (h₁' : (↑((Affine.Simplex.orthogonalProjectionSpan s : P → ↥(affineSpan ℝ (Set.range (Affine.Simplex.points s)))) p₁) : P) = Affine.Simplex.circumcenter s) (h : Affine.Simplex.points s (0 : Fin (n + (1 : ℕ))) ∈ affineSpan ℝ (Set.range (Affine.Simplex.points s))) : Dist.dist p₁ (Affine.Simplex.circumcenter s) * Dist.dist p₁ (Affine.Simplex.circumcenter s) = r * r - Affine.Simplex.circumradius s * Affine.Simplex.circumradius s := by
  apply _root_.Affine.Simplex.dist_circumcenter_sq_eq_sq_sub_circumradius <;> assumption

theorem CompatibilityTheory.MeasureTheory.summable_norm_of_tsum_eLpNorm_ne_top.{u_1, u_2, u_3} {X : Type u_1} {E : Type u_2} {x__ : MeasurableSpace X} {μ : MeasureTheory.Measure X} [NormedAddCommGroup E] {ι : Type u_3} [Countable ι] {p : ENNReal} (hp : (1 : ENNReal) ≤ p) {f : ι → X → E} (hf : ∀ (n : ι), MeasureTheory.AEStronglyMeasurable (f n) μ) (h'f : ∑' (n : ι), MeasureTheory.eLpNorm (f n) p μ ≠ ⊤) : ∀ᵐ (a : X) ∂μ, Summable fun (n : ι) => ‖f n a‖ := by
  apply _root_.MeasureTheory.summable_norm_of_tsum_eLpNorm_ne_top <;> assumption

theorem CompatibilityTheory.WellFounded.cutExpand.{u_1} {α : Type u_1} {r : α → α → Prop} (hr : WellFounded r) : WellFounded (Relation.CutExpand r) := by
  apply _root_.WellFounded.cutExpand <;> assumption

protected theorem CompatibilityTheory.MeasureTheory.UnifTight.sub.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {f g : ι → α → β} {p : ENNReal} (hf : MeasureTheory.UnifTight f p μ) (hg : MeasureTheory.UnifTight g p μ) (hf_meas : ∀ (i : ι), MeasureTheory.AEStronglyMeasurable (f i) μ) (hg_meas : ∀ (i : ι), MeasureTheory.AEStronglyMeasurable (g i) μ) : MeasureTheory.UnifTight (f - g) p μ := by
  apply _root_.MeasureTheory.UnifTight.sub <;> assumption

protected theorem CompatibilityTheory.MeasureTheory.UnifTight.add.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {f g : ι → α → β} {p : ENNReal} (hf : MeasureTheory.UnifTight f p μ) (hg : MeasureTheory.UnifTight g p μ) (hf_meas : ∀ (i : ι), MeasureTheory.AEStronglyMeasurable (f i) μ) (hg_meas : ∀ (i : ι), MeasureTheory.AEStronglyMeasurable (g i) μ) : MeasureTheory.UnifTight (f + g) p μ := by
  apply _root_.MeasureTheory.UnifTight.add <;> assumption

theorem CompatibilityTheory.MeasureTheory.AEStronglyMeasurable.comp_snd_map_prod_id.{u_1, u_2} {Ω : Type u_1} {F : Type u_2} {m mΩ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω} {f : Ω → F} [TopologicalSpace F] (hf : MeasureTheory.AEStronglyMeasurable f μ) : MeasureTheory.AEStronglyMeasurable (fun (x : Ω × Ω) => f (Prod.snd x)) (MeasureTheory.Measure.map Function.diag μ) := by
  intros; apply _root_.MeasureTheory.AEStronglyMeasurable.comp_snd_map_prod_id <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.MeasureTheory.Integrable.comp_snd_map_prod_id.{u_1, u_2} {Ω : Type u_1} {F : Type u_2} {m mΩ : MeasurableSpace Ω} {μ : MeasureTheory.Measure Ω} {f : Ω → F} [NormedAddCommGroup F] (hf : MeasureTheory.Integrable f μ) : MeasureTheory.Integrable (fun (x : Ω × Ω) => f (Prod.snd x)) (MeasureTheory.Measure.map Function.diag μ) := by
  intros; apply _root_.MeasureTheory.Integrable.comp_snd_map_prod_id <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.Float.Model.UnpackedFloat.unpack_eq_notANumber_iff_of_valid {spec : Float.Model.Format} {b : BitVec (Float.Model.Format.numBits spec)} (hvalid : Float.Model.Format.Valid spec b) (hspec : (2 : ℕ) ≤ Float.Model.Format.exponentBits spec := by decide) : Float.Model.UnpackedFloat.unpack spec b = Float.Model.UnpackedFloat.notANumber ↔ b = Float.Model.UnpackedFloat.packedNaN spec := by
  apply _root_.Float.Model.UnpackedFloat.unpack_eq_notANumber_iff_of_valid <;> assumption

theorem CompatibilityTheory.Float.Model.UnpackedFloat.unpack_eq_zero_iff_of_valid {spec : Float.Model.Format} {sign : Float.Model.UnpackedFloat.Sign} {b : BitVec (Float.Model.Format.numBits spec)} (hvalid : Float.Model.Format.Valid spec b) (hspec : (2 : ℕ) ≤ Float.Model.Format.exponentBits spec := by decide) : Float.Model.UnpackedFloat.unpack spec b = Float.Model.UnpackedFloat.zero sign ↔ b = Float.Model.UnpackedFloat.packedZero spec sign := by
  apply _root_.Float.Model.UnpackedFloat.unpack_eq_zero_iff_of_valid <;> assumption

theorem CompatibilityTheory.Float.Model.UnpackedFloat.pack_unpack {spec : Float.Model.Format} (b : BitVec (Float.Model.Format.numBits spec)) (hspec : (2 : ℕ) ≤ Float.Model.Format.exponentBits spec := by decide) : Float.Model.UnpackedFloat.pack spec (Float.Model.UnpackedFloat.unpack spec b) = if Float.Model.UnpackedFloat.isNaNBits b = Bool.true then Float.Model.UnpackedFloat.packedNaN spec else b := by
  apply _root_.Float.Model.UnpackedFloat.pack_unpack <;> assumption

theorem CompatibilityTheory.Float.Model.UnpackedFloat.unpack_inj_of_valid {spec : Float.Model.Format} {b b' : BitVec (Float.Model.Format.numBits spec)} (hb : Float.Model.Format.Valid spec b) (hb' : Float.Model.Format.Valid spec b') (hspec : (2 : ℕ) ≤ Float.Model.Format.exponentBits spec := by decide) : Float.Model.UnpackedFloat.unpack spec b = Float.Model.UnpackedFloat.unpack spec b' ↔ b = b' := by
  apply _root_.Float.Model.UnpackedFloat.unpack_inj_of_valid <;> assumption

theorem CompatibilityTheory.Float.Model.UnpackedFloat.isNaN_unpack_iff_of_valid {spec : Float.Model.Format} {b : BitVec (Float.Model.Format.numBits spec)} (hvalid : Float.Model.Format.Valid spec b) (hspec : (2 : ℕ) ≤ Float.Model.Format.exponentBits spec := by decide) : Float.Model.UnpackedFloat.isNaN (Float.Model.UnpackedFloat.unpack spec b) = Bool.true ↔ b = Float.Model.UnpackedFloat.packedNaN spec := by
  apply _root_.Float.Model.UnpackedFloat.isNaN_unpack_iff_of_valid <;> assumption

theorem CompatibilityTheory.Float.Model.UnpackedFloat.unpack_beq_unpack_iff {spec : Float.Model.Format} {b b' : BitVec (Float.Model.Format.numBits spec)} (hb : Float.Model.Format.Valid spec b) (hb' : Float.Model.Format.Valid spec b') (hspec : (2 : ℕ) ≤ Float.Model.Format.exponentBits spec := by decide) : Float.Model.UnpackedFloat.beq (Float.Model.UnpackedFloat.unpack spec b) (Float.Model.UnpackedFloat.unpack spec b') = Bool.true ↔ b ≠ Float.Model.UnpackedFloat.packedNaN spec ∧ b' ≠ Float.Model.UnpackedFloat.packedNaN spec ∧ (b = b' ∨ b = Float.Model.UnpackedFloat.packedZero spec Float.Model.UnpackedFloat.Sign.positive ∧ b' = Float.Model.UnpackedFloat.packedZero spec Float.Model.UnpackedFloat.Sign.negative ∨ b = Float.Model.UnpackedFloat.packedZero spec Float.Model.UnpackedFloat.Sign.negative ∧ b' = Float.Model.UnpackedFloat.packedZero spec Float.Model.UnpackedFloat.Sign.positive) := by
  apply _root_.Float.Model.UnpackedFloat.unpack_beq_unpack_iff <;> assumption

theorem CompatibilityTheory.Float.Model.UnpackedFloat.pack_unpack_of_valid {spec : Float.Model.Format} {b : BitVec (Float.Model.Format.numBits spec)} (hvalid : Float.Model.Format.Valid spec b) (hspec : (2 : ℕ) ≤ Float.Model.Format.exponentBits spec := by decide) : Float.Model.UnpackedFloat.pack spec (Float.Model.UnpackedFloat.unpack spec b) = b := by
  apply _root_.Float.Model.UnpackedFloat.pack_unpack_of_valid <;> assumption

theorem CompatibilityTheory.List.tfae_of_forall (b : Prop) (l : List Prop) (h : ∀ a ∈ l, a ↔ b) : List.TFAE l := by
  apply _root_.List.tfae_of_forall <;> assumption

theorem CompatibilityTheory.mul_lt_iff_lt_one_left'.{u_1} {α : Type u_1} [MulOneClass α] [LT α] [MulLeftStrictMono α] [MulLeftReflectLT α] {a b : α} : a * b < a ↔ b < (1 : α) := by
  apply _root_.mul_lt_iff_lt_one_left' <;> assumption

theorem CompatibilityTheory.Finset.prod_anti_set_of_le_one.{u_1, u_2} {ι : Type u_1} {R : Type u_2} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R] {f : ι → R} (hf0 : ∀ (x : ι), (0 : R) ≤ f x) (hf : ∀ (x : ι), f x ≤ (1 : R)) : Antitone fun (s : Finset ι) => ∏ x ∈ s, f x := by
  apply _root_.Finset.prod_anti_set_of_le_one₀ <;> assumption

theorem CompatibilityTheory.MvPolynomial.constantCoeff_eq.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] : (⇑MvPolynomial.constantCoeff : MvPolynomial σ R → R) = MvPolynomial.coeff (0 : σ →₀ ℕ) := by
  intros; ext; apply _root_.MvPolynomial.constantCoeff_eq <;> assumption

theorem CompatibilityTheory.padicValNat.maxPowDiv_eq_multiplicity {p n : ℕ} (hp : p ≠ (1 : ℕ)) (hn : n ≠ (0 : ℕ)) : padicValNat p n = multiplicity p n := by
  apply _root_.padicValNat.maxPowDiv_eq_multiplicity <;> assumption

theorem CompatibilityTheory.padicValNat_def' {p n : ℕ} (hp : p ≠ (1 : ℕ)) (hn : n ≠ (0 : ℕ)) : padicValNat p n = multiplicity p n := by
  apply _root_.padicValNat_def' <;> assumption

theorem CompatibilityTheory.IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace.{u_3} {G : Type u_3} [Group G] [UniformSpace G] [IsRightUniformGroup G] [WeaklyLocallyCompactSpace G] : CompleteSpace G := by
  apply _root_.IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace <;> assumption

theorem CompatibilityTheory.exteriorPower.finrank_eq.{u_1, u_3} (R : Type u_1) {M : Type u_3} (n : ℕ) [CommRing R] [AddCommGroup M] [Module R M] [Nontrivial R] [Module.Free R M] [Module.Finite R M] : Module.finrank R ↥(⋀[R]^n M) = Nat.choose (Module.finrank R M) n := by
  apply _root_.exteriorPower.finrank_eq <;> assumption

theorem CompatibilityTheory.MeasureTheory.Lp.memLp_of_cauchy_tendsto.{u_1, u_3} {α : Type u_1} {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} {E : Type u_3} [NormedAddCommGroup E] (hp : (1 : ENNReal) ≤ p) {f : ℕ → α → E} (hf : ∀ (n : ℕ), MeasureTheory.MemLp (f n) p μ) (f_lim : α → E) (h_lim_meas : MeasureTheory.AEStronglyMeasurable f_lim μ) (h_tendsto : Filter.Tendsto (fun (n : ℕ) => MeasureTheory.eLpNorm (f n - f_lim) p μ) Filter.atTop (nhds (0 : ENNReal))) : MeasureTheory.MemLp f_lim p μ := by
  apply _root_.MeasureTheory.Lp.memLp_of_cauchy_tendsto <;> assumption

theorem CompatibilityTheory.DFinsupp.Lex.wellFounded_of_finite.{u_1, u_2} {ι : Type u_1} {α : ι → Type u_2} (r : ι → ι → Prop) {s : (i : ι) → α i → α i → Prop} [IsStrictTotalOrder ι r] [Finite ι] [(i : ι) → Zero (α i)] (hs : ∀ (i : ι), WellFounded (s i)) : WellFounded (DFinsupp.Lex r s) := by
  apply _root_.DFinsupp.Lex.wellFounded_of_finite <;> assumption

theorem CompatibilityTheory.DFinsupp.Lex.wellFounded'.{u_1, u_2} {ι : Type u_1} {α : ι → Type u_2} [(i : ι) → Zero (α i)] {r : ι → ι → Prop} {s : (i : ι) → α i → α i → Prop} (hbot : ∀ ⦃i : ι⦄ ⦃a : α i⦄, ¬s i a (0 : α i)) (hs : ∀ (i : ι), WellFounded (s i)) [Std.Trichotomous r] (hr : WellFounded (Function.swap r)) : WellFounded (DFinsupp.Lex r s) := by
  apply _root_.DFinsupp.Lex.wellFounded' <;> assumption

theorem CompatibilityTheory.DFinsupp.Lex.wellFounded.{u_1, u_2} {ι : Type u_1} {α : ι → Type u_2} [(i : ι) → Zero (α i)] {r : ι → ι → Prop} {s : (i : ι) → α i → α i → Prop} (hbot : ∀ ⦃i : ι⦄ ⦃a : α i⦄, ¬s i a (0 : α i)) (hs : ∀ (i : ι), WellFounded (s i)) (hr : WellFounded (rᶜ ⊓ fun (x1 x2 : ι) => x1 ≠ x2)) : WellFounded (DFinsupp.Lex r s) := by
  apply _root_.DFinsupp.Lex.wellFounded <;> assumption

theorem CompatibilityTheory.DFinsupp.Lex.acc_single.{u_1, u_2} {ι : Type u_1} {α : ι → Type u_2} [(i : ι) → Zero (α i)] {r : ι → ι → Prop} {s : (i : ι) → α i → α i → Prop} (hbot : ∀ ⦃i : ι⦄ ⦃a : α i⦄, ¬s i a (0 : α i)) (hs : ∀ (i : ι), WellFounded (s i)) [DecidableEq ι] {i : ι} (hi : Acc (rᶜ ⊓ fun (x1 x2 : ι) => x1 ≠ x2) i) (a : α i) : Acc (DFinsupp.Lex r s) fun₀ | i => a := by
  apply _root_.DFinsupp.Lex.acc_single <;> assumption

theorem CompatibilityTheory.DFinsupp.Lex.acc.{u_1, u_2} {ι : Type u_1} {α : ι → Type u_2} [(i : ι) → Zero (α i)] {r : ι → ι → Prop} {s : (i : ι) → α i → α i → Prop} (hbot : ∀ ⦃i : ι⦄ ⦃a : α i⦄, ¬s i a (0 : α i)) (hs : ∀ (i : ι), WellFounded (s i)) [DecidableEq ι] [(i : ι) → (x : α i) → Decidable (x ≠ (0 : α i))] (x : Π₀ (i : ι), α i) (h : ∀ i ∈ DFinsupp.support x, Acc (rᶜ ⊓ fun (x1 x2 : ι) => x1 ≠ x2) i) : Acc (DFinsupp.Lex r s) x := by
  apply _root_.DFinsupp.Lex.acc <;> assumption

protected theorem CompatibilityTheory.MeromorphicOn.logDeriv.{u_1, u_2} {𝕜 : Type u_1} {𝕜' : Type u_2} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] {U : Set 𝕜} [CompleteSpace 𝕜'] {f : 𝕜 → 𝕜'} {hf : MeromorphicOn f U} : MeromorphicOn (logDeriv f) U := by
  apply _root_.MeromorphicOn.logDeriv <;> assumption

theorem CompatibilityTheory.CStarAlgebra.nnnorm_mem_spectrum_of_nonneg.{u_1} {A : Type u_1} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A] {a : A} (ha : (0 : A) ≤ a := by cfc_tac) : ‖a‖₊ ∈ spectrum NNReal a := by
  apply _root_.CStarAlgebra.nnnorm_mem_spectrum_of_nonneg <;> assumption

theorem CompatibilityTheory.Unitization.sqrt_inr.{u_1} {A : Type u_1} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a : A} : CFC.sqrt (↑a : Unitization ℂ A) = (↑(CFC.sqrt a) : Unitization ℂ A) := by
  apply _root_.Unitization.sqrt_inr <;> assumption

theorem CompatibilityTheory.Unitization.inr_le_iff.{u_1} {A : Type u_1} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (a b : A) (ha : IsSelfAdjoint a := by cfc_tac) (hb : IsSelfAdjoint b := by cfc_tac) : (↑a : Unitization ℂ A) ≤ (↑b : Unitization ℂ A) ↔ a ≤ b := by
  apply _root_.Unitization.inr_le_iff <;> assumption

theorem CompatibilityTheory.CStarAlgebra.star_right_conjugate_le_norm_smul.{u_1} {A : Type u_1} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a b : A} (hb : IsSelfAdjoint b := by cfc_tac) : a * b * Star.star a ≤ ‖b‖ • (a * Star.star a) := by
  apply _root_.CStarAlgebra.star_right_conjugate_le_norm_smul <;> assumption

theorem CompatibilityTheory.CStarAlgebra.mul_star_le_algebraMap_norm_sq.{u_1} {A : Type u_1} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a : A} : a * Star.star a ≤ (Algebra.algebraMap ℝ A : ℝ → A) (‖a‖ ^ (2 : ℕ)) := by
  apply _root_.CStarAlgebra.mul_star_le_algebraMap_norm_sq <;> assumption

theorem CompatibilityTheory.CFC.exists_pos_algebraMap_le_iff.{u_1} {A : Type u_1} [TopologicalSpace A] [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A] [Algebra ℝ A] [NonnegSpectrumClass ℝ A] [Nontrivial A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] {a : A} (ha : IsSelfAdjoint a := by cfc_tac) : (∃ r > (0 : ℝ), (Algebra.algebraMap ℝ A : ℝ → A) r ≤ a) ↔ ∀ x ∈ spectrum ℝ a, (0 : ℝ) < x := by
  apply _root_.CFC.exists_pos_algebraMap_le_iff <;> assumption

theorem CompatibilityTheory.IsSelfAdjoint.le_algebraMap_norm_self.{u_1} {A : Type u_1} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a : A} (ha : IsSelfAdjoint a := by cfc_tac) : a ≤ (Algebra.algebraMap ℝ A : ℝ → A) ‖a‖ := by
  apply _root_.IsSelfAdjoint.le_algebraMap_norm_self <;> assumption

theorem CompatibilityTheory.IsSelfAdjoint.neg_algebraMap_norm_le_self.{u_1} {A : Type u_1} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a : A} (ha : IsSelfAdjoint a := by cfc_tac) : -(Algebra.algebraMap ℝ A : ℝ → A) ‖a‖ ≤ a := by
  apply _root_.IsSelfAdjoint.neg_algebraMap_norm_le_self <;> assumption

theorem CompatibilityTheory.CStarAlgebra.norm_mem_spectrum_of_nonneg.{u_1} {A : Type u_1} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A] {a : A} (ha : (0 : A) ≤ a := by cfc_tac) : ‖a‖ ∈ spectrum ℝ a := by
  apply _root_.CStarAlgebra.norm_mem_spectrum_of_nonneg <;> assumption

theorem CompatibilityTheory.CStarAlgebra.star_left_conjugate_le_norm_smul.{u_1} {A : Type u_1} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a b : A} (hb : IsSelfAdjoint b := by cfc_tac) : Star.star a * b * a ≤ ‖b‖ • (Star.star a * a) := by
  apply _root_.CStarAlgebra.star_left_conjugate_le_norm_smul <;> assumption

theorem CompatibilityTheory.le_iff_norm_sqrt_mul_sqrt_inv.{u_1} {A : Type u_1} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a : A} {b : Aˣ} (ha : (0 : A) ≤ a) (hb : (0 : A) ≤ (↑b : A)) : a ≤ (↑b : A) ↔ ‖CFC.sqrt a * CFC.sqrt (↑b⁻¹ : A)‖ ≤ (1 : ℝ) := by
  apply _root_.le_iff_norm_sqrt_mul_sqrt_inv <;> assumption

theorem CompatibilityTheory.CStarAlgebra.pow_nonneg.{u_1} {A : Type u_1} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a : A} (ha : (0 : A) ≤ a := by cfc_tac) (n : ℕ) : (0 : A) ≤ a ^ n := by
  apply _root_.CStarAlgebra.pow_nonneg <;> assumption

theorem CompatibilityTheory.IsSelfAdjoint.toReal_spectralRadius_eq_norm.{u_1} {A : Type u_1} [CStarAlgebra A] {a : A} (ha : IsSelfAdjoint a) : ENNReal.toReal (spectralRadius ℝ a) = ‖a‖ := by
  apply _root_.IsSelfAdjoint.toReal_spectralRadius_eq_norm <;> assumption

theorem CompatibilityTheory.CStarAlgebra.star_mul_le_algebraMap_norm_sq.{u_1} {A : Type u_1} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {a : A} : Star.star a * a ≤ (Algebra.algebraMap ℝ A : ℝ → A) (‖a‖ ^ (2 : ℕ)) := by
  apply _root_.CStarAlgebra.star_mul_le_algebraMap_norm_sq <;> assumption

theorem CompatibilityTheory.CStarAlgebra.norm_or_neg_norm_mem_spectrum.{u_1} {A : Type u_1} [CStarAlgebra A] [Nontrivial A] {a : A} (ha : IsSelfAdjoint a := by cfc_tac) : ‖a‖ ∈ spectrum ℝ a ∨ -‖a‖ ∈ spectrum ℝ a := by
  apply _root_.CStarAlgebra.norm_or_neg_norm_mem_spectrum <;> assumption

theorem CompatibilityTheory.ContinuousLinearMap.le_def.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (f g : E →L[𝕜] E) : f ≤ g ↔ ContinuousLinearMap.IsPositive (g - f) := by
  apply _root_.ContinuousLinearMap.le_def <;> assumption

theorem CompatibilityTheory.LinearMap.nonneg_iff_isPositive.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (f : E →ₗ[𝕜] E) : (0 : E →ₗ[𝕜] E) ≤ f ↔ LinearMap.IsPositive f := by
  apply _root_.LinearMap.nonneg_iff_isPositive <;> assumption

theorem CompatibilityTheory.ContinuousLinearMap.coe_le_coe_iff.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (f g : E →L[𝕜] E) : (↑f : E →ₗ[𝕜] E) ≤ (↑g : E →ₗ[𝕜] E) ↔ f ≤ g := by
  apply _root_.ContinuousLinearMap.coe_le_coe_iff <;> assumption

theorem CompatibilityTheory.LinearMap.le_def.{u_1, u_2} {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (f g : E →ₗ[𝕜] E) : f ≤ g ↔ LinearMap.IsPositive (g - f) := by
  apply _root_.LinearMap.le_def <;> assumption

theorem CompatibilityTheory.SimpleGraph.mem_incidenceFinset.{u_1} {V : Type u_1} (G : SimpleGraph V) (v : V) [Fintype (↑(SimpleGraph.neighborSet G v) : Type u_1)] [DecidableEq V] (e : Sym2 V) : e ∈ SimpleGraph.incidenceFinset G v ↔ e ∈ SimpleGraph.incidenceSet G v := by
  apply _root_.SimpleGraph.mem_incidenceFinset <;> assumption

theorem CompatibilityTheory.SimpleGraph.Walk.bypass_eq_self_of_length_le_length_bypass.{u} {V : Type u} {G : SimpleGraph V} {u v : V} [DecidableEq V] (p : SimpleGraph.Walk G u v) (h : SimpleGraph.Walk.length p ≤ SimpleGraph.Walk.length (SimpleGraph.Walk.bypass p)) : SimpleGraph.Walk.bypass p = p := by
  intros; simp_all [_root_.SimpleGraph.Walk.bypass_eq_self_of_length_le_length_bypass]

theorem CompatibilityTheory.SimpleGraph.Walk.bypass_eq_self_of_length_le.{u} {V : Type u} {G : SimpleGraph V} {u v : V} [DecidableEq V] (p : SimpleGraph.Walk G u v) (h : SimpleGraph.Walk.length p ≤ SimpleGraph.Walk.length (SimpleGraph.Walk.bypass p)) : SimpleGraph.Walk.bypass p = p := by
  intros; simp_all [_root_.SimpleGraph.Walk.bypass_eq_self_of_length_le]

theorem CompatibilityTheory.IsNoetherian.wellFoundedGT.{u_1, u_2} {R : Type u_1} {M : Type u_2} [Semiring R] [AddCommMonoid M] [Module R M] : IsNoetherian R M → WellFoundedGT (Submodule R M) := by
  apply _root_.IsNoetherian.wellFoundedGT <;> assumption

theorem CompatibilityTheory.Nat.multiplicity_eq_factorization {n p : ℕ} (pp : Nat.Prime p) (hn : n ≠ (0 : ℕ)) : multiplicity p n = (Nat.factorization n : ℕ → ℕ) p := by
  apply _root_.Nat.multiplicity_eq_factorization <;> assumption

theorem CompatibilityTheory.CategoryTheory.Limits.zero_app.{v, v', u, u'} {C : Type u} [CategoryTheory.Category.{v, u} C] (D : Type u') [CategoryTheory.Category.{v', u'} D] [CategoryTheory.Limits.HasZeroMorphisms D] (F G : CategoryTheory.Functor C D) (j : C) : CategoryTheory.NatTrans.app (0 : F ⟶ G) j = (0 : CategoryTheory.Functor.obj F j ⟶ CategoryTheory.Functor.obj G j) := by
  apply _root_.CategoryTheory.Limits.zero_app <;> assumption

theorem CompatibilityTheory.IsScalarTower.continuousConstSMul.{u_6, u_7} {R : Type u_6} {A : Type u_7} [Monoid A] [SMul R A] [IsScalarTower R A A] [TopologicalSpace A] [SeparatelyContinuousMul A] : ContinuousConstSMul R A := by
  apply _root_.IsScalarTower.continuousConstSMul' <;> assumption

theorem CompatibilityTheory.VAddAssocClass.continuousConstVAdd.{u_6, u_7} {R : Type u_6} {A : Type u_7} [AddMonoid A] [VAdd R A] [VAddAssocClass R A A] [TopologicalSpace A] [SeparatelyContinuousAdd A] : ContinuousConstVAdd R A := by
  apply _root_.VAddAssocClass.continuousConstVAdd' <;> assumption

theorem CompatibilityTheory.ContinuousLinearMap.coprod_comp_prodComm.{u_1, u_2, u_3, u_4} {R : Type u_1} {M : Type u_2} {M₂ : Type u_3} {M₃ : Type u_4} [TopologicalSpace M] [TopologicalSpace M₂] [TopologicalSpace M₃] [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃] [ContinuousAdd M] (f : M₂ →L[R] M) (g : M₃ →L[R] M) : ContinuousLinearMap.coprod f g ∘SL (↑(ContinuousLinearEquiv.prodComm R M₃ M₂) : M₃ × M₂ →L[R] M₂ × M₃) = ContinuousLinearMap.coprod g f := by
  apply _root_.ContinuousLinearMap.coprod_comp_prodComm <;> assumption

theorem CompatibilityTheory.SSet.yonedaEquiv_symm_app.{u_1} {S : SSet} (n : SimplexCategory) (x : CategoryTheory.Functor.obj S (Opposite.op n)) (α : CategoryTheory.Functor.obj (CategoryTheory.Functor.obj SSet.stdSimplex n) (Opposite.op n)) : (CategoryTheory.ConcreteCategory.hom (CategoryTheory.NatTrans.app ((Equiv.symm SSet.yonedaEquiv : CategoryTheory.Functor.obj S (Opposite.op n) → (CategoryTheory.Functor.obj SSet.stdSimplex n ⟶ S)) x) (Opposite.op n)) : (fun (X : Type u_1) => X) (CategoryTheory.Functor.obj (CategoryTheory.Functor.obj SSet.stdSimplex n) (Opposite.op n)) → (fun (X : Type u_1) => X) (CategoryTheory.Functor.obj S (Opposite.op n))) α = (CategoryTheory.ConcreteCategory.hom (CategoryTheory.Functor.map S (Quiver.Hom.op ((SSet.stdSimplex.objEquiv : CategoryTheory.Functor.obj (CategoryTheory.Functor.obj SSet.stdSimplex n) (Opposite.op n) → (Opposite.unop (Opposite.op n) ⟶ n)) α))) : (fun (X : Type u_1) => X) (CategoryTheory.Functor.obj S (Opposite.op n)) → (fun (X : Type u_1) => X) (CategoryTheory.Functor.obj S (Opposite.op (Opposite.unop (Opposite.op n))))) x := by
  apply _root_.SSet.yonedaEquiv_symm_app <;> assumption

theorem CompatibilityTheory.MeasureTheory.ae_bdd_liminf_atTop_of_eLpNorm_bdd.{u_1, u_4} {α : Type u_1} {E : Type u_4} {m0 : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {R : NNReal} {p : ENNReal} (hp : p ≠ (0 : ENNReal)) {f : ℕ → α → E} (hfmeas : ∀ (n : ℕ), Measurable (f n)) (hbdd : ∀ (n : ℕ), MeasureTheory.eLpNorm (f n) p μ ≤ (↑R : ENNReal)) : ∀ᵐ (x : α) ∂μ, Filter.liminf (fun (n : ℕ) => ‖f n x‖ₑ) Filter.atTop < ⊤ := by
  apply _root_.MeasureTheory.ae_bdd_liminf_atTop_of_eLpNorm_bdd <;> assumption

theorem CompatibilityTheory.MeasureTheory.ae_bdd_liminf_atTop_rpow_of_eLpNorm_bdd.{u_1, u_4} {α : Type u_1} {E : Type u_4} {m0 : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {R : NNReal} {p : ENNReal} {f : ℕ → α → E} (hfmeas : ∀ (n : ℕ), Measurable (f n)) (hbdd : ∀ (n : ℕ), MeasureTheory.eLpNorm (f n) p μ ≤ (↑R : ENNReal)) : ∀ᵐ (x : α) ∂μ, Filter.liminf (fun (n : ℕ) => ‖f n x‖ₑ ^ ENNReal.toReal p) Filter.atTop < ⊤ := by
  apply _root_.MeasureTheory.ae_bdd_liminf_atTop_rpow_of_eLpNorm_bdd <;> assumption

theorem CompatibilityTheory.MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm_of_stronglyMeasurable.{u_1, u_2, u_4} {α : Type u_1} {ι : Type u_2} {E : Type u_4} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {p : ENNReal} {f : ι → α → E} {g : α → E} [SeminormedAddCommGroup E] (hp_ne_zero : p ≠ (0 : ENNReal)) (hp_ne_top : p ≠ ⊤) (hf : ∀ (n : ι), MeasureTheory.StronglyMeasurable (f n)) (hg : MeasureTheory.StronglyMeasurable g) {l : Filter ι} (hfg : Filter.Tendsto (fun (n : ι) => MeasureTheory.eLpNorm (f n - g) p μ) l (nhds (0 : ENNReal))) : MeasureTheory.TendstoInMeasure μ f l g := by
  apply _root_.MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm_of_stronglyMeasurable <;> assumption

theorem CompatibilityTheory.MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top.{u_1, u_2, u_4} {α : Type u_1} {ι : Type u_2} {E : Type u_4} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {p : ENNReal} {f : ι → α → E} {g : α → E} [SeminormedAddCommGroup E] (hp_ne_zero : p ≠ (0 : ENNReal)) (hp_ne_top : p ≠ ⊤) (hf : ∀ (n : ι), MeasureTheory.AEStronglyMeasurable (f n) μ) (hg : MeasureTheory.AEStronglyMeasurable g μ) {l : Filter ι} (hfg : Filter.Tendsto (fun (n : ι) => MeasureTheory.eLpNorm (f n - g) p μ) l (nhds (0 : ENNReal))) : MeasureTheory.TendstoInMeasure μ f l g := by
  apply _root_.MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top <;> assumption

theorem CompatibilityTheory.MeasureTheory.MemLp.induction_dense.{u_1, u_4} {α : Type u_1} {E : Type u_4} [MeasurableSpace α] [NormedAddCommGroup E] {p : ENNReal} {μ : MeasureTheory.Measure α} (hp_ne_top : p ≠ ⊤) (P : (α → E) → Prop) (h0P : ∀ (c : E) ⦃s : Set α⦄, MeasurableSet s → (μ : Set α → ENNReal) s < ⊤ → ∀ {ε : ENNReal}, ε ≠ (0 : ENNReal) → ∃ (g : α → E), MeasureTheory.eLpNorm (g - Set.indicator s fun (x : α) => c) p μ ≤ ε ∧ P g) (h1P : ∀ (f g : α → E), P f → P g → P (f + g)) (h2P : ∀ (f : α → E), P f → MeasureTheory.AEStronglyMeasurable f μ) {f : α → E} (hf : MeasureTheory.MemLp f p μ) {ε : ENNReal} (hε : ε ≠ (0 : ENNReal)) : ∃ (g : α → E), MeasureTheory.eLpNorm (f - g) p μ ≤ ε ∧ P g := by
  apply _root_.MeasureTheory.MemLp.induction_dense <;> assumption

theorem CompatibilityTheory.Complex.isIntegral_rat_I : IsIntegral ℚ Complex.I := by
  apply _root_.Complex.isIntegral_rat_I <;> assumption

theorem CompatibilityTheory.Complex.isIntegral_int_I : IsIntegral ℤ Complex.I := by
  apply _root_.Complex.isIntegral_int_I <;> assumption

theorem CompatibilityTheory.birkhoffSum_zero.{u_1, u_2} {α : Type u_1} {M : Type u_2} [AddCommMonoid M] (f : α → α) (g : α → M) (x : α) : birkhoffSum f g (0 : ℕ) x = (0 : M) := by
  intros; rw [_root_.birkhoffSum_zero] <;> first | assumption | rfl

theorem CompatibilityTheory.birkhoffSum_sub.{u_1, u_2} {α : Type u_1} {G : Type u_2} [AddCommGroup G] (f : α → α) (g g' : α → G) (n : ℕ) (x : α) : birkhoffSum f (g - g') n x = birkhoffSum f g n x - birkhoffSum f g' n x := by
  intros; rw [_root_.birkhoffSum_sub] <;> first | assumption | rfl

theorem CompatibilityTheory.birkhoffSum_neg.{u_1, u_2} {α : Type u_1} {G : Type u_2} [AddCommGroup G] (f : α → α) (g : α → G) (n : ℕ) (x : α) : birkhoffSum f (-g) n x = -birkhoffSum f g n x := by
  intros; rw [_root_.birkhoffSum_neg] <;> first | assumption | rfl

theorem CompatibilityTheory.MulRingNorm.mulRingNormEquivAbsoluteValue_symm_apply.{u_2} {R : Type u_2} [Ring R] [Nontrivial R] (v : AbsoluteValue R ℝ) (x : R) : ((Equiv.symm MulRingNorm.mulRingNormEquivAbsoluteValue : AbsoluteValue R ℝ → MulRingNorm R) v : R → ℝ) x = (v : R → ℝ) x := by
  intros; rw [_root_.MulRingNorm.mulRingNormEquivAbsoluteValue_symm_apply] <;> first | assumption | rfl

theorem CompatibilityTheory.MulRingNorm.mulRingNormEquivAbsoluteValue_apply.{u_2} {R : Type u_2} [Ring R] [Nontrivial R] (N : MulRingNorm R) (x : R) : ((MulRingNorm.mulRingNormEquivAbsoluteValue : MulRingNorm R → AbsoluteValue R ℝ) N : R → ℝ) x = (N : R → ℝ) x := by
  intros; rw [_root_.MulRingNorm.mulRingNormEquivAbsoluteValue_apply] <;> first | assumption | rfl

theorem CompatibilityTheory.CategoryTheory.Functor.isLeftDerivedFunctor_iff_of_iso.{v_1, v_3, v_5, u_1, u_2, u_3} {C : Type u_1} {D : Type u_3} {H : Type u_2} [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Category.{v_3, u_3} D] [CategoryTheory.Category.{v_5, u_2} H] (LF' LF : CategoryTheory.Functor D H) {F : CategoryTheory.Functor C H} {L : CategoryTheory.Functor C D} (α : CategoryTheory.Functor.comp L LF ⟶ F) (α' : CategoryTheory.Functor.comp L LF' ⟶ F) (W : CategoryTheory.MorphismProperty C) [CategoryTheory.Functor.IsLocalization L W] (e : LF ≅ LF') (comm : CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.whiskerLeft L (CategoryTheory.Iso.hom e)) α' = α) : CategoryTheory.Functor.IsLeftDerivedFunctor LF α W ↔ CategoryTheory.Functor.IsLeftDerivedFunctor LF' α' W := by
  apply _root_.CategoryTheory.Functor.isLeftDerivedFunctor_iff_of_iso <;> assumption

theorem CompatibilityTheory.SimpleGraph.IsClique.card_le_cliqueNum.{u_3} {α : Type u_3} {G : SimpleGraph α} [Finite α] {t : Finset α} {tc : SimpleGraph.IsClique G (↑t : Set α)} : Finset.card t ≤ SimpleGraph.cliqueNum G := by
  apply _root_.SimpleGraph.IsClique.card_le_cliqueNum <;> assumption

protected theorem CompatibilityTheory.MeasureTheory.UnifIntegrable.sub.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {f g : ι → α → β} {p : ENNReal} (hf : MeasureTheory.UnifIntegrable f p μ) (hg : MeasureTheory.UnifIntegrable g p μ) (hp : (1 : ENNReal) ≤ p) (hf_meas : ∀ (i : ι), MeasureTheory.AEStronglyMeasurable (f i) μ) (hg_meas : ∀ (i : ι), MeasureTheory.AEStronglyMeasurable (g i) μ) : MeasureTheory.UnifIntegrable (f - g) p μ := by
  apply _root_.MeasureTheory.UnifIntegrable.sub <;> assumption

protected theorem CompatibilityTheory.MeasureTheory.UnifIntegrable.add.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {ι : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup β] {f g : ι → α → β} {p : ENNReal} (hf : MeasureTheory.UnifIntegrable f p μ) (hg : MeasureTheory.UnifIntegrable g p μ) (hp : (1 : ENNReal) ≤ p) (hf_meas : ∀ (i : ι), MeasureTheory.AEStronglyMeasurable (f i) μ) (hg_meas : ∀ (i : ι), MeasureTheory.AEStronglyMeasurable (g i) μ) : MeasureTheory.UnifIntegrable (f + g) p μ := by
  apply _root_.MeasureTheory.UnifIntegrable.add <;> assumption

theorem CompatibilityTheory.MeasureTheory.toReal_eLpNorm.{u_1, u_2} {α : Type u_1} {E : Type u_2} {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup E] {f : α → E} (hf : MeasureTheory.AEStronglyMeasurable f μ) : ENNReal.toReal (MeasureTheory.eLpNorm f p μ) = MeasureTheory.lpNorm f p μ := by
  apply _root_.MeasureTheory.toReal_eLpNorm <;> assumption

theorem CompatibilityTheory.MeasureTheory.pdf.IsUniform.measure_preimage.{u_1, u_2} {E : Type u_1} [MeasurableSpace E] {μ : MeasureTheory.Measure E} {Ω : Type u_2} {x__ : MeasurableSpace Ω} {ℙ : MeasureTheory.Measure Ω} {X : Ω → E} {s : Set E} (hns : (μ : Set E → ENNReal) s ≠ (0 : ENNReal)) (hnt : (μ : Set E → ENNReal) s ≠ ⊤) (hu : MeasureTheory.pdf.IsUniform X s ℙ μ) {A : Set E} (hA : MeasurableSet A) : (ℙ : Set Ω → ENNReal) (X ⁻¹' A) = (μ : Set E → ENNReal) (s ∩ A) / (μ : Set E → ENNReal) s := by
  apply _root_.MeasureTheory.pdf.IsUniform.measure_preimage <;> assumption

theorem CompatibilityTheory.MeasureTheory.pdf.IsUniform.hasPDF.{u_1, u_2} {E : Type u_1} [MeasurableSpace E] {μ : MeasureTheory.Measure E} {Ω : Type u_2} {x__ : MeasurableSpace Ω} {ℙ : MeasureTheory.Measure Ω} {X : Ω → E} {s : Set E} (hns : (μ : Set E → ENNReal) s ≠ (0 : ENNReal)) (hnt : (μ : Set E → ENNReal) s ≠ ⊤) (hu : MeasureTheory.pdf.IsUniform X s ℙ μ) : MeasureTheory.HasPDF X ℙ μ := by
  apply _root_.MeasureTheory.pdf.IsUniform.hasPDF <;> assumption

theorem CompatibilityTheory.MeasureTheory.pdf.IsUniform.aemeasurable.{u_1, u_2} {E : Type u_1} [MeasurableSpace E] {μ : MeasureTheory.Measure E} {Ω : Type u_2} {x__ : MeasurableSpace Ω} {ℙ : MeasureTheory.Measure Ω} {X : Ω → E} {s : Set E} (hns : (μ : Set E → ENNReal) s ≠ (0 : ENNReal)) (hnt : (μ : Set E → ENNReal) s ≠ ⊤) (hu : MeasureTheory.pdf.IsUniform X s ℙ μ) : AEMeasurable X ℙ := by
  apply _root_.MeasureTheory.pdf.IsUniform.aemeasurable <;> assumption

protected theorem CompatibilityTheory.Nat.div_lt_div_right {a b c : ℕ} (ha : a ≠ (0 : ℕ)) : a ∣ b → a ∣ c → (b / a < c / a ↔ b < c) := by
  intros; apply _root_.Nat.div_lt_div_right <;> assumption

theorem CompatibilityTheory.Relation.onFun_map_onFun_eq_onFun.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : β → β → Prop} (f : α → β) : Function.onFun (Relation.Map (Function.onFun r f) f f) f = Function.onFun r f := by
  apply _root_.Relation.onFun_map_onFun_eq_onFun <;> assumption

theorem CompatibilityTheory.Relation.map_onFun_map_eq_map.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : α → α → Prop} (f : α → β) : Relation.Map (Function.onFun (Relation.Map r f f) f) f f = Relation.Map r f f := by
  apply _root_.Relation.map_onFun_map_eq_map <;> assumption

theorem CompatibilityTheory.Relation.onFun_map_eq_of_injective.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : α → α → Prop} {f : α → β} (hinj : Function.Injective f) : Function.onFun (Relation.Map r f f) f = r := by
  apply _root_.Relation.onFun_map_eq_of_injective <;> assumption

theorem CompatibilityTheory.Relation.map_onFun_eq_of_surjective.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : β → β → Prop} {f : α → β} (hsurj : Function.Surjective f) : Relation.Map (Function.onFun r f) f f = r := by
  apply _root_.Relation.map_onFun_eq_of_surjective <;> assumption

theorem CompatibilityTheory.Relation.onFun_map_onFun_iff_onFun.{u_1, u_2} {α : Type u_1} {β : Type u_2} {r : β → β → Prop} (f : α → β) (a₁ a₂ : α) : Relation.Map (Function.onFun r f) f f (f a₁) (f a₂) ↔ r (f a₁) (f a₂) := by
  apply _root_.Relation.onFun_map_onFun_iff_onFun <;> assumption

theorem CompatibilityTheory.WellFounded.asymmetric₃.{u_1} {α : Sort u_1} {r : α → α → Prop} (h : WellFounded r) (a b c : α) : r a b → r b c → ¬r c a := by
  apply _root_.WellFounded.asymmetric₃ <;> assumption

theorem CompatibilityTheory.WellFounded.asymmetric.{u_1} {α : Sort u_1} {r : α → α → Prop} (h : WellFounded r) (a b : α) : r a b → ¬r b a := by
  apply _root_.WellFounded.asymmetric <;> assumption

theorem CompatibilityTheory.WellFounded.list_chain'.{u_1} {α : Type u_1} {r : α → α → Prop} (hwf : WellFounded r) : WellFounded (List.lex_chains r) := by
  apply _root_.WellFounded.list_chain' <;> assumption

theorem CompatibilityTheory.HomotopyCategory.Plus.instIsLocalizationPlusCompQuotientQuasiIsoOfQuasiIso.{v_1, u_1, v_2, u_2} {C : Type u_1} {H : Type u_2} [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Abelian C] [CategoryTheory.Category.{v_2, u_2} H] (L : CategoryTheory.Functor (HomotopyCategory.Plus C) H) [CategoryTheory.Functor.IsLocalization L (HomotopyCategory.Plus.quasiIso C)] : CategoryTheory.Functor.IsLocalization (CategoryTheory.Functor.comp (HomotopyCategory.Plus.quotient C) L) (CochainComplex.Plus.quasiIso C) := by
  apply _root_.HomotopyCategory.Plus.instIsLocalizationPlusCompQuotientQuasiIsoOfQuasiIso <;> assumption

theorem CompatibilityTheory.DirectSum.decompose_symm_bracket.{u_1, u_3, u_4} {ι : Type u_1} {R : Type u_3} {L : Type u_4} [DecidableEq ι] [AddCommMonoid ι] [CommRing R] [LieRing L] [LieAlgebra R L] (ℒ : ι → Submodule R L) [GradedLieAlgebra ℒ] (x y : DirectSum ι fun (i : ι) => ↥(ℒ i)) : (Equiv.symm (DirectSum.decompose ℒ) : (DirectSum ι fun (i : ι) => ↥(ℒ i)) → L) ⁅x, y⁆ = ⁅(Equiv.symm (DirectSum.decompose ℒ) : (DirectSum ι fun (i : ι) => ↥(ℒ i)) → L) x, (Equiv.symm (DirectSum.decompose ℒ) : (DirectSum ι fun (i : ι) => ↥(ℒ i)) → L) y⁆ := by
  apply _root_.DirectSum.decompose_symm_bracket <;> assumption

theorem CompatibilityTheory.DirectSum.bracket_apply_apply.{u_1, u_3, u_4} {ι : Type u_1} {R : Type u_3} {L : Type u_4} [DecidableEq ι] [AddCommMonoid ι] [CommRing R] [LieRing L] [LieAlgebra R L] (ℒ : ι → Submodule R L) [GradedLieAlgebra ℒ] (x y : DirectSum ι fun (i : ι) => ↥(ℒ i)) : ⁅x, y⁆ = (DirectSum.decomposeLinearEquiv ℒ : L → DirectSum ι fun (i : ι) => ↥(ℒ i)) ⁅(LinearEquiv.symm (DirectSum.decomposeLinearEquiv ℒ) : (DirectSum ι fun (i : ι) => ↥(ℒ i)) → L) x, (LinearEquiv.symm (DirectSum.decomposeLinearEquiv ℒ) : (DirectSum ι fun (i : ι) => ↥(ℒ i)) → L) y⁆ := by
  apply _root_.DirectSum.bracket_apply_apply <;> assumption

theorem CompatibilityTheory.DirectSum.decompose_bracket.{u_1, u_3, u_4} {ι : Type u_1} {R : Type u_3} {L : Type u_4} [DecidableEq ι] [AddCommMonoid ι] [CommRing R] [LieRing L] [LieAlgebra R L] (ℒ : ι → Submodule R L) [GradedLieAlgebra ℒ] (x y : L) : (DirectSum.decompose ℒ : L → DirectSum ι fun (i : ι) => ↥(ℒ i)) ⁅x, y⁆ = ⁅(DirectSum.decompose ℒ : L → DirectSum ι fun (i : ι) => ↥(ℒ i)) x, (DirectSum.decompose ℒ : L → DirectSum ι fun (i : ι) => ↥(ℒ i)) y⁆ := by
  apply _root_.DirectSum.decompose_bracket <;> assumption

theorem CompatibilityTheory.MeasureTheory.pow_mul_meas_ge_le_eLpNorm.{u_1, u_3} {α : Type u_1} {ε' : Type u_3} {m0 : MeasurableSpace α} [TopologicalSpace ε'] [ContinuousENorm ε'] {p : ENNReal} (μ : MeasureTheory.Measure α) (hp_ne_zero : p ≠ (0 : ENNReal)) (hp_ne_top : p ≠ ⊤) {f : α → ε'} (hf : MeasureTheory.AEStronglyMeasurable f μ) (ε : ENNReal) : (ε * (μ : Set α → ENNReal) {x : α | ε ≤ ‖f x‖ₑ ^ ENNReal.toReal p}) ^ ((1 : ℝ) / ENNReal.toReal p) ≤ MeasureTheory.eLpNorm f p μ := by
  apply _root_.MeasureTheory.pow_mul_meas_ge_le_eLpNorm <;> assumption

theorem CompatibilityTheory.MeasureTheory.mul_meas_ge_le_pow_eLpNorm'.{u_1, u_3} {α : Type u_1} {ε' : Type u_3} {m0 : MeasurableSpace α} [TopologicalSpace ε'] [ContinuousENorm ε'] {p : ENNReal} (μ : MeasureTheory.Measure α) (hp_ne_zero : p ≠ (0 : ENNReal)) (hp_ne_top : p ≠ ⊤) {f : α → ε'} (hf : MeasureTheory.AEStronglyMeasurable f μ) (ε : ENNReal) : ε ^ ENNReal.toReal p * (μ : Set α → ENNReal) {x : α | ε ≤ ‖f x‖ₑ} ≤ MeasureTheory.eLpNorm f p μ ^ ENNReal.toReal p := by
  apply _root_.MeasureTheory.mul_meas_ge_le_pow_eLpNorm' <;> assumption

theorem CompatibilityTheory.MeasureTheory.mul_meas_ge_le_pow_eLpNorm.{u_1, u_3} {α : Type u_1} {ε' : Type u_3} {m0 : MeasurableSpace α} [TopologicalSpace ε'] [ContinuousENorm ε'] {p : ENNReal} (μ : MeasureTheory.Measure α) (hp_ne_zero : p ≠ (0 : ENNReal)) (hp_ne_top : p ≠ ⊤) {f : α → ε'} (hf : MeasureTheory.AEStronglyMeasurable f μ) (ε : ENNReal) : ε * (μ : Set α → ENNReal) {x : α | ε ≤ ‖f x‖ₑ ^ ENNReal.toReal p} ≤ MeasureTheory.eLpNorm f p μ ^ ENNReal.toReal p := by
  apply _root_.MeasureTheory.mul_meas_ge_le_pow_eLpNorm <;> assumption

theorem CompatibilityTheory.MeasureTheory.meas_ge_le_mul_pow_eLpNorm_enorm.{u_1, u_3} {α : Type u_1} {ε' : Type u_3} {m0 : MeasurableSpace α} [TopologicalSpace ε'] [ContinuousENorm ε'] {p : ENNReal} (μ : MeasureTheory.Measure α) (hp_ne_zero : p ≠ (0 : ENNReal)) (hp_ne_top : p ≠ ⊤) {f : α → ε'} (hf : MeasureTheory.AEStronglyMeasurable f μ) {ε : ENNReal} (hε : ε ≠ (0 : ENNReal)) (hmeas_top : ε = ⊤ → (μ : Set α → ENNReal) {x : α | ‖f x‖ₑ = ⊤} = (0 : ENNReal)) : (μ : Set α → ENNReal) {x : α | ε ≤ ‖f x‖ₑ} ≤ ε⁻¹ ^ ENNReal.toReal p * MeasureTheory.eLpNorm f p μ ^ ENNReal.toReal p := by
  apply _root_.MeasureTheory.meas_ge_le_mul_pow_eLpNorm_enorm <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_sub_le'.{u_1, u_2} {α : Type u_1} {E : Type u_2} {m : MeasurableSpace α} [NormedAddCommGroup E] {μ : MeasureTheory.Measure α} {f g : α → E} (hf : MeasureTheory.AEStronglyMeasurable f μ) (hg : MeasureTheory.AEStronglyMeasurable g μ) (p : ENNReal) : MeasureTheory.eLpNorm (f - g) p μ ≤ ENNReal.LpAddConst p * (MeasureTheory.eLpNorm f p μ + MeasureTheory.eLpNorm g p μ) := by
  apply _root_.MeasureTheory.eLpNorm_sub_le' <;> assumption

theorem CompatibilityTheory.MeasureTheory.tendsto_integral_of_L1'.{u_1, u_5, u_6} {α : Type u_1} {G : Type u_5} [NormedAddCommGroup G] [NormedSpace ℝ G] {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {ι : Type u_6} (f : α → G) (hfi : MeasureTheory.AEStronglyMeasurable f μ) {F : ι → α → G} {l : Filter ι} (hFi : ∀ᶠ (i : ι) in l, MeasureTheory.Integrable (F i) μ) (hF : Filter.Tendsto (fun (i : ι) => MeasureTheory.eLpNorm (F i - f) (1 : ENNReal) μ) l (nhds (0 : ENNReal))) : Filter.Tendsto (fun (i : ι) => ∫ (x : α), F i x ∂μ) l (nhds (∫ (x : α), f x ∂μ)) := by
  apply _root_.MeasureTheory.tendsto_integral_of_L1' <;> assumption

theorem CompatibilityTheory.MeasureTheory.tendsto_setIntegral_of_L1'.{u_1, u_5, u_6} {α : Type u_1} {G : Type u_5} [NormedAddCommGroup G] [NormedSpace ℝ G] {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {ι : Type u_6} (f : α → G) (hfi : MeasureTheory.AEStronglyMeasurable f μ) {F : ι → α → G} {l : Filter ι} (hFi : ∀ᶠ (i : ι) in l, MeasureTheory.Integrable (F i) μ) (hF : Filter.Tendsto (fun (i : ι) => MeasureTheory.eLpNorm (F i - f) (1 : ENNReal) μ) l (nhds (0 : ENNReal))) (s : Set α) : Filter.Tendsto (fun (i : ι) => ∫ (x : α) in s, F i x ∂μ) l (nhds (∫ (x : α) in s, f x ∂μ)) := by
  apply _root_.MeasureTheory.tendsto_setIntegral_of_L1' <;> assumption

theorem CompatibilityTheory.IsNonarchimedean.apply_intCast_le_one_of_isNonarchimedean.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {F : Type u_2} {α : Type u_3} [AddGroupWithOne α] [FunLike F α R] [AddGroupSeminormClass F α R] [OneHomClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) {n : ℤ} : (f : α → R) (↑n : α) ≤ (1 : R) := by
  intros; apply _root_.IsNonarchimedean.apply_intCast_le_one_of_isNonarchimedean <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.IsNonarchimedean.finset_powerset_image_add.{u_1, u_2, u_3, u_4} {R : Type u_1} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {F : Type u_2} {α : Type u_3} {β : Type u_4} [CommRing α] [FunLike F α R] [AddGroupSeminormClass F α R] {f : F} (hf_na : IsNonarchimedean (⇑f : α → R)) (s : Finset β) (b : β → α) (m : ℕ) : ∃ (u : ↥(Finset.powersetCard (Finset.card s - m) s)), (f : α → R) (∑ t ∈ Finset.powersetCard (Finset.card s - m) s, ∏ i ∈ t, -b i) ≤ (f : α → R) (∏ i ∈ (↑u : Finset β), -b i) := by
  apply _root_.IsNonarchimedean.finset_powerset_image_add <;> assumption

theorem CompatibilityTheory.IsNonarchimedean.add_eq_max_of_ne.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] {F : Type u_2} {α : Type u_3} [AddGroup α] [FunLike F α R] [AddGroupSeminormClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) {x y : α} (hne : (f : α → R) x ≠ (f : α → R) y) : (f : α → R) (x + y) = Max.max ((f : α → R) x) ((f : α → R) y) := by
  intros; apply _root_.IsNonarchimedean.add_eq_max_of_ne <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.IsNonarchimedean.finset_image_add.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] {α : Type u_2} {β : Type u_3} [AddCommMonoid α] [Nonempty β] {f : α → R} (f_zero : f (0 : α) = (0 : R)) (f_nonneg : ∀ (x : α), (0 : R) ≤ f x) (hna : IsNonarchimedean f) (g : β → α) (t : Finset β) : ∃ (i : β), (Finset.Nonempty t → i ∈ t) ∧ f (Finset.sum t g) ≤ f (g i) := by
  intros; apply _root_.IsNonarchimedean.finset_image_add <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.IsNonarchimedean.nsmul_le.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] {F : Type u_2} {α : Type u_3} [AddMonoid α] [FunLike F α R] [ZeroHomClass F α R] [NonnegHomClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) {n : ℕ} {a : α} : (f : α → R) (n • a) ≤ (f : α → R) a := by
  intros; apply _root_.IsNonarchimedean.nsmul_le <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.IsNonarchimedean.nmul_le.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] {F : Type u_2} {α : Type u_3} [NonAssocSemiring α] [FunLike F α R] [ZeroHomClass F α R] [NonnegHomClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) {n : ℕ} {a : α} : (f : α → R) ((↑n : α) * a) ≤ (f : α → R) a := by
  intros; apply _root_.IsNonarchimedean.nmul_le <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.IsNonarchimedean.multiset_image_add.{u_1, u_2, u_3, u_4} {R : Type u_1} [Semiring R] [LinearOrder R] {F : Type u_2} {α : Type u_3} {β : Type u_4} [AddCommMonoid α] [FunLike F α R] [ZeroHomClass F α R] [NonnegHomClass F α R] [Nonempty β] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) (g : β → α) (s : Multiset β) : ∃ (b : β), (s ≠ (0 : Multiset β) → b ∈ s) ∧ (f : α → R) (Multiset.sum (Multiset.map g s)) ≤ (f : α → R) (g b) := by
  intros; apply _root_.IsNonarchimedean.multiset_image_add <;> (first | assumption | infer_instance | simp_all)

theorem CompatibilityTheory.padicValRat.of_int_multiplicity {p : ℕ} {z : ℤ} (hp : p ≠ (1 : ℕ)) (hz : z ≠ (0 : ℤ)) : padicValRat p (↑z : ℚ) = (↑(multiplicity (↑p : ℤ) z) : ℤ) := by
  apply _root_.padicValRat.of_int_multiplicity <;> assumption

theorem CompatibilityTheory.padicValRat.multiplicity_sub_multiplicity {p : ℕ} {q : ℚ} (hp : p ≠ (1 : ℕ)) (hq : q ≠ (0 : ℚ)) : padicValRat p q = (↑(multiplicity (↑p : ℤ) (Rat.num q)) : ℤ) - (↑(multiplicity p (Rat.den q)) : ℤ) := by
  apply _root_.padicValRat.multiplicity_sub_multiplicity <;> assumption

theorem CompatibilityTheory.padicValInt.of_ne_one_ne_zero {p : ℕ} {z : ℤ} (hp : p ≠ (1 : ℕ)) (hz : z ≠ (0 : ℤ)) : padicValInt p z = multiplicity (↑p : ℤ) z := by
  apply _root_.padicValInt.of_ne_one_ne_zero <;> assumption

theorem CompatibilityTheory.AlgebraicTopology.DoldKan.natTransPInfty_f_app.{v_1, u_1} (C : Type u_1) [CategoryTheory.Category.{v_1, u_1} C] [CategoryTheory.Preadditive C] (n : ℕ) (X : CategoryTheory.SimplicialObject C) : CategoryTheory.NatTrans.app (AlgebraicTopology.DoldKan.natTransPInfty_f C n) X = HomologicalComplex.Hom.f AlgebraicTopology.DoldKan.PInfty n := by
  apply _root_.AlgebraicTopology.DoldKan.natTransPInfty_f_app <;> assumption

theorem CompatibilityTheory.birkhoffAverage_zero.{u_1, u_2, u_3} (R : Type u_1) {α : Type u_2} {M : Type u_3} [DivisionSemiring R] [AddCommMonoid M] [Module R M] (f : α → α) (g : α → M) (x : α) : birkhoffAverage R f g (0 : ℕ) x = (0 : M) := by
  intros; rw [_root_.birkhoffAverage_zero] <;> first | assumption | rfl

theorem CompatibilityTheory.Valued.integer.finite_quotient_maximalIdeal_pow_of_finite_residueField.{u_1, u_2} {K : Type u_1} {Γ₀ : Type u_2} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] [IsDiscreteValuationRing ↥(Valued.integer K)] (h : Finite (Valued.ResidueField K)) (n : ℕ) : Finite (↥(Valued.integer K) ⧸ Valued.maximalIdeal K ^ n) := by
  apply _root_.Valued.integer.finite_quotient_maximalIdeal_pow_of_finite_residueField <;> assumption

theorem CompatibilityTheory.MvPolynomial.aeval_eq_zero.{u, w, u_1} {R : Type u} {S₂ : Type w} {σ : Type u_1} [CommSemiring R] [CommSemiring S₂] [Algebra R S₂] (f : σ → S₂) (φ : MvPolynomial σ R) (h : ∀ (d : σ →₀ ℕ), MvPolynomial.coeff d φ ≠ (0 : R) → ∃ i ∈ Finsupp.support d, f i = (0 : S₂)) : (MvPolynomial.aeval f : MvPolynomial σ R → S₂) φ = (0 : S₂) := by
  apply _root_.MvPolynomial.aeval_eq_zero <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_add_single_C.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {n : ℕ} [NeZero n] {m : σ →₀ ℕ} (a : R) (i : σ) : MvPolynomial.coeff (m + fun₀ | i => n) ((MvPolynomial.C : R → MvPolynomial σ R) a) = (0 : R) := by
  apply _root_.MvPolynomial.coeff_add_single_C <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_C_of_ne_zero.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {m : σ →₀ ℕ} (h : m ≠ (0 : σ →₀ ℕ)) (a : R) : MvPolynomial.coeff m ((MvPolynomial.C : R → MvPolynomial σ R) a) = (0 : R) := by
  apply _root_.MvPolynomial.coeff_C_of_ne_zero <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_expand_smul.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] (p : ℕ) (hp : p ≠ (0 : ℕ)) (φ : MvPolynomial σ R) (m : σ →₀ ℕ) : MvPolynomial.coeff (p • m) ((MvPolynomial.expand p : MvPolynomial σ R → MvPolynomial σ R) φ) = MvPolynomial.coeff m φ := by
  apply _root_.MvPolynomial.coeff_expand_smul <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_linearCombination_X_pow_of_fintype.{u_1, u_2} {R : Type u_1} {σ : Type u_2} [CommSemiring R] [Fintype σ] (a : σ → R) (s : σ →₀ ℕ) (n : ℕ) : MvPolynomial.coeff s ((∑ i : σ, a i • MvPolynomial.X i) ^ n) = if (Finsupp.sum s fun (x : σ) (m : ℕ) => m) = n then (↑(Finsupp.multinomial s) : R) * Finsupp.prod s fun (r : σ) (m : ℕ) => a r ^ m else (0 : R) := by
  apply _root_.MvPolynomial.coeff_linearCombination_X_pow_of_fintype <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_modMonomial_of_not_le.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] {s' s : σ →₀ ℕ} (x : MvPolynomial σ R) (h : ¬s ≤ s') : MvPolynomial.coeff s' (MvPolynomial.modMonomial x s) = MvPolynomial.coeff s' x := by
  apply _root_.MvPolynomial.coeff_modMonomial_of_not_le <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_mul_monomial.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m s : σ →₀ ℕ) (r : R) (p : MvPolynomial σ R) : MvPolynomial.coeff (m + s) (p * (MvPolynomial.monomial s : R → MvPolynomial σ R) r) = MvPolynomial.coeff m p * r := by
  apply _root_.MvPolynomial.coeff_mul_monomial <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_one.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (m : σ →₀ ℕ) : MvPolynomial.coeff m (1 : MvPolynomial σ R) = if (0 : σ →₀ ℕ) = m then (1 : R) else (0 : R) := by
  apply _root_.MvPolynomial.coeff_one <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain.{u_1, u_2, u_4} {σ : Type u_1} {τ : Type u_2} {R : Type u_4} [CommSemiring R] (f : σ → τ) (hf : Function.Injective f) (φ : MvPolynomial σ R) (d : σ →₀ ℕ) : MvPolynomial.coeff (Finsupp.mapDomain f d) ((MvPolynomial.rename f : MvPolynomial σ R → MvPolynomial τ R) φ) = MvPolynomial.coeff d φ := by
  apply _root_.MvPolynomial.coeff_rename_mapDomain <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_single_X_pow.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (s s' : σ) (n n' : ℕ) : MvPolynomial.coeff (fun₀ | s' => n') (MvPolynomial.X s ^ n) = if s = s' ∧ n = n' ∨ n = (0 : ℕ) ∧ n' = (0 : ℕ) then (1 : R) else (0 : R) := by
  apply _root_.MvPolynomial.coeff_single_X_pow <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_sumSMulX.{u_1, u_2} {n : Type u_1} {R : Type u_2} [CommRing R] (c : n →₀ R) (i : n) : MvPolynomial.coeff (fun₀ | i => (1 : ℕ)) ((MvPolynomial.sumSMulX : (n →₀ R) → MvPolynomial n R) c) = (c : n → R) i := by
  apply _root_.MvPolynomial.coeff_sumSMulX <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_weightedHomogeneousComponent.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2} [CommSemiring R] {σ : Type u_3} [AddCommMonoid M] {w : σ → M} (n : M) (φ : MvPolynomial σ R) [DecidableEq M] (d : σ →₀ ℕ) : MvPolynomial.coeff d ((MvPolynomial.weightedHomogeneousComponent w n : MvPolynomial σ R → MvPolynomial σ R) φ) = if (Finsupp.weight w : (σ →₀ ℕ) → M) d = n then MvPolynomial.coeff d φ else (0 : R) := by
  apply _root_.MvPolynomial.coeff_weightedHomogeneousComponent <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_X_pow.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (i : σ) (m : σ →₀ ℕ) (k : ℕ) : MvPolynomial.coeff m (MvPolynomial.X i ^ k) = if (fun₀ | i => k) = m then (1 : R) else (0 : R) := by
  apply _root_.MvPolynomial.coeff_X_pow <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_zero_X.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (i : σ) : MvPolynomial.coeff (0 : σ →₀ ℕ) (MvPolynomial.X i) = (0 : R) := by
  apply _root_.MvPolynomial.coeff_zero_X <;> assumption

theorem CompatibilityTheory.MvPolynomial.eq_C_of_isEmpty.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [IsEmpty σ] (p : MvPolynomial σ R) : p = (MvPolynomial.C : R → MvPolynomial σ R) (MvPolynomial.coeff (0 : σ →₀ ℕ) p) := by
  apply _root_.MvPolynomial.eq_C_of_isEmpty <;> assumption

theorem CompatibilityTheory.MvPolynomial.eval₂_eq'.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1} [CommSemiring R] [CommSemiring S₁] [Fintype σ] (g : R →+* S₁) (X : σ → S₁) (f : MvPolynomial σ R) : MvPolynomial.eval₂ g X f = ∑ d ∈ MvPolynomial.support f, (g : R → S₁) (MvPolynomial.coeff d f) * ∏ i : σ, X i ^ (d : σ → ℕ) i := by
  apply _root_.MvPolynomial.eval₂_eq' <;> assumption

theorem CompatibilityTheory.MvPolynomial.eval_mem.{u_1, u_2, u_3} {σ : Type u_1} {S : Type u_2} {subS : Type u_3} [CommSemiring S] [SetLike subS S] [SubsemiringClass subS S] {p : MvPolynomial σ S} {s : subS} (hs : ∀ i ∈ MvPolynomial.support p, MvPolynomial.coeff i p ∈ s) {v : σ → S} (hv : ∀ (i : σ), v i ∈ s) : (MvPolynomial.eval v : MvPolynomial σ S → S) p ∈ s := by
  apply _root_.MvPolynomial.eval_mem <;> assumption

theorem CompatibilityTheory.MvPolynomial.homogeneousComponent_apply.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] (n : ℕ) (φ : MvPolynomial σ R) : (MvPolynomial.homogeneousComponent n : MvPolynomial σ R → MvPolynomial σ R) φ = ∑ d ∈ MvPolynomial.support φ with (Finsupp.degree : (σ →₀ ℕ) → ℕ) d = n, (MvPolynomial.monomial d : R → MvPolynomial σ R) (MvPolynomial.coeff d φ) := by
  apply _root_.MvPolynomial.homogeneousComponent_apply <;> assumption

theorem CompatibilityTheory.MvPolynomial.irreducible_of_totalDegree_eq_one.{u_1, u_2} {n : Type u_1} {R : Type u_2} [CommRing R] [IsDomain R] {p : MvPolynomial n R} (hp : MvPolynomial.totalDegree p = (1 : ℕ)) (hp' : ∀ (x : R), (∀ (i : n →₀ ℕ), x ∣ MvPolynomial.coeff i p) → IsUnit x) : Irreducible p := by
  apply _root_.MvPolynomial.irreducible_of_totalDegree_eq_one <;> assumption

theorem CompatibilityTheory.MvPolynomial.mem_coeffsIn.{u_2, u_3, u_4} {R : Type u_2} {S : Type u_3} {σ : Type u_4} [CommSemiring R] [CommSemiring S] [Module R S] {M : Submodule R S} {p : MvPolynomial σ S} : p ∈ MvPolynomial.coeffsIn σ M ↔ ∀ (i : σ →₀ ℕ), MvPolynomial.coeff i p ∈ M := by
  apply _root_.MvPolynomial.mem_coeffsIn <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.mem_support_iff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} {m : σ →₀ ℕ} : m ∈ MvPolynomial.support p ↔ MvPolynomial.coeff m p ≠ (0 : R) := by
  apply _root_.MvPolynomial.mem_support_iff <;> assumption

theorem CompatibilityTheory.MvPolynomial.optionEquivLeft_coeff_some_coeff_none.{u, v} (R : Type u) (S₁ : Type v) [CommSemiring R] (n : Option S₁ →₀ ℕ) (f : MvPolynomial (Option S₁) R) : MvPolynomial.coeff (Finsupp.some n) (Polynomial.coeff ((MvPolynomial.optionEquivLeft R S₁ : MvPolynomial (Option S₁) R → Polynomial (MvPolynomial S₁ R)) f) ((n : Option S₁ → ℕ) Option.none)) = MvPolynomial.coeff n f := by
  apply _root_.MvPolynomial.optionEquivLeft_coeff_some_coeff_none <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.support_sum_monomial_coeff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (p : MvPolynomial σ R) : ∑ v ∈ MvPolynomial.support p, (MvPolynomial.monomial v : R → MvPolynomial σ R) (MvPolynomial.coeff v p) = p := by
  apply _root_.MvPolynomial.support_sum_monomial_coeff <;> assumption

theorem CompatibilityTheory.MvPolynomial.vars_eq_empty_iff_eq_C.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} : MvPolynomial.vars p = ∅ ↔ p = (MvPolynomial.C : R → MvPolynomial σ R) (MvPolynomial.coeff (0 : σ →₀ ℕ) p) := by
  apply _root_.MvPolynomial.vars_eq_empty_iff_eq_C <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_truncFinset_mul_truncFinset_eq_coeff_mul.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] {s : Finset (σ →₀ ℕ)} (hs : IsLowerSet (↑s : Set (σ →₀ ℕ))) {x : σ →₀ ℕ} (f g : MvPowerSeries σ R) (hx : x ∈ s) : MvPolynomial.coeff x ((MvPowerSeries.truncFinset R s : MvPowerSeries σ R → MvPolynomial σ R) f * (MvPowerSeries.truncFinset R s : MvPowerSeries σ R → MvPolynomial σ R) g) = (MvPowerSeries.coeff x : MvPowerSeries σ R → R) (f * g) := by
  apply _root_.MvPowerSeries.coeff_truncFinset_mul_truncFinset_eq_coeff_mul <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_trunc'_mul_trunc'_eq_coeff_mul₂.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [DecidableEq σ] [CommSemiring R] (n₁ n₂ : σ →₀ ℕ) (f g : MvPowerSeries σ R) {m : σ →₀ ℕ} (h₁ : m ≤ n₁) (h₂ : m ≤ n₂) : MvPolynomial.coeff m ((MvPowerSeries.trunc' R n₁ : MvPowerSeries σ R → MvPolynomial σ R) f * (MvPowerSeries.trunc' R n₂ : MvPowerSeries σ R → MvPolynomial σ R) g) = (MvPowerSeries.coeff m : MvPowerSeries σ R → R) (f * g) := by
  apply _root_.MvPowerSeries.coeff_trunc'_mul_trunc'_eq_coeff_mul₂ <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul.{u_1, u_2} {σ : Type u_1} {R : Type u_2} {n : ℕ} [Finite σ] [CommSemiring R] (p q : MvPowerSeries σ R) {x : σ →₀ ℕ} (hx : (Finsupp.degree : (σ →₀ ℕ) → ℕ) x < n) : MvPolynomial.coeff x ((MvPowerSeries.truncTotal n : MvPowerSeries σ R → MvPolynomial σ R) p * (MvPowerSeries.truncTotal n : MvPowerSeries σ R → MvPolynomial σ R) q) = (MvPowerSeries.coeff x : MvPowerSeries σ R → R) (p * q) := by
  apply _root_.MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul <;> assumption

@[simp 1100] theorem CompatibilityTheory.FirstOrder.Ring.MvPolynomialSupportLEEquiv_symm_apply_coeff.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} {R : Type u_3} [DecidableEq κ] [CommRing R] [DecidableEq R] (p : ι → MvPolynomial κ R) : ((Equiv.symm (FirstOrder.Ring.mvPolynomialSupportLEEquiv fun (i : ι) => MvPolynomial.support (p i)) : ((i : ι) × ↥(MvPolynomial.support (p i)) → R) → { p_1 : ι → MvPolynomial κ R // ∀ (i : ι), MvPolynomial.support (p_1 i) ⊆ MvPolynomial.support (p i) }) fun (i : (i : ι) × ↥(MvPolynomial.support (p i))) => MvPolynomial.coeff (↑(Sigma.snd i) : κ →₀ ℕ) (p (Sigma.fst i))) = (⟨p, fun (x : ι) => Finset.Subset.refl (MvPolynomial.support (p x))⟩ : { p_1 : ι → MvPolynomial κ R // ∀ (i : ι), MvPolynomial.support (p_1 i) ⊆ MvPolynomial.support (p i) }) := by
  apply _root_.FirstOrder.Ring.MvPolynomialSupportLEEquiv_symm_apply_coeff <;> assumption

theorem CompatibilityTheory.IsNonarchimedean.eval_mvPolynomial_le.{u_4, u_5} {K : Type u_4} [Field K] {ι : Type u_5} [Finite ι] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean (⇑v : K → ℝ)) {p : MvPolynomial ι K} {N : ℕ} (hp : MvPolynomial.IsHomogeneous p N) (x : ι → K) : (v : K → ℝ) ((MvPolynomial.eval x : MvPolynomial ι K → K) p) ≤ (⨆ (s : ↥(MvPolynomial.support p)), (v : K → ℝ) (MvPolynomial.coeff (↑s : ι →₀ ℕ) p)) * (⨆ (i : ι), (v : K → ℝ) (x i)) ^ N := by
  apply _root_.IsNonarchimedean.eval_mvPolynomial_le <;> assumption

theorem CompatibilityTheory.MvPolynomial.as_sum.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (p : MvPolynomial σ R) : p = ∑ v ∈ MvPolynomial.support p, (MvPolynomial.monomial v : R → MvPolynomial σ R) (MvPolynomial.coeff v p) := by
  apply _root_.MvPolynomial.as_sum <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_add.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) (p q : MvPolynomial σ R) : MvPolynomial.coeff m (p + q) = MvPolynomial.coeff m p + MvPolynomial.coeff m q := by
  apply _root_.MvPolynomial.coeff_add <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_C.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (m : σ →₀ ℕ) (a : R) : MvPolynomial.coeff m ((MvPolynomial.C : R → MvPolynomial σ R) a) = if (0 : σ →₀ ℕ) = m then a else (0 : R) := by
  apply _root_.MvPolynomial.coeff_C <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_divMonomial.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] (s : σ →₀ ℕ) (x : MvPolynomial σ R) (s' : σ →₀ ℕ) : MvPolynomial.coeff s' (MvPolynomial.divMonomial x s) = MvPolynomial.coeff (s + s') x := by
  apply _root_.MvPolynomial.coeff_divMonomial <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_expand_zero.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] (p : ℕ) (hp : p ≠ (0 : ℕ)) (φ : MvPolynomial σ R) : MvPolynomial.coeff (0 : σ →₀ ℕ) ((MvPolynomial.expand p : MvPolynomial σ R → MvPolynomial σ R) φ) = MvPolynomial.coeff (0 : σ →₀ ℕ) φ := by
  apply _root_.MvPolynomial.coeff_expand_zero <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_map.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1} [CommSemiring R] [CommSemiring S₁] (f : R →+* S₁) (p : MvPolynomial σ R) (m : σ →₀ ℕ) : MvPolynomial.coeff m ((MvPolynomial.map f : MvPolynomial σ R → MvPolynomial σ S₁) p) = (f : R → S₁) (MvPolynomial.coeff m p) := by
  apply _root_.MvPolynomial.coeff_map <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_monomial.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) : MvPolynomial.coeff m ((MvPolynomial.monomial n : R → MvPolynomial σ R) a) = if n = m then a else (0 : R) := by
  apply _root_.MvPolynomial.coeff_monomial <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_mul_monomial'.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m s : σ →₀ ℕ) (r : R) (p : MvPolynomial σ R) : MvPolynomial.coeff m (p * (MvPolynomial.monomial s : R → MvPolynomial σ R) r) = if s ≤ m then MvPolynomial.coeff (m - s) p * r else (0 : R) := by
  apply _root_.MvPolynomial.coeff_mul_monomial' <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_pderiv.{u, v} {R : Type u} {σ : Type v} [CommSemiring R] {i : σ} (p : MvPolynomial σ R) (m : σ →₀ ℕ) : MvPolynomial.coeff m ((MvPolynomial.pderiv i : MvPolynomial σ R → MvPolynomial σ R) p) = MvPolynomial.coeff (m + fun₀ | i => (1 : ℕ)) p * ((↑((m : σ → ℕ) i) : R) + (1 : R)) := by
  apply _root_.MvPolynomial.coeff_pderiv <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_rename_ne_zero.{u_1, u_2, u_4} {σ : Type u_1} {τ : Type u_2} {R : Type u_4} [CommSemiring R] (f : σ → τ) (φ : MvPolynomial σ R) (d : τ →₀ ℕ) (h : MvPolynomial.coeff d ((MvPolynomial.rename f : MvPolynomial σ R → MvPolynomial τ R) φ) ≠ (0 : R)) : ∃ (u : σ →₀ ℕ), Finsupp.mapDomain f u = d ∧ MvPolynomial.coeff u φ ≠ (0 : R) := by
  apply _root_.MvPolynomial.coeff_rename_ne_zero <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_smul.{u, u_1, u_2} {R : Type u} {σ : Type u_1} [CommSemiring R] {S₁ : Type u_2} [SMulZeroClass S₁ R] (m : σ →₀ ℕ) (C : S₁) (p : MvPolynomial σ R) : MvPolynomial.coeff m (C • p) = C • MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeff_smul <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_sum_X_pow_of_fintype.{u_1, u_2} {R : Type u_1} {σ : Type u_2} [CommSemiring R] [Fintype σ] (d : σ →₀ ℕ) (n : ℕ) : MvPolynomial.coeff d ((∑ i : σ, MvPolynomial.X i) ^ n) = (↑(if (Finsupp.sum d fun (x : σ) (m : ℕ) => m) = n then Finsupp.multinomial d else (0 : ℕ)) : R) := by
  apply _root_.MvPolynomial.coeff_sum_X_pow_of_fintype <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_X.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (i : σ) (m : σ →₀ ℕ) : MvPolynomial.coeff m (MvPolynomial.X i) = if (fun₀ | i => (1 : ℕ)) = m then (1 : R) else (0 : R) := by
  apply _root_.MvPolynomial.coeff_X <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_X_same.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (i : σ) : MvPolynomial.coeff (fun₀ | i => (1 : ℕ)) (MvPolynomial.X i) = (1 : R) := by
  apply _root_.MvPolynomial.coeff_X_same <;> assumption

theorem CompatibilityTheory.MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero.{u_1, u_2} {R : Type u_1} [CommRing R] {σ : Type u_2} [Finite σ] [IsDomain R] (f : MvPolynomial σ R) (t : σ →₀ ℕ) (ht : MvPolynomial.coeff t f ≠ (0 : R)) (ht' : MvPolynomial.totalDegree f = (Finsupp.degree : (σ →₀ ℕ) → ℕ) t) (S : σ → Finset R) (htS : ∀ (i : σ), (t : σ → ℕ) i < Finset.card (S i)) : ∃ (s : σ → R), (∀ (i : σ), s i ∈ S i) ∧ (MvPolynomial.eval s : MvPolynomial σ R → R) f ≠ (0 : R) := by
  apply _root_.MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero <;> assumption

theorem CompatibilityTheory.MvPolynomial.eq_monomial_of_support_subset_singleton.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {φ : MvPolynomial σ R} {d₀ : σ →₀ ℕ} (h : ∀ d ∈ MvPolynomial.support φ, d = d₀) : φ = (MvPolynomial.monomial d₀ : R → MvPolynomial σ R) (MvPolynomial.coeff d₀ φ) := by
  apply _root_.MvPolynomial.eq_monomial_of_support_subset_singleton <;> assumption

theorem CompatibilityTheory.MvPolynomial.eval₂Hom_eq_zero.{u, w, u_1} {R : Type u} {S₂ : Type w} {σ : Type u_1} [CommSemiring R] [CommSemiring S₂] (f : R →+* S₂) (g : σ → S₂) (φ : MvPolynomial σ R) (h : ∀ (d : σ →₀ ℕ), MvPolynomial.coeff d φ ≠ (0 : R) → ∃ i ∈ Finsupp.support d, g i = (0 : S₂)) : (MvPolynomial.eval₂Hom f g : MvPolynomial σ R → S₂) φ = (0 : S₂) := by
  apply _root_.MvPolynomial.eval₂Hom_eq_zero <;> assumption

theorem CompatibilityTheory.MvPolynomial.exists_coeff_ne_zero.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} (h : p ≠ (0 : MvPolynomial σ R)) : ∃ (d : σ →₀ ℕ), MvPolynomial.coeff d p ≠ (0 : R) := by
  apply _root_.MvPolynomial.exists_coeff_ne_zero <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.homogeneousComponent_zero.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] (φ : MvPolynomial σ R) : (MvPolynomial.homogeneousComponent (0 : ℕ) : MvPolynomial σ R → MvPolynomial σ R) φ = (MvPolynomial.C : R → MvPolynomial σ R) (MvPolynomial.coeff (0 : σ →₀ ℕ) φ) := by
  apply _root_.MvPolynomial.homogeneousComponent_zero <;> assumption

theorem CompatibilityTheory.MvPolynomial.isEmptyRingEquiv_eq_coeff_zero.{u, u_1} (R : Type u) {σ : Type u_1} [CommSemiring R] [IsEmpty σ] {x : MvPolynomial σ R} : (MvPolynomial.isEmptyRingEquiv R σ : MvPolynomial σ R → R) x = MvPolynomial.coeff (0 : σ →₀ ℕ) x := by
  apply _root_.MvPolynomial.isEmptyRingEquiv_eq_coeff_zero <;> assumption

theorem CompatibilityTheory.MvPolynomial.isNilpotent_iff.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommRing R] {P : MvPolynomial σ R} : IsNilpotent P ↔ ∀ (i : σ →₀ ℕ), IsNilpotent (MvPolynomial.coeff i P) := by
  apply _root_.MvPolynomial.isNilpotent_iff <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.lcoeff_apply.{u, u_1} (R : Type u) {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) (p : MvPolynomial σ R) : (MvPolynomial.lcoeff R m : MvPolynomial σ R → R) p = MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.lcoeff_apply <;> assumption

theorem CompatibilityTheory.MvPolynomial.mem_degrees.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} {i : σ} : i ∈ MvPolynomial.degrees p ↔ ∃ (d : σ →₀ ℕ), MvPolynomial.coeff d p ≠ (0 : R) ∧ i ∈ Finsupp.support d := by
  apply _root_.MvPolynomial.mem_degrees <;> assumption

theorem CompatibilityTheory.MvPolynomial.mem_map_C_iff.{u, v} {R : Type u} {σ : Type v} [CommRing R] {I : Ideal R} {f : MvPolynomial σ R} : f ∈ Ideal.map MvPolynomial.C I ↔ ∀ (m : σ →₀ ℕ), MvPolynomial.coeff m f ∈ I := by
  apply _root_.MvPolynomial.mem_map_C_iff <;> assumption

theorem CompatibilityTheory.MvPolynomial.ne_zero_iff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} : p ≠ (0 : MvPolynomial σ R) ↔ ∃ (d : σ →₀ ℕ), MvPolynomial.coeff d p ≠ (0 : R) := by
  apply _root_.MvPolynomial.ne_zero_iff <;> assumption

theorem CompatibilityTheory.MvPolynomial.weightedHomogeneousComponent_apply.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2} [CommSemiring R] {σ : Type u_3} [AddCommMonoid M] {w : σ → M} (n : M) (φ : MvPolynomial σ R) [DecidableEq M] : (MvPolynomial.weightedHomogeneousComponent w n : MvPolynomial σ R → MvPolynomial σ R) φ = ∑ d ∈ MvPolynomial.support φ with (Finsupp.weight w : (σ →₀ ℕ) → M) d = n, (MvPolynomial.monomial d : R → MvPolynomial σ R) (MvPolynomial.coeff d φ) := by
  apply _root_.MvPolynomial.weightedHomogeneousComponent_apply <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_trunc.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [DecidableEq σ] [CommSemiring R] (m n : σ →₀ ℕ) (φ : MvPowerSeries σ R) : MvPolynomial.coeff m ((MvPowerSeries.trunc R n : MvPowerSeries σ R → MvPolynomial σ R) φ) = if m < n then (MvPowerSeries.coeff m : MvPowerSeries σ R → R) φ else (0 : R) := by
  apply _root_.MvPowerSeries.coeff_trunc <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_truncFinset_mul_truncFinset_eq_coeff_mul₂.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] {s t : Finset (σ →₀ ℕ)} (hs : IsLowerSet (↑s : Set (σ →₀ ℕ))) (ht : IsLowerSet (↑t : Set (σ →₀ ℕ))) {x : σ →₀ ℕ} (f g : MvPowerSeries σ R) (hxs : x ∈ s) (hxt : x ∈ t) : MvPolynomial.coeff x ((MvPowerSeries.truncFinset R s : MvPowerSeries σ R → MvPolynomial σ R) f * (MvPowerSeries.truncFinset R t : MvPowerSeries σ R → MvPolynomial σ R) g) = (MvPowerSeries.coeff x : MvPowerSeries σ R → R) (f * g) := by
  apply _root_.MvPowerSeries.coeff_truncFinset_mul_truncFinset_eq_coeff_mul₂ <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_trunc_mul_trunc_eq_coeff_mul₂.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [DecidableEq σ] [CommSemiring R] (n₁ n₂ : σ →₀ ℕ) (f g : MvPowerSeries σ R) {m : σ →₀ ℕ} (h₁ : m < n₁) (h₂ : m < n₂) : MvPolynomial.coeff m ((MvPowerSeries.trunc R n₁ : MvPowerSeries σ R → MvPolynomial σ R) f * (MvPowerSeries.trunc R n₂ : MvPowerSeries σ R → MvPolynomial σ R) g) = (MvPowerSeries.coeff m : MvPowerSeries σ R → R) (f * g) := by
  apply _root_.MvPowerSeries.coeff_trunc_mul_trunc_eq_coeff_mul₂ <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_truncTotal_pow.{u_1, u_2} {σ : Type u_1} {R : Type u_2} {n m : ℕ} [Finite σ] [CommSemiring R] (p : MvPowerSeries σ R) {x : σ →₀ ℕ} (h : (Finsupp.degree : (σ →₀ ℕ) → ℕ) x < n) : MvPolynomial.coeff x ((MvPowerSeries.truncTotal n : MvPowerSeries σ R → MvPolynomial σ R) p ^ m) = (MvPowerSeries.coeff x : MvPowerSeries σ R → R) (p ^ m) := by
  apply _root_.MvPowerSeries.coeff_truncTotal_pow <;> assumption

theorem CompatibilityTheory.PowerSeries.derivative_inv'.{u_1} {R : Type u_1} [Field R] (f : PowerSeries R) : (PowerSeries.derivative R : PowerSeries R → PowerSeries R) f⁻¹ = -f⁻¹ ^ (2 : ℕ) * (PowerSeries.derivative R : PowerSeries R → PowerSeries R) f := by
  apply _root_.PowerSeries.derivative_inv' <;> assumption

theorem CompatibilityTheory.FirstOrder.Ring.mvPolynomial_zeroLocus_definable.{u_1, u_2} {ι : Type u_1} {K : Type u_2} [Field K] [FirstOrder.Ring.CompatibleRing K] (S : Finset (MvPolynomial ι K)) : Set.Definable (⋃ p ∈ S, (fun (m : ι →₀ ℕ) => MvPolynomial.coeff m p) '' (↑(MvPolynomial.support p) : Set (ι →₀ ℕ))) FirstOrder.Language.ring (MvPolynomial.zeroLocus K (Ideal.span (↑S : Set (MvPolynomial ι K)))) := by
  apply _root_.FirstOrder.Ring.mvPolynomial_zeroLocus_definable <;> assumption

theorem CompatibilityTheory.MvPolynomial.C_dvd_iff_dvd_coeff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (r : R) (φ : MvPolynomial σ R) : (MvPolynomial.C : R → MvPolynomial σ R) r ∣ φ ↔ ∀ (i : σ →₀ ℕ), r ∣ MvPolynomial.coeff i φ := by
  apply _root_.MvPolynomial.C_dvd_iff_dvd_coeff <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_addMonoidAlgebraMap.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1} [CommSemiring R] [CommSemiring S₁] (g : S₁ →+ R) (φ : MvPolynomial σ S₁) (m : σ →₀ ℕ) : MvPolynomial.coeff m (AddMonoidAlgebra.map g φ) = (g : S₁ → R) (MvPolynomial.coeff m φ) := by
  apply _root_.MvPolynomial.coeff_addMonoidAlgebraMap <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_C_mul.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) : MvPolynomial.coeff m ((MvPolynomial.C : R → MvPolynomial σ R) a * p) = a * MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeff_C_mul <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_eq_zero_of_totalDegree_lt.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {f : MvPolynomial σ R} {d : σ →₀ ℕ} (h : MvPolynomial.totalDegree f < ∑ i ∈ Finsupp.support d, (d : σ → ℕ) i) : MvPolynomial.coeff d f = (0 : R) := by
  apply _root_.MvPolynomial.coeff_eq_zero_of_totalDegree_lt <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] (n : ℕ) (φ : MvPolynomial σ R) (d : σ →₀ ℕ) : MvPolynomial.coeff d ((MvPolynomial.homogeneousComponent n : MvPolynomial σ R → MvPolynomial σ R) φ) = if (Finsupp.degree : (σ →₀ ℕ) → ℕ) d = n then MvPolynomial.coeff d φ else (0 : R) := by
  apply _root_.MvPolynomial.coeff_homogeneousComponent <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_mapRange.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1} [CommSemiring R] [CommSemiring S₁] (g : S₁ →+ R) (φ : MvPolynomial σ S₁) (m : σ →₀ ℕ) : MvPolynomial.coeff m (AddMonoidAlgebra.map g φ) = (g : S₁ → R) (MvPolynomial.coeff m φ) := by
  apply _root_.MvPolynomial.coeff_mapRange <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_monomial_mul.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m s : σ →₀ ℕ) (r : R) (p : MvPolynomial σ R) : MvPolynomial.coeff (s + m) ((MvPolynomial.monomial s : R → MvPolynomial σ R) r * p) = r * MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeff_monomial_mul <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_mul_X.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) (s : σ) (p : MvPolynomial σ R) : MvPolynomial.coeff (m + fun₀ | s => (1 : ℕ)) (p * MvPolynomial.X s) = MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeff_mul_X <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_prod_X_pow.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (d : σ →₀ ℕ) (x : σ → ℕ) (s : Finset σ) : MvPolynomial.coeff d (∏ y ∈ s, MvPolynomial.X y ^ x y) = if d = Finsupp.indicator s fun (i : σ) (x_1 : i ∈ s) => x i then (1 : R) else (0 : R) := by
  apply _root_.MvPolynomial.coeff_prod_X_pow <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_rTensorAlgEquiv_monomial_tmul.{u, v, u_1, u_3} {R : Type u} {N : Type v} [CommSemiring R] {σ : Type u_1} {S : Type u_3} [CommSemiring S] [Algebra R S] [CommSemiring N] [Algebra R N] [DecidableEq σ] (e : σ →₀ ℕ) (s : S) (n : N) (d : σ →₀ ℕ) : MvPolynomial.coeff d ((MvPolynomial.rTensorAlgEquiv : TensorProduct R S (MvPolynomial σ N) → MvPolynomial σ (TensorProduct R S N)) (s ⊗ₜ[R] (MvPolynomial.monomial e : N → MvPolynomial σ N) n)) = if e = d then s ⊗ₜ[R] n else (0 : TensorProduct R S N) := by
  apply _root_.MvPolynomial.coeff_rTensorAlgEquiv_monomial_tmul <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_sub.{u, u_1} {R : Type u} (σ : Type u_1) [CommRing R] (m : σ →₀ ℕ) (p q : MvPolynomial σ R) : MvPolynomial.coeff m (p - q) = MvPolynomial.coeff m p - MvPolynomial.coeff m q := by
  apply _root_.MvPolynomial.coeff_sub <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_X'.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (i : σ) (m : σ →₀ ℕ) : MvPolynomial.coeff m (MvPolynomial.X i) = if (fun₀ | i => (1 : ℕ)) = m then (1 : R) else (0 : R) := by
  apply _root_.MvPolynomial.coeff_X' <;> assumption

theorem CompatibilityTheory.MvPolynomial.eq_zero_iff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} : p = (0 : MvPolynomial σ R) ↔ ∀ (d : σ →₀ ℕ), MvPolynomial.coeff d p = (0 : R) := by
  apply _root_.MvPolynomial.eq_zero_iff <;> assumption

theorem CompatibilityTheory.MvPolynomial.eval₂_mem.{u, u_1, u_2, u_3} {R : Type u} {σ : Type u_1} [CommSemiring R] {S : Type u_2} {subS : Type u_3} [CommSemiring S] [SetLike subS S] [SubsemiringClass subS S] {f : R →+* S} {p : MvPolynomial σ R} {s : subS} (hs : ∀ i ∈ MvPolynomial.support p, (f : R → S) (MvPolynomial.coeff i p) ∈ s) {v : σ → S} (hv : ∀ (i : σ), v i ∈ s) : MvPolynomial.eval₂ f v p ∈ s := by
  apply _root_.MvPolynomial.eval₂_mem <;> assumption

theorem CompatibilityTheory.MvPolynomial.ext.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (p q : MvPolynomial σ R) : (∀ (m : σ →₀ ℕ), MvPolynomial.coeff m p = MvPolynomial.coeff m q) → p = q := by
  apply _root_.MvPolynomial.ext <;> assumption

theorem CompatibilityTheory.MvPolynomial.image_comap_C_basicOpen.{u_1, u_2} {R : Type u_2} [CommRing R] {σ : Type u_1} (f : MvPolynomial σ R) : PrimeSpectrum.comap MvPolynomial.C '' (↑(PrimeSpectrum.basicOpen f) : Set (PrimeSpectrum (MvPolynomial σ R))) = (PrimeSpectrum.zeroLocus (Set.range fun (m : σ →₀ ℕ) => MvPolynomial.coeff m f))ᶜ := by
  apply _root_.MvPolynomial.image_comap_C_basicOpen <;> assumption

theorem CompatibilityTheory.MvPolynomial.IsHomogeneous.coeff_eq_zero.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] {φ : MvPolynomial σ R} {n : ℕ} (hφ : MvPolynomial.IsHomogeneous φ n) {d : σ →₀ ℕ} (hd : (Finsupp.degree : (σ →₀ ℕ) → ℕ) d ≠ n) : MvPolynomial.coeff d φ = (0 : R) := by
  apply _root_.MvPolynomial.IsHomogeneous.coeff_eq_zero <;> assumption

theorem CompatibilityTheory.MvPolynomial.isUnit_iff.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommRing R] {P : MvPolynomial σ R} : IsUnit P ↔ IsUnit (MvPolynomial.coeff (0 : σ →₀ ℕ) P) ∧ ∀ (i : σ →₀ ℕ), i ≠ (0 : σ →₀ ℕ) → IsNilpotent (MvPolynomial.coeff i P) := by
  apply _root_.MvPolynomial.isUnit_iff <;> assumption

theorem CompatibilityTheory.MvPolynomial.leadingCoeff_toLex.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} [LinearOrder σ] : AddMonoidAlgebra.leadingCoeff (⇑toLex : (σ →₀ ℕ) → Lex (σ →₀ ℕ)) p = MvPolynomial.coeff ((ofLex : Lex (σ →₀ ℕ) → σ →₀ ℕ) (AddMonoidAlgebra.supDegree (⇑toLex : (σ →₀ ℕ) → Lex (σ →₀ ℕ)) p)) p := by
  apply _root_.MvPolynomial.leadingCoeff_toLex <;> assumption

theorem CompatibilityTheory.MvPolynomial.mem_ideal_of_coeff_mem_ideal.{u, v} {R : Type u} {σ : Type v} [CommRing R] (I : Ideal (MvPolynomial σ R)) (p : MvPolynomial σ R) (hcoe : ∀ (m : σ →₀ ℕ), MvPolynomial.coeff m p ∈ Ideal.comap MvPolynomial.C I) : p ∈ I := by
  apply _root_.MvPolynomial.mem_ideal_of_coeff_mem_ideal <;> assumption

theorem CompatibilityTheory.MvPolynomial.mem_pow_idealOfVars_iff'.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] (n : ℕ) (p : MvPolynomial σ R) : p ∈ MvPolynomial.idealOfVars σ R ^ n ↔ ∀ (x : σ →₀ ℕ), (Finsupp.degree : (σ →₀ ℕ) → ℕ) x < n → MvPolynomial.coeff x p = (0 : R) := by
  apply _root_.MvPolynomial.mem_pow_idealOfVars_iff' <;> assumption

theorem CompatibilityTheory.MvPolynomial.notMem_support_iff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} {m : σ →₀ ℕ} : m ∉ MvPolynomial.support p ↔ MvPolynomial.coeff m p = (0 : R) := by
  apply _root_.MvPolynomial.notMem_support_iff <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.weightedHomogeneousComponent_zero.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2} [CommSemiring R] {σ : Type u_3} [AddCommMonoid M] [PartialOrder M] {w : σ → M} (φ : MvPolynomial σ R) [CanonicallyOrderedAdd M] [IsAddTorsionFree M] (hw : ∀ (i : σ), w i ≠ (0 : M)) : (MvPolynomial.weightedHomogeneousComponent w (0 : M) : MvPolynomial σ R → MvPolynomial σ R) φ = (MvPolynomial.C : R → MvPolynomial σ R) (MvPolynomial.coeff (0 : σ →₀ ℕ) φ) := by
  apply _root_.MvPolynomial.weightedHomogeneousComponent_zero <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_trunc'.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [DecidableEq σ] [CommSemiring R] (m n : σ →₀ ℕ) (φ : MvPowerSeries σ R) : MvPolynomial.coeff m ((MvPowerSeries.trunc' R n : MvPowerSeries σ R → MvPolynomial σ R) φ) = if m ≤ n then (MvPowerSeries.coeff m : MvPowerSeries σ R → R) φ else (0 : R) := by
  apply _root_.MvPowerSeries.coeff_trunc' <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_truncFinset_of_mem.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] {s : Finset (σ →₀ ℕ)} {x : σ →₀ ℕ} (p : MvPowerSeries σ R) (h : x ∈ s) : MvPolynomial.coeff x ((MvPowerSeries.truncFinset R s : MvPowerSeries σ R → MvPolynomial σ R) p) = (MvPowerSeries.coeff x : MvPowerSeries σ R → R) p := by
  apply _root_.MvPowerSeries.coeff_truncFinset_of_mem <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_truncTotal.{u_1, u_2} {σ : Type u_1} {R : Type u_2} {n : ℕ} [Finite σ] [CommSemiring R] (p : MvPowerSeries σ R) {x : σ →₀ ℕ} (h : (Finsupp.degree : (σ →₀ ℕ) → ℕ) x < n) : MvPolynomial.coeff x ((MvPowerSeries.truncTotal n : MvPowerSeries σ R → MvPolynomial σ R) p) = (MvPowerSeries.coeff x : MvPowerSeries σ R → R) p := by
  apply _root_.MvPowerSeries.coeff_truncTotal <;> assumption

theorem CompatibilityTheory.PowerSeries.deriv_log.{u_1} {A : Type u_1} [CommRing A] [Algebra ℚ A] : (PowerSeries.derivative A : PowerSeries A → PowerSeries A) (PowerSeries.log A) = PowerSeries.mk fun (n : ℕ) => (Algebra.algebraMap ℚ A : ℚ → A) ((-1 : ℚ) ^ n) := by
  intros; simpa using _root_.PowerSeries.deriv_log ..

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coe_coeffsIn.{u_2, u_3, u_4} {R : Type u_2} {S : Type u_3} (σ : Type u_4) [CommSemiring R] [CommSemiring S] [Module R S] (M : Submodule R S) : (↑(MvPolynomial.coeffsIn σ M) : Set (MvPolynomial σ S)) = {p : MvPolynomial σ S | ∀ (i : σ →₀ ℕ), MvPolynomial.coeff i p ∈ M} := by
  apply _root_.MvPolynomial.coe_coeffsIn <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeffAddMonoidHom_apply.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) (p : MvPolynomial σ R) : (MvPolynomial.coeffAddMonoidHom m : MvPolynomial σ R → R) p = MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeffAddMonoidHom_apply <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_coe.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] (φ : MvPolynomial σ R) (n : σ →₀ ℕ) : (MvPowerSeries.coeff n : MvPowerSeries σ R → R) (↑φ : MvPowerSeries σ R) = MvPolynomial.coeff n φ := by
  apply _root_.MvPolynomial.coeff_coe <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_killCompl.{u_1, u_2, u_4} {σ : Type u_1} {τ : Type u_2} {R : Type u_4} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f) {p : MvPolynomial τ R} {s : σ →₀ ℕ} : MvPolynomial.coeff s ((MvPolynomial.killCompl hf : MvPolynomial τ R → MvPolynomial σ R) p) = MvPolynomial.coeff (Finsupp.mapDomain f s) p := by
  apply _root_.MvPolynomial.coeff_killCompl <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_mem_coeffs.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} (m : σ →₀ ℕ) (h : MvPolynomial.coeff m p ≠ (0 : R)) : MvPolynomial.coeff m p ∈ MvPolynomial.coeffs p := by
  apply _root_.MvPolynomial.coeff_mem_coeffs <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_monomial_mul'.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m s : σ →₀ ℕ) (r : R) (p : MvPolynomial σ R) : MvPolynomial.coeff m ((MvPolynomial.monomial s : R → MvPolynomial σ R) r * p) = if s ≤ m then r * MvPolynomial.coeff (m - s) p else (0 : R) := by
  apply _root_.MvPolynomial.coeff_monomial_mul' <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_mul_X'.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (m : σ →₀ ℕ) (s : σ) (p : MvPolynomial σ R) : MvPolynomial.coeff m (p * MvPolynomial.X s) = if s ∈ Finsupp.support m then MvPolynomial.coeff (m - fun₀ | s => (1 : ℕ)) p else (0 : R) := by
  apply _root_.MvPolynomial.coeff_mul_X' <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_rename_embDomain.{u_1, u_2, u_4} {σ : Type u_1} {τ : Type u_2} {R : Type u_4} [CommSemiring R] (f : σ ↪ τ) (φ : MvPolynomial σ R) (d : σ →₀ ℕ) : MvPolynomial.coeff (Finsupp.embDomain f d) ((MvPolynomial.rename (⇑f : σ → τ) : MvPolynomial σ R → MvPolynomial τ R) φ) = MvPolynomial.coeff d φ := by
  apply _root_.MvPolynomial.coeff_rename_embDomain <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_rTensorAlgEquiv_tmul.{u, v, u_1, u_3} {R : Type u} {N : Type v} [CommSemiring R] {σ : Type u_1} {S : Type u_3} [CommSemiring S] [Algebra R S] [CommSemiring N] [Algebra R N] (s : S) (p : MvPolynomial σ N) (d : σ →₀ ℕ) : MvPolynomial.coeff d ((MvPolynomial.rTensorAlgEquiv : TensorProduct R S (MvPolynomial σ N) → MvPolynomial σ (TensorProduct R S N)) (s ⊗ₜ[R] p)) = s ⊗ₜ[R] MvPolynomial.coeff d p := by
  apply _root_.MvPolynomial.coeff_rTensorAlgEquiv_tmul <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_sum.{u, u_1, u_2} {R : Type u} {σ : Type u_1} [CommSemiring R] {X : Type u_2} (s : Finset X) (f : X → MvPolynomial σ R) (m : σ →₀ ℕ) : MvPolynomial.coeff m (∑ x ∈ s, f x) = ∑ x ∈ s, MvPolynomial.coeff m (f x) := by
  apply _root_.MvPolynomial.coeff_sum <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_uniqueAlgEquiv.{u, u_1} (R : Type u) {σ : Type u_1} [CommSemiring R] [Unique σ] (P : MvPolynomial σ R) (n : ℕ) : Polynomial.coeff ((MvPolynomial.uniqueAlgEquiv R σ : MvPolynomial σ R → Polynomial R) P) n = MvPolynomial.coeff (fun₀ | Inhabited.default => n) P := by
  apply _root_.MvPolynomial.coeff_uniqueAlgEquiv <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_X_mul.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (m : σ →₀ ℕ) (s : σ) (p : MvPolynomial σ R) : MvPolynomial.coeff ((fun₀ | s => (1 : ℕ)) + m) (MvPolynomial.X s * p) = MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeff_X_mul <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_zero_C.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (a : R) : MvPolynomial.coeff (0 : σ →₀ ℕ) ((MvPolynomial.C : R → MvPolynomial σ R) a) = a := by
  apply _root_.MvPolynomial.coeff_zero_C <;> assumption

theorem CompatibilityTheory.MvPolynomial.eval₂_congr.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1} [CommSemiring R] [CommSemiring S₁] {p : MvPolynomial σ R} (f : R →+* S₁) (g₁ g₂ : σ → S₁) (h : ∀ {i : σ} {c : σ →₀ ℕ}, i ∈ Finsupp.support c → MvPolynomial.coeff c p ≠ (0 : R) → g₁ i = g₂ i) : MvPolynomial.eval₂ f g₁ p = MvPolynomial.eval₂ f g₂ p := by
  apply _root_.MvPolynomial.eval₂_congr <;> assumption

theorem CompatibilityTheory.MvPolynomial.eval_eq.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] (X : σ → R) (f : MvPolynomial σ R) : (MvPolynomial.eval X : MvPolynomial σ R → R) f = ∑ d ∈ MvPolynomial.support f, MvPolynomial.coeff d f * ∏ i ∈ Finsupp.support d, X i ^ (d : σ → ℕ) i := by
  apply _root_.MvPolynomial.eval_eq <;> assumption

protected theorem CompatibilityTheory.MvPolynomial.ext_iff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p q : MvPolynomial σ R} : p = q ↔ ∀ (m : σ →₀ ℕ), MvPolynomial.coeff m p = MvPolynomial.coeff m q := by
  apply _root_.MvPolynomial.ext_iff <;> assumption

theorem CompatibilityTheory.MvPolynomial.isUnit_iff_totalDegree_of_isReduced.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommRing R] {P : MvPolynomial σ R} [IsReduced R] : IsUnit P ↔ IsUnit (MvPolynomial.coeff (0 : σ →₀ ℕ) P) ∧ MvPolynomial.totalDegree P = (0 : ℕ) := by
  apply _root_.MvPolynomial.isUnit_iff_totalDegree_of_isReduced <;> assumption

theorem CompatibilityTheory.MvPolynomial.map_mapRange_eq_iff.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1} [CommSemiring R] [CommSemiring S₁] (f : R →+* S₁) (g : S₁ → R) (hg : g (0 : S₁) = (0 : R)) (φ : MvPolynomial σ S₁) : (MvPolynomial.map f : MvPolynomial σ R → MvPolynomial σ S₁) (AddMonoidAlgebra.ofCoeff (Finsupp.mapRange g hg (AddMonoidAlgebra.coeff φ))) = φ ↔ ∀ (d : σ →₀ ℕ), (f : R → S₁) (g (MvPolynomial.coeff d φ)) = MvPolynomial.coeff d φ := by
  apply _root_.MvPolynomial.map_mapRange_eq_iff <;> assumption

theorem CompatibilityTheory.MvPolynomial.mem_ideal_span_monomial_image_iff_dvd.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] {x : MvPolynomial σ R} {s : Set (σ →₀ ℕ)} : x ∈ Ideal.span ((fun (s : σ →₀ ℕ) => (MvPolynomial.monomial s : R → MvPolynomial σ R) (1 : R)) '' s) ↔ ∀ xi ∈ MvPolynomial.support x, ∃ si ∈ s, (MvPolynomial.monomial si : R → MvPolynomial σ R) (1 : R) ∣ (MvPolynomial.monomial xi : R → MvPolynomial σ R) (MvPolynomial.coeff xi x) := by
  apply _root_.MvPolynomial.mem_ideal_span_monomial_image_iff_dvd <;> assumption

theorem CompatibilityTheory.MvPolynomial.notMem_support_sub_monomial_sub_monomial.{u, u_1} {R : Type u} {σ : Type u_1} [CommRing R] (p : MvPolynomial σ R) (d d' : σ →₀ ℕ) (c : R) (hdd' : d ≠ d') (hc : MvPolynomial.coeff d p = c) : d ∉ MvPolynomial.support (p - ((MvPolynomial.monomial d : R → MvPolynomial σ R) c - (MvPolynomial.monomial d' : R → MvPolynomial σ R) c)) := by
  apply _root_.MvPolynomial.notMem_support_sub_monomial_sub_monomial <;> assumption

theorem CompatibilityTheory.MvPolynomial.sum_def.{u, u_1, u_2} {R : Type u} {σ : Type u_1} [CommSemiring R] {A : Type u_2} [AddCommMonoid A] {p : MvPolynomial σ R} {b : (σ →₀ ℕ) → R → A} : Finsupp.sum (AddMonoidAlgebra.coeff p) b = ∑ m ∈ MvPolynomial.support p, b m (MvPolynomial.coeff m p) := by
  apply _root_.MvPolynomial.sum_def <;> assumption

theorem MvPowerSeries.coeff_mul_eq_coeff_trunc'_mul_trunc'.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [DecidableEq σ] [CommSemiring R] (n : σ →₀ ℕ) (f g : MvPowerSeries σ R) {m : σ →₀ ℕ} (h : m ≤ n) : (MvPowerSeries.coeff m : MvPowerSeries σ R → R) (f * g) = MvPolynomial.coeff m ((MvPowerSeries.trunc' R n : MvPowerSeries σ R → MvPolynomial σ R) f * (MvPowerSeries.trunc' R n : MvPowerSeries σ R → MvPolynomial σ R) g) := by
  intros; simp_all [_root_.MvPowerSeries.coeff_trunc'_mul_trunc'_eq_coeff_mul]

theorem CompatibilityTheory.MvPowerSeries.coeff_truncFinset.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] {s : Finset (σ →₀ ℕ)} [DecidableEq σ] {x : σ →₀ ℕ} (p : MvPowerSeries σ R) : MvPolynomial.coeff x ((MvPowerSeries.truncFinset R s : MvPowerSeries σ R → MvPolynomial σ R) p) = if x ∈ s then (MvPowerSeries.coeff x : MvPowerSeries σ R → R) p else (0 : R) := by
  apply _root_.MvPowerSeries.coeff_truncFinset <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_trunc'_mul_trunc'_eq_coeff_mul.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [DecidableEq σ] [CommSemiring R] (n : σ →₀ ℕ) (f g : MvPowerSeries σ R) {m : σ →₀ ℕ} (h : m ≤ n) : MvPolynomial.coeff m ((MvPowerSeries.trunc' R n : MvPowerSeries σ R → MvPolynomial σ R) f * (MvPowerSeries.trunc' R n : MvPowerSeries σ R → MvPolynomial σ R) g) = (MvPowerSeries.coeff m : MvPowerSeries σ R → R) (f * g) := by
  apply _root_.MvPowerSeries.coeff_trunc'_mul_trunc'_eq_coeff_mul <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_truncTotal_eq_ite.{u_1, u_2} {σ : Type u_1} {R : Type u_2} {n : ℕ} [Finite σ] [CommSemiring R] (p : MvPowerSeries σ R) {x : σ →₀ ℕ} : MvPolynomial.coeff x ((MvPowerSeries.truncTotal n : MvPowerSeries σ R → MvPolynomial σ R) p) = if (Finsupp.degree : (σ →₀ ℕ) → ℕ) x < n then (MvPowerSeries.coeff x : MvPowerSeries σ R → R) p else (0 : R) := by
  apply _root_.MvPowerSeries.coeff_truncTotal_eq_ite <;> assumption

theorem CompatibilityTheory.Polynomial.coeff_homogenize.{u_1} {R : Type u_1} [CommSemiring R] (p : Polynomial R) (n : ℕ) (m : Fin (2 : ℕ) →₀ ℕ) : MvPolynomial.coeff m (Polynomial.homogenize p n) = if (m : Fin (2 : ℕ) → ℕ) (0 : Fin (2 : ℕ)) + (m : Fin (2 : ℕ) → ℕ) (1 : Fin (2 : ℕ)) = n then Polynomial.coeff p ((m : Fin (2 : ℕ) → ℕ) (0 : Fin (2 : ℕ))) else (0 : R) := by
  apply _root_.Polynomial.coeff_homogenize <;> assumption

theorem CompatibilityTheory.MvPolynomial.coe_def.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] (φ : MvPolynomial σ R) : (↑φ : MvPowerSeries σ R) = fun (n : σ →₀ ℕ) => MvPolynomial.coeff n φ := by
  apply _root_.MvPolynomial.coe_def <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_add_pow.{u_1} {R : Type u_1} [CommSemiring R] (d : Fin (2 : ℕ) →₀ ℕ) (n : ℕ) : MvPolynomial.coeff d ((MvPolynomial.X (0 : Fin (2 : ℕ)) + MvPolynomial.X (1 : Fin (2 : ℕ))) ^ n) = (↑(if ((d : Fin (2 : ℕ) → ℕ) (0 : Fin (2 : ℕ)), (d : Fin (2 : ℕ) → ℕ) (1 : Fin (2 : ℕ))) ∈ Finset.HasAntidiagonal.antidiagonal n then Nat.choose n ((d : Fin (2 : ℕ) → ℕ) (0 : Fin (2 : ℕ))) else (0 : ℕ)) : R) := by
  apply _root_.MvPolynomial.coeff_add_pow <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_expand_of_not_dvd.{u_1, u_3} {σ : Type u_1} {R : Type u_3} [CommSemiring R] {p : ℕ} (φ : MvPolynomial σ R) {m : σ →₀ ℕ} {i : σ} (h : ¬p ∣ (m : σ → ℕ) i) : MvPolynomial.coeff m ((MvPolynomial.expand p : MvPolynomial σ R → MvPolynomial σ R) φ) = (0 : R) := by
  apply _root_.MvPolynomial.coeff_expand_of_not_dvd <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_linearCombination_X_pow.{u_1, u_2} {R : Type u_1} {σ : Type u_2} [CommSemiring R] (a : σ →₀ R) (s : σ →₀ ℕ) (n : ℕ) : MvPolynomial.coeff s ((Finsupp.linearCombination R MvPolynomial.X : (σ →₀ R) → MvPolynomial σ R) a ^ n) = if (Finsupp.sum s fun (x : σ) (m : ℕ) => m) = n then (↑(Finsupp.multinomial s) : R) * Finsupp.prod s fun (r : σ) (m : ℕ) => (a : σ → R) r ^ m else (0 : R) := by
  apply _root_.MvPolynomial.coeff_linearCombination_X_pow <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_modMonomial_of_le.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] {s' s : σ →₀ ℕ} (x : MvPolynomial σ R) (h : s ≤ s') : MvPolynomial.coeff s' (MvPolynomial.modMonomial x s) = (0 : R) := by
  apply _root_.MvPolynomial.coeff_modMonomial_of_le <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_mul.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (p q : MvPolynomial σ R) (n : σ →₀ ℕ) : MvPolynomial.coeff n (p * q) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, MvPolynomial.coeff (Prod.fst x) p * MvPolynomial.coeff (Prod.snd x) q := by
  apply _root_.MvPolynomial.coeff_mul <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_neg.{u, u_1} {R : Type u} (σ : Type u_1) [CommRing R] (m : σ →₀ ℕ) (p : MvPolynomial σ R) : MvPolynomial.coeff m (-p) = -MvPolynomial.coeff m p := by
  apply _root_.MvPolynomial.coeff_neg <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero.{u_1, u_2, u_4} {σ : Type u_1} {τ : Type u_2} {R : Type u_4} [CommSemiring R] (f : σ → τ) (φ : MvPolynomial σ R) (d : τ →₀ ℕ) (h : ∀ (u : σ →₀ ℕ), Finsupp.mapDomain f u = d → MvPolynomial.coeff u φ = (0 : R)) : MvPolynomial.coeff d ((MvPolynomial.rename f : MvPolynomial σ R → MvPolynomial τ R) φ) = (0 : R) := by
  apply _root_.MvPolynomial.coeff_rename_eq_zero <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_single_X.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (s s' : σ) (n : ℕ) : MvPolynomial.coeff (fun₀ | s' => n) (MvPolynomial.X s) = if n = (1 : ℕ) ∧ s = s' then (1 : R) else (0 : R) := by
  apply _root_.MvPolynomial.coeff_single_X <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_uniqueAlgEquiv_symm.{u, u_1} (R : Type u) {σ : Type u_1} [CommSemiring R] [Unique σ] (P : Polynomial R) (d : σ →₀ ℕ) : MvPolynomial.coeff d ((AlgEquiv.symm (MvPolynomial.uniqueAlgEquiv R σ) : Polynomial R → MvPolynomial σ R) P) = Polynomial.coeff P ((d : σ → ℕ) Inhabited.default) := by
  apply _root_.MvPolynomial.coeff_uniqueAlgEquiv_symm <;> assumption

theorem CompatibilityTheory.MvPolynomial.coeff_X_mul'.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [DecidableEq σ] (m : σ →₀ ℕ) (s : σ) (p : MvPolynomial σ R) : MvPolynomial.coeff m (MvPolynomial.X s * p) = if s ∈ Finsupp.support m then MvPolynomial.coeff (m - fun₀ | s => (1 : ℕ)) p else (0 : R) := by
  apply _root_.MvPolynomial.coeff_X_mul' <;> assumption

@[simp 1100] theorem CompatibilityTheory.MvPolynomial.coeff_zero_one.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] : MvPolynomial.coeff (0 : σ →₀ ℕ) (1 : MvPolynomial σ R) = (1 : R) := by
  apply _root_.MvPolynomial.coeff_zero_one <;> assumption

theorem CompatibilityTheory.MvPolynomial.degreeOf_sub_lt.{u, u_1} {R : Type u} {σ : Type u_1} [CommRing R] {x : σ} {f g : MvPolynomial σ R} {k : ℕ} (h : (0 : ℕ) < k) (hf : ∀ m ∈ MvPolynomial.support f, k ≤ (m : σ → ℕ) x → MvPolynomial.coeff m f = MvPolynomial.coeff m g) (hg : ∀ m ∈ MvPolynomial.support g, k ≤ (m : σ → ℕ) x → MvPolynomial.coeff m f = MvPolynomial.coeff m g) : MvPolynomial.degreeOf x (f - g) < k := by
  apply _root_.MvPolynomial.degreeOf_sub_lt <;> assumption

theorem CompatibilityTheory.MvPolynomial.eval₂_eq.{u, v, u_1} {R : Type u} {S₁ : Type v} {σ : Type u_1} [CommSemiring R] [CommSemiring S₁] (g : R →+* S₁) (X : σ → S₁) (f : MvPolynomial σ R) : MvPolynomial.eval₂ g X f = ∑ d ∈ MvPolynomial.support f, (g : R → S₁) (MvPolynomial.coeff d f) * ∏ i ∈ Finsupp.support d, X i ^ (d : σ → ℕ) i := by
  apply _root_.MvPolynomial.eval₂_eq <;> assumption

theorem CompatibilityTheory.MvPolynomial.eval_eq'.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] [Fintype σ] (X : σ → R) (f : MvPolynomial σ R) : (MvPolynomial.eval X : MvPolynomial σ R → R) f = ∑ d ∈ MvPolynomial.support f, MvPolynomial.coeff d f * ∏ i : σ, X i ^ (d : σ → ℕ) i := by
  apply _root_.MvPolynomial.eval_eq' <;> assumption

theorem CompatibilityTheory.MvPolynomial.finSuccEquiv_coeff_coeff.{u} {R : Type u} [CommSemiring R] {n : ℕ} (m : Fin n →₀ ℕ) (f : MvPolynomial (Fin (n + (1 : ℕ))) R) (i : ℕ) : MvPolynomial.coeff m (Polynomial.coeff ((MvPolynomial.finSuccEquiv R n : MvPolynomial (Fin (n + (1 : ℕ))) R → Polynomial (MvPolynomial (Fin n) R)) f) i) = MvPolynomial.coeff (Finsupp.cons i m) f := by
  apply _root_.MvPolynomial.finSuccEquiv_coeff_coeff <;> assumption

theorem CompatibilityTheory.MvPolynomial.irreducible_of_disjoint_support.{u_1, u_2} {n : Type u_1} {R : Type u_2} [CommRing R] [IsDomain R] {f : MvPolynomial n R} (nontrivial : Finset.Nontrivial (MvPolynomial.support f)) {d : n →₀ ℕ} (hd : d ∈ MvPolynomial.support f) {i : n} (hdi : (d : n → ℕ) i = (1 : ℕ)) (disjoint : Set.PairwiseDisjoint (↑(MvPolynomial.support f) : Set (n →₀ ℕ)) Finsupp.support) (isPrimitive : ∀ (r : R), (∀ (d : n →₀ ℕ), r ∣ MvPolynomial.coeff d f) → IsUnit r) : Irreducible f := by
  apply _root_.MvPolynomial.irreducible_of_disjoint_support <;> assumption

theorem CompatibilityTheory.MvPolynomial.mem_coeffs_iff.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} {c : R} : c ∈ MvPolynomial.coeffs p ↔ ∃ n ∈ MvPolynomial.support p, c = MvPolynomial.coeff n p := by
  apply _root_.MvPolynomial.mem_coeffs_iff <;> assumption

theorem CompatibilityTheory.MvPolynomial.mem_image_comap_C_basicOpen.{u_1, u_2} {R : Type u_2} [CommRing R] {σ : Type u_1} (f : MvPolynomial σ R) (x : PrimeSpectrum R) : x ∈ PrimeSpectrum.comap MvPolynomial.C '' (↑(PrimeSpectrum.basicOpen f) : Set (PrimeSpectrum (MvPolynomial σ R))) ↔ ∃ (i : σ →₀ ℕ), MvPolynomial.coeff i f ∉ PrimeSpectrum.asIdeal x := by
  apply _root_.MvPolynomial.mem_image_comap_C_basicOpen <;> assumption

theorem CompatibilityTheory.MvPolynomial.optionEquivLeft_coeff_coeff.{u, u_1} (R : Type u) {σ : Type u_1} [CommSemiring R] (p : MvPolynomial (Option σ) R) (m : ℕ) (d : σ →₀ ℕ) : MvPolynomial.coeff d (Polynomial.coeff ((MvPolynomial.optionEquivLeft R σ : MvPolynomial (Option σ) R → Polynomial (MvPolynomial σ R)) p) m) = MvPolynomial.coeff (Finsupp.optionElim m d) p := by
  apply _root_.MvPolynomial.optionEquivLeft_coeff_coeff <;> assumption

theorem CompatibilityTheory.MvPolynomial.support_sub_monomial_sub_monomial_subset.{u, u_1} {R : Type u} {σ : Type u_1} [CommRing R] (p : MvPolynomial σ R) [DecidableEq σ] (d d' : σ →₀ ℕ) (c : R) (hdd' : d ≠ d') (hc : MvPolynomial.coeff d p = c) : MvPolynomial.support (p - ((MvPolynomial.monomial d : R → MvPolynomial σ R) c - (MvPolynomial.monomial d' : R → MvPolynomial σ R) c)) ⊆ Finset.erase (MvPolynomial.support p) d ∪ {d'} := by
  apply _root_.MvPolynomial.support_sub_monomial_sub_monomial_subset <;> assumption

theorem CompatibilityTheory.MvPolynomial.totalDegree_eq_zero_iff_eq_C.{u, u_1} {R : Type u} {σ : Type u_1} [CommSemiring R] {p : MvPolynomial σ R} : MvPolynomial.totalDegree p = (0 : ℕ) ↔ p = (MvPolynomial.C : R → MvPolynomial σ R) (MvPolynomial.coeff (0 : σ →₀ ℕ) p) := by
  apply _root_.MvPolynomial.totalDegree_eq_zero_iff_eq_C <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_truncFinset_eq_zero.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [CommSemiring R] {s : Finset (σ →₀ ℕ)} {x : σ →₀ ℕ} (p : MvPowerSeries σ R) (h : x ∉ s) : MvPolynomial.coeff x ((MvPowerSeries.truncFinset R s : MvPowerSeries σ R → MvPolynomial σ R) p) = (0 : R) := by
  apply _root_.MvPowerSeries.coeff_truncFinset_eq_zero <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_trunc_mul_trunc_eq_coeff_mul.{u_1, u_2} {σ : Type u_1} {R : Type u_2} [DecidableEq σ] [CommSemiring R] (n : σ →₀ ℕ) (f g : MvPowerSeries σ R) {m : σ →₀ ℕ} (h : m < n) : MvPolynomial.coeff m ((MvPowerSeries.trunc R n : MvPowerSeries σ R → MvPolynomial σ R) f * (MvPowerSeries.trunc R n : MvPowerSeries σ R → MvPolynomial σ R) g) = (MvPowerSeries.coeff m : MvPowerSeries σ R → R) (f * g) := by
  apply _root_.MvPowerSeries.coeff_trunc_mul_trunc_eq_coeff_mul <;> assumption

theorem CompatibilityTheory.MvPowerSeries.coeff_truncTotal_eq_zero.{u_1, u_2} {σ : Type u_1} {R : Type u_2} {n : ℕ} [Finite σ] [CommSemiring R] (p : MvPowerSeries σ R) {x : σ →₀ ℕ} (h : n ≤ (Finsupp.degree : (σ →₀ ℕ) → ℕ) x) : MvPolynomial.coeff x ((MvPowerSeries.truncTotal n : MvPowerSeries σ R → MvPolynomial σ R) p) = (0 : R) := by
  apply _root_.MvPowerSeries.coeff_truncTotal_eq_zero <;> assumption

theorem CompatibilityTheory.MvPowerSeries.pderiv_inv'.{u_1, u_2} {σ : Type u_1} {R : Type u_2} {i : σ} [Field R] (f : MvPowerSeries σ R) : (MvPowerSeries.pderiv R i : MvPowerSeries σ R → MvPowerSeries σ R) f⁻¹ = -f⁻¹ ^ (2 : ℕ) * (MvPowerSeries.pderiv R i : MvPowerSeries σ R → MvPowerSeries σ R) f := by
  apply _root_.MvPowerSeries.pderiv_inv' <;> assumption

end

@[expose, reducible] def CompatibilityTheory.Polynomial.coeff {R : Type*} [Semiring R] :
    Polynomial R → ℕ → R :=
  fun p => ⇑(_root_.Polynomial.coeff p)

end
