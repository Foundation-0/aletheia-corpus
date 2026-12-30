module

public import Mathlib
public import ForMathlib.Compatibility.Declarations

public section

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.overlappingInstances false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

attribute [ext (iff := false) 1100] CompatibilityTheory.MvPolynomial.ext

theorem CompatibilityTheory.PresheafOfModules.tensorHom_app.{v_1, u_1} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {R : CategoryTheory.Functor Cᵒᵖ CommRingCat} {M₁ M₂ M₃ M₄ : PresheafOfModules (CategoryTheory.Functor.comp R (CategoryTheory.forget₂ CommRingCat RingCat))} (f : M₁ ⟶ M₂) (g : M₃ ⟶ M₄) (X : Cᵒᵖ) : PresheafOfModules.Hom.app (CategoryTheory.MonoidalCategoryStruct.tensorHom f g) X = CategoryTheory.MonoidalCategoryStruct.tensorHom (PresheafOfModules.Hom.app f X) (PresheafOfModules.Hom.app g X) := by
  rfl

theorem CompatibilityTheory.PresheafOfModules.whiskerLeft_app.{v_1, u_1} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {R : CategoryTheory.Functor Cᵒᵖ CommRingCat} (M₁ : PresheafOfModules (CategoryTheory.Functor.comp R (CategoryTheory.forget₂ CommRingCat RingCat))) {M₂ M₃ : PresheafOfModules (CategoryTheory.Functor.comp R (CategoryTheory.forget₂ CommRingCat RingCat))} (f : M₂ ⟶ M₃) (X : Cᵒᵖ) : PresheafOfModules.Hom.app (CategoryTheory.MonoidalCategoryStruct.whiskerLeft M₁ f) X = CategoryTheory.MonoidalCategoryStruct.whiskerLeft (PresheafOfModules.obj M₁ X) (PresheafOfModules.Hom.app f X) := by
  rfl

theorem CompatibilityTheory.PresheafOfModules.whiskerRight_app.{v_1, u_1} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {R : CategoryTheory.Functor Cᵒᵖ CommRingCat} {M₁ M₂ : PresheafOfModules (CategoryTheory.Functor.comp R (CategoryTheory.forget₂ CommRingCat RingCat))} (f : M₁ ⟶ M₂) (M₃ : PresheafOfModules (CategoryTheory.Functor.comp R (CategoryTheory.forget₂ CommRingCat RingCat))) (X : Cᵒᵖ) : PresheafOfModules.Hom.app (CategoryTheory.MonoidalCategoryStruct.whiskerRight f M₃) X = CategoryTheory.MonoidalCategoryStruct.whiskerRight (PresheafOfModules.Hom.app f X) (PresheafOfModules.obj M₃ X) := by
  rfl

theorem CompatibilityTheory.PresheafOfModules.leftUnitor_hom_app.{v_1, u_1} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {R : CategoryTheory.Functor Cᵒᵖ CommRingCat} (M₁ : PresheafOfModules (CategoryTheory.Functor.comp R (CategoryTheory.forget₂ CommRingCat RingCat))) (X : Cᵒᵖ) : PresheafOfModules.Hom.app (CategoryTheory.Iso.hom (CategoryTheory.MonoidalCategoryStruct.leftUnitor M₁)) X = CategoryTheory.Iso.hom (CategoryTheory.MonoidalCategoryStruct.leftUnitor (PresheafOfModules.obj M₁ X)) := by
  rfl

theorem CompatibilityTheory.PresheafOfModules.rightUnitor_hom_app.{v_1, u_1} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {R : CategoryTheory.Functor Cᵒᵖ CommRingCat} (M₁ : PresheafOfModules (CategoryTheory.Functor.comp R (CategoryTheory.forget₂ CommRingCat RingCat))) (X : Cᵒᵖ) : PresheafOfModules.Hom.app (CategoryTheory.Iso.hom (CategoryTheory.MonoidalCategoryStruct.rightUnitor M₁)) X = CategoryTheory.Iso.hom (CategoryTheory.MonoidalCategoryStruct.rightUnitor (PresheafOfModules.obj M₁ X)) := by
  rfl

theorem CompatibilityTheory.PresheafOfModules.rightUnitor_inv_app.{v_1, u_1} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {R : CategoryTheory.Functor Cᵒᵖ CommRingCat} (M₁ : PresheafOfModules (CategoryTheory.Functor.comp R (CategoryTheory.forget₂ CommRingCat RingCat))) (X : Cᵒᵖ) : PresheafOfModules.Hom.app (CategoryTheory.Iso.inv (CategoryTheory.MonoidalCategoryStruct.rightUnitor M₁)) X = CategoryTheory.Iso.inv (CategoryTheory.MonoidalCategoryStruct.rightUnitor (PresheafOfModules.obj M₁ X)) := by
  rfl

theorem CompatibilityTheory.PresheafOfModules.braiding_inv_app.{v_1, u_1} {C : Type u_1} [CategoryTheory.Category.{v_1, u_1} C] {R : CategoryTheory.Functor Cᵒᵖ CommRingCat} (M₁ M₂ : PresheafOfModules (CategoryTheory.Functor.comp R (CategoryTheory.forget₂ CommRingCat RingCat))) (X : Cᵒᵖ) : PresheafOfModules.Hom.app (CategoryTheory.Iso.inv (β_ M₁ M₂)) X = CategoryTheory.Iso.inv (β_ (PresheafOfModules.obj M₁ X) (PresheafOfModules.obj M₂ X)) := by
  rfl

@[instance] theorem Ring.HasFiniteQuotients.instOfIsDomainOfFiniteInt.{u_1} {R : Type u_1} [CommRing R] [IsDomain R] [Module.Finite ℤ R] : Ring.HasFiniteQuotients R := by
  exact .of_module_finite ℤ R

theorem CompatibilityTheory.CategoryTheory.Limits.zero_of_comp_mono.{v, u} {C : Type u} [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} {f : X ⟶ Y} (g : Y ⟶ Z) [CategoryTheory.Mono g] (h : CategoryTheory.CategoryStruct.comp f g = (0 : X ⟶ Z)) : f = (0 : X ⟶ Y) := by
  exact _root_.CategoryTheory.Limits.zero_of_comp_mono g h

theorem CompatibilityTheory.tsum_apply.{u_1, u_4, u_5} {α : Type u_1} {ι : Type u_4} {X : α → Type u_5} [(x : α) → AddCommMonoid (X x)] [(x : α) → TopologicalSpace (X x)] {L : SummationFilter ι} [SummationFilter.NeBot L] [∀ (x : α), T2Space (X x)] {f : ι → (x : α) → X x} {x : α} (hf : Summable f L) : (∑'[L] (i : ι), f i) x = ∑'[L] (i : ι), f i x := by
  exact Pi.tsum_apply hf

theorem CompatibilityTheory.StarAlgebra.isMulCommutative_adjoin.{u_2, u_3} (R : Type u_2) {A : Type u_3} [CommSemiring R] [StarRing R] [Semiring A] [Algebra R A] [StarRing A] [StarModule R A] {s : Set A} (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) (hcomm_star : ∀ a ∈ s, ∀ b ∈ s, a * Star.star b = Star.star b * a) : IsMulCommutative ↥(StarAlgebra.adjoin R s) := by
  exact _root_.StarAlgebra.isMulCommutative_adjoin R (fun x hx => ⟨(hcomm_star x hx x hx).symm⟩) (fun x hx y hy _ => hcomm x hx y hy) (fun x hx y hy _ => hcomm_star x hx y hy)

open scoped ComplexOrder in
theorem CompatibilityTheory.Matrix.PosSemidef.dotProduct_mulVec_zero_iff.{u_1, u_2} {𝕜 : Type u_1} {n : Type u_2} [RCLike 𝕜] [Fintype n] {A : Matrix n n 𝕜} (hA : Matrix.PosSemidef A) (x : n → 𝕜) : Star.star x ⬝ᵥ Matrix.mulVec A x = (0 : 𝕜) ↔ Matrix.mulVec A x = (0 : n → 𝕜) := by
  apply _root_.Matrix.PosSemidef.dotProduct_mulVec_zero_iff <;> assumption

theorem CompatibilityTheory.tprod_apply.{u_1, u_4, u_5} {α : Type u_1} {ι : Type u_4} {X : α → Type u_5} [(x : α) → CommMonoid (X x)] [(x : α) → TopologicalSpace (X x)] {L : SummationFilter ι} [SummationFilter.NeBot L] [∀ (x : α), T2Space (X x)] {f : ι → (x : α) → X x} {x : α} (hf : Multipliable f L) : (∏'[L] (i : ι), f i) x = ∏'[L] (i : ι), f i x := by
  exact Pi.tprod_apply hf

theorem CompatibilityTheory.MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm.{u_1, u_2} {α : Type u_1} {E : Type u_2} {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [SeminormedAddGroup E] {f : ℕ → α → E} (hf : ∀ (n : ℕ), MeasureTheory.AEStronglyMeasurable (f n) μ) (f_lim : α → E) (h_lim : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun (n : ℕ) => f n x) Filter.atTop (nhds (f_lim x))) : MeasureTheory.eLpNorm f_lim p μ ≤ Filter.liminf (fun (n : ℕ) => MeasureTheory.eLpNorm (f n) p μ) Filter.atTop := by
  exact _root_.MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm hf f_lim (aestronglyMeasurable_of_tendsto_ae Filter.atTop hf h_lim) h_lim

theorem CompatibilityTheory.NonUnitalStarAlgebra.isMulCommutative_adjoin.{u, v} (R : Type u) {A : Type v} [CommSemiring R] [StarRing R] [NonUnitalSemiring A] [StarRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A] {s : Set A} (hcomm : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) (hcomm_star : ∀ a ∈ s, ∀ b ∈ s, a * Star.star b = Star.star b * a) : IsMulCommutative ↥(NonUnitalStarAlgebra.adjoin R s) := by
  exact _root_.NonUnitalStarAlgebra.isMulCommutative_adjoin R (fun x hx => ⟨(hcomm_star x hx x hx).symm⟩) (fun x hx y hy _ => hcomm x hx y hy) (fun x hx y hy _ => hcomm_star x hx y hy)

theorem CompatibilityTheory.IsSeparable.of_algHom.{u_1, u_3, u_4} {F : Type u_1} [Field F] {E : Type u_3} {E' : Type u_4} [Field E] [Field E'] [Algebra F E] [Algebra F E'] (f : E →ₐ[F] E') {x : E} (h : IsSeparable F ((f : E → E') x)) : IsSeparable F x := by
  exact _root_.IsSeparable.of_algHom F f h

theorem CompatibilityTheory.Ideal.IsMaximal.of_isLocalization_of_disjoint.{u_1, u_4} {R : Type u_1} [CommSemiring R] (M : Submonoid R) {S : Type u_4} [CommSemiring S] [Algebra R S] [IsLocalization M S] {J : Ideal S} [Ideal.IsMaximal (Ideal.under R J)] : Ideal.IsMaximal J := by
  exact IsLocalization.isMaximal_of_isMaximal_under M S J

theorem CompatibilityTheory.birkhoffSum_add.{u_1, u_2} {α : Type u_1} {M : Type u_2} [AddCommMonoid M] (f : α → α) (g : α → M) (m n : ℕ) (x : α) : birkhoffSum f g (m + n) x = birkhoffSum f g m x + birkhoffSum f g n (f^[m] x) := by
  exact birkhoffSum_add_right_apply f g m n x

@[elab_as_elim] theorem CompatibilityTheory.IsBaseChange.inductionOn.{v₁, v₂, v₃, u_1} {R : Type u_1} {M : Type v₁} {N : Type v₂} {S : Type v₃} [AddCommMonoid M] [AddCommMonoid N] [CommSemiring R] [CommSemiring S] [Algebra R S] [Module R M] [Module R N] [Module S N] [IsScalarTower R S N] {f : M →ₗ[R] N} (h : IsBaseChange S f) (x : N) (motive : N → Prop) (zero : motive (0 : N)) (tmul : ∀ (m : M), motive ((f : M → N) m)) (smul : ∀ (s : S) (n : N), motive n → motive (s • n)) (add : ∀ (n₁ n₂ : N), motive n₁ → motive n₂ → motive (n₁ + n₂)) : motive x := by
  exact _root_.IsBaseChange.inductionOn h x tmul smul add

@[elab_as_elim] theorem CompatibilityTheory.IsTensorProduct.inductionOn.{u_1, u_2, u_3, u_4} {R : Type u_1} [CommSemiring R] {M₁ : Type u_2} {M₂ : Type u_3} {M : Type u_4} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M] [Module R M₁] [Module R M₂] [Module R M] {f : M₁ →ₗ[R] M₂ →ₗ[R] M} (h : IsTensorProduct f) {motive : M → Prop} (m : M) (zero : motive (0 : M)) (tmul : ∀ (x : M₁) (y : M₂), motive (((f : M₁ → M₂ →ₗ[R] M) x : M₂ → M) y)) (add : ∀ (x y : M), motive x → motive y → motive (x + y)) : motive m := by
  exact _root_.IsTensorProduct.inductionOn h m tmul add

theorem CompatibilityTheory.IsNonarchimedean.apply_sum_eq_of_lt.{u_1, u_2, u_3} {R : Type u_1} [LinearOrder R] {α : Type u_2} {β : Type u_3} [AddCommGroup α] {f : α → R} (fna : IsNonarchimedean f) (f_neg : ∀ (a : α), f a = f (-a)) {s : Finset β} {l : β → α} {k : β} (hk : k ∈ s) (hmax : ∀ j ∈ s, j ≠ k → f (l j) < f (l k)) : f (∑ i ∈ s, l i) = f (l k) := by
  exact _root_.IsNonarchimedean.apply_sum_eq_of_lt l fna (fun a => (f_neg a).symm) hk hmax

theorem CompatibilityTheory.IsNonarchimedean.apply_natCast_le_one.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] {F : Type u_2} {α : Type u_3} [AddMonoidWithOne α] [FunLike F α R] [ZeroHomClass F α R] [NonnegHomClass F α R] [OneHomClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) {n : ℕ} : (f : α → R) (↑n : α) ≤ (1 : R) := by
  exact _root_.IsNonarchimedean.apply_natCast_le_one (by rw [map_zero]; exact apply_nonneg f 1) (map_one f) hna

theorem CompatibilityTheory.IsNonarchimedean.apply_natCast_le_one_of_isNonarchimedean.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] {F : Type u_2} {α : Type u_3} [AddMonoidWithOne α] [FunLike F α R] [ZeroHomClass F α R] [NonnegHomClass F α R] [OneHomClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) {n : ℕ} : (f : α → R) (↑n : α) ≤ (1 : R) := by
  exact _root_.IsNonarchimedean.apply_natCast_le_one (by rw [map_zero]; exact apply_nonneg f 1) (map_one f) hna

theorem CompatibilityTheory.IsNonarchimedean.add_pow_le.{u_1, u_2, u_3} {R : Type u_1} [Semiring R] [LinearOrder R] {F : Type u_2} {α : Type u_3} [CommRing α] [FunLike F α R] [ZeroHomClass F α R] [NonnegHomClass F α R] [SubmultiplicativeHomClass F α R] {f : F} (hna : IsNonarchimedean (⇑f : α → R)) (n : ℕ) (a b : α) : ∃ m < n + (1 : ℕ), (f : α → R) ((a + b) ^ n) ≤ (f : α → R) (a ^ m) * (f : α → R) (b ^ (n - m)) := by
  exact _root_.IsNonarchimedean.add_pow_le a b n (map_mul_le_mul f) hna

theorem CompatibilityTheory.IsNonarchimedean.add_eq_max_of_ne'.{u_2, u_3} {α : Type u_2} {S : Type u_3} [LinearOrder S] [AddCommGroup α] (f : α → S) (fna : IsNonarchimedean f) (Neg : ∀ (a : α), f a = f (-a)) {a b : α} (hne : f a ≠ f b) : f (a + b) = Max.max (f a) (f b) := by
  exact _root_.IsNonarchimedean.add_eq_max_of_ne (fun a => (Neg a).symm) fna hne

theorem CompatibilityTheory.MonomialOrder.coeff_mul_of_degree_add.{u_1, u_2} {σ : Type u_1} {m : MonomialOrder σ} {R : Type u_2} [CommSemiring R] {f g : MvPolynomial σ R} : MvPolynomial.coeff (MonomialOrder.degree m f + MonomialOrder.degree m g) (f * g) = MonomialOrder.leadingCoeff m f * MonomialOrder.leadingCoeff m g := by
  apply _root_.MonomialOrder.coeff_mul_of_degree_add <;> assumption

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem CompatibilityTheory.MvPolynomial.isIntegral_iff_isIntegral_coeff.{u_1, u_2, w} {R : Type u_1} {S : Type u_2} [CommRing R] [CommRing S] [Algebra R S] {σ : Type w} {f : MvPolynomial σ S} : IsIntegral (MvPolynomial σ R) f ↔ ∀ (n : σ →₀ ℕ), IsIntegral R (MvPolynomial.coeff n f) := by
  exact _root_.MvPolynomial.isIntegral_iff_isIntegral_coeff

theorem CompatibilityTheory.MvPolynomial.IsWeightedHomogeneous.eq_monomial_of_unique_weight.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2} [CommSemiring R] {σ : Type u_3} [AddCommMonoid M] {φ : MvPolynomial σ R} {n : M} {w : σ → M} {d₀ : σ →₀ ℕ} (hφ : MvPolynomial.IsWeightedHomogeneous w φ n) (huniq : ∀ (d : σ →₀ ℕ), (Finsupp.weight w : (σ →₀ ℕ) → M) d = n → d = d₀) : φ = (MvPolynomial.monomial d₀ : R → MvPolynomial σ R) (MvPolynomial.coeff d₀ φ) := by
  exact _root_.MvPolynomial.IsWeightedHomogeneous.eq_monomial_of_unique_weight hφ huniq

@[simp 1100] theorem CompatibilityTheory.MonomialOrder.coeff_degree_eq_zero_iff.{u_1, u_2} {σ : Type u_1} {m : MonomialOrder σ} {R : Type u_2} [CommSemiring R] {f : MvPolynomial σ R} : MvPolynomial.coeff (MonomialOrder.degree m f) f = (0 : R) ↔ f = (0 : MvPolynomial σ R) := by
  apply _root_.MonomialOrder.coeff_degree_eq_zero_iff <;> assumption

theorem CompatibilityTheory.MonomialOrder.coeff_degree_ne_zero_iff.{u_1, u_2} {σ : Type u_1} {m : MonomialOrder σ} {R : Type u_2} [CommSemiring R] {f : MvPolynomial σ R} : MvPolynomial.coeff (MonomialOrder.degree m f) f ≠ (0 : R) ↔ f ≠ (0 : MvPolynomial σ R) := by
  apply _root_.MonomialOrder.coeff_degree_ne_zero_iff <;> assumption

theorem CompatibilityTheory.MonomialOrder.coeff_eq_zero_of_lt.{u_1, u_2} {σ : Type u_1} {m : MonomialOrder σ} {R : Type u_2} [CommSemiring R] {f : MvPolynomial σ R} {d : σ →₀ ℕ} (hd : (MonomialOrder.toSyn m : (σ →₀ ℕ) → MonomialOrder.syn m) (MonomialOrder.degree m f) < (MonomialOrder.toSyn m : (σ →₀ ℕ) → MonomialOrder.syn m) d) : MvPolynomial.coeff d f = (0 : R) := by
  apply _root_.MonomialOrder.coeff_eq_zero_of_lt <;> assumption

theorem CompatibilityTheory.MonomialOrder.coeff_mul_of_add_of_degree_le.{u_1, u_2} {σ : Type u_1} {m : MonomialOrder σ} {R : Type u_2} [CommSemiring R] {f g : MvPolynomial σ R} {a b : σ →₀ ℕ} (ha : (MonomialOrder.toSyn m : (σ →₀ ℕ) → MonomialOrder.syn m) (MonomialOrder.degree m f) ≤ (MonomialOrder.toSyn m : (σ →₀ ℕ) → MonomialOrder.syn m) a) (hb : (MonomialOrder.toSyn m : (σ →₀ ℕ) → MonomialOrder.syn m) (MonomialOrder.degree m g) ≤ (MonomialOrder.toSyn m : (σ →₀ ℕ) → MonomialOrder.syn m) b) : MvPolynomial.coeff (a + b) (f * g) = MvPolynomial.coeff a f * MvPolynomial.coeff b g := by
  apply _root_.MonomialOrder.coeff_mul_of_add_of_degree_le <;> assumption

theorem CompatibilityTheory.MvPolynomial.IsWeightedHomogeneous.coeff_eq_zero.{u_1, u_2, u_3} {R : Type u_1} {M : Type u_2} [CommSemiring R] {σ : Type u_3} [AddCommMonoid M] {φ : MvPolynomial σ R} {n : M} {w : σ → M} (hφ : MvPolynomial.IsWeightedHomogeneous w φ n) (d : σ →₀ ℕ) (hd : (Finsupp.weight w : (σ →₀ ℕ) → M) d ≠ n) : MvPolynomial.coeff d φ = (0 : R) := by
  exact _root_.MvPolynomial.IsWeightedHomogeneous.coeff_eq_zero hφ d hd

@[elab_as_elim, induction_eliminator] protected theorem CompatibilityTheory.FreeGroup.induction_on.{u} {α : Type u} {C : FreeGroup α → Prop} (z : FreeGroup α) (C1 : C (1 : FreeGroup α)) (of : ∀ (x : α), C (FreeGroup.of x)) (inv_of : ∀ (x : α), C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹) (mul : ∀ (x y : FreeGroup α), C x → C y → C (x * y)) : C z := by
  exact _root_.FreeGroup.induction_on z C1 of inv_of mul

@[elab_as_elim, induction_eliminator] protected theorem CompatibilityTheory.FreeAddGroup.induction_on.{u} {α : Type u} {C : FreeAddGroup α → Prop} (z : FreeAddGroup α) (C1 : C (0 : FreeAddGroup α)) (of : ∀ (x : α), C (FreeAddGroup.of x)) (neg_of : ∀ (x : α), C (FreeAddGroup.of x) → C (-FreeAddGroup.of x)) (add : ∀ (x y : FreeAddGroup α), C x → C y → C (x + y)) : C z := by
  exact _root_.FreeAddGroup.induction_on z C1 of neg_of add

@[elab_as_elim, induction_eliminator] protected theorem CompatibilityTheory.FreeRing.induction_on.{u} {α : Type u} {C : FreeRing α → Prop} (z : FreeRing α) (hn1 : C (-1 : FreeRing α)) (hb : ∀ (b : α), C (FreeRing.of b)) (ha : ∀ (x y : FreeRing α), C x → C y → C (x + y)) (hm : ∀ (x y : FreeRing α), C x → C y → C (x * y)) : C z := by
  exact _root_.FreeRing.induction_on z hn1 hb ha hm

theorem padicValNat_def {p : ℕ} [hp : Fact (Nat.Prime p)] {n : ℕ} (hn : n ≠ (0 : ℕ)) : padicValNat p n = multiplicity p n := by
  apply _root_.padicValNat_def' <;> assumption

theorem CompatibilityTheory.MeasureTheory.Measure.map_smul.{u_1, u_2, u_4} {α : Type u_1} {β : Type u_2} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {R : Type u_4} [SMul R ENNReal] [IsScalarTower R ENNReal ENNReal] (c : R) (μ : MeasureTheory.Measure α) (f : α → β) (hnew0 : AEMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.Measure.map f (c • μ) = c • MeasureTheory.Measure.map f μ := by
  apply _root_.MeasureTheory.Measure.map_smul <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal.{u_1, u_2} {α : Type u_1} {ε : Type u_2} {m0 : MeasurableSpace α} {p : ENNReal} [ENorm ε] [TopologicalSpace ε] {μ : MeasureTheory.Measure α} (hp_ne_zero : p ≠ (0 : ENNReal)) (hp_ne_top : p ≠ ⊤) {f : α → ε} (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ = (∫⁻ (x : α), ‖f x‖ₑ ^ ENNReal.toReal p ∂μ) ^ ((1 : ℝ) / ENNReal.toReal p) := by
  apply _root_.MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_congr_norm_ae.{u_1, u_5, u_6} {α : Type u_1} {F : Type u_5} {G : Type u_6} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] [NormedAddCommGroup G] {f : α → F} {g : α → G} (hfg : ∀ᵐ (x : α) ∂μ, ‖f x‖ = ‖g x‖) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) (hnew1 : MeasureTheory.AEStronglyMeasurable g μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ = MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_congr_norm_ae <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top.{u_1, u_2} {α : Type u_1} {ε : Type u_2} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [ENorm ε] [TopologicalSpace ε] {f : α → ε} (hp_ne_zero : p ≠ (0 : ENNReal)) (hp_ne_top : p ≠ ⊤) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ < ⊤ ↔ ∫⁻ (a : α), ‖f a‖ₑ ^ ENNReal.toReal p ∂μ < ⊤ := by
  apply _root_.MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_one_eq_lintegral_enorm.{u_1, u_2} {α : Type u_1} {ε : Type u_2} {m0 : MeasurableSpace α} [ENorm ε] [TopologicalSpace ε] {μ : MeasureTheory.Measure α} {f : α → ε} (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f (1 : ENNReal) μ = ∫⁻ (x : α), ‖f x‖ₑ ∂μ := by
  apply _root_.MeasureTheory.eLpNorm_one_eq_lintegral_enorm <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_add_le.{u_1, u_3} {α : Type u_1} {ε : Type u_3} {m : MeasurableSpace α} [TopologicalSpace ε] [ESeminormedAddMonoid ε] [ContinuousAdd ε] {p : ENNReal} {μ : MeasureTheory.Measure α} {f g : α → ε} (hf : MeasureTheory.AEStronglyMeasurable f μ) (hg : MeasureTheory.AEStronglyMeasurable g μ) (hp1 : (1 : ENNReal) ≤ p) : MeasureTheory.eLpNorm (f + g) p μ ≤ MeasureTheory.eLpNorm f p μ + MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_add_le <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_mono.{u_1, u_5, u_6} {α : Type u_1} {F : Type u_5} {G : Type u_6} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] [NormedAddCommGroup G] {f : α → F} {g : α → G} (h : ∀ (x : α), ‖f x‖ ≤ ‖g x‖) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_mono <;> assumption

theorem CompatibilityTheory.MeasureTheory.lintegral_map_le.{u_1, u_2} {α : Type u_1} {β : Type u_2} [MeasurableSpace α] [MeasurableSpace β] {μ : MeasureTheory.Measure α} (f : β → ENNReal) (g : α → β) (hnew0 : AEMeasurable g μ := by first | assumption | fun_prop | measurability) : ∫⁻ (a : β), f a ∂MeasureTheory.Measure.map g μ ≤ ∫⁻ (a : α), f (g a) ∂μ := by
  apply _root_.MeasureTheory.lintegral_map_le <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_nnreal_pow_eq_lintegral.{u_1, u_2} {α : Type u_1} {ε : Type u_2} {m0 : MeasurableSpace α} [ENorm ε] [TopologicalSpace ε] {μ : MeasureTheory.Measure α} {f : α → ε} {p : NNReal} (hp : p ≠ (0 : NNReal)) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f (↑p : ENNReal) μ ^ (↑p : ℝ) = ∫⁻ (x : α), ‖f x‖ₑ ^ (↑p : ℝ) ∂μ := by
  apply _root_.MeasureTheory.eLpNorm_nnreal_pow_eq_lintegral <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_le_of_ae_bound.{u_1, u_5} {α : Type u_1} {F : Type u_5} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] {f : α → F} {C : ℝ} (hfC : ∀ᵐ (x : α) ∂μ, ‖f x‖ ≤ C) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ (μ : Set α → ENNReal) Set.univ ^ (ENNReal.toReal p)⁻¹ * ENNReal.ofReal C := by
  apply _root_.MeasureTheory.eLpNorm_le_of_ae_bound <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_eq_eLpNorm'.{u_1, u_2} {α : Type u_1} {ε : Type u_2} {m0 : MeasurableSpace α} {p : ENNReal} [ENorm ε] [TopologicalSpace ε] {μ : MeasureTheory.Measure α} (hp_ne_zero : p ≠ (0 : ENNReal)) (hp_ne_top : p ≠ ⊤) {f : α → ε} (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ = MeasureTheory.eLpNorm' f (ENNReal.toReal p) μ := by
  apply _root_.MeasureTheory.eLpNorm_eq_eLpNorm' <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm.{u_1, u_2} {α : Type u_1} {ε : Type u_2} {m0 : MeasurableSpace α} {p : ENNReal} [ENorm ε] [TopologicalSpace ε] {μ : MeasureTheory.Measure α} (hp_ne_zero : p ≠ (0 : ENNReal)) (hp_ne_top : p ≠ ⊤) {f : α → ε} (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ = (∫⁻ (x : α), ‖f x‖ₑ ^ ENNReal.toReal p ∂μ) ^ ((1 : ℝ) / ENNReal.toReal p) := by
  apply _root_.MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_mono_enorm.{u_1, u_2, u_3} {α : Type u_1} {ε : Type u_2} {ε' : Type u_3} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [ENorm ε] [ENorm ε'] [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε} {g : α → ε'} (h : ∀ (x : α), ‖f x‖ₑ ≤ ‖g x‖ₑ) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_mono_enorm <;> assumption

theorem CompatibilityTheory.MeasureTheory.ae_map_mem_range.{u_1, u_2} {α : Type u_1} {β : Type u_2} {mβ : MeasurableSpace β} {m0 : MeasurableSpace α} (f : α → β) (hf : MeasurableSet (Set.range f)) (μ : MeasureTheory.Measure α) (hnew0 : AEMeasurable f μ := by first | assumption | fun_prop | measurability) : ∀ᵐ (x : β) ∂MeasureTheory.Measure.map f μ, x ∈ Set.range f := by
  apply _root_.MeasureTheory.ae_map_mem_range <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'.{u_1, u_5, u_6} {α : Type u_1} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {ε : Type u_5} {ε' : Type u_6} [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace ε'] [ContinuousENorm ε'] {f : α → ε} {g : α → ε'} {c : NNReal} (h : ∀ᵐ (x : α) ∂μ, ‖f x‖ₑ ≤ (↑c : ENNReal) * ‖g x‖ₑ) (p : ENNReal) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ c • MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_smul_measure_of_ne_top.{u_1, u_7} {α : Type u_1} {m0 : MeasurableSpace α} {μ : MeasureTheory.Measure α} {ε : Type u_7} [TopologicalSpace ε] [ContinuousENorm ε] {p : ENNReal} (hp_ne_top : p ≠ ⊤) (f : α → ε) (c : ENNReal) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p (c • μ) = c ^ ENNReal.toReal ((1 : ENNReal) / p) • MeasureTheory.eLpNorm f p μ := by
  apply _root_.MeasureTheory.eLpNorm_smul_measure_of_ne_top <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm.{u_1, u_2, u_3, u_4} {α : Type u_1} {E : Type u_2} {F : Type u_3} {G : Type u_4} {m : MeasurableSpace α} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : MeasureTheory.Measure α} {f : α → E} {g : α → F} {p q r : ENNReal} (hf : MeasureTheory.AEStronglyMeasurable f μ) (hg : MeasureTheory.AEStronglyMeasurable g μ) (b : E → F → G) (c : NNReal) (h : ∀ᵐ (x : α) ∂μ, ‖b (f x) (g x)‖ ≤ (↑c : ℝ) * ‖f x‖ * ‖g x‖) [hpqr : ENNReal.HolderTriple p q r] (hnew0 : Continuous (Function.uncurry b) := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm (fun (x : α) => b (f x) (g x)) r μ ≤ (↑c : ENNReal) * MeasureTheory.eLpNorm f p μ * MeasureTheory.eLpNorm g q μ := by
  apply _root_.MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm <;> assumption

theorem CompatibilityTheory.MeasureTheory.Measure.measure_preimage_of_map_eq_self.{u_1} {α : Type u_1} {mα : MeasurableSpace α} {μ : MeasureTheory.Measure α} {f : α → α} (hf : MeasureTheory.Measure.map f μ = μ) {s : Set α} (hs : MeasureTheory.NullMeasurableSet s μ) (hnew0 : AEMeasurable f μ := by first | assumption | fun_prop | measurability) : (μ : Set α → ENNReal) (f ⁻¹' s) = (μ : Set α → ENNReal) s := by
  apply _root_.MeasureTheory.Measure.measure_preimage_of_map_eq_self <;> assumption

theorem CompatibilityTheory.MeasureTheory.Integrable.norm_integral_condDistrib_map.{u_1, u_2, u_3, u_4} {α : Type u_1} {β : Type u_2} {Ω : Type u_3} {F : Type u_4} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [NormedAddCommGroup F] {mα : MeasurableSpace α} {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] {X : α → β} {Y : α → Ω} {mβ : MeasurableSpace β} {f : β × Ω → F} [NormedSpace ℝ F] (hY : AEMeasurable Y μ) (hf_int : MeasureTheory.Integrable f (MeasureTheory.Measure.map (fun (a : α) => (X a, Y a)) μ)) (hnew0 : AEMeasurable X μ := by first | assumption | fun_prop | measurability) : MeasureTheory.Integrable (fun (x : β) => ‖∫ (y : Ω), f (x, y) ∂(ProbabilityTheory.condDistrib Y X μ : β → MeasureTheory.Measure Ω) x‖) (MeasureTheory.Measure.map X μ) := by
  apply _root_.MeasureTheory.Integrable.norm_integral_condDistrib_map <;> assumption

theorem CompatibilityTheory.MeasureTheory.AEStronglyMeasurable.ae_integrable_condDistrib_map_iff.{u_1, u_2, u_3, u_4} {α : Type u_1} {β : Type u_2} {Ω : Type u_3} {F : Type u_4} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [NormedAddCommGroup F] {mα : MeasurableSpace α} {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] {X : α → β} {Y : α → Ω} {mβ : MeasurableSpace β} {f : β × Ω → F} (hY : AEMeasurable Y μ) (hf : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.Measure.map (fun (a : α) => (X a, Y a)) μ)) (hnew0 : AEMeasurable X μ := by first | assumption | fun_prop | measurability) : (∀ᵐ (a : β) ∂MeasureTheory.Measure.map X μ, MeasureTheory.Integrable (fun (ω : Ω) => f (a, ω)) ((ProbabilityTheory.condDistrib Y X μ : β → MeasureTheory.Measure Ω) a)) ∧ MeasureTheory.Integrable (fun (a : β) => ∫ (ω : Ω), ‖f (a, ω)‖ ∂(ProbabilityTheory.condDistrib Y X μ : β → MeasureTheory.Measure Ω) a) (MeasureTheory.Measure.map X μ) ↔ MeasureTheory.Integrable f (MeasureTheory.Measure.map (fun (a : α) => (X a, Y a)) μ) := by
  apply _root_.MeasureTheory.AEStronglyMeasurable.ae_integrable_condDistrib_map_iff <;> assumption

theorem CompatibilityTheory.MeasureTheory.AEStronglyMeasurable.integral_condDistrib_map.{u_1, u_2, u_3, u_4} {α : Type u_1} {β : Type u_2} {Ω : Type u_3} {F : Type u_4} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [NormedAddCommGroup F] {mα : MeasurableSpace α} {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] {X : α → β} {Y : α → Ω} {mβ : MeasurableSpace β} {f : β × Ω → F} [NormedSpace ℝ F] (hY : AEMeasurable Y μ) (hf : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.Measure.map (fun (a : α) => (X a, Y a)) μ)) (hnew0 : AEMeasurable X μ := by first | assumption | fun_prop | measurability) : MeasureTheory.AEStronglyMeasurable (fun (x : β) => ∫ (y : Ω), f (x, y) ∂(ProbabilityTheory.condDistrib Y X μ : β → MeasureTheory.Measure Ω) x) (MeasureTheory.Measure.map X μ) := by
  apply _root_.MeasureTheory.AEStronglyMeasurable.integral_condDistrib_map <;> assumption

theorem CompatibilityTheory.MeasureTheory.Integrable.condDistrib_ae_map.{u_1, u_2, u_3, u_4} {α : Type u_1} {β : Type u_2} {Ω : Type u_3} {F : Type u_4} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [NormedAddCommGroup F] {mα : MeasurableSpace α} {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] {X : α → β} {Y : α → Ω} {mβ : MeasurableSpace β} {f : β × Ω → F} (hY : AEMeasurable Y μ) (hf_int : MeasureTheory.Integrable f (MeasureTheory.Measure.map (fun (a : α) => (X a, Y a)) μ)) (hnew0 : AEMeasurable X μ := by first | assumption | fun_prop | measurability) : ∀ᵐ (b : β) ∂MeasureTheory.Measure.map X μ, MeasureTheory.Integrable (fun (ω : Ω) => f (b, ω)) ((ProbabilityTheory.condDistrib Y X μ : β → MeasureTheory.Measure Ω) b) := by
  apply _root_.MeasureTheory.Integrable.condDistrib_ae_map <;> assumption

theorem CompatibilityTheory.MeasureTheory.Integrable.integral_condDistrib_map.{u_1, u_2, u_3, u_4} {α : Type u_1} {β : Type u_2} {Ω : Type u_3} {F : Type u_4} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [NormedAddCommGroup F] {mα : MeasurableSpace α} {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] {X : α → β} {Y : α → Ω} {mβ : MeasurableSpace β} {f : β × Ω → F} [NormedSpace ℝ F] (hY : AEMeasurable Y μ) (hf_int : MeasureTheory.Integrable f (MeasureTheory.Measure.map (fun (a : α) => (X a, Y a)) μ)) (hnew0 : AEMeasurable X μ := by first | assumption | fun_prop | measurability) : MeasureTheory.Integrable (fun (x : β) => ∫ (y : Ω), f (x, y) ∂(ProbabilityTheory.condDistrib Y X μ : β → MeasureTheory.Measure Ω) x) (MeasureTheory.Measure.map X μ) := by
  apply _root_.MeasureTheory.Integrable.integral_condDistrib_map <;> assumption

theorem CompatibilityTheory.MeasureTheory.Integrable.integral_norm_condDistrib_map.{u_1, u_2, u_3, u_4} {α : Type u_1} {β : Type u_2} {Ω : Type u_3} {F : Type u_4} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [NormedAddCommGroup F] {mα : MeasurableSpace α} {μ : MeasureTheory.Measure α} [MeasureTheory.IsFiniteMeasure μ] {X : α → β} {Y : α → Ω} {mβ : MeasurableSpace β} {f : β × Ω → F} (hY : AEMeasurable Y μ) (hf_int : MeasureTheory.Integrable f (MeasureTheory.Measure.map (fun (a : α) => (X a, Y a)) μ)) (hnew0 : AEMeasurable X μ := by first | assumption | fun_prop | measurability) : MeasureTheory.Integrable (fun (x : β) => ∫ (y : Ω), ‖f (x, y)‖ ∂(ProbabilityTheory.condDistrib Y X μ : β → MeasureTheory.Measure Ω) x) (MeasureTheory.Measure.map X μ) := by
  apply _root_.MeasureTheory.Integrable.integral_norm_condDistrib_map <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_indicator_const_le.{u_1, u_7} {α : Type u_1} {m0 : MeasurableSpace α} {μ : MeasureTheory.Measure α} {ε : Type u_7} [TopologicalSpace ε] [ESeminormedAddMonoid ε] (c : ε) {s : Set α} (p : ENNReal) (hnew0 : MeasureTheory.NullMeasurableSet s μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm (Set.indicator s fun (x : α) => c) p μ ≤ ‖c‖ₑ * (μ : Set α → ENNReal) s ^ ((1 : ℝ) / ENNReal.toReal p) := by
  apply _root_.MeasureTheory.eLpNorm_indicator_const_le <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_indicator_sub_le_of_dist_bdd.{u_1, u_9} {α : Type u_1} {m0 : MeasurableSpace α} {p : ENNReal} {s : Set α} {β : Type u_9} [NormedAddCommGroup β] (μ : MeasureTheory.Measure α := by volume_tac) (hp' : p ≠ ⊤) (hs : MeasurableSet s) {f g : α → β} {c : ℝ} (hc : (0 : ℝ) ≤ c) (hf : ∀ x ∈ s, Dist.dist (f x) (g x) ≤ c) (hnew0 : MeasureTheory.NullMeasurableSet s μ := by first | assumption | fun_prop | measurability) (hnew1 : MeasureTheory.AEStronglyMeasurable (Set.indicator s (f - g)) μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm (Set.indicator s (f - g)) p μ ≤ ENNReal.ofReal c * (μ : Set α → ENNReal) s ^ ((1 : ℝ) / ENNReal.toReal p) := by
  apply _root_.MeasureTheory.eLpNorm_indicator_sub_le_of_dist_bdd <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_indicator_le.{u_1, u_7} {α : Type u_1} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} {ε : Type u_7} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {s : Set α} (f : α → ε) (hnew0 : MeasurableSet s := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm (Set.indicator s f) p μ ≤ MeasureTheory.eLpNorm f p μ := by
  apply _root_.MeasureTheory.eLpNorm_indicator_le <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_sub_le_of_dist_bdd.{u_1, u_9} {α : Type u_1} {m0 : MeasurableSpace α} {p : ENNReal} {s : Set α} {β : Type u_9} [NormedAddCommGroup β] (μ : MeasureTheory.Measure α := by volume_tac) (hp : p ≠ ⊤) (hs : MeasurableSet s) {c : ℝ} (hc : (0 : ℝ) ≤ c) {f g : α → β} (h : ∀ (x : α), Dist.dist (f x) (g x) ≤ c) (hs₁ : Function.support f ⊆ s) (hs₂ : Function.support g ⊆ s) (hnew0 : MeasureTheory.NullMeasurableSet s μ := by first | assumption | fun_prop | measurability) (hnew1 : MeasureTheory.AEStronglyMeasurable (f - g) μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm (f - g) p μ ≤ ENNReal.ofReal c * (μ : Set α → ENNReal) s ^ ((1 : ℝ) / ENNReal.toReal p) := by
  apply _root_.MeasureTheory.eLpNorm_sub_le_of_dist_bdd <;> assumption

theorem CompatibilityTheory.MeasureTheory.Lp.eLpNorm_exponent_top_lim_eq_essSup_liminf.{u_1, u_2, u_3} {α : Type u_1} {E : Type u_2} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [SeminormedAddGroup E] {ι : Type u_3} [Nonempty ι] [LinearOrder ι] {f : ι → α → E} {f_lim : α → E} (h_lim : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun (n : ι) => f n x) Filter.atTop (nhds (f_lim x))) (hnew0 : MeasureTheory.AEStronglyMeasurable f_lim μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f_lim ⊤ μ = essSup (fun (x : α) => Filter.liminf (fun (m : ι) => ‖f m x‖ₑ) Filter.atTop) μ := by
  apply _root_.MeasureTheory.Lp.eLpNorm_exponent_top_lim_eq_essSup_liminf <;> assumption

theorem CompatibilityTheory.MeasureTheory.Lp.eLpNorm_exponent_top_lim_le_liminf_eLpNorm_exponent_top.{u_1, u_2, u_3} {α : Type u_1} {E : Type u_2} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [SeminormedAddGroup E] {ι : Type u_3} [Nonempty ι] [Countable ι] [LinearOrder ι] {f : ι → α → E} {f_lim : α → E} (h_lim : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun (n : ι) => f n x) Filter.atTop (nhds (f_lim x))) (hnew0 : ∀ (n : ι), MeasureTheory.AEStronglyMeasurable (f n) μ := by first | assumption | fun_prop | measurability) (hnew1 : MeasureTheory.AEStronglyMeasurable f_lim μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f_lim ⊤ μ ≤ Filter.liminf (fun (n : ι) => MeasureTheory.eLpNorm (f n) ⊤ μ) Filter.atTop := by
  apply _root_.MeasureTheory.Lp.eLpNorm_exponent_top_lim_le_liminf_eLpNorm_exponent_top <;> assumption

theorem CompatibilityTheory.MeasureTheory.FiniteMeasure.mass_map_le.{u_1, u_2} {Ω : Type u_1} {Ω' : Type u_2} [MeasurableSpace Ω] [MeasurableSpace Ω'] (f : Ω → Ω') (μ : MeasureTheory.FiniteMeasure Ω) (hnew0 : AEMeasurable f (↑μ : MeasureTheory.Measure Ω) := by first | assumption | fun_prop | measurability) : MeasureTheory.FiniteMeasure.mass (MeasureTheory.FiniteMeasure.map μ f) ≤ MeasureTheory.FiniteMeasure.mass μ := by
  apply _root_.MeasureTheory.FiniteMeasure.mass_map_le <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_mono_enorm_ae.{u_1, u_2, u_3} {α : Type u_1} {ε : Type u_2} {ε' : Type u_3} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [ENorm ε] [ENorm ε'] [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε} {g : α → ε'} (h : ∀ᵐ (x : α) ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_mono_enorm_ae <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_mono_real.{u_1, u_5} {α : Type u_1} {F : Type u_5} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] {f : α → F} {g : α → ℝ} (h : ∀ (x : α), ‖f x‖ ≤ g x) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_mono_real <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_congr_nnnorm_ae.{u_1, u_5, u_6} {α : Type u_1} {F : Type u_5} {G : Type u_6} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] [NormedAddCommGroup G] {f : α → F} {g : α → G} (hfg : ∀ᵐ (x : α) ∂μ, ‖f x‖₊ = ‖g x‖₊) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) (hnew1 : MeasureTheory.AEStronglyMeasurable g μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ = MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_congr_nnnorm_ae <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_norm.{u_1, u_5} {α : Type u_1} {F : Type u_5} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] (f : α → F) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm (fun (x : α) => ‖f x‖) p μ = MeasureTheory.eLpNorm f p μ := by
  apply _root_.MeasureTheory.eLpNorm_norm <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_le_of_ae_enorm_bound.{u_1, u_7} {α : Type u_1} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} {ε : Type u_7} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f : α → ε} {C : ENNReal} (hfC : ∀ᵐ (x : α) ∂μ, ‖f x‖ₑ ≤ C) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ C • (μ : Set α → ENNReal) Set.univ ^ (ENNReal.toReal p)⁻¹ := by
  apply _root_.MeasureTheory.eLpNorm_le_of_ae_enorm_bound <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_congr_enorm_ae.{u_1, u_2, u_3} {α : Type u_1} {ε : Type u_2} {ε' : Type u_3} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [ENorm ε] [ENorm ε'] [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε} {g : α → ε'} (hfg : ∀ᵐ (x : α) ∂μ, ‖f x‖ₑ = ‖g x‖ₑ) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) (hnew1 : MeasureTheory.AEStronglyMeasurable g μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ = MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_congr_enorm_ae <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_smul_measure_of_ne_top'.{u_1, u_7} {α : Type u_1} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} {ε : Type u_7} [TopologicalSpace ε] [ContinuousENorm ε] (hp : p ≠ ⊤) (c : NNReal) (f : α → ε) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p (c • μ) = c ^ (ENNReal.toReal p)⁻¹ • MeasureTheory.eLpNorm f p μ := by
  apply _root_.MeasureTheory.eLpNorm_smul_measure_of_ne_top' <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_lt_top_of_finite.{u_1, u_5} {α : Type u_1} {F : Type u_5} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] {f : α → F} [Finite α] [MeasureTheory.IsFiniteMeasure μ] (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ < ⊤ := by
  apply _root_.MeasureTheory.eLpNorm_lt_top_of_finite <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_exponent_zero.{u_1, u_2} {α : Type u_1} {ε : Type u_2} {m0 : MeasurableSpace α} {μ : MeasureTheory.Measure α} [ENorm ε] [TopologicalSpace ε] {f : α → ε} (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f (0 : ENNReal) μ = (0 : ENNReal) := by
  apply _root_.MeasureTheory.eLpNorm_exponent_zero <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_mono_ae_real.{u_1, u_5} {α : Type u_1} {F : Type u_5} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] {f : α → F} {g : α → ℝ} (h : ∀ᵐ (x : α) ∂μ, ‖f x‖ ≤ g x) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_mono_ae_real <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_norm_rpow.{u_1, u_5} {α : Type u_1} {F : Type u_5} {m0 : MeasurableSpace α} {p : ENNReal} {q : ℝ} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] (f : α → F) (hq_pos : (0 : ℝ) < q) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm (fun (x : α) => ‖f x‖ ^ q) p μ = MeasureTheory.eLpNorm f (p * ENNReal.ofReal q) μ ^ q := by
  apply _root_.MeasureTheory.eLpNorm_norm_rpow <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_mono_nnnorm_ae.{u_1, u_5, u_6} {α : Type u_1} {F : Type u_5} {G : Type u_6} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] [NormedAddCommGroup G] {f : α → F} {g : α → G} (h : ∀ᵐ (x : α) ∂μ, ‖f x‖₊ ≤ ‖g x‖₊) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_mono_nnnorm_ae <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_restrict_eq_of_support_subset.{u_1, u_7} {α : Type u_1} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} {ε : Type u_7} [TopologicalSpace ε] [ENormedAddMonoid ε] {s : Set α} {f : α → ε} (hsf : Function.support f ⊆ s) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p (MeasureTheory.Measure.restrict μ s) = MeasureTheory.eLpNorm f p μ := by
  apply _root_.MeasureTheory.eLpNorm_restrict_eq_of_support_subset <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_mono_ae.{u_1, u_5, u_6} {α : Type u_1} {F : Type u_5} {G : Type u_6} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] [NormedAddCommGroup G] {f : α → F} {g : α → G} (h : ∀ᵐ (x : α) ∂μ, ‖f x‖ ≤ ‖g x‖) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_mono_ae <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_mono_ae'.{u_1, u_2, u_3} {α : Type u_1} {ε : Type u_2} {ε' : Type u_3} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [ENorm ε] [ENorm ε'] [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε} {g : α → ε'} (h : ∀ᵐ (x : α) ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_mono_ae' <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_le_of_ae_nnnorm_bound.{u_1, u_5} {α : Type u_1} {F : Type u_5} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] {f : α → F} {C : NNReal} (hfC : ∀ᵐ (x : α) ∂μ, ‖f x‖₊ ≤ C) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ C • (μ : Set α → ENNReal) Set.univ ^ (ENNReal.toReal p)⁻¹ := by
  apply _root_.MeasureTheory.eLpNorm_le_of_ae_nnnorm_bound <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_mono_nnnorm.{u_1, u_5, u_6} {α : Type u_1} {F : Type u_5} {G : Type u_6} {m0 : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] [NormedAddCommGroup G] {f : α → F} {g : α → G} (h : ∀ (x : α), ‖f x‖₊ ≤ ‖g x‖₊) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_mono_nnnorm <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul.{u_1, u_3, u_4} {α : Type u_1} {F : Type u_3} {G : Type u_4} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] [NormedAddCommGroup G] {f : α → F} {g : α → G} {c : NNReal} (h : ∀ᵐ (x : α) ∂μ, ‖f x‖₊ ≤ c * ‖g x‖₊) (p : ENNReal) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ c • MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul <;> assumption

theorem CompatibilityTheory.MeasureTheory.le_eLpNorm_of_bddBelow.{u_1, u_3} {α : Type u_1} {F : Type u_3} {m : MeasurableSpace α} {p : ENNReal} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] (hp : p ≠ (0 : ENNReal)) (hp' : p ≠ ⊤) {f : α → F} (C : NNReal) {s : Set α} (hs : MeasurableSet s) (hf : ∀ᵐ (x : α) ∂μ, x ∈ s → C ≤ ‖f x‖₊) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : C • (μ : Set α → ENNReal) s ^ ((1 : ℝ) / ENNReal.toReal p) ≤ MeasureTheory.eLpNorm f p μ := by
  apply _root_.MeasureTheory.le_eLpNorm_of_bddBelow <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul.{u_1, u_3, u_4} {α : Type u_1} {F : Type u_3} {G : Type u_4} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedAddCommGroup F] [NormedAddCommGroup G] {f : α → F} {g : α → G} {c : ℝ} (h : ∀ᵐ (x : α) ∂μ, ‖f x‖ ≤ c * ‖g x‖) (p : ENNReal) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ ENNReal.ofReal c * MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul'.{u_1, u_5, u_6} {α : Type u_1} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} {ε : Type u_5} {ε' : Type u_6} [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace ε'] [ContinuousENorm ε'] {f : α → ε} {g : α → ε'} {c : NNReal} (h : ∀ᵐ (x : α) ∂μ, ‖f x‖ₑ ≤ (↑c : ENNReal) * ‖g x‖ₑ) (p : ENNReal) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f p μ ≤ (↑c : ENNReal) * MeasureTheory.eLpNorm g p μ := by
  apply _root_.MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul' <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm.{u_1, u_2, u_3} {𝕜 : Type u_1} {α : Type u_2} {E : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedRing 𝕜] [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E] {f : α → E} (p : ENNReal) (hf : MeasureTheory.AEStronglyMeasurable f μ) (φ : α → 𝕜) (hnew0 : MeasureTheory.AEStronglyMeasurable φ μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm (φ • f) p μ ≤ MeasureTheory.eLpNorm φ ⊤ μ * MeasureTheory.eLpNorm f p μ := by
  apply _root_.MeasureTheory.eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm.{u_1, u_2, u_3, u_4} {α : Type u_1} {E : Type u_2} {F : Type u_3} {G : Type u_4} {m : MeasurableSpace α} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : MeasureTheory.Measure α} {f : α → E} {g : α → F} {p q r : ENNReal} (hf : MeasureTheory.AEStronglyMeasurable f μ) (hg : MeasureTheory.AEStronglyMeasurable g μ) (b : E → F → G) (c : NNReal) (h : ∀ᵐ (x : α) ∂μ, ‖b (f x) (g x)‖₊ ≤ c * ‖f x‖₊ * ‖g x‖₊) [hpqr : ENNReal.HolderTriple p q r] (hnew0 : Continuous (Function.uncurry b) := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm (fun (x : α) => b (f x) (g x)) r μ ≤ (↑c : ENNReal) * MeasureTheory.eLpNorm f p μ * MeasureTheory.eLpNorm g q μ := by
  apply _root_.MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top.{u_1, u_2, u_3} {𝕜 : Type u_1} {α : Type u_2} {E : Type u_3} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α} [NormedRing 𝕜] [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [IsBoundedSMul 𝕜 E] (p : ENNReal) (f : α → E) {φ : α → 𝕜} (hφ : MeasureTheory.AEStronglyMeasurable φ μ) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm (φ • f) p μ ≤ MeasureTheory.eLpNorm φ p μ * MeasureTheory.eLpNorm f ⊤ μ := by
  apply _root_.MeasureTheory.eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top <;> assumption

theorem CompatibilityTheory.MeasureTheory.Measure.snd_map_prodMk.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {X : α → β} {Y : α → γ} {μ : MeasureTheory.Measure α} (hX : Measurable X) (hnew0 : Measurable Y := by first | assumption | fun_prop | measurability) : MeasureTheory.Measure.snd (MeasureTheory.Measure.map (fun (a : α) => (X a, Y a)) μ) = MeasureTheory.Measure.map Y μ := by
  apply _root_.MeasureTheory.Measure.snd_map_prodMk <;> assumption

theorem CompatibilityTheory.MeasureTheory.Measure.fst_map_prodMk₀.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {X : α → β} {Y : α → γ} {μ : MeasureTheory.Measure α} (hY : AEMeasurable Y μ) (hnew0 : AEMeasurable X μ := by first | assumption | fun_prop | measurability) : MeasureTheory.Measure.fst (MeasureTheory.Measure.map (fun (a : α) => (X a, Y a)) μ) = MeasureTheory.Measure.map X μ := by
  apply _root_.MeasureTheory.Measure.fst_map_prodMk₀ <;> assumption

theorem CompatibilityTheory.MeasureTheory.Measure.fst_map_prodMk.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {X : α → β} {Y : α → γ} {μ : MeasureTheory.Measure α} (hY : Measurable Y) (hnew0 : Measurable X := by first | assumption | fun_prop | measurability) : MeasureTheory.Measure.fst (MeasureTheory.Measure.map (fun (a : α) => (X a, Y a)) μ) = MeasureTheory.Measure.map X μ := by
  apply _root_.MeasureTheory.Measure.fst_map_prodMk <;> assumption

theorem CompatibilityTheory.MeasureTheory.Measure.snd_map_prodMk₀.{u_1, u_2, u_3} {α : Type u_1} {β : Type u_2} {γ : Type u_3} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {X : α → β} {Y : α → γ} {μ : MeasureTheory.Measure α} (hX : AEMeasurable X μ) (hnew0 : AEMeasurable Y μ := by first | assumption | fun_prop | measurability) : MeasureTheory.Measure.snd (MeasureTheory.Measure.map (fun (a : α) => (X a, Y a)) μ) = MeasureTheory.Measure.map Y μ := by
  apply _root_.MeasureTheory.Measure.snd_map_prodMk₀ <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_nnreal_eq_eLpNorm'.{u_1, u_2} {α : Type u_1} {ε : Type u_2} {m0 : MeasurableSpace α} [ENorm ε] [TopologicalSpace ε] {μ : MeasureTheory.Measure α} {f : α → ε} {p : NNReal} (hp : p ≠ (0 : NNReal)) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f (↑p : ENNReal) μ = MeasureTheory.eLpNorm' f (↑p : ℝ) μ := by
  apply _root_.MeasureTheory.eLpNorm_nnreal_eq_eLpNorm' <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_nnreal_eq_lintegral.{u_1, u_2} {α : Type u_1} {ε : Type u_2} {m0 : MeasurableSpace α} [ENorm ε] [TopologicalSpace ε] {μ : MeasureTheory.Measure α} {f : α → ε} {p : NNReal} (hp : p ≠ (0 : NNReal)) (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f (↑p : ENNReal) μ = (∫⁻ (x : α), ‖f x‖ₑ ^ (↑p : ℝ) ∂μ) ^ ((1 : ℝ) / (↑p : ℝ)) := by
  apply _root_.MeasureTheory.eLpNorm_nnreal_eq_lintegral <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_exponent_top.{u_1, u_2} {α : Type u_1} {ε : Type u_2} {m0 : MeasurableSpace α} [ENorm ε] [TopologicalSpace ε] {μ : MeasureTheory.Measure α} {f : α → ε} (hnew0 : MeasureTheory.AEStronglyMeasurable f μ := by first | assumption | fun_prop | measurability) : MeasureTheory.eLpNorm f ⊤ μ = MeasureTheory.eLpNormEssSup f μ := by
  apply _root_.MeasureTheory.eLpNorm_exponent_top <;> assumption

theorem CompatibilityTheory.MeasureTheory.eLpNorm_add_le'.{u_1, u_3} {α : Type u_1} {ε : Type u_3} {m : MeasurableSpace α} [TopologicalSpace ε] [ESeminormedAddMonoid ε] [ContinuousAdd ε] {μ : MeasureTheory.Measure α} {f g : α → ε} (hf : MeasureTheory.AEStronglyMeasurable f μ) (hg : MeasureTheory.AEStronglyMeasurable g μ) (p : ENNReal) : MeasureTheory.eLpNorm (f + g) p μ ≤ ENNReal.LpAddConst p * (MeasureTheory.eLpNorm f p μ + MeasureTheory.eLpNorm g p μ) := by
  apply _root_.MeasureTheory.eLpNorm_add_le' <;> assumption

end
