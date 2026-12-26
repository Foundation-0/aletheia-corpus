/- Reading edition
Relates germ representatives to sequences, computes cardinality of ultraproduct sets from
eventual cardinalities, and embeds quotients of forms into rational functions over a
field.
-/

import P.AdditionalResults.U.UltraproductCurveChainReduction
import P.AdditionalResults.P.PlaceOrdersOfProjectivePointsAndCurves
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.TraceForms.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 SpecializationProperty)
open scoped Classical
theorem eventually_out_eq_of_eq {X : Type} {a : Germ hyperfilterNat X} {f : ℕ → X} (h : a = f) : ∀ᶠ n in hyperfilterNat, germRep a n = f n := h ▸ eventually_out_coe f
theorem ncard_of_eventually_card {X : Type} [Nonempty X] {T : ℕ → Finset X} {e : ℕ} (h : ∀ᶠ n in hyperfilterNat, (T n).card = e) :
    {x : Germ hyperfilterNat X | ∀ᶠ n in hyperfilterNat, germRep x n ∈ T n}.ncard = e := by
  obtain ⟨g, hg⟩ := (h.mono fun n h => show ∃ g : Fin e → X, g.Injective ∧ ∀ x, x ∈ T n ↔ ∃ i, x = g i from
    ⟨fun i => ((T n).equivFinOfCardEq h).symm i, Subtype.val_injective.comp (Equiv.injective _),
      fun x => ⟨fun m => ⟨(T n).equivFinOfCardEq h ⟨x, m⟩, by simp⟩, fun ⟨_, y⟩ => y ▸ Subtype.property _⟩⟩).choice
  have : {x : Germ hyperfilterNat X | ∀ᶠ n in hyperfilterNat, germRep x n ∈ T n} = Set.range fun i => ((fun n => g n i : ℕ → X) : Germ hyperfilterNat X) := by
    ext x
    refine (eventually_congr (hg.mono fun n a => a.2 _)).trans (Ultrafilter.eventually_exists_iff.trans
      (exists_congr fun i => ?_))
    exact ⟨fun a => ((out_coe_eq x).symm.trans (Germ.coe_eq.2 a)).symm, fun a => eventually_out_eq_of_eq a.symm⟩
  rw [this, Set.ncard_range_of_injective fun i j k => ((Germ.coe_eq.1 k).and hg).exists.elim fun n a => a.2.1 a.1]
  simp
theorem coeff_vector_smul {x y : Fin 3 → Q} : (∃ c : Q, x = c • y) ↔ ∀ᶠ n in hyperfilterNat, ∃ c : Qbar, germFamilyRep n x = c • germFamilyRep n y := by
  refine ⟨fun ⟨c, e⟩ => (eventually_all.2 fun i => eventually_out_mul c (y i)).mono fun n h => ⟨germRep c n, e ▸ funext h⟩, fun h => ?_⟩
  obtain ⟨c, h⟩ := h.choice
  refine ⟨(c : Germ hyperfilterNat Qbar), funext fun i => germ_eq_iff_eventually.2 ?_⟩
  filter_upwards [h, eventually_out_mul (c : Germ hyperfilterNat Qbar) (y i), eventually_out_coe c] with n a b d
  exact (congrFun a i).trans (b.trans (congrArg (· * _) d)).symm
theorem ratio_mem_ratioField2 {κ : Type} [Field κ] {A B : ArithmeticCompatibleForms κ 2} {d : ℕ} (a : A.IsHomogeneous d) (b : B.IsHomogeneous d) : survives A B ∈ ratioField κ := by
  have x0 : algebraMap (ArithmeticCompatibleForms κ 2) (Frame2 κ) (X 0) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero 0)
  have k : ∀ A : ArithmeticCompatibleForms κ 2, A.IsHomogeneous d → ∃ y ∈ ratioField κ, algebraMap _ (Frame2 κ) A = algebraMap (ArithmeticCompatibleForms κ 2) _ (X 0) ^ d * y :=
    fun A h => ⟨aeval (fun i => survives (X i) (X 0)) A, Algebra.adjoin_le (S := (ratioField κ).toSubalgebra) (Set.range_subset_iff.2
      fun i => IntermediateField.subset_adjoin _ _ ⟨(i, 0), rfl⟩) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨A, rfl⟩),
      (DFunLike.congr_fun (aeval_unique (IsScalarTower.toAlgHom κ _ (Frame2 κ))) A).trans ((congrArg (aeval · A)
        (funext fun i => (mul_div_cancel₀ _ x0).symm)).trans (ArithmeticBackground.aeval_smul_of_is_homogeneous h _ _))⟩
  obtain ⟨y, hYMem, y2⟩ := k A a
  obtain ⟨z, hZMem, hZEq⟩ := k B b
  rw [survives, y2, hZEq, mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  exact div_mem hYMem hZMem
theorem doubleLowerThreshold {κ W : Type} [Field κ] [Field W] (Θ : ArithmeticCompatibleForms κ 2 →+* W) (h : ∀ A d, A.IsHomogeneous d → Θ A = 0 → A = 0) :
    ∃ θ : Frame2 κ →+* RatFunc W, ∀ A B d, A.IsHomogeneous d → B.IsHomogeneous d → θ (survives A B) = RatFunc.C (Θ A / Θ B) := by
  obtain ⟨g, g1, g2⟩ : ∃ g : ArithmeticCompatibleForms κ 2 →+* RatFunc W, Function.Injective g ∧ ∀ A d, A.IsHomogeneous d →
      g A = RatFunc.C (Θ A) * RatFunc.X ^ d := by
    refine ⟨(algebraMap _ _).comp ((Polynomial.mapRingHom Θ).comp ArithmeticBackground.homogeneousComponentSeries.toRingHom), (IsFractionRing.injective _ _).comp
      ((injective_iff_map_eq_zero _).2 fun A z => ?_), fun A d a => by simp [ArithmeticBackground.component_series_of_homogeneous a]⟩
    rw [← sum_homogeneousComponent A]
    exact Finset.sum_eq_zero fun d _ => h _ d (homogeneousComponent_isHomogeneous _ _) (by
      simpa [ArithmeticBackground.coeff_component_series] using congrArg (·.coeff d) z)
  refine ⟨IsFractionRing.lift g1, fun A B d a b => ?_⟩
  rw [survives, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, g2 A d a, g2 B d b,
    mul_div_mul_right _ _ (pow_ne_zero _ RatFunc.X_ne_zero), map_div₀]
theorem algebraMap_eq_ratio {κ : Type} [Field κ] (c : κ) : algebraMap κ (Frame2 κ) c = survives (C c) 1 := by rw [survives, map_one, div_one]; rfl

end SupplementaryConditions.TraceForms.U
