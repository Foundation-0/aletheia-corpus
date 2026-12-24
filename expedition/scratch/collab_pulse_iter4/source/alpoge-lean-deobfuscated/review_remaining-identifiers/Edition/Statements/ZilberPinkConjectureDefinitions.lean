/- Reading edition
Compare the public definitions with their counterparts in the proof library for Zilber
Pink Conjecture.
-/

import Statements.ZilberPinkConjecture
import P.SpecialPoints.E.EffectiveZilberPinkFormulations
import P.SpecialSubvarieties.S.ShimuraComponentBoundDefinitions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace ConjectureBridge

variable {n : ℕ}

def toL (L : ZilberPinkConjecture.PureShimura.LieLattice n) : PureShimura2.LieLattice2 n := ⟨L.c, L.alt, L.jac⟩
def fromL (L : PureShimura2.LieLattice2 n) : ZilberPinkConjecture.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem to_l_from_l (L : PureShimura2.LieLattice2 n) : toL (fromL L) = L := rfl
theorem from_l_to_l (L : ZilberPinkConjecture.PureShimura.LieLattice n) : fromL (toL L) = L := rfl

def toD (D : ZilberPinkConjecture.MixedShimura.Datum n) : MixedShimura3.ActionCompatibilityData n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def fromD (D : MixedShimura3.ActionCompatibilityData n) : ZilberPinkConjecture.MixedShimura.Datum n := ⟨fromL D.L, D.w, D.u, D.deg, D.lieCenter, D.low⟩
theorem to_d_from_d (D : MixedShimura3.ActionCompatibilityData n) : toD (fromD D) = D := rfl
theorem from_d_to_d (D : ZilberPinkConjecture.MixedShimura.Datum n) : fromD (toD D) = D := rfl

section pure
variable (L : ZilberPinkConjecture.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem periodPoints2 : ZilberPinkConjecture.PureShimura.periodPoints L = PureShimura2.periodPoints2 (toL L) := rfl
theorem dom : ZilberPinkConjecture.PureShimura.hermitianDomain L J₀ = PureShimura2.hermitianDomain2 (toL L) J₀ := rfl
theorem complexDimension2 : ZilberPinkConjecture.PureShimura.complexDimension L J₀ = PureShimura2.complexDimension2 (toL L) J₀ := rfl
theorem period_nondensity_and_density : ZilberPinkConjecture.PureShimura.Arithmetic L J₀ Γ = PureShimura2.IsArithmeticSubgroup (toL L) J₀ Γ := rfl
theorem pure_special_eq : ZilberPinkConjecture.PureShimura.Special L J₀ Γ = PureShimura2.IsSpecialSet (toL L) J₀ Γ := rfl
theorem pure_is_form_eq : ZilberPinkConjecture.PureShimura.IsForm L J₀ Γ = PureShimura2.IsForm2 (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkConjecture.PureShimura.Closed L J₀ Γ = PureShimura2.Closed2 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Closed PureShimura2.Closed2
  rewrite [pure_is_form_eq L J₀ Γ]
  exact rfl

theorem pure_subvariety_eq : ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ = PureShimura2.Subvariety2 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.Subvariety PureShimura2.Subvariety2
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkConjecture.PureShimura.chains L J₀ Γ = PureShimura2.chains2 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.chains PureShimura2.chains2
  rewrite [pure_subvariety_eq L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkConjecture.PureShimura.krullDimension L J₀ Γ = PureShimura2.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.krullDimension PureShimura2.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkConjecture.PureShimura.defect L J₀ Γ = PureShimura2.sectionMassDefect (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkConjecture.PureShimura.defect PureShimura2.sectionMassDefect
  rewrite [pure_special_eq L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem pure_optimal_eq : ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ = PureShimura2.Optimal2 (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.PureShimura.Optimal PureShimura2.Optimal2
  rewrite [pure_subvariety_eq L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem pure_atypical_eq : ZilberPinkConjecture.PureShimura.Atypical L J₀ Γ = PureShimura2.Atypical2 (toL L) J₀ Γ := by
  funext S V W
  unfold ZilberPinkConjecture.PureShimura.Atypical PureShimura2.Atypical2
  rewrite [pure_special_eq L J₀ Γ, pure_subvariety_eq L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem pure_atyp_finite_eq : ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ = PureShimura2.AtypFinite2 (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.AtypFinite PureShimura2.AtypFinite2
  rewrite [pure_special_eq L J₀ Γ, pure_subvariety_eq L J₀ Γ, pure_atypical_eq L J₀ Γ]
  exact rfl

theorem sound : ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ = PureShimura2.FinitenessConditions (toL L) J₀ Γ := by
  unfold ZilberPinkConjecture.PureShimura.WellDefined PureShimura2.FinitenessConditions
  rewrite [pure_special_eq L J₀ Γ, pure_subvariety_eq L J₀ Γ, chains L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkConjecture.PureShimuraBounds.Comp L J₀ Γ = PureShimuraBounds2.Comp2 (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.PureShimuraBounds.Comp PureShimuraBounds2.Comp2
  rewrite [pure_subvariety_eq L J₀ Γ]
  exact rfl

theorem cut : ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight L J₀ Γ = PureShimuraBounds2.CutOutInWeight2 (toL L) J₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.PureShimuraBounds.CutOutInWeight PureShimuraBounds2.CutOutInWeight2
  rewrite [pure_is_form_eq L J₀ Γ]
  exact rfl

theorem pure_optimal_bound_eq : ZilberPinkConjecture.PureShimuraBounds.OptimalBound L J₀ Γ = PureShimuraBounds2.HasComponentBounds (toL L) J₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.PureShimuraBounds.OptimalBound PureShimuraBounds2.HasComponentBounds
  rewrite [closed L J₀ Γ, cut L J₀ Γ, pure_optimal_eq L J₀ Γ, comp L J₀ Γ]
  exact rfl

theorem pure_well_defined_iff :
    (ZilberPinkConjecture.PureShimura.WellDefined L J₀ Γ ∧
      (∀ V, ZilberPinkConjecture.PureShimura.Subvariety L J₀ Γ V → {W | ZilberPinkConjecture.PureShimura.Optimal L J₀ Γ V W}.Finite) ∧
        ZilberPinkConjecture.PureShimura.AtypFinite L J₀ Γ) =
    (PureShimura2.FinitenessConditions (toL L) J₀ Γ ∧
      (∀ V, PureShimura2.Subvariety2 (toL L) J₀ Γ V → {W | PureShimura2.Optimal2 (toL L) J₀ Γ V W}.Finite) ∧
        PureShimura2.AtypFinite2 (toL L) J₀ Γ) := by
  rewrite [sound L J₀ Γ, pure_subvariety_eq L J₀ Γ, pure_optimal_eq L J₀ Γ, pure_atyp_finite_eq L J₀ Γ]
  exact rfl

end pure

theorem closed_eq : @ZilberPinkConjecture.OptimalSubvarieties.Closed = @MixedShimura2.Closed2 := rfl
theorem subvariety_eq : @ZilberPinkConjecture.OptimalSubvarieties.Subvariety = @MixedShimura2.Subvariety2 := rfl
theorem optimal_eq : @ZilberPinkConjecture.OptimalSubvarieties.Optimal = @MixedShimura2.Optimal2 := rfl
theorem zilber_pink_holds_eq : @ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds = @MixedShimura2.ZilberPinkHolds2 := rfl

section mixedModelTransfer
variable (D : ZilberPinkConjecture.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem mixed_period_points_eq : ZilberPinkConjecture.MixedShimura.periodPoints D = MixedShimura3.periodPoints2 (toD D) := rfl
theorem mixed_hermitian_domain_eq : ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀ = MixedShimura3.hermitianDomain2 (toD D) μ₀ := rfl
theorem mixed_complex_dimension_eq : ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ = MixedShimura3.complexDimension2 (toD D) μ₀ := rfl
theorem mixed_arithmetic_eq : ZilberPinkConjecture.MixedShimura.Arithmetic D μ₀ Γ = MixedShimura3.IsArithmeticSubgroup (toD D) μ₀ Γ := rfl
theorem mixed_special_eq : ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ = MixedShimura3.IsSpecialSet (toD D) μ₀ Γ := rfl
theorem mixed_is_form_eq : ZilberPinkConjecture.MixedShimura.IsForm D μ₀ Γ = MixedShimura3.IsForm2 (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem mixed_forms_eq : ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ = MixedShimura3.forms2 (toD D) μ₀ Γ := by
  unfold ZilberPinkConjecture.MixedShimura.forms MixedShimura3.forms2
  rewrite [mixed_is_form_eq D μ₀ Γ]
  exact rfl

theorem mixed_forms_le_eq : ZilberPinkConjecture.MixedShimuraBounds.formsLe D μ₀ Γ = ShimuraComponentBounds.formsLe2 (toD D) μ₀ Γ := by
  funext δ
  unfold ZilberPinkConjecture.MixedShimuraBounds.formsLe ShimuraComponentBounds.formsLe2
  rewrite [mixed_is_form_eq D μ₀ Γ]
  exact rfl

theorem mixed_cut_out_in_weight_eq : ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight D μ₀ Γ = ShimuraComponentBounds.CutOutInWeight2 (toD D) μ₀ Γ := by
  funext δ V
  unfold ZilberPinkConjecture.MixedShimuraBounds.CutOutInWeight ShimuraComponentBounds.CutOutInWeight2
  rewrite [mixed_forms_le_eq D μ₀ Γ]
  exact rfl

theorem mixed_optimal_within_eq : ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin D μ₀ Γ = ShimuraComponentBounds.OptimalWithin2 (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalWithin ShimuraComponentBounds.OptimalWithin2
  rewrite [mixed_forms_eq D μ₀ Γ]
  exact rfl

theorem mixed_comp_eq : ZilberPinkConjecture.MixedShimuraBounds.Comp D μ₀ Γ = ShimuraComponentBounds.Comp2 (toD D) μ₀ Γ := by
  funext W Z
  unfold ZilberPinkConjecture.MixedShimuraBounds.Comp ShimuraComponentBounds.Comp2
  rewrite [mixed_forms_eq D μ₀ Γ]
  exact rfl

theorem mixed_optimal_bound_eq : ZilberPinkConjecture.MixedShimuraBounds.OptimalBound D μ₀ Γ = ShimuraComponentBounds.HasComponentBounds (toD D) μ₀ Γ := by
  funext C
  unfold ZilberPinkConjecture.MixedShimuraBounds.OptimalBound ShimuraComponentBounds.HasComponentBounds
  rewrite [mixed_forms_eq D μ₀ Γ, mixed_cut_out_in_weight_eq D μ₀ Γ, mixed_optimal_within_eq D μ₀ Γ, mixed_comp_eq D μ₀ Γ]
  exact rfl

theorem mixed_statement_iff :
    ZilberPinkConjecture.OptimalSubvarieties.ZilberPinkHolds (ZilberPinkConjecture.MixedShimura.hermitianDomain D μ₀) (ZilberPinkConjecture.MixedShimura.forms D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.Special D μ₀ Γ) (ZilberPinkConjecture.MixedShimura.OrbitEquivalent D Γ)
      (ZilberPinkConjecture.MixedShimura.complexDimension D μ₀ - Module.finrank ℚ D.u) =
    MixedShimura2.ZilberPinkHolds2 (MixedShimura3.hermitianDomain2 (toD D) μ₀) (MixedShimura3.forms2 (toD D) μ₀ Γ) (MixedShimura3.IsSpecialSet (toD D) μ₀ Γ) (MixedShimura3.Eqv (toD D) Γ)
      (MixedShimura3.complexDimension2 (toD D) μ₀ - Module.finrank ℚ (toD D).u) := by
  rewrite [mixed_forms_eq D μ₀ Γ, mixed_special_eq D μ₀ Γ, mixed_hermitian_domain_eq D μ₀, mixed_complex_dimension_eq D μ₀, zilber_pink_holds_eq]
  exact rfl

end mixedModelTransfer

theorem pure_zilber_pink_iff : ZilberPinkConjecture.PureShimura.ZilberPink ↔ PureShimura2.ZilberPink2 :=
  ⟨fun h n L J₀ Γ a b => (pure_well_defined_iff (fromL L) J₀ Γ).mp (h n (fromL L) J₀ Γ a b),
   fun h n L J₀ Γ a b => (pure_well_defined_iff L J₀ Γ).mpr (h n (toL L) J₀ Γ a b)⟩

theorem mixed_zilber_pink_iff : ZilberPinkConjecture.MixedShimura.ZilberPink ↔ MixedShimura3.ZilberPink2 :=
  ⟨fun h n D μ₀ Γ a b => (mixed_statement_iff (fromD D) μ₀ Γ).mp (h n (fromD D) μ₀ Γ a b),
   fun h n D μ₀ Γ a b => (mixed_statement_iff D μ₀ Γ).mpr (h n (toD D) μ₀ Γ a b)⟩

theorem pure_effective_bound_iff : ZilberPinkConjecture.PureShimuraBounds.EffectiveBound ↔ PureShimuraBounds2.AckermannComponentBoundsForm :=
  ⟨fun h n L J₀ Γ s a b c => (congrFun (pure_optimal_bound_eq (fromL L) J₀ Γ) _).mp (h n (fromL L) J₀ Γ s a b c),
   fun h n L J₀ Γ s a b c => (congrFun (pure_optimal_bound_eq L J₀ Γ) _).mpr (h n (toL L) J₀ Γ s a b c)⟩

theorem mixed_effective_bound_iff : ZilberPinkConjecture.MixedShimuraBounds.EffectiveBound ↔ ShimuraComponentBounds.AckermannComponentBoundsForm :=
  ⟨fun h n D μ₀ Γ s a b c => (congrFun (mixed_optimal_bound_eq (fromD D) μ₀ Γ) _).mp (h n (fromD D) μ₀ Γ s a b c),
   fun h n D μ₀ Γ s a b c => (congrFun (mixed_optimal_bound_eq D μ₀ Γ) _).mpr (h n (toD D) μ₀ Γ s a b c)⟩

theorem iff : ZilberPinkConjecture.Statement ↔ PureShimura2.ZilberPink2 ∧ MixedShimura3.ZilberPink2 ∧ PureShimuraBounds2.AckermannComponentBoundsForm ∧ ShimuraComponentBounds.AckermannComponentBoundsForm :=
  and_congr pure_zilber_pink_iff (and_congr mixed_zilber_pink_iff (and_congr pure_effective_bound_iff mixed_effective_bound_iff))

end ConjectureBridge
