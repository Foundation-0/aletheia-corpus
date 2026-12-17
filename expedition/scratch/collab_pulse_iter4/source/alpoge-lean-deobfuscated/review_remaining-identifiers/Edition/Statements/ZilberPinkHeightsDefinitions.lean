/- Reading edition
Compare the public definitions with their counterparts in the proof library for Zilber
Pink Heights.
-/

import Statements.ZilberPinkHeights
import P.SpecialPoints.A.ArithmeticIntersectionBoundStatement
import P.SpecialSubvarieties.E.EffectiveShimuraModelDefinitions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace HeightsBridge

variable {n : ℕ}

def toL (L : ZilberPinkHeights.PureShimura.LieLattice n) : PureShimura2.LieLattice2 n := ⟨L.c, L.alt, L.jac⟩
def fromL (L : PureShimura2.LieLattice2 n) : ZilberPinkHeights.PureShimura.LieLattice n := ⟨L.c, L.alt, L.jac⟩
theorem to_l_from_l (L : PureShimura2.LieLattice2 n) : toL (fromL L) = L := rfl
theorem from_l_to_l (L : ZilberPinkHeights.PureShimura.LieLattice n) : fromL (toL L) = L := rfl

def toD (D : ZilberPinkHeights.MixedShimura.Datum n) : MixedShimura3.ActionCompatibilityData n := ⟨toL D.L, D.w, D.u, D.deg, D.cen, D.low⟩
def fromD (D : MixedShimura3.ActionCompatibilityData n) : ZilberPinkHeights.MixedShimura.Datum n := ⟨fromL D.L, D.w, D.u, D.deg, D.lieCenter, D.low⟩
theorem to_d_from_d (D : MixedShimura3.ActionCompatibilityData n) : toD (fromD D) = D := rfl
theorem from_d_to_d (D : ZilberPinkHeights.MixedShimura.Datum n) : fromD (toD D) = D := rfl

section pure
variable (L : ZilberPinkHeights.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem periodPoints2 : ZilberPinkHeights.PureShimura.periodPoints L = PureShimura2.periodPoints2 (toL L) := rfl
theorem dom : ZilberPinkHeights.PureShimura.hermitianDomain L J₀ = PureShimura2.hermitianDomain2 (toL L) J₀ := rfl
theorem complexDimension2 : ZilberPinkHeights.PureShimura.complexDimension L J₀ = PureShimura2.complexDimension2 (toL L) J₀ := rfl
theorem pure_special_eq : ZilberPinkHeights.PureShimura.Special L J₀ Γ = PureShimura2.IsSpecialSet (toL L) J₀ Γ := rfl
theorem pure_is_form_eq : ZilberPinkHeights.PureShimura.IsForm L J₀ Γ = PureShimura2.IsForm2 (toL L) J₀ Γ :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩⟩

theorem closed : ZilberPinkHeights.PureShimura.Closed L J₀ Γ = PureShimura2.Closed2 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Closed PureShimura2.Closed2
  rewrite [pure_is_form_eq L J₀ Γ]
  exact rfl

theorem pure_subvariety_eq : ZilberPinkHeights.PureShimura.Subvariety L J₀ Γ = PureShimura2.Subvariety2 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.Subvariety PureShimura2.Subvariety2
  rewrite [closed L J₀ Γ]
  exact rfl

theorem chains : ZilberPinkHeights.PureShimura.chains L J₀ Γ = PureShimura2.chains2 (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.chains PureShimura2.chains2
  rewrite [pure_subvariety_eq L J₀ Γ]
  exact rfl

theorem dim : ZilberPinkHeights.PureShimura.krullDimension L J₀ Γ = PureShimura2.dim (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.krullDimension PureShimura2.dim
  rewrite [chains L J₀ Γ]
  exact rfl

theorem defect : ZilberPinkHeights.PureShimura.defect L J₀ Γ = PureShimura2.sectionMassDefect (toL L) J₀ Γ := by
  funext W
  unfold ZilberPinkHeights.PureShimura.defect PureShimura2.sectionMassDefect
  rewrite [pure_special_eq L J₀ Γ, dim L J₀ Γ]
  exact rfl

theorem pure_optimal_eq : ZilberPinkHeights.PureShimura.Optimal L J₀ Γ = PureShimura2.Optimal2 (toL L) J₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.PureShimura.Optimal PureShimura2.Optimal2
  rewrite [pure_subvariety_eq L J₀ Γ, defect L J₀ Γ]
  exact rfl

theorem comp : ZilberPinkHeights.PureShimuraBounds.Comp L J₀ Γ = PureShimuraBounds2.Comp2 (toL L) J₀ Γ := by
  funext W Z
  unfold ZilberPinkHeights.PureShimuraBounds.Comp PureShimuraBounds2.Comp2
  rewrite [pure_subvariety_eq L J₀ Γ]
  exact rfl

theorem level2 : ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ = PureShimuraBounds2.level2 (toL L) J₀ := rfl
theorem index : ZilberPinkHeights.PureShimuraBounds.Index L J₀ Γ = PureShimuraBounds2.Index2 (toL L) J₀ Γ := rfl
theorem small : ZilberPinkHeights.PureShimuraBounds.Small L = PureShimuraBounds2.Small2 (toL L) := rfl
theorem exists_complex_matrix_of_commute : ZilberPinkHeights.PureShimuraBounds.ComplexityAtMost L J₀ Γ = PureShimuraBounds2.ComplexityAtMost2 (toL L) J₀ Γ := rfl
theorem fg : ZilberPinkHeights.PureShimuraBounds.FinitelyGeneratedOfDegree = PureShimuraBounds2.FinitelyGeneratedOfDegree2 := rfl
theorem ackermannBound2 : ZilberPinkHeights.PureShimuraBounds.ackermannBound = PureShimuraBounds2.ackermannBound2 := rfl

theorem slotDegree (k x : ℕ) : ZilberPinkHeights.PureShimuraBounds.iteratedTower k x = PureShimuraBounds2.slotDegree k x := by
  induction k with
  | zero => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, PureShimuraBounds2.slotDegree]
  | succ k ih => simp only [ZilberPinkHeights.PureShimuraBounds.iteratedTower, PureShimuraBounds2.slotDegree, ih]

theorem om : ZilberPinkHeights.PureShimuraBounds.towerBound = PureShimuraBounds2.SampleDomain := by
  funext a b c d
  unfold ZilberPinkHeights.PureShimuraBounds.towerBound PureShimuraBounds2.SampleDomain
  exact slotDegree _ _

variable {r : ℕ} (θ : Fin r → ZilberPinkHeights.PureShimura.FrameMatrix L J₀ → ℂ)

theorem cone : ZilberPinkHeights.PureShimuraBounds.cone L J₀ θ = PureShimuraBounds2.cone2 (toL L) J₀ θ := rfl
theorem ceMinBound : ZilberPinkHeights.PureShimuraBounds.CutOutOverField L J₀ θ = PureShimuraBounds2.CutOutOverField2 (toL L) J₀ θ := rfl
theorem pure_cut_out_over_integers_eq : ZilberPinkHeights.PureShimuraBounds.CutOutOverIntegers L J₀ θ = PureShimuraBounds2.CutOutOverIntegers2 (toL L) J₀ θ := rfl

theorem modularModel (R : ℕ) (ζ : ℂ) : ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ Γ R ζ ↔ PureShimuraBounds2.ProjectiveModel2 (toL L) J₀ θ Γ R ζ := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, h.alg, h.eqn⟩⟩
  · have f := h.form
    rewrite [pure_is_form_eq L J₀ Γ] at f
    exact f
  · rewrite [pure_is_form_eq L J₀ Γ]
    exact h.form

theorem unmatched_card_bound_of_mixing : ZilberPinkHeights.PureShimuraBounds.FewOptimal L J₀ Γ θ = PureShimuraBounds2.FewOptimal2 (toL L) J₀ Γ θ := by
  funext K ω ω' V
  unfold ZilberPinkHeights.PureShimuraBounds.FewOptimal PureShimuraBounds2.FewOptimal2
  rewrite [pure_optimal_eq L J₀ Γ, comp L J₀ Γ, ceMinBound L J₀ θ, pure_special_eq L J₀ Γ, exists_complex_matrix_of_commute L J₀ Γ]
  exact rfl

theorem pure_model_bound_eq : ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ = PureShimuraBounds2.ModelBound2 (toL L) J₀ θ Γ := by
  funext ζ C κ
  unfold ZilberPinkHeights.PureShimuraBounds.ModelBound PureShimuraBounds2.ModelBound2
  rewrite [closed L J₀ Γ, unmatched_card_bound_of_mixing L J₀ Γ θ, ceMinBound L J₀ θ, fg]
  exact rfl

theorem subgroup_bounds_of_equation_height : ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ = PureShimuraBounds2.optimalSubsetBounds (toL L) J₀ θ Γ := by
  funext c
  unfold ZilberPinkHeights.PureShimuraBounds.OptimalHeights PureShimuraBounds2.optimalSubsetBounds
  rewrite [closed L J₀ Γ, pure_optimal_eq L J₀ Γ, dim L J₀ Γ, pure_cut_out_over_integers_eq L J₀ θ, cone L J₀ θ]
  exact rfl

theorem body (M s : ℕ) (ζ : ℂ) :
    (ZilberPinkHeights.PureShimuraBounds.ProjectiveModel L J₀ θ (Γ ⊓ ZilberPinkHeights.PureShimuraBounds.congruenceSubgroup L J₀ M) (ZilberPinkHeights.PureShimuraBounds.ackermannBound s) ζ ∧
      ZilberPinkHeights.PureShimuraBounds.ModelBound L J₀ θ Γ ζ (ZilberPinkHeights.PureShimuraBounds.towerBound n (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)))
        (ZilberPinkHeights.PureShimuraBounds.ackermannBound (ZilberPinkHeights.PureShimuraBounds.ackermannBound s)) ∧
      ZilberPinkHeights.PureShimuraBounds.OptimalHeights L J₀ θ Γ fun b => ZilberPinkHeights.PureShimuraBounds.ackermannBound^[12] (b + s)) ↔
    (PureShimuraBounds2.ProjectiveModel2 (toL L) J₀ θ (Γ ⊓ PureShimuraBounds2.level2 (toL L) J₀ M) (PureShimuraBounds2.ackermannBound2 s) ζ ∧
      PureShimuraBounds2.ModelBound2 (toL L) J₀ θ Γ ζ (PureShimuraBounds2.SampleDomain n (PureShimuraBounds2.ackermannBound2 (PureShimuraBounds2.ackermannBound2 s))) (PureShimuraBounds2.ackermannBound2 (PureShimuraBounds2.ackermannBound2 s)) ∧
      PureShimuraBounds2.optimalSubsetBounds (toL L) J₀ θ Γ fun b => PureShimuraBounds2.ackermannBound2^[12] (b + s)) := by
  rewrite [pure_model_bound_eq L J₀ Γ θ, subgroup_bounds_of_equation_height L J₀ Γ θ, om, ackermannBound2, level2 L J₀]
  exact and_congr (modularModel L J₀ _ θ _ _) Iff.rfl

end pure

theorem closed_eq : @ZilberPinkHeights.OptimalSubvarieties.Closed = @MixedShimura2.Closed2 := rfl
theorem subvariety_eq : @ZilberPinkHeights.OptimalSubvarieties.Subvariety = @MixedShimura2.Subvariety2 := rfl
theorem optimal_eq : @ZilberPinkHeights.OptimalSubvarieties.Optimal = @MixedShimura2.Optimal2 := rfl

section mixedModelTransfer
variable (D : ZilberPinkHeights.MixedShimura.Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

theorem mixed_period_points_eq : ZilberPinkHeights.MixedShimura.periodPoints D = MixedShimura3.periodPoints2 (toD D) := rfl
theorem mixed_hermitian_domain_eq : ZilberPinkHeights.MixedShimura.hermitianDomain D μ₀ = MixedShimura3.hermitianDomain2 (toD D) μ₀ := rfl
theorem mixed_complex_dimension_eq : ZilberPinkHeights.MixedShimura.complexDimension D μ₀ = MixedShimura3.complexDimension2 (toD D) μ₀ := rfl
theorem mixed_arithmetic_eq : ZilberPinkHeights.MixedShimura.Arithmetic D μ₀ Γ = MixedShimura3.IsArithmeticSubgroup (toD D) μ₀ Γ := rfl
theorem mixed_special_eq : ZilberPinkHeights.MixedShimura.Special D μ₀ Γ = MixedShimura3.IsSpecialSet (toD D) μ₀ Γ := rfl
theorem mixed_is_form_eq : ZilberPinkHeights.MixedShimura.IsForm D μ₀ Γ = MixedShimura3.IsForm2 (toD D) μ₀ Γ :=
  funext fun _ => funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩⟩

theorem mixed_forms_eq : ZilberPinkHeights.MixedShimura.forms D μ₀ Γ = MixedShimura3.forms2 (toD D) μ₀ Γ := by
  unfold ZilberPinkHeights.MixedShimura.forms MixedShimura3.forms2
  rewrite [mixed_is_form_eq D μ₀ Γ]
  exact rfl

theorem mixed_optimal_within_eq : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ Γ = ShimuraComponentBounds.OptimalWithin2 (toD D) μ₀ Γ := by
  funext V W
  unfold ZilberPinkHeights.MixedShimuraBounds.OptimalWithin ShimuraComponentBounds.OptimalWithin2
  rewrite [mixed_forms_eq D μ₀ Γ]
  exact rfl

theorem mixed_forms_fun_eq : ZilberPinkHeights.MixedShimura.forms D μ₀ = MixedShimura3.forms2 (toD D) μ₀ := funext fun Γ => mixed_forms_eq D μ₀ Γ
theorem mixed_optimal_within_fun_eq : ZilberPinkHeights.MixedShimuraBounds.OptimalWithin D μ₀ = ShimuraComponentBounds.OptimalWithin2 (toD D) μ₀ := funext fun Γ => mixed_optimal_within_eq D μ₀ Γ
theorem mixed_index_eq : ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ = ShimuraComponentBounds.Index2 (toD D) μ₀ Γ := rfl
theorem mixed_small_eq : ZilberPinkHeights.MixedShimuraBounds.Small D = ShimuraComponentBounds.Small2 (toD D) := rfl
theorem mixed_ackermann_bound_eq : ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound = ShimuraComponentBounds.Q.ackermannBound2 := rfl

variable {κ : Type} (θ : (Fin n → ℂ) → κ → ℂ)

theorem mixed_cut_out_over_integers_eq : ZilberPinkHeights.MixedShimuraBounds.Models.CutOutOverIntegers D μ₀ θ = ShimuraComponentBounds.Q.CutOutOverIntegers2 (toD D) μ₀ θ := rfl
theorem mixed_eqns_eq : ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ = ShimuraComponentBounds.Q.Eqns2 (toD D) μ₀ Γ θ := rfl

theorem mixed_heights_at_most_eq : ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ = ShimuraComponentBounds.Q.HeightsAtMost2 (toD D) μ₀ Γ θ := by
  funext c
  unfold ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost ShimuraComponentBounds.Q.HeightsAtMost2
  rewrite [mixed_forms_fun_eq D μ₀, mixed_optimal_within_fun_eq D μ₀, mixed_cut_out_over_integers_eq D μ₀ θ]
  exact rfl

theorem mixed_model_iff [Fintype κ] (R : ℕ) : ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ R ↔ ShimuraComponentBounds.Q.ImportedModel (toD D) μ₀ Γ θ R := by
  refine ⟨fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩, fun h => ⟨h.card, ?_, h.ne, h.sep, ?_, h.eqn⟩⟩
  · have f := h.form
    rewrite [mixed_is_form_eq D μ₀ Γ] at f
    exact f
  · have f := h.cl
    rewrite [mixed_forms_eq D μ₀ Γ] at f
    exact f
  · rewrite [mixed_is_form_eq D μ₀ Γ]
    exact h.form
  · rewrite [mixed_forms_eq D μ₀ Γ]
    exact h.cl

theorem mixed_statement_iff [Fintype κ] (N s : ℕ) :
    (ZilberPinkHeights.MixedShimuraBounds.Index D μ₀ Γ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Model D μ₀ Γ θ (ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound s) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.Eqns D μ₀ Γ θ (fun ω => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (ω + s)) ∧
      ZilberPinkHeights.MixedShimuraBounds.Models.HeightsAtMost D μ₀ Γ θ fun b => ZilberPinkHeights.MixedShimuraBounds.Models.ackermannBound (b + s)) ↔
    (ShimuraComponentBounds.Index2 (toD D) μ₀ Γ (ShimuraComponentBounds.Q.ackermannBound2 s) ∧ (∀ γ ∈ Γ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧
      ShimuraComponentBounds.Q.ImportedModel (toD D) μ₀ Γ θ (ShimuraComponentBounds.Q.ackermannBound2 s) ∧
      ShimuraComponentBounds.Q.Eqns2 (toD D) μ₀ Γ θ (fun ω => ShimuraComponentBounds.Q.ackermannBound2 (ω + s)) ∧
      ShimuraComponentBounds.Q.HeightsAtMost2 (toD D) μ₀ Γ θ fun b => ShimuraComponentBounds.Q.ackermannBound2 (b + s)) := by
  rewrite [mixed_index_eq D μ₀ Γ, mixed_eqns_eq D μ₀ Γ θ, mixed_heights_at_most_eq D μ₀ Γ θ, mixed_ackermann_bound_eq]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr (mixed_model_iff D μ₀ Γ θ _) Iff.rfl))

end mixedModelTransfer

def pureModelHeights : Prop := PureShimuraBounds2.everyAtom fun {n} L J₀ M s => ∀ Γ, PureShimuraBounds2.Index2 L J₀ Γ s →
  ∃ (r : ℕ) (θ : Fin r → PureShimura2.Frame2 L J₀ → ℂ), ∃ ζ,
    PureShimuraBounds2.ProjectiveModel2 L J₀ θ (Γ ⊓ PureShimuraBounds2.level2 L J₀ M) (PureShimuraBounds2.ackermannBound2 s) ζ ∧
      PureShimuraBounds2.ModelBound2 L J₀ θ Γ ζ (PureShimuraBounds2.SampleDomain n (PureShimuraBounds2.ackermannBound2 (PureShimuraBounds2.ackermannBound2 s))) (PureShimuraBounds2.ackermannBound2 (PureShimuraBounds2.ackermannBound2 s)) ∧
      PureShimuraBounds2.optimalSubsetBounds L J₀ θ Γ fun b => PureShimuraBounds2.ackermannBound2^[12] (b + s)

def pureAnyModelBounds : Prop := PureShimuraBounds2.everyAtom fun {n} L J₀ M s => ∀ Γ, PureShimuraBounds2.Index2 L J₀ Γ s →
  ∀ (r : ℕ) (θ : Fin r → PureShimura2.Frame2 L J₀ → ℂ) ζ, PureShimuraBounds2.ProjectiveModel2 L J₀ θ (Γ ⊓ PureShimuraBounds2.level2 L J₀ M) s ζ → ∃ ξ,
    PureShimuraBounds2.ProjectiveModel2 L J₀ θ (Γ ⊓ PureShimuraBounds2.level2 L J₀ M) (PureShimuraBounds2.ackermannBound2 s) ξ ∧
      PureShimuraBounds2.ModelBound2 L J₀ θ Γ ξ (PureShimuraBounds2.SampleDomain n (PureShimuraBounds2.ackermannBound2 (PureShimuraBounds2.ackermannBound2 s))) (PureShimuraBounds2.ackermannBound2 (PureShimuraBounds2.ackermannBound2 s)) ∧
      PureShimuraBounds2.optimalSubsetBounds L J₀ θ Γ fun b => PureShimuraBounds2.ackermannBound2^[12] (b + s)

theorem model_heights_of_full_bounds (h : PureShimuraBounds2.existsModelWithFullBounds) : pureModelHeights := fun n L J₀ M s a b c d e Γ i => by
  obtain ⟨r, θ, ζ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i
  exact ⟨r, θ, ζ, m, u, v⟩

theorem any_model_bounds_of_intersection (h : PureShimuraBounds2.ArithmeticIntersectionBounds) : pureAnyModelBounds := fun n L J₀ M s a b c d e Γ i r θ ζ g => by
  obtain ⟨ξ, m, u, -, v⟩ := h n L J₀ M s a b c d e Γ i r θ ζ g
  exact ⟨ξ, m, u, v⟩

theorem pure_model_heights_iff : ZilberPinkHeights.PureShimuraBounds.ModelHeights ↔ pureModelHeights :=
  ⟨fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (fromL L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body (fromL L) J₀ Γ θ M s ζ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i => by
    obtain ⟨r, θ, ζ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i
    exact ⟨r, θ, ζ, (body L J₀ Γ θ M s ζ).mpr m⟩⟩

theorem pure_any_model_bounds_iff : ZilberPinkHeights.PureShimuraBounds.AnyModelBounds ↔ pureAnyModelBounds :=
  ⟨fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (fromL L) J₀ M s a b c d e Γ i r θ ζ ((modularModel (fromL L) J₀ _ θ s ζ).mpr g)
    exact ⟨ξ, (body (fromL L) J₀ Γ θ M s ξ).mp m⟩,
   fun h n L J₀ M s a b c d e Γ i r θ ζ g => by
    obtain ⟨ξ, m⟩ := h n (toL L) J₀ M s a b c d e Γ i r θ ζ ((modularModel L J₀ _ θ s ζ).mp g)
    exact ⟨ξ, (body L J₀ Γ θ M s ξ).mpr m⟩⟩

theorem mixed_model_heights_iff : ZilberPinkHeights.MixedShimuraBounds.Models.Heights ↔ ShimuraComponentBounds.Q.EffectiveMixedShimuraModelForm :=
  ⟨fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (fromD D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (mixed_statement_iff (fromD D) μ₀ Λ θ N s).mp m⟩,
   fun h n D μ₀ N s a b c d => by
    obtain ⟨Λ, κ, f, θ, m⟩ := h n (toD D) μ₀ N s a b c d
    exact ⟨Λ, κ, f, θ, (mixed_statement_iff D μ₀ Λ θ N s).mpr m⟩⟩

theorem iff : ZilberPinkHeights.Statement ↔ pureModelHeights ∧ pureAnyModelBounds ∧ ShimuraComponentBounds.Q.EffectiveMixedShimuraModelForm :=
  and_congr pure_model_heights_iff (and_congr pure_any_model_bounds_iff mixed_model_heights_iff)

theorem of (a : PureShimuraBounds2.existsModelWithFullBounds) (b : PureShimuraBounds2.ArithmeticIntersectionBounds) (c : ShimuraComponentBounds.Q.EffectiveMixedShimuraModelForm) : ZilberPinkHeights.Statement :=
  iff.mpr ⟨model_heights_of_full_bounds a, any_model_bounds_of_intersection b, c⟩

end HeightsBridge
