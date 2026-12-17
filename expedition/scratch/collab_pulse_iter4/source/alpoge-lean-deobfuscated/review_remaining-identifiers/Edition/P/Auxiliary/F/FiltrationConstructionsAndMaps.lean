/- Reading edition
Builds basic filtrations such as constants, indicators, translates, scalings, truncations,
discretizations, sums, finite joins and pushforwards along value-preserving monotone maps,
and proves step formulas and compatibility of these maps with the constructions.
-/

module

public import P.Auxiliary.F.FiltrationsOnValuedLattices
import P.Auxiliary.F.FiltrationConstructions
import P.Auxiliary.F.FiniteStepFiltrationStructure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]

theorem valid_const (c : ℝ) : IsFiltration (L := L) fun a => if a ≤ c then ⊤ else ⊥ :=
  RealFiltrations.valid_const c
def const (c : ℝ) : Filtration2 L := of_dist_le2 (fun a => if a ≤ c then ⊤ else ⊥) (valid_const c)
theorem valid_indicator (S : L) : IsFiltration fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  RealFiltrations.valid_indicator S
def indicator2 (S : L) : Filtration2 L := of_dist_le2 (fun a => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (valid_indicator S)
theorem valid_translate (x : Filtration2 L) (c : ℝ) : IsFiltration fun a => x.step (a - c) :=
  RealFiltrations.valid_translate x c
def translate2 (x : Filtration2 L) (c : ℝ) : Filtration2 L := of_dist_le2 (fun a => x.step (a - c)) (valid_translate x c)
theorem valid_scale (t : ℝ≥0) (x : Filtration2 L) :
    IsFiltration fun a => if t = 0 then (const 0 : Filtration2 L).step a else x.step (a / t) := by
  by_cases h : t = 0
  · simpa only [if_pos h] using (const 0 : Filtration2 L).isFiltration_step
  · simpa only [if_neg h] using
      RealFiltrations.valid_dilate x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h))
def scale_transfer_props (t : ℝ≥0) (x : Filtration2 L) : Filtration2 L :=
  of_dist_le2 (fun a => if t = 0 then (const 0 : Filtration2 L).step a else x.step (a / t)) (valid_scale t x)
theorem valid_truncate (A : ℝ≥0) (x : Filtration2 L) :
    IsFiltration fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ :=
  RealFiltrations.valid_truncate A x
def truncate2 (A : ℝ≥0) (x : Filtration2 L) : Filtration2 L :=
  of_dist_le2 (fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (valid_truncate A x)
theorem valid_discretize (δ θ : ℝ) (hδ : 0 < δ) (x : Filtration2 L) :
    IsFiltration fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  RealFiltrations.valid_discretize θ hδ x
def discretize (δ θ : ℝ) (hδ : 0 < δ) (x : Filtration2 L) : Filtration2 L :=
  of_dist_le2 (fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉)) (valid_discretize δ θ hδ x)
private theorem map_bot_eq_bot_of_val_eq {L' : Type*} [CompleteValuedLattice L'] {f : L →o L'} (hWitness : ∀ a, val (f a) = val a) :
    f ⊥ = ⊥ :=
  CompleteValuedLattice.eq_bot_of_val_nonpos ((hWitness ⊥).trans_le CompleteValuedLattice.val_bot.le)
theorem valid_map {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (x : Filtration2 L) : IsFiltration fun a => f (x.step a) :=
  RealFiltrations.valid_map_bounded f.monotone (C := 1) (fun a b _ => by simp [hWitness]) ht
    (map_bot_eq_bot_of_val_eq hWitness) x
def map2 {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : Filtration2 L) : Filtration2 L' := of_dist_le2 (fun a => f (x.step a)) (valid_map f hWitness ht x)
theorem valid_map_bounded {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ)
    (hWitness : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : Filtration2 L) :
    IsFiltration fun a => f (x.step a) :=
  RealFiltrations.valid_map_bounded f.monotone hWitness ht hb x
def mapBounded {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C : ℝ)
    (hWitness : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : Filtration2 L) :
    Filtration2 L' := of_dist_le2 (fun a => f (x.step a)) (valid_map_bounded f C hWitness ht hb x)
theorem valid_sum (x y : Filtration2 L) :
    IsFiltration fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) :=
  RealFiltrations.valid_sum x y
def sum2 (x y : Filtration2 L) : Filtration2 L :=
  of_dist_le2 (fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (valid_sum x y)
structure MonotoneWithLinearGrowth (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  linear_growth : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem levelSets_lp {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) (x : Filtration2 L) :
    IsFiltration fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.linear_growth.elim fun _ hC => RealFiltrations.levelSets_lp h.mono hC x
def comp (φ : ℝ → ℝ) (h : MonotoneWithLinearGrowth φ) (x : Filtration2 L) : Filtration2 L :=
  of_dist_le2 (fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b) (levelSets_lp h x)
theorem valid_finite_sup {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    IsFiltration fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i :=
  RealFiltrations.valid_finite_sup s S β h
def join2 {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : Filtration2 L :=
  of_dist_le2 (fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (valid_finite_sup s S β h)
theorem valid_sup (x y : Filtration2 L) : IsFiltration fun a => x.step a ⊔ y.step a :=
  RealFiltrations.valid_sup x y
theorem valid_inf (x y : Filtration2 L) : IsFiltration fun a => x.step a ⊓ y.step a :=
  RealFiltrations.valid_inf x y
instance : Lattice (Filtration2 L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := Filtration2.ext (funext fun a => (h a).antisymm (h' a))
  sup x y := of_dist_le2 _ (valid_sup x y)
  inf x y := of_dist_le2 _ (valid_inf x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
def intervalProjection (b a : L) [h : Fact (b ≤ a)] : L →o Set.Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem interval_projection_val_sub_le (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (intervalProjection b a S) - val (intervalProjection b a T) ≤ 1 * (val S - val T) := by
  have := (ValuedLattice.valDist_sup_le (T ⊓ a) (S ⊓ a) b).trans (ValuedLattice.valDist_inf_le T S a)
  rw [ValuedLattice.valDist_of_le (sup_le_sup_right (inf_le_inf_right a h) b), ValuedLattice.valDist_of_le h] at this
  simp only [CompleteValuedLattice.val_Icc]
  exact (sub_sub_sub_cancel_right _ _ _).trans_le (this.trans (one_mul _).symm.le)
def upper_companion (b a : L) [h : Fact (b ≤ a)] (x : Filtration2 L) : Filtration2 (Set.Icc b a) :=
  mapBounded (intervalProjection b a) 1 (interval_projection_val_sub_le b a)
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem step_const (c a : ℝ) : (const c : Filtration2 L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem step_indicator (S : L) (a : ℝ) :
    (indicator2 S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem step_translate (x : Filtration2 L) (c a : ℝ) : (x.translate2 c).step a = x.step (a - c) := rfl
theorem transformed_filtration_eq (t : ℝ≥0) (x : Filtration2 L) (a : ℝ) :
    (scale_transfer_props t x).step a = if t = 0 then (const 0 : Filtration2 L).step a else x.step (a / t) := rfl
theorem step_scale_of_ne_zero {t : ℝ≥0} (ht : t ≠ 0) (x : Filtration2 L) (a : ℝ) :
    (scale_transfer_props t x).step a = x.step (a / t) :=
  if_neg ht
theorem step_truncate (A : ℝ≥0) (x : Filtration2 L) (a : ℝ) :
    (truncate2 A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem step_discretize (δ θ : ℝ) (hδ : 0 < δ) (x : Filtration2 L) (a : ℝ) :
    (discretize δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem step_map {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness) (ht) (x : Filtration2 L) (a : ℝ) :
    (map2 f hWitness ht x).step a = f (x.step a) := rfl
theorem step_const_of_le {c a : ℝ} (h : a ≤ c) : (const c : Filtration2 L).step a = ⊤ :=
  if_pos h
theorem step_const_of_lt {c a : ℝ} (h : c < a) : (const c : Filtration2 L).step a = ⊥ :=
  if_neg h.not_ge
theorem step_indicator_of_nonpos (S : L) {a : ℝ} (h : a ≤ 0) : (indicator2 S).step a = ⊤ :=
  if_pos h
theorem step_indicator_of_pos_le_one (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (indicator2 S).step a = S :=
  (if_neg h₀.not_ge).trans (if_pos h₁)
theorem step_indicator_of_one_lt (S : L) {a : ℝ} (h : 1 < a) : (indicator2 S).step a = ⊥ :=
  (if_neg (one_pos.trans h).not_ge).trans (if_neg h.not_ge)
@[simp] theorem translate_zero (x : Filtration2 L) : x.translate2 0 = x := by
  ext; simp
theorem translate2_translate2 (x : Filtration2 L) (c d : ℝ) :
    (x.translate2 c).translate2 d = x.translate2 (c + d) := by
  ext; simp [sub_sub, add_comm]
@[simp] theorem step_map_bounded {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (C hWitness ht hb) (x : Filtration2 L) (a : ℝ) :
    (mapBounded f C hWitness ht hb x).step a = f (x.step a) := rfl
theorem step_sum (x y : Filtration2 L) (c : ℝ) :
    (sum2 x y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem step_comp (φ : ℝ → ℝ) (h : MonotoneWithLinearGrowth φ) (x : Filtration2 L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem step_finite_sup {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (join2 s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem step_sup (x y : Filtration2 L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem step_inf (x y : Filtration2 L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem coe_step_restrict (b a : L) [Fact (b ≤ a)] (x : Filtration2 L) (c : ℝ) :
    ((upper_companion b a x).step c).1 = x.step c ⊓ a ⊔ b := rfl
theorem ext_of_dense {x y : Filtration2 L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) :
    x = y :=
  le_antisymm (RealFiltrations.step_le_of_dense hD fun b hb => (h b hb).le)
    (RealFiltrations.step_le_of_dense hD fun b hb => (h b hb).ge)
theorem le_of_dense {x y : Filtration2 L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) :
    x ≤ y :=
  RealFiltrations.step_le_of_dense hD h
theorem exists_finite_step_representation {x : Filtration2 L} (hx : (Set.range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) :=
  RealFiltrations.exists_finite_step_representation hx
section ValuationPreservingMaps
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include hWitness in
theorem map_bot_of_val_eq : f ⊥ = ⊥ :=
  map_bot_eq_bot_of_val_eq hWitness
theorem map_const2 (c : ℝ) : map2 f hWitness ht (const c) = const c := by
  ext; simp [step_const, apply_ite f, ht, map_bot_eq_bot_of_val_eq hWitness]
theorem map_indicator (S : L) : map2 f hWitness ht (indicator2 S) = indicator2 (f S) := by
  ext; simp [step_indicator, apply_ite f, ht, map_bot_eq_bot_of_val_eq hWitness]
theorem map_scale (t : ℝ≥0) (x : Filtration2 L) :
    map2 f hWitness ht (scale_transfer_props t x) = scale_transfer_props t (map2 f hWitness ht x) := by
  ext; simp [transformed_filtration_eq, step_const, apply_ite f, ht, map_bot_eq_bot_of_val_eq hWitness]
theorem map_truncate (A : ℝ≥0) (x : Filtration2 L) :
    map2 f hWitness ht (truncate2 A x) = truncate2 A (map2 f hWitness ht x) := by
  ext; simp [step_truncate, apply_ite f, ht, map_bot_eq_bot_of_val_eq hWitness]
end ValuationPreservingMaps
end Filtration2

end AuxiliaryTheory
