module

public import AbcConjecture.Foundations.HadamardValuedLattices.Filtration
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationConstructors.Basic
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationConstructors.FiniteFiltrations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Fil
variable {L : Type*} [RkLat L]

theorem isFil_const (c : ℝ) : IsFil (L := L) fun a => if a ≤ c then ⊤ else ⊥ := FilConstructors.isFil_const c
def const (c : ℝ) : Fil L := of (fun a => if a ≤ c then ⊤ else ⊥) (isFil_const c)
theorem isFil_ind (S : L) : IsFil fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  FilConstructors.isFil_ind S
def ind (S : L) : Fil L := of (fun a => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (isFil_ind S)
theorem isFil_addConst (x : Fil L) (c : ℝ) : IsFil fun a => x.step (a - c) := FilConstructors.isFil_addConst x c
def addConst (x : Fil L) (c : ℝ) : Fil L := of (fun a => x.step (a - c)) (isFil_addConst x c)
theorem isFil_scale (t : ℝ≥0) (x : Fil L) :
    IsFil fun a => if t = 0 then (const 0 : Fil L).step a else x.step (a / t) := by
  by_cases ht : t = 0
  · simpa only [ht, ite_true] using (const 0 : Fil L).isFil
  · simpa only [ht, ite_false] using FilConstructors.isFil_div x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))
def scale (t : ℝ≥0) (x : Fil L) : Fil L :=
  of (fun a => if t = 0 then (const 0 : Fil L).step a else x.step (a / t)) (isFil_scale t x)
theorem isFiltration_clip (A : ℝ≥0) (x : Fil L) :
    IsFil fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := FilConstructors.isFiltration_clip A x
def clip (A : ℝ≥0) (x : Fil L) : Fil L :=
  of (fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (isFiltration_clip A x)
theorem isFil_round (δ θ : ℝ) (hδ : 0 < δ) (x : Fil L) : IsFil fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  FilConstructors.isFil_round θ hδ x
def round (δ θ : ℝ) (hδ : 0 < δ) (x : Fil L) : Fil L :=
  of (fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉)) (isFil_round δ θ hδ x)
theorem isFil_mapVal {L' : Type*} [RkLat L'] (f : L →o L') (hv : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : Fil L) : IsFil fun a => f (x.step a) :=
  FilConstructors.isFil_mapLip f.mono (C := 1) (fun a b _ => by rw [hv, hv, one_mul]) ht
    (RkLat.eq_bot_of_val (by rw [hv, RkLat.val_bot])) x
def mapVal {L' : Type*} [RkLat L'] (f : L →o L') (hv : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) (x : Fil L) :
    Fil L' := of (fun a => f (x.step a)) (isFil_mapVal f hv ht x)
theorem isFil_mapLip {L' : Type*} [RkLat L'] (f : L →o L') (C : ℝ)
    (hv : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : Fil L) :
    IsFil fun a => f (x.step a) := FilConstructors.isFil_mapLip f.mono hv ht hb x
def mapLip {L' : Type*} [RkLat L'] (f : L →o L') (C : ℝ)
    (hv : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : Fil L) :
    Fil L' := of (fun a => f (x.step a)) (isFil_mapLip f C hv ht hb x)
theorem isFil_sum (x y : Fil L) :
    IsFil fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := FilConstructors.isFil_sum x y
def sum (x y : Fil L) : Fil L := of (fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (isFil_sum x y)
structure Lev (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  growth : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem isFil_lev {φ : ℝ → ℝ} (h : Lev φ) (x : Fil L) : IsFil fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.growth.elim fun _ hC => FilConstructors.isFil_lev h.mono hC x
def comp (φ : ℝ → ℝ) (h : Lev φ) (x : Fil L) : Fil L := of (fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b) (isFil_lev h x)
theorem isFil_join {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    IsFil fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := FilConstructors.isFil_join s S β h
def join {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : Fil L :=
  of (fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (isFil_join s S β h)
theorem isFil_sup (x y : Fil L) : IsFil fun a => x.step a ⊔ y.step a := FilConstructors.isFil_sup x y
theorem isFil_inf (x y : Fil L) : IsFil fun a => x.step a ⊓ y.step a := FilConstructors.isFil_inf x y
instance : Lattice (Fil L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := Fil.ext (funext fun a => (h a).antisymm (h' a))
  sup x y := of _ (isFil_sup x y)
  inf x y := of _ (isFil_inf x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
def resMap (b a : L) [h : Fact (b ≤ a)] : L →o Set.Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem resMap_lip (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (resMap b a S) - val (resMap b a T) ≤ 1 * (val S - val T) := by
  have lip := (ValLat.d1_sup_le (T ⊓ a) (S ⊓ a) b).trans (ValLat.d1_inf_le T S a)
  rw [ValLat.d1_of_le h, ValLat.d1_of_le (sup_le_sup_right (inf_le_inf_right a h) b)] at lip
  change val (S ⊓ a ⊔ b) - val b - (val (T ⊓ a ⊔ b) - val b) ≤ _
  linarith
def res (b a : L) [h : Fact (b ≤ a)] (x : Fil L) : Fil (Set.Icc b a) :=
  mapLip (resMap b a) 1 (resMap_lip b a) 
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem const_step (c a : ℝ) : (const c : Fil L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem ind_step (S : L) (a : ℝ) : (ind S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem addConst_step (x : Fil L) (c a : ℝ) : (x.addConst c).step a = x.step (a - c) := rfl
theorem scale_step (t : ℝ≥0) (x : Fil L) (a : ℝ) :
    (scale t x).step a = if t = 0 then (const 0 : Fil L).step a else x.step (a / t) := rfl
theorem scale_step_of_ne {t : ℝ≥0} (ht : t ≠ 0) (x : Fil L) (a : ℝ) : (scale t x).step a = x.step (a / t) :=
  ite_eq_right ht
theorem step_clip_eq_ite (A : ℝ≥0) (x : Fil L) (a : ℝ) :
    (clip A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem round_step (δ θ : ℝ) (hδ : 0 < δ) (x : Fil L) (a : ℝ) :
    (round δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem mapVal_step {L' : Type*} [RkLat L'] (f : L →o L') (hv) (ht) (x : Fil L) (a : ℝ) :
    (mapVal f hv ht x).step a = f (x.step a) := rfl
theorem const_step_of_le {c a : ℝ} (h : a ≤ c) : (const c : Fil L).step a = ⊤ := ite_eq_left h
theorem const_step_of_lt {c a : ℝ} (h : c < a) : (const c : Fil L).step a = ⊥ := ite_eq_right h.not_ge
theorem ind_step_of_nonpos (S : L) {a : ℝ} (h : a ≤ 0) : (ind S).step a = ⊤ := ite_eq_left h
theorem ind_step_of_mem (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (ind S).step a = S := by
  rw [ind_step, ite_eq_right h₀.not_ge, ite_eq_left h₁]
theorem ind_step_of_one_lt (S : L) {a : ℝ} (h : 1 < a) : (ind S).step a = ⊥ := by
  rw [ind_step, ite_eq_right (by linarith), ite_eq_right h.not_ge]
@[simp] theorem addConst_zero (x : Fil L) : x.addConst 0 = x := by ext a; simp
theorem addConst_addConst (x : Fil L) (c d : ℝ) : (x.addConst c).addConst d = x.addConst (c + d) := by
  ext a; simp only [addConst_step]; congr 1; ring
@[simp] theorem mapLip_step {L' : Type*} [RkLat L'] (f : L →o L') (C hv ht hb) (x : Fil L) (a : ℝ) :
    (mapLip f C hv ht hb x).step a = f (x.step a) := rfl
theorem sum_step (x y : Fil L) (c : ℝ) :
    (sum x y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem comp_step (φ : ℝ → ℝ) (h : Lev φ) (x : Fil L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem join_step {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (join s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem sup_step (x y : Fil L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem inf_step (x y : Fil L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem res_step (b a : L) [Fact (b ≤ a)] (x : Fil L) (c : ℝ) : ((res b a x).step c).1 = x.step c ⊓ a ⊔ b := rfl
theorem ext_dense {x y : Fil L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) : x = y :=
  Fil.ext (funext fun a => le_antisymm (FilConstructors.step_le_of_dense hD (fun b hb => (h b hb).le) a)
    (FilConstructors.step_le_of_dense hD (fun b hb => (h b hb).ge) a))
theorem le_of_dense {x y : Fil L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) : x ≤ y :=
  FilConstructors.step_le_of_dense hD h
theorem exists_chain_of_finite {x : Fil L} (hx : (Set.range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) :=
  FilConstructors.exists_chain_of_finite hx
section MapVal
variable {L' : Type*} [RkLat L'] (f : L →o L') (hv : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include hv in
theorem map_bot_of_val : f ⊥ = ⊥ := RkLat.eq_bot_of_val (by rw [hv, RkLat.val_bot])
theorem mapVal_const (c : ℝ) : mapVal f hv ht (const c) = const c := by
  ext a; simp only [mapVal_step, const_step, apply_ite f, ht, map_bot_of_val f hv]
theorem mapVal_ind (S : L) : mapVal f hv ht (ind S) = ind (f S) := by
  ext a; simp only [mapVal_step, ind_step, apply_ite f, ht, map_bot_of_val f hv]
theorem mapVal_scale (t : ℝ≥0) (x : Fil L) : mapVal f hv ht (scale t x) = scale t (mapVal f hv ht x) := by
  ext a; simp only [mapVal_step, scale_step, const_step, apply_ite f, ht, map_bot_of_val f hv]
theorem mapVal_clip_comm (A : ℝ≥0) (x : Fil L) : mapVal f hv ht (clip A x) = clip A (mapVal f hv ht x) := by
  ext a; simp only [mapVal_step, step_clip_eq_ite, apply_ite f, ht, map_bot_of_val f hv]
end MapVal
end Fil

end AbcFoundations
