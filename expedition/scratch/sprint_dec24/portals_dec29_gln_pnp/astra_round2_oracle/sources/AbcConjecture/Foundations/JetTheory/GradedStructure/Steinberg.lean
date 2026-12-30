module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open Matrix
section
variable {A : Type} [CommRing A]
def lowerM (α : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, 0; α, 1], by simp [det_fin_two]⟩
def upperM (β : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, β; 0, 1], by simp [det_fin_two]⟩
def diagonalSL2 (t : Aˣ) : SpecialLinearGroup (Fin 2) A := ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩

private theorem det_entries (g : SpecialLinearGroup (Fin 2) A) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [det_fin_two] at h

private theorem ext_entries {g k : SpecialLinearGroup (Fin 2) A} (h00 : g 0 0 = k 0 0) (h01 : g 0 1 = k 0 1)
    (h10 : g 1 0 = k 1 0) (h11 : g 1 1 = k 1 1) : g = k := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem mul_entry (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] private theorem lowerM_00 (α : A) : lowerM α 0 0 = 1 := rfl
@[simp] private theorem lowerM_01 (α : A) : lowerM α 0 1 = 0 := rfl
@[simp] private theorem lowerM_10 (α : A) : lowerM α 1 0 = α := rfl
@[simp] private theorem lowerM_11 (α : A) : lowerM α 1 1 = 1 := rfl
@[simp] private theorem upperM_00 (β : A) : upperM β 0 0 = 1 := rfl
@[simp] private theorem upperM_01 (β : A) : upperM β 0 1 = β := rfl
@[simp] private theorem upperM_10 (β : A) : upperM β 1 0 = 0 := rfl
@[simp] private theorem upperM_11 (β : A) : upperM β 1 1 = 1 := rfl
@[simp] private theorem diagonalSL2_zero_zero (t : Aˣ) : diagonalSL2 t 0 0 = (t⁻¹ : Aˣ) := rfl
@[simp] private theorem diagonalSL2_zero_one (t : Aˣ) : diagonalSL2 t 0 1 = 0 := rfl
@[simp] private theorem diagonalSL2_one_zero (t : Aˣ) : diagonalSL2 t 1 0 = 0 := rfl
@[simp] private theorem diagonalSL2_one_one (t : Aˣ) : diagonalSL2 t 1 1 = t := rfl

private theorem eq_elementary_of_unit (g : SpecialLinearGroup (Fin 2) A) (c' : A) (hc : g 1 0 * c' = 1) :
    g = upperM ((g 0 0 - 1) * c') * lowerM (g 1 0) * upperM ((g 1 1 - 1) * c') := by
  have hd := det_entries g
  apply ext_entries <;> simp only [mul_entry, lowerM_00, lowerM_01, lowerM_10, lowerM_11, upperM_00, upperM_01,
    upperM_10, upperM_11]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-c') * hd - (g 0 1 + (g 0 0 - 1) * (g 1 1 - 1) * c') * hc
  · ring
  · linear_combination (1 - g 1 1) * hc

theorem closure_elementary [IsLocalRing A] :
    Subgroup.closure (Set.range (lowerM (A := A)) ∪ Set.range upperM) = ⊤ := by
  set H := Subgroup.closure (Set.range (lowerM (A := A)) ∪ Set.range upperM)
  have hl : ∀ α : A, lowerM α ∈ H := fun α => Subgroup.subset_closure (Or.inl ⟨α, rfl⟩)
  have hu : ∀ β : A, upperM β ∈ H := fun β => Subgroup.subset_closure (Or.inr ⟨β, rfl⟩)
  have hunit : ∀ g : SpecialLinearGroup (Fin 2) A, IsUnit (g 1 0) → g ∈ H := by
    intro g hg
    obtain ⟨c', hc⟩ := hg.exists_right_inv
    rw [eq_elementary_of_unit g c' hc]
    exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  rw [eq_top_iff]
  intro g _
  have hsum : IsUnit (g 0 0 * g 1 1 + g 1 0 * -g 0 1) := by
    rw [show g 0 0 * g 1 1 + g 1 0 * -g 0 1 = 1 by linear_combination det_entries g]
    exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with ha | hc
  · obtain ⟨a', ha'⟩ := (isUnit_of_mul_isUnit_left ha).exists_right_inv
    have hmem : lowerM ((1 - g 1 0) * a') * g ∈ H := by
      apply hunit
      rw [show (lowerM ((1 - g 1 0) * a') * g) 1 0 = 1 by
        rw [mul_entry, lowerM_10, lowerM_11]
        linear_combination (1 - g 1 0) * ha']
      exact isUnit_one
    exact (H.mul_mem_cancel_left (hl _)).1 hmem
  · exact hunit g (isUnit_of_mul_isUnit_left hc)

theorem borel_eq (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = diagonalSL2 t * upperM β := by
  have hd : g 0 0 * g 1 1 = 1 := by linear_combination det_entries g + g 0 1 * h
  refine ⟨⟨g 1 1, g 0 0, by rw [mul_comm, hd], hd⟩, g 0 1 * g 1 1, ?_⟩
  apply ext_entries <;> simp only [mul_entry, diagonalSL2_zero_zero, diagonalSL2_zero_one, diagonalSL2_one_zero, diagonalSL2_one_one, upperM_00, upperM_01,
    upperM_10, upperM_11, Units.inv_mk]
  · ring
  · linear_combination (-g 0 1) * hd
  · rw [h]; ring
  · ring
end
def weyl {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]

private theorem weylMatrix_entries {t : F} (ht : t ≠ 0) :
    weyl (lowerM (A := F)) upperM t 0 0 = 0 ∧ weyl (lowerM (A := F)) upperM t 0 1 = -t⁻¹ ∧
      weyl (lowerM (A := F)) upperM t 1 0 = t ∧ weyl (lowerM (A := F)) upperM t 1 1 = 0 := by
  simp only [weyl, mul_entry, lowerM_00, lowerM_01, lowerM_10, lowerM_11, upperM_00, upperM_01,
    upperM_10, upperM_11]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem weyl_mul_inv (t : Fˣ) :
    weyl (lowerM (A := F)) upperM t * (weyl (lowerM (A := F)) upperM 1)⁻¹ = diagonalSL2 t := by
  obtain ⟨t00, t01, t10, t11⟩ := weylMatrix_entries t.ne_zero
  obtain ⟨w00, w01, w10, w11⟩ := weylMatrix_entries (one_ne_zero (α := F))
  rw [mul_inv_eq_iff_eq_mul]
  apply ext_entries <;> simp [mul_entry, t00, t01, t10, t11, w00, w01, w10, w11]

private theorem weylMatrix_mul_upperUnipotent (a : F) :
    weyl (lowerM (A := F)) upperM 1 * upperM (-a) = lowerM a * weyl (lowerM (A := F)) upperM 1 := by
  obtain ⟨w00, w01, w10, w11⟩ := weylMatrix_entries (one_ne_zero (α := F))
  apply ext_entries <;> simp [mul_entry, w00, w01, w10, w11]
end

private structure Relations {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  u_add : ∀ a b, u (a + b) = u a * u b
  v_add : ∀ a b, v (a + b) = v a * v b
  weyl_u : ∀ t ≠ 0, ∀ a, weyl u v t * u a = v (-a / t ^ 2) * weyl u v t
  weyl_v : ∀ t ≠ 0, ∀ b, weyl u v t * v b = u (-(t ^ 2 * b)) * weyl u v t
  torus_mul : ∀ s ≠ 0, ∀ t ≠ 0, weyl u v s * (weyl u v 1)⁻¹ * (weyl u v t * (weyl u v 1)⁻¹) =
    weyl u v (s * t) * (weyl u v 1)⁻¹

private def torus {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := weyl u v t * (weyl u v 1)⁻¹

private def bruhat {F G : Type} [Field F] [Group G] (u v : F → G) (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then torus u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * weyl u v (g 1 0) * v (g 1 1 / g 1 0)

namespace Relations
variable {F G : Type} [Field F] [Group G] {u v : F → G}

private theorem u_zero (R : Relations u v) : u 0 = 1 := by
  have h := R.u_add 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem v_zero (R : Relations u v) : v 0 = 1 := by
  have h := R.v_add 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem u_neg (R : Relations u v) (a : F) : u (-a) = (u a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.u_add, neg_add_cancel, R.u_zero]

private theorem v_neg (R : Relations u v) (a : F) : v (-a) = (v a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.v_add, neg_add_cancel, R.v_zero]

private theorem weyl_neg (R : Relations u v) (t : F) : weyl u v (-t) = (weyl u v t)⁻¹ := by
  simp only [weyl, inv_neg, R.u_neg, R.v_neg, _root_.mul_inv_rev, mul_assoc]

private theorem braid (R : Relations u v) {t : F} (ht : t ≠ 0) : weyl u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.weyl_u t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp, mul_inv_eq_iff_eq_mul.symm] at h
  calc weyl u v t = weyl u v t * u t * (u t)⁻¹ := by group
    _ = v (-t⁻¹) * weyl u v t * (u t)⁻¹ := by rw [← h]; group
    _ = v (-t⁻¹) * u t * v (-t⁻¹) := by rw [weyl]; group

private theorem u_eq (R : Relations u v) {t : F} (ht : t ≠ 0) : u t = v t⁻¹ * weyl u v t * v t⁻¹ := by
  rw [R.braid ht, R.v_neg]
  group

private theorem weyl_one_u (R : Relations u v) (a : F) : weyl u v 1 * u a = v (-a) * weyl u v 1 := by
  simpa using R.weyl_u 1 one_ne_zero a

private theorem weyl_one_v (R : Relations u v) (b : F) : weyl u v 1 * v b = u (-b) * weyl u v 1 := by
  simpa using R.weyl_v 1 one_ne_zero b

private theorem v_mul_torus (R : Relations u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * torus u v t = torus u v t * v (β * t ^ 2) := by
  have h₁ := R.weyl_u t ht (-(β * t ^ 2))
  have h₂ := R.weyl_one_u (-(β * t ^ 2))
  rw [show - -(β * t ^ 2) / t ^ 2 = β by field_simp] at h₁
  rw [neg_neg] at h₂
  calc v β * torus u v t = weyl u v t * u (-(β * t ^ 2)) * (weyl u v 1)⁻¹ := by rw [h₁, torus, mul_assoc]
    _ = torus u v t * (weyl u v 1 * u (-(β * t ^ 2))) * (weyl u v 1)⁻¹ := by rw [torus]; group
    _ = torus u v t * v (β * t ^ 2) := by rw [h₂]; group

private theorem weyl_one_mul_torus (R : Relations u v) {t : F} (ht : t ≠ 0) :
    weyl u v 1 * torus u v t = weyl u v t⁻¹ := by
  have hu := R.weyl_one_u t
  have hv := R.weyl_one_v (-t⁻¹)
  rw [neg_neg] at hv
  rw [R.braid (inv_ne_zero ht), inv_inv, torus, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  calc weyl u v 1 * weyl u v t = weyl u v 1 * u t * v (-t⁻¹) * u t := by simp only [weyl, mul_assoc]
    _ = v (-t) * (weyl u v 1 * v (-t⁻¹)) * u t := by rw [hu]; group
    _ = v (-t) * u t⁻¹ * (weyl u v 1 * u t) := by rw [hv]; group
    _ = v (-t) * u t⁻¹ * v (-t) * weyl u v 1 := by rw [hu]; group

private theorem weyl_mul_torus (R : Relations u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    weyl u v s * torus u v t = weyl u v (s * t⁻¹) := by
  have h := R.torus_mul s hs t⁻¹ (inv_ne_zero ht)
  calc weyl u v s * torus u v t = weyl u v s * (weyl u v 1)⁻¹ * (weyl u v 1 * torus u v t) := by group
    _ = weyl u v s * (weyl u v 1)⁻¹ * (weyl u v t⁻¹ * (weyl u v 1)⁻¹) * weyl u v 1 := by
      rw [R.weyl_one_mul_torus ht]; group
    _ = weyl u v (s * t⁻¹) := by rw [h]; group

private theorem weyl_one_mul_weyl (R : Relations u v) {t : F} (ht : t ≠ 0) :
    weyl u v 1 * weyl u v t = torus u v (-t⁻¹) := by
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hminus : weyl u v (-1) = (weyl u v 1)⁻¹ := R.weyl_neg 1
  have hfour := R.torus_mul (-1) hneg (-1) hneg
  rw [hminus, neg_mul_neg, one_mul, mul_inv_cancel] at hfour
  have hprod := R.torus_mul t⁻¹ (inv_ne_zero ht) (-1) hneg
  rw [hminus, mul_neg_one] at hprod
  calc weyl u v 1 * weyl u v t = weyl u v 1 * torus u v t * weyl u v 1 * 1 := by rw [torus]; group
    _ = weyl u v t⁻¹ * weyl u v 1 *
        ((weyl u v 1)⁻¹ * (weyl u v 1)⁻¹ * ((weyl u v 1)⁻¹ * (weyl u v 1)⁻¹)) := by
      rw [R.weyl_one_mul_torus ht, hfour]
    _ = torus u v (-t⁻¹) := by rw [torus, ← hprod]; group

private theorem bruhat_of_eq {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    bruhat u v g = torus u v (g 1 1) * v (g 0 1 * g 1 1) := ite_eq_left h

private theorem bruhat_of_ne {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    bruhat u v g = v (g 0 0 / g 1 0) * weyl u v (g 1 0) * v (g 1 1 / g 1 0) := ite_eq_right h

private theorem bruhat_upperM (b : F) : bruhat u v (upperM b) = v b := by
  rw [bruhat_of_eq (upperM_10 b)]
  simp [torus]

private theorem bruhat_one (R : Relations u v) : bruhat u v 1 = 1 := by
  have h : (1 : SpecialLinearGroup (Fin 2) F) = upperM 0 := by apply ext_entries <;> simp
  rw [h, bruhat_upperM, R.v_zero]

private theorem bruhat_weylMatrix (R : Relations u v) : bruhat u v (weyl lowerM upperM 1) = weyl u v 1 := by
  obtain ⟨w00, -, w10, w11⟩ := weylMatrix_entries (one_ne_zero (α := F))
  rw [bruhat_of_ne (by rw [w10]; exact one_ne_zero), w00, w10, w11]
  simp [R.v_zero]

private theorem bruhat_upperM_mul (R : Relations u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    bruhat u v (upperM β * g) = v β * bruhat u v g := by
  have e00 : (upperM β * g) 0 0 = g 0 0 + β * g 1 0 := by simp [mul_entry]
  have e01 : (upperM β * g) 0 1 = g 0 1 + β * g 1 1 := by simp [mul_entry]
  have e10 : (upperM β * g) 1 0 = g 1 0 := by simp [mul_entry]
  have e11 : (upperM β * g) 1 1 = g 1 1 := by simp [mul_entry]
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro hd
      simpa [hc, hd] using det_entries g
    rw [bruhat_of_eq hc, bruhat_of_eq (e10.trans hc), e01, e11, ← mul_assoc, R.v_mul_torus hd, mul_assoc,
      ← R.v_add]
    congr 2
    ring
  · rw [bruhat_of_ne hc, bruhat_of_ne (e10 ▸ hc), e00, e10, e11, ← mul_assoc, ← mul_assoc, ← R.v_add]
    congr 3
    field_simp
    ring

private theorem bruhat_weylMatrix_mul (R : Relations u v) (g : SpecialLinearGroup (Fin 2) F) :
    bruhat u v (weyl lowerM upperM 1 * g) = weyl u v 1 * bruhat u v g := by
  obtain ⟨w00, w01, w10, w11⟩ := weylMatrix_entries (one_ne_zero (α := F))
  set W : SpecialLinearGroup (Fin 2) F := weyl lowerM upperM 1
  have e00 : (W * g) 0 0 = -g 1 0 := by simp [mul_entry, w00, w01]
  have e01 : (W * g) 0 1 = -g 1 1 := by simp [mul_entry, w00, w01]
  have e10 : (W * g) 1 0 = g 0 0 := by simp [mul_entry, w10, w11]
  have e11 : (W * g) 1 1 = g 0 1 := by simp [mul_entry, w10, w11]
  have hdet := det_entries g
  by_cases hc : g 1 0 = 0
  ·
    have had : g 0 0 * g 1 1 = 1 := by linear_combination hdet + g 0 1 * hc
    have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one had
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left had
    rw [bruhat_of_eq hc, bruhat_of_ne (e10 ▸ left_ne_zero_of_mul_eq_one had), e00, e10, e11, hc, neg_zero,
      zero_div, R.v_zero, one_mul, ← mul_assoc, R.weyl_one_mul_torus hd, ha, div_inv_eq_mul]
  by_cases ha : g 0 0 = 0
  ·
    have hb : g 0 1 = -(g 1 0)⁻¹ := by
      field_simp
      linear_combination -hdet + g 1 1 * ha
    rw [bruhat_of_ne hc, bruhat_of_eq (e10.trans ha), e01, e11, ha, zero_div, R.v_zero, one_mul, ← mul_assoc,
      R.weyl_one_mul_weyl hc, hb, neg_mul_neg, div_eq_mul_inv]
  ·
    have hs : -(g 0 0 / g 1 0) ≠ 0 := neg_ne_zero.2 (div_ne_zero ha hc)
    have ht : -(g 1 0)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc)
    have hleft : (-(g 0 0 / g 1 0))⁻¹ = -g 1 0 / g 0 0 := by field_simp
    have hmid : -(g 0 0 / g 1 0) * (-(g 1 0)⁻¹)⁻¹ = g 0 0 := by field_simp
    have hright : -g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2 + g 1 1 / g 1 0 = g 0 1 / g 0 0 := by
      field_simp
      linear_combination hdet
    rw [bruhat_of_ne hc, bruhat_of_ne (e10 ▸ ha), e00, e10, e11]
    symm
    calc weyl u v 1 * (v (g 0 0 / g 1 0) * weyl u v (g 1 0) * v (g 1 1 / g 1 0))
        = weyl u v 1 * v (g 0 0 / g 1 0) * weyl u v (g 1 0) * v (g 1 1 / g 1 0) := by group
      _ = u (-(g 0 0 / g 1 0)) * (weyl u v 1 * weyl u v (g 1 0)) * v (g 1 1 / g 1 0) := by
        rw [R.weyl_one_v]; group
      _ = v (-g 1 0 / g 0 0) * weyl u v (-(g 0 0 / g 1 0)) * (v (-g 1 0 / g 0 0) * torus u v (-(g 1 0)⁻¹)) *
          v (g 1 1 / g 1 0) := by
        rw [R.u_eq hs, R.weyl_one_mul_weyl hc, hleft]; group
      _ = v (-g 1 0 / g 0 0) * (weyl u v (-(g 0 0 / g 1 0)) * torus u v (-(g 1 0)⁻¹)) *
          (v (-g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2) * v (g 1 1 / g 1 0)) := by
        rw [R.v_mul_torus ht]; group
      _ = v (-g 1 0 / g 0 0) * weyl u v (g 0 0) * v (g 0 1 / g 0 0) := by
        rw [R.weyl_mul_torus hs ht, hmid, ← R.v_add, hright]

private def multipliers (R : Relations u v) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, bruhat u v (x * g) = bruhat u v x * bruhat u v g}
  one_mem' g := by rw [one_mul, R.bruhat_one, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹ * g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.bruhat_one] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]

private theorem bruhat_mul (R : Relations u v) (x g : SpecialLinearGroup (Fin 2) F) :
    bruhat u v (x * g) = bruhat u v x * bruhat u v g := by
  have hupper : ∀ β : F, upperM β ∈ R.multipliers := fun β g => by
    rw [R.bruhat_upperM_mul, bruhat_upperM]
  have hweyl : weyl lowerM upperM (1 : F) ∈ R.multipliers := fun g => by
    rw [R.bruhat_weylMatrix_mul, R.bruhat_weylMatrix]
  have hlower : ∀ a : F, lowerM a ∈ R.multipliers := fun a => by
    rw [← R.multipliers.mul_mem_cancel_right hweyl, ← weylMatrix_mul_upperUnipotent]
    exact R.multipliers.mul_mem hweyl (hupper _)
  have htop : ⊤ ≤ R.multipliers := by
    rw [← closure_elementary, Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    exacts [hlower a, hupper b]
  exact htop (Subgroup.mem_top x) g

private theorem bruhat_lowerM (R : Relations u v) (a : F) : bruhat u v (lowerM a) = u a := by
  have h := congrArg (bruhat u v) (weylMatrix_mul_upperUnipotent a)
  rw [R.bruhat_mul, R.bruhat_mul, R.bruhat_weylMatrix, bruhat_upperM, R.weyl_one_v, neg_neg] at h
  exact (mul_right_cancel h).symm
end Relations

theorem steinberg {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (hv : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, weyl u v t * u a = v (-a / t ^ 2) * weyl u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, weyl u v t * v b = u (-(t ^ 2 * b)) * weyl u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, weyl u v s * (weyl u v 1)⁻¹ * (weyl u v t * (weyl u v 1)⁻¹) =
      weyl u v (s * t) * (weyl u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G, (∀ a, ρ (lowerM a) = u a) ∧ ∀ b, ρ (upperM b) = v b :=
  have R : Relations u v := ⟨hu, hv, h₁, h₂, h₃⟩
  ⟨MonoidHom.mk' (bruhat u v) R.bruhat_mul, R.bruhat_lowerM, Relations.bruhat_upperM⟩
end AbcFoundations.JetTheory
