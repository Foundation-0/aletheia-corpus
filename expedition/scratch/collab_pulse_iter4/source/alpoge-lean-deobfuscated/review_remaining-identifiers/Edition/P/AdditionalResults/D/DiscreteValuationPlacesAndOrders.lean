/- Reading edition
Defines places of a function field as surjective ℤ-valued valuations trivial on constants,
with a uniformizer, integer orders, order threshold lemmas, coordinate minimum order,
height, and the canonical degree via a fixed derivation.
-/

import Mathlib

namespace ArithmeticBackground
open IntermediateField WithZero
noncomputable section

class OneVariableFunctionField (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Prop where
  out : ∃ t : Φ, Transcendental k t ∧ FiniteDimensional k⟮t⟯ Φ

@[ext] structure IndexSet (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] where
  val : Valuation Φ ℤᵐ⁰
  surj : Function.Surjective val
  const : ∀ c : k, c ≠ 0 → val (algebraMap k Φ c) = 1

def indexWeight (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] (u : Φ) : ℕ := Module.finrank k⟮u⟯ Φ

def growthRate {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] (φ : E →ₐ[k] L) : ℕ :=
  Module.finrank φ.fieldRange L

variable {k Φ : Type} [Field k] [Field Φ] [Algebra k Φ]

namespace IndexSet
variable (v : IndexSet k Φ)

def ord2 (u : Φ) : ℤ := -log (v.val u)

def OrderGE (u : Φ) (n : ℤ) : Prop := v.val u ≤ exp (-n)

def uniformizer : Φ := (v.surj (exp (-1))).choose

theorem val_uniformizer : v.val v.uniformizer = exp (-1) := (v.surj (exp (-1))).choose_spec
theorem uniformizer_ne_zero3 : v.uniformizer ≠ 0 := fun h => by
  have := v.val_uniformizer
  rw [h, map_zero] at this
  exact exp_ne_zero this.symm
@[simp] theorem ord_uniformizer : v.ord2 v.uniformizer = 1 := by simp [ord2, val_uniformizer]
@[simp] theorem order_zero4 : v.ord2 0 = 0 := by simp [ord2]
@[simp] theorem order_one6 : v.ord2 1 = 0 := by simp [ord2]
@[simp] theorem order_neg3 (u : Φ) : v.ord2 (-u) = v.ord2 u := by simp [ord2]
@[simp] theorem order_inv2 (u : Φ) : v.ord2 u⁻¹ = -v.ord2 u := by simp [ord2]
@[simp] theorem order_pow_mul (u : Φ) (n : ℕ) : v.ord2 (u ^ n) = n * v.ord2 u := by simp [ord2]
@[simp] theorem order_zpow2 (u : Φ) (n : ℤ) : v.ord2 (u ^ n) = n * v.ord2 u := by simp [ord2]
@[simp] theorem order_algebra_map (c : k) : v.ord2 (algebraMap k Φ c) = 0 := by
  by_cases h : c = 0
  · simp [h]
  · simp [ord2, v.const c h]

theorem val_eq_measure {u : Φ} (h : u ≠ 0) : v.val u = exp (-v.ord2 u) := by
  rw [ord2, neg_neg, exp_log (by simpa using h)]

theorem order_mul6 {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.ord2 (u * w) = v.ord2 u + v.ord2 w := by
  rw [ord2, map_mul, log_mul (by simpa using hu) (by simpa using hw), ord2, ord2]; ring

theorem order_div2 {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.ord2 (u / w) = v.ord2 u - v.ord2 w := by
  rw [div_eq_mul_inv, v.order_mul6 hu (inv_ne_zero hw), order_inv2]; ring

theorem order_prod {ι : Type*} (s : Finset ι) (u : ι → Φ) (h : ∀ i ∈ s, u i ≠ 0) :
    v.ord2 (∏ i ∈ s, u i) = ∑ i ∈ s, v.ord2 (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, v.order_mul6 (h i (by simp))
      (Finset.prod_ne_zero_iff.2 fun j hj => h j (by simp [hj])), ih fun j hj => h j (by simp [hj])]

theorem ordGe_iff_le_ord {u : Φ} (h : u ≠ 0) {n : ℤ} : v.OrderGE u n ↔ n ≤ v.ord2 u := by
  rw [OrderGE, v.val_eq_measure h, exp_le_exp]; omega

theorem ordGe_iff {u : Φ} {n : ℤ} : v.OrderGE u n ↔ u = 0 ∨ n ≤ v.ord2 u := by
  by_cases h : u = 0
  · simp [h, OrderGE]
  · simp [h, v.ordGe_iff_le_ord h]

@[simp] theorem order_ge_zero_left (n : ℤ) : v.OrderGE 0 n := by simp [OrderGE]
theorem ordGe_ord_self (u : Φ) : v.OrderGE u (v.ord2 u) := v.ordGe_iff.2 (Or.inr le_rfl)
theorem ordGe_zero_iff {u : Φ} : v.OrderGE u 0 ↔ v.val u ≤ 1 := by simp [OrderGE]
theorem ordGe_one_iff {u : Φ} : v.OrderGE u 1 ↔ v.val u < 1 := by
  by_cases h : u = 0
  · simp [h]
  · rw [v.ordGe_iff_le_ord h, v.val_eq_measure h, ← exp_zero, exp_lt_exp]; omega
theorem ordGe_zero_algebraMap (c : k) : v.OrderGE (algebraMap k Φ c) 0 := v.ordGe_iff.2 (Or.inr (by simp))
theorem ordGe_zero_one : v.OrderGE 1 0 := v.ordGe_iff.2 (Or.inr (by simp))
theorem ordGe_one_algebraMap_iff {c : k} : v.OrderGE (algebraMap k Φ c) 1 ↔ c = 0 := by
  rw [ordGe_iff]; simp

variable {v}
theorem OrderGE.mono {u : Φ} {m n : ℤ} (h : v.OrderGE u n) (hm : m ≤ n) : v.OrderGE u m :=
  le_trans h (exp_le_exp.2 (by omega))
theorem OrderGE.add {u w : Φ} {n : ℤ} (hu : v.OrderGE u n) (hw : v.OrderGE w n) : v.OrderGE (u + w) n := v.val.map_add_le hu hw
theorem OrderGE.neg2 {u : Φ} {n : ℤ} (hu : v.OrderGE u n) : v.OrderGE (-u) n := by simpa [OrderGE] using hu
theorem OrderGE.sub2 {u w : Φ} {n : ℤ} (hu : v.OrderGE u n) (hw : v.OrderGE w n) : v.OrderGE (u - w) n := v.val.map_sub_le hu hw
theorem OrderGE.mul {u w : Φ} {m n : ℤ} (hu : v.OrderGE u m) (hw : v.OrderGE w n) : v.OrderGE (u * w) (m + n) := by
  unfold OrderGE at *
  rw [map_mul, neg_add, exp_add]; exact mul_le_mul' hu hw
theorem OrderGE.smul {u : Φ} {n : ℤ} (hu : v.OrderGE u n) (c : k) : v.OrderGE (c • u) n := by
  simpa [Algebra.smul_def] using (v.ordGe_zero_algebraMap c).mul hu
theorem OrderGE.sum2 {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ℤ} (h : ∀ i ∈ s, v.OrderGE (u i) n) :
    v.OrderGE (∑ i ∈ s, u i) n := v.val.map_sum_le h
theorem OrderGE.abelianProd {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ι → ℤ} (h : ∀ i ∈ s, v.OrderGE (u i) (n i)) :
    v.OrderGE (∏ i ∈ s, u i) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v.ordGe_zero_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem OrderGE.pow {u : Φ} {n : ℤ} (hu : v.OrderGE u n) (m : ℕ) : v.OrderGE (u ^ m) (m * n) := by
  simpa using OrderGE.abelianProd (s := Finset.range m) (u := fun _ => u) (n := fun _ => n) fun _ _ => hu
theorem OrderGE.aeval {σ : Type*} {y : σ → Φ} (hy : ∀ i, v.OrderGE (y i) 0) (A : MvPolynomial σ k) :
    v.OrderGE (MvPolynomial.aeval y A) 0 := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using v.ordGe_zero_algebraMap a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hy i)
theorem OrderGE.of_const_mul_error {u w : Φ} {m n : ℤ} (h : v.OrderGE (u * w) (m + n)) (hu : ¬ v.OrderGE u (m + 1)) : v.OrderGE w n := by
  by_cases hw : w = 0
  · simp [hw]
  have hu0 : u ≠ 0 := fun e => hu (by simp [e])
  rw [v.ordGe_iff_le_ord (mul_ne_zero hu0 hw), v.order_mul6 hu0 hw] at h
  rw [v.ordGe_iff_le_ord hu0] at hu
  rw [v.ordGe_iff_le_ord hw]; omega

variable (v)
def placeOrder3 {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ := -log (Finset.univ.sup fun i => v.val (y i))

def derivOrd (D : Derivation k Φ Φ) : ℤ := v.ord2 (D v.uniformizer)
end IndexSet

def ht (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ :=
  ∑ᶠ v : IndexSet k Φ, -v.placeOrder3 y

open Classical in
def shiftDerivation (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Derivation k Φ Φ :=
  if h : ∃ D : Derivation k Φ Φ, D ≠ 0 then h.choose else 0

def ratIndicator (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : ℤ := ∑ᶠ v : IndexSet k Φ, v.derivOrd (shiftDerivation k Φ)

end
end ArithmeticBackground
