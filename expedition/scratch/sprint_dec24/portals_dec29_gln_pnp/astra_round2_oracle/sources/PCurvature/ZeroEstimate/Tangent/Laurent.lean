import PCurvature.Defs
import Mathlib.RingTheory.LaurentSeries

noncomputable section

namespace PCurvatureTheory.Zero.Tangent

open Polynomial
open HahnSeries (single)
open scoped LaurentSeries

variable {R A ι : Type*} [CommRing R] [CommRing A] [Fintype ι] {a b n : ℤ} {y z : R⸨X⸩}

def Van (n : ℤ) (y : R⸨X⸩) : Prop := ∀ j < n, y.coeff j = 0

theorem van_order (y : R⸨X⸩) : Van y.order y := fun _ => HahnSeries.coeff_eq_zero_of_lt_order

theorem Van.le_order (h : Van n y) (hy : y ≠ 0) : n ≤ y.order :=
  not_lt.1 fun hn => hy (HahnSeries.coeff_order_eq_zero.1 (h _ hn))

theorem Van.order_eq (h : Van n y) (hy : y.coeff n ≠ 0) : y ≠ 0 ∧ y.order = n :=
  have := HahnSeries.ne_zero_of_coeff_ne_zero hy
  ⟨this, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hy) (h.le_order this)⟩

theorem Van.mono (h : Van a y) (hb : b ≤ a) : Van b y := fun j hj => h j (by omega)

theorem Van.coeff_mul (hy : Van a y) (hz : Van b z) (n : ℤ) :
    (y * z).coeff n = ∑ i ∈ Finset.Icc a (n - b), y.coeff i * z.coeff (n - i) := by
  rw [HahnSeries.coeff_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun i _ _ => (i, n - i)) (fun i _ h => ?_) (by simp) (fun ij h h' => ?_) (by simp)
  · simp [left_ne_zero_of_mul h, right_ne_zero_of_mul h]
  · obtain ⟨h1, h2, rfl⟩ : y.coeff ij.1 ≠ 0 ∧ z.coeff ij.2 ≠ 0 ∧ ij.1 + ij.2 = n := by simpa using h
    have := mt (hy _) h1
    have := mt (hz _) h2
    exact ⟨ij.1, by simp; omega, by simpa using h', by simp⟩

theorem Van.mul (hy : Van a y) (hz : Van b z) : Van (a + b) (y * z) := fun j hj => by
  rw [hy.coeff_mul hz, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem van_single (n : ℤ) (c : R) : Van n (single n c) := fun _ h => HahnSeries.coeff_single_of_ne h.ne

theorem Van.pow (hy : Van a y) : ∀ i : ℕ, Van (a * i) (y ^ i)
  | 0 => by simpa using van_single 0 (1 : R)
  | i + 1 => by simpa [mul_add, pow_succ] using (hy.pow i).mul hy

theorem coeff_C_mul (c : R) (y : R⸨X⸩) (n : ℤ) : (HahnSeries.C c * y).coeff n = c * y.coeff n := by simp

def Ord (n : ℤ) (M : Matrix ι ι R⸨X⸩) : Prop := ∀ i j, Van n (M i j)

namespace Ord

variable {M N : Matrix ι ι R⸨X⸩}

theorem mono (h : Ord a M) (hb : b ≤ a := by omega) : Ord b M := fun i j => (h i j).mono hb

theorem add (h : Ord a M) (h' : Ord a N) : Ord a (M + N) := fun i j n hn => by simp [h i j n hn, h' i j n hn]

theorem sub (h : Ord a M) (h' : Ord a N) : Ord a (M - N) := fun i j n hn => by simp [h i j n hn, h' i j n hn]

theorem mul (h : Ord a M) (h' : Ord b N) : Ord (a + b) (M * N) := fun i j n hn => by
  rw [Matrix.mul_apply, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun k _ => (h i k).mul (h' k j) n hn

theorem smul (hy : Van a y) (h : Ord b M) : Ord (a + b) (y • M) := fun i j => hy.mul (h i j)

theorem zero : Ord a (0 : Matrix ι ι R⸨X⸩) := fun _ _ _ _ => rfl

end Ord

theorem exists_ord (M : Matrix ι ι R⸨X⸩) : ∃ c : ℕ, Ord (-c) M := by
  obtain ⟨c, h⟩ := Finite.exists_le fun i : ι × ι => (M i.1 i.2).order.natAbs
  exact ⟨c, fun i j => (van_order _).mono (by have := h (i, j); dsimp only at this; omega)⟩

def twist (φ : R →+* A) (w : ℤ → A) : R⸨X⸩ →+ A⸨X⸩ :=
  .mk' (fun y => ⟨fun n => w n * φ (y.coeff n), y.isPWO_support.mono fun n h h0 => h (by simp [h0])⟩) fun y z => by
    ext; simp [mul_add]

@[simp] theorem coeff_twist (φ : R →+* A) (w : ℤ → A) (y : R⸨X⸩) (n : ℤ) : (twist φ w y).coeff n = w n * φ (y.coeff n) := rfl

theorem Van.twist (h : Van n y) (φ : R →+* A) (w : ℤ → A) : Van n (twist φ w y) := fun j hj => by simp [h j hj]

theorem Ord.twist {M : Matrix ι ι R⸨X⸩} (h : Ord n M) (φ : R →+* A) (w : ℤ → A) : Ord n (M.map (twist φ w)) :=
  fun i j => (h i j).twist φ w

@[simp] theorem twist_single (φ : R →+* A) (w : ℤ → A) (n : ℤ) (c : R) : twist φ w (single n c) = single n (w n * φ c) := by
  ext j; by_cases h : j = n <;> simp [h]

def scale (φ : R →+* A) (l : Aˣ) : R⸨X⸩ →+* A⸨X⸩ where
  __ := twist φ fun n => ↑(l ^ n)
  map_one' := (twist_single φ _ 0 1).trans (by simp)
  map_mul' y z := by
    ext n
    change (twist φ _ (y * z)).coeff n = (twist φ _ y * twist φ _ z).coeff n
    rw [((van_order y).twist _ _).coeff_mul ((van_order z).twist _ _), coeff_twist, (van_order y).coeff_mul (van_order z), map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_twist, coeff_twist, mul_mul_mul_comm, ← Units.val_mul, ← zpow_add, add_sub_cancel, map_mul]

@[simp] theorem coeff_scale (φ : R →+* A) (l : Aˣ) (y : R⸨X⸩) (n : ℤ) : (scale φ l y).coeff n = ↑(l ^ n) * φ (y.coeff n) := rfl

@[simp] theorem scale_single (φ : R →+* A) (l : Aˣ) (n : ℤ) (c : R) : scale φ l (single n c) = single n (↑(l ^ n) * φ c) :=
  twist_single ..

def lmap (φ : R →+* A) : R⸨X⸩ →+* A⸨X⸩ := scale φ 1

@[simp] theorem coeff_lmap (φ : R →+* A) (y : R⸨X⸩) (n : ℤ) : (lmap φ y).coeff n = φ (y.coeff n) := by simp [lmap]

@[simp] theorem lmap_single (φ : R →+* A) (n : ℤ) (c : R) : lmap φ (single n c) = single n (φ c) := by simp [lmap]

theorem Ord.scale {M : Matrix ι ι R⸨X⸩} (h : Ord n M) (φ : R →+* A) (l : Aˣ) : Ord n (M.map (scale φ l)) := h.twist φ _

theorem Ord.lmap {M : Matrix ι ι R⸨X⸩} (h : Ord n M) (φ : R →+* A) : Ord n (M.map (lmap φ)) := h.scale φ 1

theorem Ord.of_lmap {M : Matrix ι ι R⸨X⸩} {φ : R →+* A} (hφ : Function.Injective φ) (h : Ord n (M.map (Tangent.lmap φ))) : Ord n M :=
  fun i j m hm => hφ (by simpa using h i j m hm)

def loc (s : R) (e : ℤ) : R[X] →+* R⸨X⸩ := eval₂RingHom HahnSeries.C (single e 1 + single 0 s)

@[simp] theorem loc_C (s c : R) (e : ℤ) : loc s e (C c) = single 0 c := by simp [loc]

@[simp] theorem loc_X (s : R) (e : ℤ) : loc s e X = single e 1 + single 0 s := by simp [loc]

theorem lmap_loc (φ : R →+* A) (s : R) (e : ℤ) (P : R[X]) : lmap φ (loc s e P) = loc (φ s) e (P.map φ) :=
  RingHom.congr_fun (ringHom_ext (by simp) (by simp) : (lmap φ).comp (loc s e) = (loc (φ s) e).comp (mapRingHom φ)) P

theorem loc_taylor (s : R) (e : ℤ) (P : R[X]) : loc 0 e (taylor s P) = loc s e P := by
  simp [loc, taylor_apply, eval₂_comp]

theorem coeff_loc (s : R) (e : ℤ) (P : R[X]) (j : ℤ) :
    (loc s e P).coeff j = ∑ n ∈ (taylor s P).support, if j = e * (n : ℕ) then (taylor s P).coeff n else 0 := by
  rw [← loc_taylor, loc, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun n _ => by by_cases h : j = n * e <;> simp [h, mul_comm e]

def mult (s : R) (e : ℤ) (P : R[X]) : ℕ := if 0 < e then P.rootMultiplicity s else P.natDegree

theorem mult_eq (s : R) (e : ℤ) (P : R[X]) : mult s e P = if 0 < e then (taylor s P).natTrailingDegree else (taylor s P).natDegree := by
  rw [mult, natDegree_taylor, rootMultiplicity_eq_natTrailingDegree, taylor_apply]

theorem mult_le (s : R) (e : ℤ) (P : R[X]) : mult s e P ≤ P.natDegree := by
  rw [mult_eq, ← natDegree_taylor P s]
  split_ifs
  exacts [natTrailingDegree_le_natDegree _, le_rfl]

theorem van_loc (s : R) (e : ℤ) (P : R[X]) : Van (e * mult s e P) (loc s e P) := fun j hj => by
  rw [coeff_loc]
  refine Finset.sum_eq_zero fun n hn => ite_eq_right (hj.trans_le ?_).ne
  rw [mult_eq]
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (mod_cast natTrailingDegree_le_of_mem_supp n hn) h.le
  · exact mul_le_mul_of_nonpos_left (mod_cast le_natDegree_of_mem_supp n hn) (not_lt.1 h)

theorem order_loc (s : R) {e : ℤ} (he : e ≠ 0) {P : R[X]} (hP : P ≠ 0) : loc s e P ≠ 0 ∧ (loc s e P).order = e * mult s e P := by
  have : (taylor s P).coeff (mult s e P) ≠ 0 := by
    have h : taylor s P ≠ 0 := by simpa
    rw [mult_eq]
    split_ifs
    exacts [trailingCoeff_nonzero_iff_nonzero.2 h, leadingCoeff_ne_zero.2 h]
  refine (van_loc s e P).order_eq ?_
  rwa [coeff_loc, Finset.sum_eq_single_of_mem _ (mem_support_iff.2 this) fun n _ h => ite_eq_right (by simp [he, h.symm]), ite_eq_left rfl]

end PCurvatureTheory.Zero.Tangent
