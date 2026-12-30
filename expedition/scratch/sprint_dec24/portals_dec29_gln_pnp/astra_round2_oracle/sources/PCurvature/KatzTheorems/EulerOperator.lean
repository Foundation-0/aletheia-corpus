import Mathlib.RingTheory.LaurentSeries
noncomputable section
namespace PCurvatureTheory.Katz
open Polynomial Matrix
open HahnSeries (single)
open scoped LaurentSeries
variable {R R' ι : Type*} [CommRing R] [CommRing R'] [Fintype ι]

def euler : R⸨X⸩ →+ R⸨X⸩ := .mk' (fun f => ⟨fun k => k * f.coeff k, f.isPWO_support.mono fun _ => right_ne_zero_of_mul⟩)
  fun _ _ => HahnSeries.ext (funext fun _ => mul_add ..)

@[simp] theorem coeff_euler (f : R⸨X⸩) (k : ℤ) : (euler f).coeff k = k * f.coeff k := rfl

theorem euler_mul (f g : R⸨X⸩) : euler (f * g) = euler f * g + f * euler g := by
  ext k
  rw [HahnSeries.coeff_add, HahnSeries.coeff_mul_left' (x := euler f) f.isPWO_support fun _ => right_ne_zero_of_mul,
    HahnSeries.coeff_mul_right' (y := euler g) g.isPWO_support fun _ => right_ne_zero_of_mul, coeff_euler, HahnSeries.coeff_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have : a.1 + a.2 = k := by simp at ha; exact ha.2.2
  simp only [← this, coeff_euler, Int.cast_add]; ring

theorem euler_single (k : ℤ) (a : R) : euler (single k a) = k * single k a := by
  ext n
  rw [← HahnSeries.single_zero_intCast, HahnSeries.coeff_single_zero_mul]
  by_cases h : n = k <;> simp [h]

@[simp] theorem euler_one : euler (1 : R⸨X⸩) = 0 := by simpa using euler_single 0 (1 : R)

theorem smul_row (a : R) (w : ι → R⸨X⸩) : a • w = (single 0 a : R⸨X⸩) • w := by
  ext j k; simp

def nabla (C : Matrix ι ι R⸨X⸩) : Module.End R (ι → R⸨X⸩) where
  toFun w j := euler (w j) + ∑ i, w i * C i j
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring
  map_smul' _ _ := by
    rw [smul_row, smul_row]; funext j
    simp only [Pi.smul_apply, smul_eq_mul, euler_mul, euler_single, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]; push_cast; ring

variable (C : Matrix ι ι R⸨X⸩)

scoped instance (priority := high) instAlgebraIntEndForallLaurentSeries : Algebra ℤ (Module.End R (ι → R⸨X⸩)) := Ring.toIntAlgebra _

theorem aeval_int (P : ℤ[X]) : aeval (nabla C) (P.map (Int.castRingHom R)) = aeval (nabla C) P :=
  (aeval_eq_aeval_map (RingHom.ext_int ..) ..).symm

theorem nabla_apply (w : ι → R⸨X⸩) (j : ι) : nabla C w j = euler (w j) + ∑ i, w i * C i j := rfl

theorem nabla_smul (f : R⸨X⸩) (w : ι → R⸨X⸩) : nabla C (f • w) = euler f • w + f • nabla C w := funext fun _ => by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nabla_apply, euler_mul, mul_assoc, ← Finset.mul_sum]; ring

def lmap (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun f := f.map φ
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem coeff_lmap (φ : R →+* R') (f : R⸨X⸩) (k : ℤ) : (lmap φ f).coeff k = φ (f.coeff k) := rfl

theorem pow_nabla_map (φ : R →+* R') (w : ι → R⸨X⸩) (n : ℕ) (j : ι) :
    (nabla (C.map (lmap φ)) ^ n) (lmap φ ∘ w) j = lmap φ ((nabla C ^ n) w j) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, nabla_apply, ih, map_add, map_sum, map_mul, Matrix.map_apply, add_left_inj]
    ext; simp

theorem aeval_nabla_map (φ : R →+* R') (w : ι → R⸨X⸩) (P : ℤ[X]) (j : ι) :
    aeval (nabla (C.map (lmap φ))) P (lmap φ ∘ w) j = lmap φ (aeval (nabla C) P w j) := by
  induction P using Polynomial.induction_on' with
  | add _ _ h h' => simp [h, h']
  | monomial n a => simp [pow_nabla_map]

def Deep (m : ℤ) (f : R⸨X⸩) : Prop := ∀ k < m, f.coeff k = 0

variable {a m : ℤ} {f g : R⸨X⸩} {w : ι → R⸨X⸩} {C}

theorem Deep.mono (h : Deep m f) (ha : a ≤ m) : Deep a f := fun k hk => h k (hk.trans_le ha)

theorem Deep.mul (h : Deep a f) (hg : Deep m g) : Deep (a + m) (f * g) := fun k hk => by
  by_contra h0
  obtain ⟨x, hx, y, hy, rfl⟩ := HahnSeries.support_mul_subset h0
  exact (add_le_add (not_lt.1 (mt (h x) hx)) (not_lt.1 (mt (hg y) hy))).not_gt hk

theorem Deep.euler (h : Deep m f) : Deep m (euler f) := fun k hk => by simp [h k hk]

theorem Deep.sum {κ : Type*} {s : Finset κ} {f : κ → R⸨X⸩} (h : ∀ i, Deep m (f i)) : Deep m (∑ i ∈ s, f i) := fun k hk => by
  simp [h _ k hk]

theorem deep_order (f : R⸨X⸩) : Deep f.order f := fun _ => HahnSeries.coeff_eq_zero_of_lt_order

theorem deep_single (m : ℤ) (a : R) : Deep m (single m a) := fun _ h => HahnSeries.coeff_single_of_ne h.ne

theorem exists_deep {κ : Type*} [Finite κ] (f : κ → R⸨X⸩) : ∃ m ≤ 0, ∀ i, Deep m (f i) :=
  ((Filter.eventually_le_atBot 0).and (Filter.eventually_all.2 fun i =>
    (Filter.eventually_le_atBot _).mono fun _ => (deep_order (f i)).mono)).exists

theorem eq_zero_of_deep (h : ∀ m, Deep (m + a) f) : f = 0 := by
  ext k; exact h (k + 1 - a) k (by omega)

def deep (R ι : Type*) [CommRing R] (m : ℤ) : Submodule R (ι → R⸨X⸩) where
  carrier := {w | ∀ j, Deep m (w j)}
  zero_mem' _ _ _ := rfl
  add_mem' h h' j k hk := by simp [h j k hk, h' j k hk]
  smul_mem' _ _ h j k hk := by simp [h j k hk]

def stable (C : Matrix ι ι R⸨X⸩) (m : ℤ) : Submodule R (ι → R⸨X⸩) :=
  (⨅ n : ℕ, (deep R ι m).comap (nabla C ^ n)).copy {w | ∀ n : ℕ, (nabla C ^ n) w ∈ deep R ι m} (by ext; simp)

theorem stable_mono (h : w ∈ stable C m) (ha : a ≤ m) : w ∈ stable C a := fun n j => (h n j).mono ha

theorem pow_mem_stable (h : w ∈ stable C m) (k : ℕ) : (nabla C ^ k) w ∈ stable C m := fun n => by
  simpa [pow_add] using h (n + k)

theorem aeval_mem_stable (h : w ∈ stable C m) (P : R[X]) : aeval (nabla C) P w ∈ stable C m := by
  rw [aeval_endomorphism]
  exact sum_mem fun n _ => Submodule.smul_mem _ _ (pow_mem_stable h n)

theorem smul_mem_stable (hf : Deep a f) (h : w ∈ stable C m) : f • w ∈ stable C (a + m) := fun n => by
  induction n generalizing f w with
  | zero => exact fun j => hf.mul (h 0 j)
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, nabla_smul, map_add]
    exact add_mem (ih hf.euler h) (ih hf (pow_mem_stable h 1))

end PCurvatureTheory.Katz
