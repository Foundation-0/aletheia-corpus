import Mathlib.RingTheory.LaurentSeries

noncomputable section
namespace PCurvatureTheory.Zero.Expo
open Polynomial
open HahnSeries (single ofPowerSeries)
open scoped PowerSeries LaurentSeries

variable {R R' α : Type} [CommRing R] [CommRing R'] {m n : ℤ} {x y : R⸨X⸩} {s : Option R} {f g : R[X]}

def Low (n : ℤ) (x : R⸨X⸩) : Prop := ∀ k < n, x.coeff k = 0

theorem low_zero : Low n (0 : R⸨X⸩) := fun _ _ => rfl

theorem low_order (x : R⸨X⸩) : Low x.order x := fun _ => HahnSeries.coeff_eq_zero_of_lt_order

theorem low_iff (h : x ≠ 0) : Low n x ↔ n ≤ x.order := (HahnSeries.le_order_iff_forall h).symm

theorem low_coe (u : R⟦X⟧) : Low 0 (u : R⸨X⸩) := fun k h => by simp [PowerSeries.coeff_coe, h]

namespace Low

theorem mono (h : Low n x) (le : m ≤ n) : Low m x := fun k hk => h k (hk.trans_le le)

theorem add (h : Low n x) (h' : Low n y) : Low n (x + y) := fun k hk => by simp [h k hk, h' k hk]

theorem sub (h : Low n x) (h' : Low n y) : Low n (x - y) := fun k hk => by simp [h k hk, h' k hk]

theorem sum {t : Finset α} {x : α → R⸨X⸩} (h : ∀ a ∈ t, Low n (x a)) : Low n (∑ a ∈ t, x a) := fun k hk => by
  rw [HahnSeries.coeff_sum]; exact Finset.sum_eq_zero fun a ha => h a ha k hk

theorem mul (h : Low m x) (h' : Low n y) : Low (m + n) (x * y) := fun k hk => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun a ha => ?_
  have : a.1 + a.2 = k := by simp at ha; exact ha.2.2
  by_cases c : a.1 < m
  · simp [h _ c]
  · simp [h' a.2 (by omega)]

theorem cancel [IsDomain R] (h : Low (n + y.order) (x * y)) (hy : y ≠ 0) : Low n x := by
  obtain rfl | hx := eq_or_ne x 0
  · exact low_zero
  · rwa [low_iff (mul_ne_zero hx hy), HahnSeries.order_mul hx hy, add_le_add_iff_right, ← low_iff hx] at h

end Low

def lmap (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun x := x.map φ
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem coeff_lmap (φ : R →+* R') : (lmap φ x).coeff n = φ (x.coeff n) := rfl

def ord (s : Option R) (f : R[X]) : ℤ := s.elim (-f.natDegree) fun s => f.rootMultiplicity s

def Van (s : Option R) (n : ℤ) (f : R[X]) : Prop := f = 0 ∨ n ≤ ord s f

def par (s : Option R) : R[X] := X - C (s.getD 0)

def sgn (s : Option α) : ℤ := s.elim (-1) fun _ => 1

@[simp] theorem sgn_map {β : Type} (φ : α → β) (s : Option α) : sgn (s.map φ) = sgn s := by cases s <;> rfl

def germ (s : Option R) : R[X] →+* R⸨X⸩ := eval₂RingHom HahnSeries.C (single (sgn s) 1 + HahnSeries.C (s.getD 0))

theorem germ_C (a : R) : germ s (C a) = HahnSeries.C a := eval₂_C _ _

theorem germ_X : germ s X = single (sgn s) 1 + HahnSeries.C (s.getD 0) := eval₂_X _ _

theorem germ_par : germ s (par s) = single (sgn s) 1 := by simp [par, germ_C, germ_X]

theorem par_map (φ : R →+* R') : (par s).map φ = par (s.map φ) := by cases s <;> simp [par]

theorem lmap_germ (φ : R →+* R') : lmap φ (germ s f) = germ (s.map φ) (f.map φ) := by
  have e (n : ℤ) (a : R) : lmap φ (single n a) = single n (φ a) := HahnSeries.map_single φ.toAddMonoidHom.toZeroHom
  refine DFunLike.congr_fun (?_ : (lmap φ).comp (germ s) = (germ _).comp (mapRingHom φ)) f
  apply ringHom_ext <;> cases s <;> simp [germ_C, germ_X, e, sgn]

theorem germ_some (s : R) (f : R[X]) : ofPowerSeries ℤ R (taylor s f : R[X]) = germ (some s) f := by
  induction f using Polynomial.induction_on <;> simp_all [germ_C, germ_X, sgn]

theorem germ_none {d : ℕ} (h : f.natDegree ≤ d) : ofPowerSeries ℤ R (reflect d f : R[X]) = single (d : ℤ) 1 * germ none f := by
  refine induction_with_natDegree_le (fun f => ofPowerSeries ℤ R (reflect d f : R[X]) = single (d : ℤ) 1 * germ none f) d
    (by simp) (fun n r _ h => ?_) (fun f g _ _ a b => by simp [a, b, mul_add]) f h
  simp [revAt_le h, germ_C, germ_X, sgn, Nat.cast_sub h, sub_eq_add_neg]

theorem van_some {s : R} : Van (some s) n f ↔ (X - C s) ^ n.toNat ∣ f := by
  by_cases h : f = 0 <;> simp [Van, ord, h, ← le_rootMultiplicity_iff]

theorem van_ord (s : Option R) (f : R[X]) : Van s (ord s f) f := .inr le_rfl

theorem van_zero : Van s n 0 := .inl rfl

theorem Van.mono (h : Van s n f) (le : m ≤ n) : Van s m f := h.imp_right le.trans

@[simp] theorem ord_C (a : R) : ord s (C a) = 0 := by cases s <;> simp [ord]

variable [IsDomain R]

theorem ord_par : ord s (par s) = sgn s := by cases s <;> simp [ord, par, sgn, rootMultiplicity_X_sub_C_self]

theorem ord_mul (hf : f ≠ 0) (hg : g ≠ 0) : ord s (f * g) = ord s f + ord s g := by
  cases s <;> simp [ord, natDegree_mul hf hg, rootMultiplicity_mul (mul_ne_zero hf hg), add_comm]

theorem ord_pow (hf : f ≠ 0) (i : ℕ) : ord s (f ^ i) = i * ord s f := by
  induction i with
  | zero => simpa using ord_C (s := s) 1
  | succ i h => simp [pow_succ, ord_mul (pow_ne_zero i hf) hf, h, add_mul]

theorem exists_germ (s : Option R) (h : f ≠ 0) : ∃ u : R[X], u.coeff 0 ≠ 0 ∧ germ s f = single (ord s f) 1 * ofPowerSeries ℤ R u := by
  cases s with
  | none => exact ⟨reflect f.natDegree f, by simpa using h, by simp [germ_none le_rfl, ord, ← mul_assoc]⟩
  | some s =>
    obtain ⟨g, e, hg⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f h s
    refine ⟨taylor s g, by simpa [dvd_iff_isRoot] using hg, (congrArg _ e).trans ?_⟩
    simp [germ_some, germ_C, germ_X, sgn, ord]

theorem coeff_germ_ne_zero (s : Option R) (h : f ≠ 0) : (germ s f).coeff (ord s f) ≠ 0 := by
  obtain ⟨u, hu, e⟩ := exists_germ s h
  simpa [e, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe] using hu

theorem van_iff : Van s n f ↔ Low n (germ s f) := by
  obtain rfl | h := eq_or_ne f 0
  · simp [van_zero, low_zero]
  refine ⟨fun v k hk => ?_, fun v => .inr (not_lt.1 fun c => coeff_germ_ne_zero s h (v _ c))⟩
  obtain ⟨u, -, e⟩ := exists_germ s h
  simp [e, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, hk.trans_le (v.resolve_left h)]

namespace Van

theorem add (h : Van s n f) (h' : Van s n g) : Van s n (f + g) := by
  rw [van_iff] at *; simpa using h.add h'

theorem sub (h : Van s n f) (h' : Van s n g) : Van s n (f - g) := by
  rw [van_iff] at *; simpa using h.sub h'

theorem mul (h : Van s m f) (h' : Van s n g) : Van s (m + n) (f * g) := by
  rw [van_iff] at *; simpa using h.mul h'

theorem sum {t : Finset α} {f : α → R[X]} (h : ∀ a ∈ t, Van s n (f a)) : Van s n (∑ a ∈ t, f a) :=
  Finset.sum_induction _ _ (fun _ _ => add) van_zero h

end Van

theorem van_pow (s : Option R) (f : R[X]) (i : ℕ) : Van s (i * ord s f) (f ^ i) := by
  induction i with
  | zero => simpa using (van_ord s (C 1)).mono (ord_C 1).ge
  | succ i h => simpa [pow_succ, add_mul] using h.mul (van_ord s f)

end PCurvatureTheory.Zero.Expo
