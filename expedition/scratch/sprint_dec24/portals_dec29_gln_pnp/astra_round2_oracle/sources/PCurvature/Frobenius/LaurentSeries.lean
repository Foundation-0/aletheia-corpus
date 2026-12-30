import PCurvature.Frobenius.FramedSystems
import Mathlib.Algebra.Polynomial.Expand

noncomputable section
namespace PCurvatureTheory.Frob
open Polynomial
open scoped PowerSeries LaurentSeries
variable {R R' : Type} [CommRing R] [CommRing R'] {f g : R⸨X⸩} {a b : ℚ} {p : ℕ}

theorem support_theta (f : R⸨X⸩) : (theta f).support ⊆ f.support := fun _ => right_ne_zero_of_mul

theorem theta_mul (f g : R⸨X⸩) : theta (f * g) = f * theta g + g * theta f := by
  ext n
  rw [mul_comm g, HahnSeries.coeff_add, HahnSeries.coeff_mul_right' g.isPWO_support (support_theta g),
    HahnSeries.coeff_mul_left' f.isPWO_support (support_theta f), coeff_theta, HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x h => ?_
  obtain rfl : x.1 + x.2 = n := by simp at h; exact h.2.2
  simp only [coeff_theta]; push_cast; ring

@[simp] theorem theta_single (n : ℤ) (c : R) : theta (.single n c) = .single n (n * c) := by
  ext k; by_cases h : k = n <;> simp [h]

@[simp] theorem theta_one : theta (1 : R⸨X⸩) = 0 := by simpa using theta_single 0 (1 : R)
@[simp] theorem theta_natCast (n : ℕ) : theta (n : R⸨X⸩) = 0 := by induction n <;> simp_all

theorem Ord.mono (h : Ord a f) (l : b ≤ a) : Ord b f := fun k hk => h k (hk.trans_le l)
theorem Ord.zero : Ord a (0 : R⸨X⸩) := fun _ _ => rfl
theorem Ord.add (h : Ord a f) (h' : Ord a g) : Ord a (f + g) := fun k l => by simp [h k l, h' k l]
theorem Ord.neg (h : Ord a f) : Ord a (-f) := fun k l => by simp [h k l]
theorem Ord.sub (h : Ord a f) (h' : Ord a g) : Ord a (f - g) := fun k l => by simp [h k l, h' k l]
theorem Ord.theta (h : Ord a f) : Ord a (theta f) := fun k l => by simp [h k l]
theorem Ord.single (n : ℤ) (c : R) : Ord n (.single n c) := fun k l => HahnSeries.coeff_single_of_ne (by exact_mod_cast l.ne)
theorem Ord.one : Ord 0 (1 : R⸨X⸩) := by simpa using Ord.single 0 (1 : R)
theorem Ord.natCast (n : ℕ) : Ord 0 (n : R⸨X⸩) := by
  induction n with
  | zero => simpa using Ord.zero
  | succ n h => simpa using h.add .one
theorem Ord.order (f : R⸨X⸩) : Ord f.order f := fun _ l => HahnSeries.coeff_eq_zero_of_lt_order (by exact_mod_cast l)

theorem Ord.mul (h : Ord a f) (h' : Ord b g) : Ord (a + b) (f * g) := fun k l => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x m => ?_
  obtain rfl : x.1 + x.2 = k := by simp at m; exact m.2.2
  by_cases c : x.1 < a
  · simp [h _ c]
  · simp [h' x.2 (by push_cast at l; linarith)]

theorem Ord.sum {ι : Type*} {s : Finset ι} {f : ι → R⸨X⸩} (h : ∀ i ∈ s, Ord a (f i)) : Ord a (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Ord.add) .zero h

theorem Ord.prod {ι : Type*} {s : Finset ι} {f : ι → R⸨X⸩} {a : ι → ℚ} (h : ∀ i ∈ s, Ord (a i) (f i)) : Ord (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact .one
  | cons i s _ ih => rw [Finset.sum_cons, Finset.prod_cons]; exact (h i (by simp)).mul (ih fun j m => h j (by simp [m]))

theorem Ord.pow (h : Ord a f) (n : ℕ) : Ord (n * a) (f ^ n) := by simpa using Ord.prod (s := .range n) fun _ _ => h

@[simp] theorem stretch_single (hp : p ≠ 0) (n : ℤ) (c : R) : stretch p (.single n c) = .single (p * n) c := by
  rw [stretch, dite_eq_right hp]; exact HahnSeries.embDomain_single

theorem coeff_stretch_mul (hp : p ≠ 0) (f : R⸨X⸩) (n : ℤ) : (stretch p f).coeff (p * n) = f.coeff n := by
  rw [stretch, dite_eq_right hp]; exact HahnSeries.embDomain_coeff (a := n)

theorem coeff_stretch_of_not_dvd (hp : p ≠ 0) (f : R⸨X⸩) {n : ℤ} (h : ¬(p : ℤ) ∣ n) : (stretch p f).coeff n = 0 := by
  rw [stretch, dite_eq_right hp]
  by_contra c
  obtain ⟨k, -, e⟩ := HahnSeries.support_embDomain_subset c
  exact h ⟨k, e.symm⟩

theorem Ord.stretch (h : Ord a f) (hp : p ≠ 0) : Ord (p * a) (stretch p f) := fun k l => by
  by_cases d : (p : ℤ) ∣ k
  · obtain ⟨k, rfl⟩ := d
    rw [coeff_stretch_mul hp]; push_cast at l; exact h k (lt_of_mul_lt_mul_left l p.cast_nonneg)
  · exact coeff_stretch_of_not_dvd hp f d

theorem theta_stretch (hp : p ≠ 0) (f : R⸨X⸩) : theta (stretch p f) = p * stretch p (theta f) := by
  ext k
  rw [← nsmul_eq_mul, HahnSeries.coeff_nsmul]
  by_cases d : (p : ℤ) ∣ k
  · obtain ⟨k, rfl⟩ := d; simp [coeff_stretch_mul hp, mul_assoc]
  · simp [coeff_stretch_of_not_dvd hp _ d]

theorem lmap_stretch (φ : R →+* R') (p : ℕ) (f : R⸨X⸩) : lmap φ (stretch p f) = stretch p (lmap φ f) := by
  by_cases hp : p = 0
  · simp [stretch, hp]
  ext k
  by_cases d : (p : ℤ) ∣ k
  · obtain ⟨k, rfl⟩ := d; simp [coeff_stretch_mul hp]
  · simp [coeff_stretch_of_not_dvd hp _ d]

@[simp] theorem loc_C (s : Option R) (c : R) : loc s (C c) = .single 0 c := by simp [loc]
theorem loc_some_X (s : R) : loc (some s) X = .single 0 s + .single 1 1 := by simp [loc]
theorem loc_none_X : loc (none : Option R) X = .single (-1) 1 := by simp [loc]
theorem loc_X_sub_C (s : R) : loc (some s) (X - C s) = .single 1 1 := by simp [loc_some_X]

theorem loc_some (s : R) (P : R[X]) : loc (some s) P = ((taylor s P : R[X]) : R⟦X⟧) := by
  have : loc (some s) = (HahnSeries.ofPowerSeries ℤ R).comp (Polynomial.coeToPowerSeries.ringHom.comp (compRingHom (X + C s))) :=
    Polynomial.ringHom_ext (by simp) (by simp [loc_some_X, add_comm])
  exact congr($this P)

theorem coeff_loc_some (s : R) (P : R[X]) (n : ℕ) : (loc (some s) P).coeff n = (taylor s P).coeff n := by
  simp [loc_some]

theorem Ord.loc_some (s : R) (P : R[X]) : Ord 0 (loc (some s) P) := fun k l => by
  rw [Frob.loc_some, PowerSeries.coeff_coe, ite_eq_left (by exact_mod_cast l)]

theorem loc_none_monomial (n : ℕ) (c : R) : loc none (monomial n c) = .single (-n : ℤ) c := by
  simp [loc]

theorem coeff_loc_none (P : R[X]) (n : ℕ) : (loc none P).coeff (-n) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add _ _ h k => simp [h, k]
  | monomial k c => simp [loc_none_monomial, HahnSeries.coeff_single, coeff_monomial, eq_comm]

theorem ord_loc_none {P : R[X]} {n : ℕ} : Ord (-n) (loc none P) ↔ P.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  refine ⟨fun h k l => ?_, fun h k l => ?_⟩
  · rw [← coeff_loc_none]; exact h _ (by simpa)
  · have l : k < -n := by exact_mod_cast l
    obtain ⟨j, rfl⟩ := Int.exists_eq_neg_ofNat (show k ≤ 0 by omega)
    rw [coeff_loc_none]; exact h _ (by omega)

theorem loc_injective (s : Option R) : Function.Injective (loc s) := fun P Q h => by
  cases s with
  | none => ext n; simp only [← coeff_loc_none, h]
  | some s => apply taylor_injective s; ext n; simp only [← coeff_loc_some, h]

end PCurvatureTheory.Frob
