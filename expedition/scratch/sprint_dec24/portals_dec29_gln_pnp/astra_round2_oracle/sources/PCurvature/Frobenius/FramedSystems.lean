import PCurvature.Defs
import Mathlib.RingTheory.LaurentSeries

noncomputable section
namespace PCurvatureTheory.Frob
open Polynomial Matrix
open scoped PowerSeries LaurentSeries
variable {R R' ι κ : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι] [Fintype κ] {m b : ℕ}

def theta : R⸨X⸩ →+ R⸨X⸩ where
  toFun f := ⟨fun n => n * f.coeff n, f.isPWO_support.mono fun _ => right_ne_zero_of_mul⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [mul_add]

@[simp] theorem coeff_theta (f : R⸨X⸩) (n : ℤ) : (theta f).coeff n = n * f.coeff n := rfl

def lmap (f : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun x := x.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem coeff_lmap (f : R →+* R') (x : R⸨X⸩) (n : ℤ) : (lmap f x).coeff n = f (x.coeff n) := rfl

@[simp] theorem lmap_single (f : R →+* R') (n : ℤ) (c : R) : lmap f (.single n c) = .single n (f c) := by
  ext k; simp [HahnSeries.coeff_single, apply_ite f]

theorem lmap_theta (f : R →+* R') (x : R⸨X⸩) : lmap f (theta x) = theta (lmap f x) := by ext; simp

def stretch (p : ℕ) : R⸨X⸩ →+* R⸨X⸩ :=
  if h : p = 0 then .id _ else HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (p : ℤ))
    (mul_right_injective₀ (by omega)) fun _ _ => Int.mul_le_mul_left (by omega)

def loc (s : Option R) : R[X] →+* R⸨X⸩ :=
  eval₂RingHom HahnSeries.C (s.elim (.single (-1) 1) fun s => .single 0 s + .single 1 1)

theorem lmap_loc (f : R →+* R') (s : Option R) (a : R[X]) : lmap f (loc s a) = loc (s.map f) (a.map f) := by
  have : (lmap f).comp (loc s) = (loc (s.map f)).comp (mapRingHom f) :=
    Polynomial.ringHom_ext (by simp [loc]) (by cases s <;> simp [loc])
  exact congr($this a)

def Ord (n : ℚ) (f : R⸨X⸩) : Prop := ∀ k : ℤ, k < n → f.coeff k = 0

theorem Ord.lmap {n : ℚ} {x : R⸨X⸩} (h : Ord n x) (f : R →+* R') : Ord n (lmap f x) := fun k l => by simp [h k l]

variable (R ι κ) in
structure Framed (m b : ℕ) extends Sys R ι where
  pt : κ → R
  apart : Pairwise fun a a' => IsUnit (pt a - pt a')
  factor : ∃ (c : R) (n : κ → ℕ), IsUnit c ∧ (∀ a, 0 < n a) ∧ q = C c * ∏ a, (X - C (pt a)) ^ n a
  degree_q : q.natDegree ≤ b
  degree_A (i j) : (A i j).natDegree ≤ b
  m_pos : 0 < m
  unit_m : IsUnit (m : R)
  e : Option κ → ι → ℕ
  e_lt (a i) : e a i < m
  (H Hinv B : Option κ → Matrix ι ι R⸨X⸩)
  mul_inverse_at (a) : H a * Hinv a = 1
  ord_H (a i j) : Ord (-b) (H a i j)
  order_inverse_entry (a i j) : Ord (-b) (Hinv a i j)
  ord_B (a i j) : Ord 1 (B a i j)
  eq (a) : loc (a.map pt) q • ((m : R⸨X⸩) • (H a).map theta + H a * (diagonal (fun i => (e a i : R⸨X⸩)) + B a)) =
    (m * theta (loc (a.map pt) X)) • (A.map (loc (a.map pt)) * H a)
  fuchs : ∃ d : Option κ → ℤ, (∀ a, Ord (d a) (H a).det ∧ Ord (-d a) (Hinv a).det) ∧ ∑ a, (m * d a + ∑ i, (e a i : ℤ)) = 0
  wronskian : ∃ (u v : R[X]) (n : ℕ), u * v ∣ q ^ n ∧ m * A.trace * u * v = q * (derivative u * v - u * derivative v)

def Framed.map (T : Framed R ι κ m b) (f : R →+* R') : Framed R' ι κ m b where
  toSys := T.toSys.map f
  pt a := f (T.pt a)
  apart a a' h := by simpa using (T.apart h).map f
  factor := by
    obtain ⟨c, n, hc, hn, e⟩ := T.factor
    exact ⟨f c, n, hc.map f, hn, by simp [Sys.map, e, Polynomial.map_prod]⟩
  degree_q := natDegree_map_le.trans T.degree_q
  degree_A i j := natDegree_map_le.trans (T.degree_A i j)
  m_pos := T.m_pos
  unit_m := by simpa using T.unit_m.map f
  e := T.e
  e_lt := T.e_lt
  H a := (T.H a).map (lmap f)
  Hinv a := (T.Hinv a).map (lmap f)
  B a := (T.B a).map (lmap f)
  mul_inverse_at a := by simp [← Matrix.map_mul, T.mul_inverse_at]
  ord_H a i j := (T.ord_H a i j).lmap f
  order_inverse_entry a i j := (T.order_inverse_entry a i j).lmap f
  ord_B a i j := (T.ord_B a i j).lmap f
  eq a := by
    ext1 i j
    have := congr(lmap f ($(T.eq a) i j))
    simpa [Matrix.mul_apply, lmap_loc, lmap_theta, Sys.map, Function.comp_def, diagonal_apply, apply_ite (lmap f)] using this
  fuchs := by
    obtain ⟨d, h, e⟩ := T.fuchs
    refine ⟨d, fun a => ⟨?_, ?_⟩, e⟩
    · simpa [RingHom.map_det] using (h a).1.lmap f
    · simpa [RingHom.map_det] using (h a).2.lmap f
  wronskian := by
    obtain ⟨u, v, n, h, e⟩ := T.wronskian
    exact ⟨u.map f, v.map f, n, by simpa [Sys.map] using Polynomial.map_dvd f h,
      by simpa [Sys.map, Matrix.trace, Polynomial.map_sum] using congr(Polynomial.map f $e)⟩

end PCurvatureTheory.Frob
