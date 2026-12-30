import PCurvature.Frobenius.LaurentSeries
import PCurvature.Frobenius.RemovablePoles.DividedCovariantDerivatives
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas

noncomputable section
namespace PCurvatureTheory.Frob.Local
open Polynomial Matrix Finset
open scoped PowerSeries LaurentSeries Nat
variable {R ι κ : Type} [CommRing R] {m b : ℕ}

def Divides (c : R) (g : Matrix ι ι R) : Prop := ∀ i k, c ∣ g i k

def IdelesOfOrders (n : ℚ) (g : Matrix ι ι R⸨X⸩) : Prop := ∀ i k, Ord n (g i k)

section
variable {c : R} {f g : Matrix ι ι R}

theorem Divides.of_eq (h : Divides c f) (e : g = f) : Divides c g := e ▸ h
theorem Divides.add (h : Divides c f) (h' : Divides c g) : Divides c (f + g) := fun i k => dvd_add (h i k) (h' i k)
theorem Divides.smul (h : Divides c f) (a : R) : Divides c (a • f) := fun i k => (h i k).mul_left a
theorem divides_smul {a : R} (h : c ∣ a) (f : Matrix ι ι R) : Divides c (a • f) := fun _ _ => h.mul_right _

variable [Fintype ι]

theorem Divides.mul_left (h : Divides c f) (g) : Divides c (g * f) := fun _ k => dvd_sum fun j _ => (h j k).mul_left _
theorem Divides.mul_right (h : Divides c f) (g) : Divides c (f * g) := fun i _ => dvd_sum fun j _ => (h i j).mul_right _

end

theorem IdelesOfOrders.mono {n n' : ℚ} {g : Matrix ι ι R⸨X⸩} (h : IdelesOfOrders n g) (l : n' ≤ n) : IdelesOfOrders n' g := fun i k => (h i k).mono l

theorem IdelesOfOrders.mul [Fintype ι] {n n' : ℚ} {f g : Matrix ι ι R⸨X⸩} (h : IdelesOfOrders n f) (h' : IdelesOfOrders n' g) : IdelesOfOrders (n + n') (f * g) :=
  fun i k => Ord.sum fun j _ => (h i j).mul (h' j k)

theorem coeff_natCast_mul (c : ℕ) (f : R⸨X⸩) (n : ℤ) : (c * f).coeff n = c * f.coeff n := by
  rw [← nsmul_eq_mul, HahnSeries.coeff_nsmul]; simp

def sgn (a : Option κ) : ℤ := a.elim (-1) fun _ => 1

theorem sgn_mul (a : Option κ) : sgn a * sgn a = 1 := by cases a <;> rfl

def dx (a : Option κ) : R⸨X⸩ →+ R⸨X⸩ := (AddMonoidHom.mulLeft (.single (-sgn a) (sgn a : R))).comp theta

theorem localDerivative_apply (a : Option κ) (f : R⸨X⸩) : dx a f = .single (-sgn a) (sgn a : R) * theta f := rfl

theorem localDerivative_mul (a : Option κ) (f g : R⸨X⸩) : dx a (f * g) = f * dx a g + g * dx a f := by simp only [localDerivative_apply, theta_mul]; ring

theorem order_localDerivative {n : ℚ} {f : R⸨X⸩} (h : Ord n f) (a : Option κ) : Ord (n - 1) (dx a f) :=
  ((Ord.single _ _).mul h.theta).mono (by cases a <;> simp [sgn]; linarith)

theorem coeff_iterate_localDerivative (a : Option κ) (j : ℕ) (f : R⸨X⸩) (n : ℤ) :
    ((dx a)^[j] f).coeff n = (∏ i ∈ range j, (sgn a * n + 1 + i) : ℤ) * f.coeff (n + j * sgn a) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, localDerivative_apply, HahnSeries.coeff_single_mul, coeff_theta, prod_range_succ,
      show n + j * sgn a - -sgn a = n + (j + 1 : ℕ) * sgn a by push_cast; ring, Int.cast_mul, mul_assoc, ← mul_assoc (sgn a : R), ← Int.cast_mul]
    congr 3
    push_cast; linear_combination (j + 1) * sgn_mul a

theorem factorial_dvd_iterate_localDerivative (a : Option κ) (j : ℕ) (f : R⸨X⸩) : (j ! : R⸨X⸩) ∣ (dx a)^[j] f := by
  choose c e using fun n => Nat.factorial_coe_dvd_prod j (sgn a * n + 1)
  let g := HahnSeries.single (-(j * sgn a)) (1 : R) * f
  refine ⟨⟨fun n => c n * g.coeff n, g.isPWO_support.mono fun _ => right_ne_zero_of_mul⟩, ?_⟩
  ext n
  rw [coeff_iterate_localDerivative, e, coeff_natCast_mul]
  simp [g, HahnSeries.coeff_single_mul, mul_assoc]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] (T : Framed R ι κ m b) (a : Option κ)

abbrev germ : R[X] →+* R⸨X⸩ := loc (a.map T.pt)

theorem theta_germ_X : theta (germ T a X) = .single (sgn a) (sgn a : R) := by cases a <;> simp [germ, loc_some_X, loc_none_X, sgn]

theorem theta_germ_mul_localDerivative (f : R⸨X⸩) : theta (germ T a X) * dx a f = theta f := by
  rw [theta_germ_X, localDerivative_apply, ← mul_assoc, HahnSeries.single_mul_single, ← Int.cast_mul, sgn_mul]; simp

theorem localDerivative_germ (P : R[X]) : dx a (germ T a P) = germ T a (derivative P) := by
  have x : dx a (germ T a X) = 1 := by rw [localDerivative_apply, theta_germ_X, HahnSeries.single_mul_single, ← Int.cast_mul, sgn_mul]; simp
  induction P using Polynomial.induction_on with
  | C c => simp [localDerivative_apply]
  | add _ _ h k => simp [h, k]
  | monomial n c h => rw [pow_succ, ← mul_assoc, map_mul, localDerivative_mul, h, x, derivative_mul (g := X), map_add, derivative_X]; simp only [map_mul, map_one]; ring

def diff : Diff R R⸨X⸩ := ⟨germ T a, dx a, localDerivative_mul a, localDerivative_germ T a, factorial_dvd_iterate_localDerivative a⟩

theorem ord_germ {P : R[X]} {n : ℕ} (h : P.natDegree ≤ n) : Ord (-n) (germ T a P) := by
  cases a with
  | none => exact ord_loc_none.2 h
  | some a => exact (Ord.loc_some _ _).mono (by simp)

theorem exists_inv_linear (s : κ) : ∃ f, germ T a (X - C (T.pt s)) * f = 1 ∧ Ord (-1) f := by
  obtain ⟨n, u, l, hu, e⟩ : ∃ (n : ℤ) (u : R⟦X⟧), n ≤ 1 ∧ IsUnit u.constantCoeff ∧ germ T a (X - C (T.pt s)) = HahnSeries.single n (1 : R) * (u : R⸨X⸩) := by
    obtain _ | a := a
    · exact ⟨-1, 1 - .X * .C (T.pt s), by simp, by simp, by simp [germ, loc_none_X, mul_sub]⟩
    obtain rfl | n := eq_or_ne a s
    · exact ⟨1, 1, le_rfl, by simp, by simp [germ, loc_some_X]⟩
    · exact ⟨0, .C (T.pt a) + .X - .C (T.pt s), by simp, by simpa using T.apart n, by simp [germ, loc_some_X]⟩
  obtain ⟨v, hv⟩ := (PowerSeries.isUnit_iff_constantCoeff.2 hu).exists_right_inv
  have o : Ord 0 (v : R⸨X⸩) := fun k l => by simp [PowerSeries.coeff_coe, show k < 0 from mod_cast l]
  refine ⟨HahnSeries.single (-n) (1 : R) * (v : R⸨X⸩), ?_, ((Ord.single _ _).mul o).mono (by norm_cast; omega)⟩
  rw [e, mul_mul_mul_comm, ← map_mul, hv]; simp

theorem exists_germInverse : ∃ f, germ T a T.q * f = 1 ∧ Ord (-b) f := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact ⟨0, Subsingleton.elim _ _, .zero⟩
  obtain ⟨_, n, ⟨c, rfl⟩, -, e⟩ := T.factor
  choose f h o using exists_inv_linear T a
  refine ⟨HahnSeries.single (0 : ℤ) (↑c⁻¹ : R) * ∏ s, f s ^ n s, ?_, ((Ord.single _ _).mul (Ord.prod fun s _ => (o s).pow _)).mono ?_⟩
  · rw [e, map_mul, mul_mul_mul_comm, map_prod, ← prod_mul_distrib]
    simp only [map_pow, ← mul_pow, h]; simp
  · have := T.degree_q
    rw [e, natDegree_C_mul_of_isUnit c.isUnit, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _] at this
    simpa [(monic_X_sub_C _).natDegree_pow] using Nat.cast_le (α := ℚ).2 this

def inverseExpansion : R⸨X⸩ := (exists_germInverse T a).choose

theorem germ_mul_germInverse : germ T a T.q * inverseExpansion T a = 1 := (exists_germInverse T a).choose_spec.1
theorem order_germInverse : Ord (-b) (inverseExpansion T a) := (exists_germInverse T a).choose_spec.2
theorem isUnit_germ : IsUnit (germ T a T.q) := .of_mul_eq_one _ (germ_mul_germInverse T a)

def frac (n : ℕ) (G : Matrix ι ι R[X]) : Matrix ι ι R⸨X⸩ := inverseExpansion T a ^ n • G.map (germ T a)

theorem smul_frac (n G) : germ T a T.q ^ n • frac T a n G = G.map (germ T a) := by rw [frac, smul_smul, ← mul_pow, germ_mul_germInverse]; simp

theorem entryOrders_fraction (n : ℕ) {G : Matrix ι ι R[X]} {d : ℕ} (h : ∀ i k, (G i k).natDegree ≤ d) : IdelesOfOrders (n * -b + -d) (frac T a n G) :=
  fun i k => ((order_germInverse T a).pow n).mul (ord_germ T a (h i k))

def mat : Matrix ι ι R⸨X⸩ := frac T a 1 T.A

theorem smul_mat : germ T a T.q • mat T a = T.A.map (germ T a) := by simpa [mat] using smul_frac T a 1 T.A

theorem glue {P : R[X]} {n N : ℕ} (h : ∀ a, ∃ f, Ord (-N) f ∧ germ T a T.q ^ n * f = germ T a P) :
    ∃ G : R[X], G.natDegree ≤ (b + 1) * N ∧ T.q ^ N * P = T.q ^ n * G := by
  obtain ⟨G, hG⟩ : T.q ^ n ∣ T.q ^ N * P := by
    obtain ⟨c, v, hc, pos, e⟩ := T.factor
    nth_rw 1 [e]
    rw [mul_pow, ((hc.map C).pow n).mul_left_dvd, ← prod_pow]
    refine Fintype.prod_dvd_of_coprime (fun _ _ h => (isCoprime_X_sub_C_of_isUnit_sub (T.apart h)).pow.pow) fun s => ?_
    have oq : Ord (v s) (germ T (some s) T.q) := by
      obtain ⟨r, hr⟩ : (X - C (T.pt s)) ^ v s ∣ T.q := e ▸ (dvd_prod_of_mem (fun s => (X - C (T.pt s)) ^ v s) (mem_univ s)).mul_left _
      rw [hr, map_mul, map_pow, germ, Option.map_some, loc_X_sub_C]
      exact (((Ord.single _ _).pow _).mul (.loc_some _ _)).mono (by simp)
    obtain ⟨f, o, hf⟩ := h (some s)
    have : Ord (v s * n : ℕ) (germ T (some s) (T.q ^ N * P)) := by
      rw [map_mul, map_pow, ← hf]
      have : (N : ℚ) ≤ N * v s := mod_cast Nat.le_mul_of_pos_right _ (pos s)
      exact ((oq.pow _).mul ((oq.pow _).mul o)).mono (by push_cast; linarith)
    rw [← pow_mul, X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
    exact fun k l => (coeff_loc_some _ _ _).symm.trans (this k (mod_cast l))
  obtain ⟨f, o, hf⟩ := h none
  have : germ T none G = germ T none T.q ^ N * f := ((isUnit_germ T none).pow n).mul_left_cancel (by
    rw [mul_left_comm, hf]; simp only [← map_pow, ← map_mul, hG])
  have o := this ▸ ((ord_germ T none T.degree_q).pow N).mul o
  exact ⟨G, ord_loc_none.1 (o.mono (by push_cast; linarith)), hG⟩

end PCurvatureTheory.Frob.Local
