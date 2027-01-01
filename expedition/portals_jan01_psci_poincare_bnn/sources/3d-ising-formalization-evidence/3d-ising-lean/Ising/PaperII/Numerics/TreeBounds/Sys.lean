import Ising.Shared.Foundations.Prelude

/-!
# Order-34 speed-up S4: the majorant system of the parity-ordered tree-graph bound (design II.3)

Statements from the design of 17 December 2026
(`IsingNonDFinite_data/evidence/paper2_2026_12_17/design_bounds/`, `PLAN.md` section 3): a
sharper tree-graph bound on the moment polynomials whose coefficient bound shows that five CRT
primes suffice for the order-34 computation of the hand-off repository.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

noncomputable section

/-- The constant `z` of the majorant system, inside `ℤ[z]⟦x⟧`. -/
def bnd_z : PowerSeries ℤ[X] := PowerSeries.C (X : ℤ[X])

/-- `Σ_{r ≥ 1} x^r (1 + r z A)^P`: a light-site stay cluster of `r` labels whose bonds leave
through at most `P` distinct neighbouring sites, each bond attached to one of the `r` labels. -/
def bnd_light (A : PowerSeries ℤ[X]) (P : ℕ) : PowerSeries ℤ[X] :=
  PowerSeries.mk fun n ↦ ∑ r ∈ Finset.Icc 1 n,
    PowerSeries.coeff (n - r) ((1 + (r : PowerSeries ℤ[X]) * bnd_z * A) ^ P)

/-- **The parity-ordered Penrose majorant system** (`checks/q2`, `q3`, `q4`), unknowns
`(A_L, A_H, B_H)`:
`A_L = Σ_r x^r (1 + r z A_H)^5`, `A_H = x (1 + z A_L)^5 + x (1 + z A_L)^6 A_H`,
`B_H = x (1 + z A_L)^6 (1 + B_H)`, all without constant term. -/
def bnd_IsSys (t : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X]) : Prop :=
  PowerSeries.constantCoeff t.1 = 0 ∧ PowerSeries.constantCoeff t.2.1 = 0 ∧
    PowerSeries.constantCoeff t.2.2 = 0 ∧
    t.1 = bnd_light t.2.1 5 ∧
    t.2.1 = PowerSeries.X * (1 + bnd_z * t.1) ^ 5 +
      PowerSeries.X * (1 + bnd_z * t.1) ^ 6 * t.2.1 ∧
    t.2.2 = PowerSeries.X * (1 + bnd_z * t.1) ^ 6 * (1 + t.2.2)

/-- The right-hand side of the majorant system `bnd_IsSys`, as a map on triples. -/
def bnd_aux_sys_map (t : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X]) :
    PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X] :=
  (bnd_light t.2.1 5, PowerSeries.X * (1 + bnd_z * t.1) ^ 5 +
      PowerSeries.X * (1 + bnd_z * t.1) ^ 6 * t.2.1,
    PowerSeries.X * (1 + bnd_z * t.1) ^ 6 * (1 + t.2.2))

/-- Two triples agree in all `x`-coefficients of degree `< n`. -/
def bnd_aux_sys_close (n : ℕ)
    (t s : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X]) : Prop :=
  PowerSeries.X ^ n ∣ t.1 - s.1 ∧ PowerSeries.X ^ n ∣ t.2.1 - s.2.1 ∧
    PowerSeries.X ^ n ∣ t.2.2 - s.2.2

/-- If `A ≡ B` modulo `x^n`, then `bnd_light A P ≡ bnd_light B P` modulo `x^(n+1)`. -/
theorem bnd_aux_sys_light_close (n P : ℕ) (A B : PowerSeries ℤ[X])
    (h : PowerSeries.X ^ n ∣ A - B) :
    PowerSeries.X ^ (n + 1) ∣ bnd_light A P - bnd_light B P := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  have key : ∀ r : ℕ, PowerSeries.X ^ n ∣ (1 + (r : PowerSeries ℤ[X]) * bnd_z * A) ^ P -
      (1 + (r : PowerSeries ℤ[X]) * bnd_z * B) ^ P := by
    intro r
    have e : (1 + (r : PowerSeries ℤ[X]) * bnd_z * A) - (1 + (r : PowerSeries ℤ[X]) * bnd_z * B)
        = ((r : PowerSeries ℤ[X]) * bnd_z) * (A - B) := by ring
    have h' : PowerSeries.X ^ n ∣ (1 + (r : PowerSeries ℤ[X]) * bnd_z * A) -
        (1 + (r : PowerSeries ℤ[X]) * bnd_z * B) := by
      rw [e]; exact dvd_mul_of_dvd_right h _
    exact h'.trans (sub_dvd_pow_sub_pow _ _ _)
  simp only [bnd_light, map_sub, PowerSeries.coeff_mk, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_Icc] at hr
  rw [← map_sub]
  exact (PowerSeries.X_pow_dvd_iff.mp (key r)) _ (by omega)

/-- The map `bnd_aux_sys_map` raises the order of agreement by one. -/
theorem bnd_aux_sys_map_close (n : ℕ)
    (t s : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X])
    (h : bnd_aux_sys_close n t s) :
    bnd_aux_sys_close (n + 1) (bnd_aux_sys_map t) (bnd_aux_sys_map s) := by
  obtain ⟨h1, h2, h3⟩ := h
  set I : Ideal (PowerSeries ℤ[X]) := Ideal.span {PowerSeries.X ^ n}
  have q : ∀ a b : PowerSeries ℤ[X], PowerSeries.X ^ n ∣ a - b ↔
      Ideal.Quotient.mk I a = Ideal.Quotient.mk I b := by
    intro a b; rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hX : ∀ a b : PowerSeries ℤ[X], Ideal.Quotient.mk I a = Ideal.Quotient.mk I b →
      PowerSeries.X ^ (n + 1) ∣ PowerSeries.X * a - PowerSeries.X * b := by
    intro a b hab
    rw [← q] at hab
    rw [← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ hab
  refine ⟨bnd_aux_sys_light_close n 5 _ _ h2, ?_, ?_⟩
  · rw [q] at h1 h2
    simp only [bnd_aux_sys_map]
    rw [mul_assoc, ← mul_add, mul_assoc, ← mul_add]
    apply hX
    simp only [map_add, map_mul, map_pow, map_one, h1, h2]
  · rw [q] at h1 h3
    simp only [bnd_aux_sys_map]
    rw [mul_assoc, mul_assoc]
    apply hX
    simp only [map_add, map_mul, map_pow, map_one, h1, h3]

/-- Every two triples agree below degree `0`. -/
theorem bnd_aux_sys_close_zero (t s : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X]) :
    bnd_aux_sys_close 0 t s := by
  simp only [bnd_aux_sys_close, pow_zero, one_dvd, and_self]

/-- Agreement below degree `n` is reflexive. -/
theorem bnd_aux_sys_close_refl (n : ℕ)
    (t : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X]) :
    bnd_aux_sys_close n t t := by
  simp only [bnd_aux_sys_close, sub_self, dvd_zero, and_self]

/-- Agreement below degree `n` is symmetric. -/
theorem bnd_aux_sys_close_symm {n : ℕ}
    {t s : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X]}
    (h : bnd_aux_sys_close n t s) : bnd_aux_sys_close n s t :=
  ⟨dvd_sub_comm.mp h.1, dvd_sub_comm.mp h.2.1, dvd_sub_comm.mp h.2.2⟩

/-- Agreement below degree `n` is transitive. -/
theorem bnd_aux_sys_close_trans {n : ℕ}
    {t s u : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X]}
    (h : bnd_aux_sys_close n t s) (h' : bnd_aux_sys_close n s u) :
    bnd_aux_sys_close n t u := by
  refine ⟨?_, ?_, ?_⟩
  · have := dvd_add h.1 h'.1; rwa [sub_add_sub_cancel] at this
  · have := dvd_add h.2.1 h'.2.1; rwa [sub_add_sub_cancel] at this
  · have := dvd_add h.2.2 h'.2.2; rwa [sub_add_sub_cancel] at this

/-- Agreement below degree `m` implies agreement below any `n ≤ m`. -/
theorem bnd_aux_sys_close_mono {m n : ℕ}
    {t s : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X]}
    (h : bnd_aux_sys_close m t s) (hnm : n ≤ m) : bnd_aux_sys_close n t s :=
  ⟨(pow_dvd_pow _ hnm).trans h.1, (pow_dvd_pow _ hnm).trans h.2.1,
    (pow_dvd_pow _ hnm).trans h.2.2⟩

/-- Triples agreeing below every degree are equal. -/
theorem bnd_aux_sys_eq_of_close
    {t s : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X]}
    (h : ∀ n, bnd_aux_sys_close n t s) : t = s := by
  have e : ∀ f g : PowerSeries ℤ[X], (∀ n, PowerSeries.X ^ n ∣ f - g) → f = g := by
    intro f g hfg
    ext n : 1
    have := PowerSeries.X_pow_dvd_iff.mp (hfg (n + 1)) n (by omega)
    rwa [map_sub, sub_eq_zero] at this
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := s
  simp only [Prod.mk.injEq]
  exact ⟨e _ _ fun n ↦ (h n).1, e _ _ fun n ↦ (h n).2.1, e _ _ fun n ↦ (h n).2.2⟩

/-- `bnd_IsSys t` says exactly that `t` is a fixed point of `bnd_aux_sys_map`. -/
theorem bnd_aux_sys_isSys_iff (t : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X]) :
    bnd_IsSys t ↔ bnd_aux_sys_map t = t := by
  obtain ⟨a, b, c⟩ := t
  constructor
  · rintro ⟨-, -, -, h1, h2, h3⟩
    simp only [bnd_aux_sys_map, Prod.mk.injEq]
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  · intro h
    simp only [bnd_aux_sys_map, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, ?_, ?_, h1.symm, h2.symm, h3.symm⟩
    · rw [← h1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [bnd_light]
    · rw [← h2]; simp
    · rw [← h3]; simp

/-- The iterates `bnd_aux_sys_map^[k] 0`. -/
def bnd_aux_sys_iter (k : ℕ) : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X] :=
  bnd_aux_sys_map^[k] 0

/-- One more iteration of `bnd_aux_sys_map`. -/
theorem bnd_aux_sys_iter_succ (k : ℕ) :
    bnd_aux_sys_iter (k + 1) = bnd_aux_sys_map (bnd_aux_sys_iter k) := by
  simp only [bnd_aux_sys_iter, Function.iterate_succ_apply']

/-- Consecutive iterates agree below degree `k`. -/
theorem bnd_aux_sys_close_iter_succ (k : ℕ) :
    bnd_aux_sys_close k (bnd_aux_sys_iter k) (bnd_aux_sys_iter (k + 1)) := by
  induction k with
  | zero => exact bnd_aux_sys_close_zero _ _
  | succ k ih =>
    rw [bnd_aux_sys_iter_succ k, bnd_aux_sys_iter_succ (k + 1)]
    exact bnd_aux_sys_map_close k _ _ ih

/-- The iterates `k ≤ m` agree below degree `k`. -/
theorem bnd_aux_sys_close_iter {k m : ℕ} (hkm : k ≤ m) :
    bnd_aux_sys_close k (bnd_aux_sys_iter k) (bnd_aux_sys_iter m) := by
  induction m, hkm using Nat.le_induction with
  | base => exact bnd_aux_sys_close_refl _ _
  | succ m hkm ih =>
    exact bnd_aux_sys_close_trans ih (bnd_aux_sys_close_mono (bnd_aux_sys_close_iter_succ m) hkm)

/-- The limit of the iterates: its `n`-th coefficient is that of the `(n+1)`-st iterate. -/
def bnd_aux_sys_lim : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X] :=
  (PowerSeries.mk fun n ↦ PowerSeries.coeff n (bnd_aux_sys_iter (n + 1)).1,
    PowerSeries.mk fun n ↦ PowerSeries.coeff n (bnd_aux_sys_iter (n + 1)).2.1,
    PowerSeries.mk fun n ↦ PowerSeries.coeff n (bnd_aux_sys_iter (n + 1)).2.2)

/-- The limit agrees with the `n`-th iterate below degree `n`. -/
theorem bnd_aux_sys_close_lim (n : ℕ) :
    bnd_aux_sys_close n bnd_aux_sys_lim (bnd_aux_sys_iter n) := by
  have key : ∀ i < n, bnd_aux_sys_close (i + 1) (bnd_aux_sys_iter (i + 1))
      (bnd_aux_sys_iter n) := fun i hi ↦ bnd_aux_sys_close_iter (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> rw [PowerSeries.X_pow_dvd_iff] <;> intro i hi <;>
    rw [map_sub, sub_eq_zero] <;> simp only [bnd_aux_sys_lim, PowerSeries.coeff_mk]
  · have := PowerSeries.X_pow_dvd_iff.mp (key i hi).1 i (by omega)
    rwa [map_sub, sub_eq_zero] at this
  · have := PowerSeries.X_pow_dvd_iff.mp (key i hi).2.1 i (by omega)
    rwa [map_sub, sub_eq_zero] at this
  · have := PowerSeries.X_pow_dvd_iff.mp (key i hi).2.2 i (by omega)
    rwa [map_sub, sub_eq_zero] at this

/-- The limit is a fixed point of `bnd_aux_sys_map`. -/
theorem bnd_aux_sys_lim_fix : bnd_aux_sys_map bnd_aux_sys_lim = bnd_aux_sys_lim := by
  apply bnd_aux_sys_eq_of_close
  intro n
  have h1 := bnd_aux_sys_map_close n _ _ (bnd_aux_sys_close_lim n)
  rw [← bnd_aux_sys_iter_succ] at h1
  exact bnd_aux_sys_close_mono
    (bnd_aux_sys_close_trans h1 (bnd_aux_sys_close_symm (bnd_aux_sys_close_lim (n + 1))))
    (by omega)

/-- The limit solves the majorant system. -/
theorem bnd_aux_sys_lim_isSys : bnd_IsSys bnd_aux_sys_lim :=
  (bnd_aux_sys_isSys_iff _).mpr bnd_aux_sys_lim_fix

/-- The system has exactly one solution (coefficients by induction on the degree in `x`). -/
theorem bnd_sys_existsUnique : ∃! t, bnd_IsSys t := by
  refine ⟨bnd_aux_sys_lim, bnd_aux_sys_lim_isSys, fun t ht ↦ ?_⟩
  replace ht := (bnd_aux_sys_isSys_iff t).mp ht
  apply bnd_aux_sys_eq_of_close
  intro n
  induction n with
  | zero => exact bnd_aux_sys_close_zero _ _
  | succ n ih =>
    have := bnd_aux_sys_map_close n _ _ ih
    rwa [ht, bnd_aux_sys_lim_fix] at this

/-- The solution of the majorant system. -/
def bnd_sys : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X] :=
  Classical.epsilon bnd_IsSys

/-- A power series over `ℤ[z]` all of whose coefficients have nonnegative `z`-coefficients. -/
def bnd_aux_sys_nonneg (f : PowerSeries ℤ[X]) : Prop :=
  ∀ n j : ℕ, 0 ≤ (PowerSeries.coeff n f).coeff j

/-- A constant series `C p` with `p ∈ ℤ_{≥0}[z]` is nonnegative. -/
theorem bnd_aux_sys_nonneg_C (p : ℤ[X]) (hp : ∀ j : ℕ, 0 ≤ p.coeff j) :
    bnd_aux_sys_nonneg (PowerSeries.C p) := by
  intro n j
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hp j
  · simp

/-- Nonnegativity is closed under addition. -/
theorem bnd_aux_sys_nonneg_add {f g : PowerSeries ℤ[X]} (hf : bnd_aux_sys_nonneg f)
    (hg : bnd_aux_sys_nonneg g) : bnd_aux_sys_nonneg (f + g) := by
  intro n j
  simp only [map_add, Polynomial.coeff_add]
  exact add_nonneg (hf n j) (hg n j)

/-- Nonnegativity is closed under multiplication. -/
theorem bnd_aux_sys_nonneg_mul {f g : PowerSeries ℤ[X]} (hf : bnd_aux_sys_nonneg f)
    (hg : bnd_aux_sys_nonneg g) : bnd_aux_sys_nonneg (f * g) := by
  intro n j
  rw [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hf _ _) (hg _ _)

/-- The series `1` is nonnegative. -/
theorem bnd_aux_sys_nonneg_one : bnd_aux_sys_nonneg 1 := by
  rw [← map_one PowerSeries.C]
  refine bnd_aux_sys_nonneg_C _ fun j ↦ ?_
  rw [Polynomial.coeff_one]
  split_ifs <;> norm_num

/-- Nonnegativity is closed under powers. -/
theorem bnd_aux_sys_nonneg_pow {f : PowerSeries ℤ[X]} (hf : bnd_aux_sys_nonneg f) (k : ℕ) :
    bnd_aux_sys_nonneg (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact bnd_aux_sys_nonneg_one
  | succ k ih => rw [pow_succ]; exact bnd_aux_sys_nonneg_mul ih hf

/-- Natural-number constants are nonnegative. -/
theorem bnd_aux_sys_nonneg_natCast (r : ℕ) : bnd_aux_sys_nonneg (r : PowerSeries ℤ[X]) := by
  rw [← map_natCast PowerSeries.C]
  refine bnd_aux_sys_nonneg_C _ fun j ↦ ?_
  rw [Polynomial.coeff_natCast_ite]
  split_ifs <;> simp

/-- The constant `z` is nonnegative. -/
theorem bnd_aux_sys_nonneg_z : bnd_aux_sys_nonneg bnd_z := by
  refine bnd_aux_sys_nonneg_C _ fun j ↦ ?_
  rw [Polynomial.coeff_X]
  split_ifs <;> norm_num

/-- The variable `x` is nonnegative. -/
theorem bnd_aux_sys_nonneg_X : bnd_aux_sys_nonneg (PowerSeries.X : PowerSeries ℤ[X]) := by
  intro n j
  rw [PowerSeries.coeff_X]
  split_ifs
  · rw [Polynomial.coeff_one]; split_ifs <;> norm_num
  · simp

/-- `bnd_light A P` is nonnegative when `A` is. -/
theorem bnd_aux_sys_nonneg_light {A : PowerSeries ℤ[X]} (hA : bnd_aux_sys_nonneg A) (P : ℕ) :
    bnd_aux_sys_nonneg (bnd_light A P) := by
  intro n j
  rw [bnd_light, PowerSeries.coeff_mk, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  exact bnd_aux_sys_nonneg_pow (bnd_aux_sys_nonneg_add bnd_aux_sys_nonneg_one
    (bnd_aux_sys_nonneg_mul (bnd_aux_sys_nonneg_mul (bnd_aux_sys_nonneg_natCast r)
      bnd_aux_sys_nonneg_z) hA)) P _ _

/-- `bnd_aux_sys_map` preserves nonnegativity of all three components. -/
theorem bnd_aux_sys_nonneg_map {t : PowerSeries ℤ[X] × PowerSeries ℤ[X] × PowerSeries ℤ[X]}
    (ht : bnd_aux_sys_nonneg t.1 ∧ bnd_aux_sys_nonneg t.2.1 ∧ bnd_aux_sys_nonneg t.2.2) :
    bnd_aux_sys_nonneg (bnd_aux_sys_map t).1 ∧ bnd_aux_sys_nonneg (bnd_aux_sys_map t).2.1 ∧
      bnd_aux_sys_nonneg (bnd_aux_sys_map t).2.2 := by
  obtain ⟨h1, h2, h3⟩ := ht
  have hb : bnd_aux_sys_nonneg (1 + bnd_z * t.1) :=
    bnd_aux_sys_nonneg_add bnd_aux_sys_nonneg_one (bnd_aux_sys_nonneg_mul bnd_aux_sys_nonneg_z h1)
  refine ⟨bnd_aux_sys_nonneg_light h2 5, ?_, ?_⟩
  · exact bnd_aux_sys_nonneg_add
      (bnd_aux_sys_nonneg_mul bnd_aux_sys_nonneg_X (bnd_aux_sys_nonneg_pow hb 5))
      (bnd_aux_sys_nonneg_mul
        (bnd_aux_sys_nonneg_mul bnd_aux_sys_nonneg_X (bnd_aux_sys_nonneg_pow hb 6)) h2)
  · exact bnd_aux_sys_nonneg_mul
      (bnd_aux_sys_nonneg_mul bnd_aux_sys_nonneg_X (bnd_aux_sys_nonneg_pow hb 6))
      (bnd_aux_sys_nonneg_add bnd_aux_sys_nonneg_one h3)

/-- All iterates are nonnegative. -/
theorem bnd_aux_sys_nonneg_iter (k : ℕ) :
    bnd_aux_sys_nonneg (bnd_aux_sys_iter k).1 ∧ bnd_aux_sys_nonneg (bnd_aux_sys_iter k).2.1 ∧
      bnd_aux_sys_nonneg (bnd_aux_sys_iter k).2.2 := by
  induction k with
  | zero => simp [bnd_aux_sys_iter, bnd_aux_sys_nonneg]
  | succ k ih => rw [bnd_aux_sys_iter_succ]; exact bnd_aux_sys_nonneg_map ih

/-- The solution `bnd_sys` is the limit of the iterates. -/
theorem bnd_aux_sys_eq_lim : bnd_sys = bnd_aux_sys_lim :=
  bnd_sys_existsUnique.unique (Classical.epsilon_spec ⟨_, bnd_aux_sys_lim_isSys⟩)
    bnd_aux_sys_lim_isSys

/-- All three components of the solution `bnd_sys` are nonnegative. -/
theorem bnd_aux_sys_nonneg_sys :
    bnd_aux_sys_nonneg bnd_sys.1 ∧ bnd_aux_sys_nonneg bnd_sys.2.1 ∧
      bnd_aux_sys_nonneg bnd_sys.2.2 := by
  rw [bnd_aux_sys_eq_lim]
  refine ⟨fun n j ↦ ?_, fun n j ↦ ?_, fun n j ↦ ?_⟩ <;>
    simp only [bnd_aux_sys_lim, PowerSeries.coeff_mk]
  · exact (bnd_aux_sys_nonneg_iter (n + 1)).1 n j
  · exact (bnd_aux_sys_nonneg_iter (n + 1)).2.1 n j
  · exact (bnd_aux_sys_nonneg_iter (n + 1)).2.2 n j

/-- **The majorant** `Maj_m(z) = ([x^m] B_L + [x^m] B_H)/2 ∈ ℚ[z]`, `B_L = Σ_r x^r (1 + r z A_H)^6`
(root on a light or a heavy site, averaged: half the sites of an even torus are heavy). -/
def bnd_maj (m : ℕ) : ℚ[X] :=
  (1 / 2 : ℚ) • ((PowerSeries.coeff m (bnd_light bnd_sys.2.1 6) +
    PowerSeries.coeff m bnd_sys.2.2).map (Int.castRingHom ℚ))

/-- `Maj_m` has nonnegative coefficients (so it is increasing in `z ≥ 0`). -/
theorem bnd_maj_coeff_nonneg (m j : ℕ) : 0 ≤ (bnd_maj m).coeff j := by
  obtain ⟨-, h2, h3⟩ := bnd_aux_sys_nonneg_sys
  have h := add_nonneg (bnd_aux_sys_nonneg_light h2 6 m j) (h3 m j)
  rw [← Polynomial.coeff_add] at h
  rw [bnd_maj, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_map, smul_eq_mul, eq_intCast]
  exact mul_nonneg (by norm_num) (Int.cast_nonneg h)

/-- The moment bounds used for `z = |w - 1|` on the roots of unity: `μ_{2r} = binom(2r, r)`,
`μ_{2r+1} = binom(2r, r) + binom(2r+2, r+1)/4` (from `z ≤ 1 + z²/4`). -/
def bnd_moment (j : ℕ) : ℚ :=
  if j % 2 = 0 then ((j).choose (j / 2) : ℚ)
  else ((j - 1).choose ((j - 1) / 2) : ℚ) + ((j + 1).choose ((j + 1) / 2) : ℚ) / 4

/-- The rational bound `μ_m = Σ_j [z^j] Maj_m · μ_j`. -/
def bnd_mu (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range ((bnd_maj m).natDegree + 1), (bnd_maj m).coeff j * bnd_moment j

end

end Ising3D
