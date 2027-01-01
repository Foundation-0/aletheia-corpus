import Ising.PaperII.Numerics.WalkRecursion.Definitions

/-!
# Stage SawT: congruences of power series modulo a power of the variable

Generic tools for the correctness proof of the self-avoiding-walk tree recursion
(`SawTDefs.lean`, `evidence/compnote_2026_12_03/ANCHOR.md`). Two series are congruent modulo
`z^{r+1}` when all their coefficients of index at most `r` agree; this file shows that the
operations of the recursion respect such congruences.

* `sawT_foldl_inv`, `sawT_foldl_rel`: an invariant, respectively a relation, preserved by every
  step of a `List.foldl` holds at the end.
* `sawT_mul_congr`, `sawT_invOfUnit_congr`: products and `PowerSeries.invOfUnit` respect
  congruences (no hypothesis on the constant terms: the coefficient of index `k` of
  `invOfUnit f u` only reads the coefficients of index at most `k` of `f`).
* `sawT_X_mul_congr`, `sawT_act_mul_congr`: multiplication by the variable, hence by an
  activity `z Y^k`, raises the order of a congruence by one.
* `sawT_factor_congr`, `sawT_factor_zero`, `sawT_factor_spec`: the factor
  `(1 + Y R)/(1 + R)` of the recursion.
* `sawT_inv_unique`: the inverse of a series with constant term one is unique.
* `sawT_quot_congr`: `R ↦ R/(1 + R)` respects congruences.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-! ### Folds -/

/-- An invariant preserved by every step of a left fold over a list holds at the end. -/
theorem sawT_foldl_inv {α γ : Type*} (I : α → Prop) (f : α → γ → α) :
    ∀ (l : List γ) (a : α), I a → (∀ c ∈ l, ∀ a, I a → I (f a c)) → I (l.foldl f a)
  | [], _, h, _ => h
  | c :: l, a, h, hstep => by
    rw [List.foldl_cons]
    exact sawT_foldl_inv I f l _ (hstep c List.mem_cons_self a h)
      fun c' hc' ↦ hstep c' (List.mem_cons_of_mem c hc')

/-- A relation between two states that is preserved when both are advanced by the same element
of a list holds between the two left folds over that list. -/
theorem sawT_foldl_rel {α β γ : Type*} (Rel : α → β → Prop) (f : α → γ → α) (g : β → γ → β) :
    ∀ (l : List γ) (a : α) (b : β), Rel a b →
      (∀ c ∈ l, ∀ a b, Rel a b → Rel (f a c) (g b c)) → Rel (l.foldl f a) (l.foldl g b)
  | [], _, _, h, _ => h
  | c :: l, a, b, h, hstep => by
    rw [List.foldl_cons, List.foldl_cons]
    exact sawT_foldl_rel Rel f g l _ _ (hstep c List.mem_cons_self a b h)
      fun c' hc' ↦ hstep c' (List.mem_cons_of_mem c hc')

/-! ### Congruences modulo a power of the variable -/

/-- Products of series that agree through order `r` agree through order `r`. -/
theorem sawT_mul_congr {R : Type*} [CommRing R] {f f' g g' : R⟦X⟧} (r : ℕ)
    (hf : ∀ k ≤ r, PowerSeries.coeff k f = PowerSeries.coeff k f')
    (hg : ∀ k ≤ r, PowerSeries.coeff k g = PowerSeries.coeff k g') :
    ∀ k ≤ r, PowerSeries.coeff k (f * g) = PowerSeries.coeff k (f' * g') := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

/-- The series `invOfUnit f u` only reads the coefficients of `f` up to the order at which it
is evaluated: if `f` and `g` agree through order `r`, so do `invOfUnit f u` and
`invOfUnit g u`. No assumption on the constant terms is needed. -/
theorem sawT_invOfUnit_congr {R : Type*} [CommRing R] {f g : R⟦X⟧} (u : Rˣ) (r : ℕ)
    (h : ∀ k ≤ r, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    ∀ k ≤ r, PowerSeries.coeff k (PowerSeries.invOfUnit f u) =
      PowerSeries.coeff k (PowerSeries.invOfUnit g u) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [PowerSeries.coeff_invOfUnit, PowerSeries.coeff_invOfUnit]
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      by_cases h1 : p.2 < k
      · simp only [h1, ↓reduceIte]
        rw [h p.1 (by omega), ih p.2 h1 (by omega)]
      · simp only [h1, ↓reduceIte]

/-- Multiplication by the variable raises the order of a congruence by one. -/
theorem sawT_X_mul_congr {R : Type*} [CommRing R] {f g : R⟦X⟧} (r : ℕ)
    (h : ∀ k ≤ r, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    ∀ k ≤ r + 1, PowerSeries.coeff k (PowerSeries.X * f) =
      PowerSeries.coeff k (PowerSeries.X * g) := by
  intro k hk
  cases k with
  | zero => rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    exact h k (by omega)

/-- Multiplication by an activity `z Y^a` raises the order of a congruence by one. -/
theorem sawT_act_mul_congr (a : ℕ) {f g : (ℤ[X])⟦X⟧} (r : ℕ)
    (h : ∀ k ≤ r, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    ∀ k ≤ r + 1, PowerSeries.coeff k (sawT_act a * f) = PowerSeries.coeff k (sawT_act a * g) := by
  intro k hk
  rw [sawT_act, mul_assoc, mul_assoc]
  refine sawT_X_mul_congr r (fun j hj ↦ ?_) k hk
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, h j hj]

/-- The constant term of an activity times a series vanishes. -/
theorem sawT_act_mul_coeff_zero (a : ℕ) (f : (ℤ[X])⟦X⟧) :
    PowerSeries.coeff 0 (sawT_act a * f) = 0 := by
  rw [sawT_act, mul_assoc, PowerSeries.coeff_zero_X_mul]

/-- The coefficient of `z` of an activity `z Y^a` times a series `f` is `Y^a f(0)`. -/
theorem sawT_act_mul_coeff_one (a : ℕ) (f : (ℤ[X])⟦X⟧) :
    PowerSeries.coeff 1 (sawT_act a * f) = (X : ℤ[X]) ^ a * PowerSeries.constantCoeff f := by
  rw [sawT_act, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-! ### Inverses -/

/-- The inverse of a series with constant term one is unique: if `f g = 1`, then
`invOfUnit f 1 = g`. -/
theorem sawT_inv_unique {R : Type*} [CommRing R] (f g : R⟦X⟧)
    (hf : PowerSeries.constantCoeff f = 1) (h : f * g = 1) : PowerSeries.invOfUnit f 1 = g := by
  have h1 : f * PowerSeries.invOfUnit f 1 = 1 := PowerSeries.mul_invOfUnit f 1 (by simp [hf])
  calc PowerSeries.invOfUnit f 1 = PowerSeries.invOfUnit f 1 * (f * g) := by rw [h, mul_one]
    _ = f * PowerSeries.invOfUnit f 1 * g := by ring
    _ = g := by rw [h1, one_mul]

/-- For a series `R` without constant term, `(1 + R) · invOfUnit (1 + R) 1 = 1`. -/
theorem sawT_one_add_mul_inv {R : Type*} [CommRing R] (F : R⟦X⟧)
    (hF : PowerSeries.constantCoeff F = 0) : (1 + F) * PowerSeries.invOfUnit (1 + F) 1 = 1 :=
  PowerSeries.mul_invOfUnit (1 + F) 1 (by simp [hF])

/-! ### The factor `(1 + Y R)/(1 + R)` -/

/-- The factor of a vanishing occupation ratio is one. -/
theorem sawT_factor_zero : sawT_factor 0 = 1 := by
  have h := sawT_one_add_mul_inv (0 : (ℤ[X])⟦X⟧) (map_zero _)
  rw [add_zero, one_mul] at h
  rw [sawT_factor, mul_zero, add_zero, one_mul, h]

/-- For an occupation ratio `R` without constant term, `(1 + R) · factor R = 1 + Y R`. -/
theorem sawT_factor_spec (R : (ℤ[X])⟦X⟧) (hR : PowerSeries.constantCoeff R = 0) :
    (1 + R) * sawT_factor R = 1 + sawT_Y * R := by
  rw [sawT_factor, mul_left_comm, sawT_one_add_mul_inv R hR, mul_one]

/-- The factor `(1 + Y R)/(1 + R)` respects congruences: if `R` and `R'` agree through order
`r`, so do their factors. -/
theorem sawT_factor_congr {R R' : (ℤ[X])⟦X⟧} (r : ℕ)
    (h : ∀ k ≤ r, PowerSeries.coeff k R = PowerSeries.coeff k R') :
    ∀ k ≤ r, PowerSeries.coeff k (sawT_factor R) = PowerSeries.coeff k (sawT_factor R') := by
  have h1 : ∀ k ≤ r, PowerSeries.coeff k (1 + R) = PowerSeries.coeff k (1 + R') := by
    intro k hk
    rw [map_add, map_add, h k hk]
  have h2 : ∀ k ≤ r, PowerSeries.coeff k (1 + sawT_Y * R) =
      PowerSeries.coeff k (1 + sawT_Y * R') := by
    intro k hk
    rw [map_add, map_add, sawT_Y, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, h k hk]
  exact sawT_mul_congr r h2 (sawT_invOfUnit_congr 1 r h1)

/-- The density `R/(1 + R)` respects congruences: if `R` and `R'` agree through order `r`, so
do `R · invOfUnit (1 + R) 1` and `R' · invOfUnit (1 + R') 1`. -/
theorem sawT_quot_congr {R R' : (ℤ[X])⟦X⟧} (r : ℕ)
    (h : ∀ k ≤ r, PowerSeries.coeff k R = PowerSeries.coeff k R') :
    ∀ k ≤ r, PowerSeries.coeff k (R * PowerSeries.invOfUnit (1 + R) 1) =
      PowerSeries.coeff k (R' * PowerSeries.invOfUnit (1 + R') 1) := by
  have h1 : ∀ k ≤ r, PowerSeries.coeff k (1 + R) = PowerSeries.coeff k (1 + R') := by
    intro k hk
    rw [map_add, map_add, h k hk]
  exact sawT_mul_congr r h (sawT_invOfUnit_congr 1 r h1)

end

end Ising3D
