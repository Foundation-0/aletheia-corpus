import PCurvature.TraceFormula.PoleReduction.GaussNormBounds
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.LaurentSeries

namespace PCurvatureTheory.Trace.Poles
open Polynomial Finset
open HahnSeries (single ofPowerSeries)
open scoped PowerSeries LaurentSeries
noncomputable section
variable {K : Type*} [Field K] {a b c : ℤ} {F G : K⸨X⸩}

def ge (K) [Field K] (a : ℤ) : Submodule K K⸨X⸩ where
  carrier := {F | ∀ k < a, F.coeff k = 0}
  add_mem' hF hG k hk := by simp [hF k hk, hG k hk]
  zero_mem' := by simp
  smul_mem' c F hF k hk := by simp [hF k hk]

theorem ge_mono (h : F ∈ ge K a) (hb : b ≤ a) : F ∈ ge K b := fun k hk => h k (hk.trans_le hb)

theorem ge_mul (hF : F ∈ ge K a) (hG : G ∈ ge K b) (h : c ≤ a + b) : F * G ∈ ge K c := fun k hk => by
  rw [HahnSeries.coeff_mul]
  refine sum_eq_zero fun l hl => ?_
  have : l.1 + l.2 = k := by simp at hl; tauto
  by_cases h1 : l.1 < a
  · simp [hF _ h1]
  · simp [hG l.2 (by omega)]

theorem ge_single (a : ℤ) (x : K) : single a x ∈ ge K a := fun _ hk => HahnSeries.coeff_single_of_ne hk.ne
theorem ge_coe (f : K⟦X⟧) : ofPowerSeries ℤ K f ∈ ge K 0 := fun k hk => by simp [PowerSeries.coeff_coe, hk]
theorem ge_order (F : K⸨X⸩) : F ∈ ge K F.order := fun _ => HahnSeries.coeff_eq_zero_of_lt_order

theorem ge_pow (h : F ∈ ge K a) (n : ℕ) : F ^ n ∈ ge K (n * a) := by
  induction n with
  | zero => simpa using ge_single 0 (1 : K)
  | succ n ih => rw [pow_succ]; exact ge_mul ih h (by simp [add_mul])

theorem ge_inv (h : F ≠ 0) : F⁻¹ ∈ ge K (-F.order) := by
  have := HahnSeries.order_mul h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, HahnSeries.order_one] at this
  exact ge_mono (ge_order _) (by omega)

def scale (w : ℤ → K) : Module.End K K⸨X⸩ where
  toFun F := ⟨fun k => w k * F.coeff k, F.isPWO_support.mono fun _ h => right_ne_zero_of_mul h⟩
  map_add' F G := by ext; simp [mul_add]
  map_smul' c F := by ext; simp [mul_left_comm]

@[simp] theorem coeff_scale (w : ℤ → K) (k : ℤ) : (scale w F).coeff k = w k * F.coeff k := rfl

abbrev δ : Module.End K K⸨X⸩ := scale Int.cast

theorem δ_mul (F G : K⸨X⸩) : δ (F * G) = δ F * G + F * δ G := by
  ext k
  rw [HahnSeries.coeff_add, HahnSeries.coeff_mul_left' (x := δ F) F.isPWO_support fun _ h => right_ne_zero_of_mul h,
    HahnSeries.coeff_mul_right' (y := δ G) G.isPWO_support fun _ h => right_ne_zero_of_mul h, coeff_scale, HahnSeries.coeff_mul,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l hl => ?_
  obtain rfl : l.1 + l.2 = k := by simp at hl; tauto
  simp; ring

theorem δ_single (a : ℤ) (x : K) : δ (single a x) = single a (a * x) := by
  ext k; by_cases h : k = a <;> simp [h]

theorem δ_C (x : K) : δ (HahnSeries.C x : K⸨X⸩) = 0 := by simp [δ_single]

theorem δ_coe (f : K⟦X⟧) : δ (ofPowerSeries ℤ K f) = ofPowerSeries ℤ K (PowerSeries.X * PowerSeries.derivative f) := by
  ext k
  simp only [coeff_scale, PowerSeries.coeff_coe]
  split_ifs with h
  · simp
  lift k to ℕ using not_lt.1 h
  rw [Int.natAbs_natCast]
  cases k <;> simp [PowerSeries.coeff_derivative]; ring

def polar (c : ℕ) : K⸨X⸩ →ₗ[K] K[X] :=
  have h (F : K⸨X⸩) : ∃ P : K[X], ∀ k : ℕ, P.coeff k = if c < k then F.coeff (-k) else 0 :=
    ⟨PowerSeries.trunc (F.order.natAbs + 1) (.mk fun k => if c < k then F.coeff (-k) else 0), fun k => by
      rw [PowerSeries.coeff_trunc, PowerSeries.coeff_mk, ite_eq_left_iff]
      intro h; simp [ge_order F (-k) (by omega)]⟩
  { toFun F := (h F).choose
    map_add' F G := by ext; rw [coeff_add, (h _).choose_spec, (h _).choose_spec, (h _).choose_spec]; split_ifs <;> simp
    map_smul' x F := by ext; rw [coeff_smul, (h _).choose_spec, (h _).choose_spec]; simp }

theorem coeff_polar (c : ℕ) : ∀ k : ℕ, (polar c F).coeff k = if c < k then F.coeff (-k) else 0 :=
  Exists.choose_spec (p := fun P : K[X] => ∀ k : ℕ, P.coeff k = if c < k then F.coeff (-k) else 0) _

def coord : Option K → K⸨X⸩
  | none => single (-1) 1
  | some s => single 1 1 + HahnSeries.C s

def sign : Option K → K
  | none => -1
  | some _ => 1

def ev (p : Option K) : K[X] →+* K⸨X⸩ := eval₂RingHom HahnSeries.C (coord p)

variable (p : Option K) (P : K[X])

theorem ev_X : ev p X = coord p := eval₂_X _ _
theorem ev_C (x : K) : ev p (C x) = HahnSeries.C x := eval₂_C _ _

theorem ev_some (s : K) : ev (some s) P = ofPowerSeries ℤ K (taylor s P) := by
  induction P using Polynomial.induction_on' with
  | add P R hP hR => simp only [map_add, Polynomial.coe_add, hP, hR]
  | monomial n x => simp [← C_mul_X_pow_eq_monomial, ev_X, ev_C, coord]

theorem coeff_ev_none (k : ℤ) : (ev none P).coeff k = if k ≤ 0 then P.coeff k.natAbs else 0 := by
  induction P using Polynomial.induction_on' with
  | add P R hP hR => simp only [map_add, HahnSeries.coeff_add, hP, hR]; split_ifs <;> simp
  | monomial n x =>
    have : ev none (monomial n x) = single (-n : ℤ) x := by
      simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, ev_X, ev_C, coord, HahnSeries.single_pow, HahnSeries.C_apply,
        HahnSeries.single_mul_single]
      simp
    rw [this, HahnSeries.coeff_single, coeff_monomial]
    split_ifs <;> first | rfl | omega

theorem coe_reflect {N : ℕ} (h : P.natDegree ≤ N) : ofPowerSeries ℤ K (reflect N P) = single (N : ℤ) 1 * ev none P := by
  ext k
  rw [HahnSeries.coeff_single_mul, coeff_ev_none, PowerSeries.coeff_coe, coeff_coe, coeff_reflect, one_mul]
  split_ifs
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · rfl
  · rw [revAt_le (by omega)]; congr 1; omega
  · rw [revAt_eq_self_of_lt (by omega)]; exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem ev_ne {P : K[X]} (h : P ≠ 0) : ev p P ≠ 0 := by
  cases p with
  | none => exact fun e => h (by ext k; simpa [e] using (coeff_ev_none P (-k)).symm)
  | some s => rw [ev_some, map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective]; simpa using h

theorem δ_ev : HahnSeries.C (sign p) * δ (ev p P) = ev p (X - C (p.getD 0)) * ev p (derivative P) := by
  have h : HahnSeries.C (sign p) * δ (ev p X) = ev p (X - C (p.getD 0)) := by
    cases p <;> simp [ev_X, ev_C, coord, sign, δ_single]
  generalize ev p (X - C (p.getD 0)) = y at h
  induction P using Polynomial.induction_on with
  | C x => rw [ev_C, δ_C]; simp
  | add P R hP hR => simp only [map_add, mul_add, hP, hR]
  | monomial n x ih =>
    rw [pow_succ, ← mul_assoc (C x)]
    generalize C x * X ^ n = R at ih
    simp only [derivative_mul, map_mul, δ_mul, map_add, derivative_X, map_one]
    linear_combination ev p X * ih + ev p R * h

open scoped RatFunc in
theorem exists_expansion : ∃ E : K⟦X⟧ →ₗ[K] K⸨X⸩, E 1 = 1 ∧ ∀ (P : K[X]) (f : K⟦X⟧), E (P * f) = ev p P * E f := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one (RatFunc K) (one_ne_zero (α := K⸨X⸩))
  let r : RatFunc K →+* K⸨X⸩ := RatFunc.liftRingHom (ev p) fun P h => by simpa using ev_ne p (nonZeroDivisors.ne_zero h)
  have h (P : K[X]) (f : K⟦X⟧) : r (l (ofPowerSeries ℤ K (P * f))) = ev p P * r (l (ofPowerSeries ℤ K f)) := by
    have : ofPowerSeries ℤ K (P * f) = algebraMap K[X] (RatFunc K) P • ofPowerSeries ℤ K f := by
      rw [map_mul, RatFunc.coe_coe]; rfl
    rw [this, map_smul, smul_eq_mul, map_mul, RatFunc.liftRingHom_algebraMap]
  refine ⟨⟨⟨fun f => r (l (ofPowerSeries ℤ K f)), by simp⟩, fun x f => ?_⟩, by simp [hl], h⟩
  have := h (C x) f
  rwa [ev_C, HahnSeries.C_mul_eq_smul, coe_C, ← PowerSeries.smul_eq_C_mul] at this

def at' : K⟦X⟧ →ₗ[K] K⸨X⸩ := (exists_expansion p).choose

theorem at_coe_mul (f : K⟦X⟧) : at' p (P * f) = ev p P * at' p f := (exists_expansion p).choose_spec.2 P f
theorem at_one : at' p 1 = 1 := (exists_expansion p).choose_spec.1
theorem at_coe : at' p P = ev p P := by simpa [at_one] using at_coe_mul p P 1

def rat (q : K[X]) : Subalgebra K K⟦X⟧ where
  carrier := {f | ∃ (n : ℕ) (P : K[X]), (q ^ n : K[X]) * f = P}
  mul_mem' := fun ⟨n, P, h⟩ ⟨m, R, h'⟩ => ⟨n + m, P * R, by rw [Polynomial.coe_mul, ← h, ← h']; push_cast; ring⟩
  add_mem' := fun ⟨n, P, h⟩ ⟨m, R, h'⟩ => ⟨n + m, P * q ^ m + R * q ^ n, by push_cast at *; rw [← h, ← h']; ring⟩
  algebraMap_mem' x := ⟨0, C x, by simp⟩

variable {q : K[X]} {f : K⟦X⟧}

theorem rat_coe : (P : K⟦X⟧) ∈ rat q := ⟨0, P, by simp⟩

theorem rat_derivative (h : f ∈ rat q) : PowerSeries.derivative f ∈ rat q := by
  obtain ⟨n, P, h⟩ := h
  refine ⟨n + n, q ^ n * derivative P - derivative (q ^ n) * P, ?_⟩
  rw [pow_add]
  generalize q ^ n = R at h
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, ← PowerSeries.derivative_coe, ← h, Derivation.leibniz, smul_eq_mul]
  ring

theorem at_mul (hq : q ≠ 0) (h : f ∈ rat q) (g : K⟦X⟧) : at' p (f * g) = at' p f * at' p g := by
  obtain ⟨n, P, h⟩ := h
  apply mul_left_cancel₀ (ev_ne p (pow_ne_zero n hq))
  rw [← mul_assoc, ← at_coe_mul, ← at_coe_mul, ← mul_assoc, h, at_coe, at_coe_mul]

theorem at_aeval (hq : q ≠ 0) (h : f ∈ rat q) : at' p (aeval f P) = P.eval₂ HahnSeries.C (at' p f) := by
  induction P using Polynomial.induction_on with
  | C x => simpa [ev_C] using at_coe p (C x)
  | add P R hP hR => simp only [map_add, eval₂_add, hP, hR]
  | monomial n x ih => rw [pow_succ, ← mul_assoc, mul_comm, map_mul, aeval_X, at_mul p hq h, ih, eval₂_mul (p := X), eval₂_X]

theorem at_derivative (hq : q ≠ 0) (h : f ∈ rat q) :
    ev p (X - C (p.getD 0)) * at' p (PowerSeries.derivative f) = HahnSeries.C (sign p) * δ (at' p f) := by
  obtain ⟨n, P, h⟩ := h
  apply mul_left_cancel₀ (ev_ne p (pow_ne_zero n hq))
  generalize q ^ n = R at h
  have h1 := congrArg (fun f => at' p (PowerSeries.derivative f)) h
  have h2 := congrArg (fun f => δ (at' p f)) h
  simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_coe, mul_comm f, map_add, at_coe_mul, at_coe, δ_mul] at h1 h2
  linear_combination ev p (X - C (p.getD 0)) * h1 - HahnSeries.C (sign p) * h2 - δ_ev p P + at' p f * δ_ev p R

end
end PCurvatureTheory.Trace.Poles
