import Ising.PaperII.Numerics.TreeBounds.Sys

/-!
# Order-34 speed-up S4: a computable model of the majorant system (II.9)

The numerical certificate `2 μ_m < P₅` (`bnd_mu_numeric`, `BndNumeric.lean`) needs the
`z`-polynomials `[x^m] (B_L + B_H)` of the majorant system `bnd_IsSys` for `m ≤ 34`, whose
coefficients reach `2^121`.  They are obtained without computing in `ℤ[z]`:

* the system is evaluated at an integer `z = c` (`bndN_solEval`): a system over `ℤ⟦x⟧` with the
  same right-hand side `bndN_map (C c)`;
* integer lists truncated to `x`-degree `< 35` model the series (`bndN_mul`, `bndN_shift`,
  `bndN_lightL`, …), and `bndN_agree` records that a list gives the first `35` coefficients of a
  series;
* a list triple that is a fixed point of the truncated right-hand side agrees with the evaluated
  solution below degree `35` (`bndN_close_fix`, the contraction of the system);
* evaluation at `z = 1` bounds every coefficient (they are nonnegative), and evaluation at
  `z = B = 2^128` then gives the coefficients as base-`B` digits (`bndN_coeff_eq_digit`).

The finite checks themselves (`decide +kernel` on natural-number lists) are in
`BndNumericCheck*.lean`; `bndN_mu_lt_of_checks` assembles them.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

noncomputable section

/-! ### The system over a general ring -/

section General

variable {R : Type*} [CommRing R]

/-- `Σ_{r ≥ 1} x^r (1 + r w A)^P` over a general ring; `bnd_light` is the case `w = bnd_z`. -/
def bndN_light (w A : PowerSeries R) (P : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ ∑ r ∈ Finset.Icc 1 n,
    PowerSeries.coeff (n - r) ((1 + (r : PowerSeries R) * w * A) ^ P)

/-- `bnd_light` is `bndN_light bnd_z`. -/
theorem bndN_light_bnd (A : PowerSeries ℤ[X]) (P : ℕ) : bnd_light A P = bndN_light bnd_z A P :=
  rfl

/-- The right-hand side of the majorant system with the constant `w` in place of `z`. -/
def bndN_map (w : PowerSeries R) (t : PowerSeries R × PowerSeries R × PowerSeries R) :
    PowerSeries R × PowerSeries R × PowerSeries R :=
  (bndN_light w t.2.1 5, PowerSeries.X * (1 + w * t.1) ^ 5 +
      PowerSeries.X * (1 + w * t.1) ^ 6 * t.2.1,
    PowerSeries.X * (1 + w * t.1) ^ 6 * (1 + t.2.2))

/-- Two triples agree in all `x`-coefficients of degree `< n`. -/
def bndN_close (n : ℕ) (t s : PowerSeries R × PowerSeries R × PowerSeries R) : Prop :=
  PowerSeries.X ^ n ∣ t.1 - s.1 ∧ PowerSeries.X ^ n ∣ t.2.1 - s.2.1 ∧
    PowerSeries.X ^ n ∣ t.2.2 - s.2.2

/-- If `A ≡ B` modulo `x^n`, then `bndN_light w A P ≡ bndN_light w B P` modulo `x^(n+1)`. -/
theorem bndN_light_close (w : PowerSeries R) (n P : ℕ) (A B : PowerSeries R)
    (h : PowerSeries.X ^ n ∣ A - B) :
    PowerSeries.X ^ (n + 1) ∣ bndN_light w A P - bndN_light w B P := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  have key : ∀ r : ℕ, PowerSeries.X ^ n ∣ (1 + (r : PowerSeries R) * w * A) ^ P -
      (1 + (r : PowerSeries R) * w * B) ^ P := by
    intro r
    have e : (1 + (r : PowerSeries R) * w * A) - (1 + (r : PowerSeries R) * w * B)
        = ((r : PowerSeries R) * w) * (A - B) := by ring
    have h' : PowerSeries.X ^ n ∣ (1 + (r : PowerSeries R) * w * A) -
        (1 + (r : PowerSeries R) * w * B) := by
      rw [e]; exact dvd_mul_of_dvd_right h _
    exact h'.trans (sub_dvd_pow_sub_pow _ _ _)
  simp only [bndN_light, map_sub, PowerSeries.coeff_mk, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_Icc] at hr
  rw [← map_sub]
  exact (PowerSeries.X_pow_dvd_iff.mp (key r)) _ (by omega)

/-- The map `bndN_map w` raises the order of agreement by one. -/
theorem bndN_map_close (w : PowerSeries R) (n : ℕ)
    (t s : PowerSeries R × PowerSeries R × PowerSeries R) (h : bndN_close n t s) :
    bndN_close (n + 1) (bndN_map w t) (bndN_map w s) := by
  obtain ⟨h1, h2, h3⟩ := h
  set I : Ideal (PowerSeries R) := Ideal.span {PowerSeries.X ^ n}
  have q : ∀ a b : PowerSeries R, PowerSeries.X ^ n ∣ a - b ↔
      Ideal.Quotient.mk I a = Ideal.Quotient.mk I b := by
    intro a b; rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hX : ∀ a b : PowerSeries R, Ideal.Quotient.mk I a = Ideal.Quotient.mk I b →
      PowerSeries.X ^ (n + 1) ∣ PowerSeries.X * a - PowerSeries.X * b := by
    intro a b hab
    rw [← q] at hab
    rw [← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ hab
  refine ⟨bndN_light_close w n 5 _ _ h2, ?_, ?_⟩
  · rw [q] at h1 h2
    simp only [bndN_map]
    rw [mul_assoc, ← mul_add, mul_assoc, ← mul_add]
    apply hX
    simp only [map_add, map_mul, map_pow, map_one, h1, h2]
  · rw [q] at h1 h3
    simp only [bndN_map]
    rw [mul_assoc, mul_assoc]
    apply hX
    simp only [map_add, map_mul, map_pow, map_one, h1, h3]

/-- Agreement below degree `n` is transitive. -/
theorem bndN_close_trans {n : ℕ} {t s u : PowerSeries R × PowerSeries R × PowerSeries R}
    (h : bndN_close n t s) (h' : bndN_close n s u) : bndN_close n t u := by
  refine ⟨?_, ?_, ?_⟩
  · have := dvd_add h.1 h'.1; rwa [sub_add_sub_cancel] at this
  · have := dvd_add h.2.1 h'.2.1; rwa [sub_add_sub_cancel] at this
  · have := dvd_add h.2.2 h'.2.2; rwa [sub_add_sub_cancel] at this

/-- Agreement below degree `m` implies agreement below any `n ≤ m`. -/
theorem bndN_close_mono {m n : ℕ} {t s : PowerSeries R × PowerSeries R × PowerSeries R}
    (h : bndN_close m t s) (hnm : n ≤ m) : bndN_close n t s :=
  ⟨(pow_dvd_pow _ hnm).trans h.1, (pow_dvd_pow _ hnm).trans h.2.1,
    (pow_dvd_pow _ hnm).trans h.2.2⟩

/-- **Contraction.** A triple that is a fixed point of `bndN_map w` modulo `x^N` agrees modulo
`x^N` with every exact fixed point. -/
theorem bndN_close_fix (w : PowerSeries R) (N : ℕ)
    {t s : PowerSeries R × PowerSeries R × PowerSeries R} (hs : bndN_map w s = s)
    (ht : bndN_close N t (bndN_map w t)) : bndN_close N t s := by
  have key : ∀ k, k ≤ N → bndN_close k t s := by
    intro k
    induction k with
    | zero => intro _; exact ⟨by simp, by simp, by simp⟩
    | succ k ih =>
      intro hk
      have h1 := bndN_map_close w k t s (ih (by omega))
      rw [hs] at h1
      exact bndN_close_trans (bndN_close_mono ht hk) h1
  exact key N le_rfl

/-- `bndN_light` commutes with a change of coefficient ring. -/
theorem bndN_map_light {S : Type*} [CommRing S] (φ : R →+* S) (w A : PowerSeries R) (P : ℕ) :
    PowerSeries.map φ (bndN_light w A P) =
      bndN_light (PowerSeries.map φ w) (PowerSeries.map φ A) P := by
  ext n
  simp only [bndN_light, PowerSeries.coeff_map, PowerSeries.coeff_mk, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← PowerSeries.coeff_map, map_pow, map_add, map_one, map_mul, map_mul, map_natCast]

end General

/-! ### The solution evaluated at an integer `z = c` -/

/-- The solution `bnd_sys` solves the system. -/
theorem bndN_sys_isSys : bnd_IsSys bnd_sys :=
  Classical.epsilon_spec bnd_sys_existsUnique.exists

/-- The solution evaluated at `z = c`, a triple of integer power series. -/
def bndN_solEval (c : ℤ) : PowerSeries ℤ × PowerSeries ℤ × PowerSeries ℤ :=
  (PowerSeries.map (Polynomial.evalRingHom c) bnd_sys.1,
    PowerSeries.map (Polynomial.evalRingHom c) bnd_sys.2.1,
    PowerSeries.map (Polynomial.evalRingHom c) bnd_sys.2.2)

/-- `z` evaluated at `c` is the constant `c`. -/
theorem bndN_map_z (c : ℤ) :
    PowerSeries.map (Polynomial.evalRingHom c) bnd_z = PowerSeries.C c := by
  simp [bnd_z, PowerSeries.map_C]

/-- The evaluated solution is a fixed point of the evaluated system `bndN_map (C c)`. -/
theorem bndN_solEval_fix (c : ℤ) :
    bndN_map (PowerSeries.C c) (bndN_solEval c) = bndN_solEval c := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := bndN_sys_isSys
  simp only [bndN_solEval, bndN_map, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · conv_rhs => rw [h1]
    rw [bndN_light_bnd, bndN_map_light, bndN_map_z]
  · conv_rhs => rw [h2]
    simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, bndN_map_z]
  · conv_rhs => rw [h3]
    simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, bndN_map_z]

/-! ### Truncated list models of integer power series -/

/-- The power series whose coefficients are the entries of `l` (and `0` beyond its end). -/
def bndN_ps (l : List ℕ) : PowerSeries ℤ := PowerSeries.mk fun n ↦ ((l.getD n 0 : ℕ) : ℤ)

/-- The list `l` gives the coefficients of `f` of degree `< N`. -/
def bndN_agree (N : ℕ) (l : List ℕ) (f : PowerSeries ℤ) : Prop :=
  ∀ n < N, PowerSeries.coeff n f = ((l.getD n 0 : ℕ) : ℤ)

/-- Truncated product. -/
def bndN_mul (N : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range N).map fun n ↦ ((List.range (n + 1)).map fun i ↦ a.getD i 0 * b.getD (n - i) 0).sum

/-- Multiplication by `x`, truncated. -/
def bndN_shift (N : ℕ) (a : List ℕ) : List ℕ :=
  (List.range N).map fun n ↦ if n = 0 then 0 else a.getD (n - 1) 0

/-- Truncated sum. -/
def bndN_add (N : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range N).map fun n ↦ a.getD n 0 + b.getD n 0

/-- `1 + c a`, truncated. -/
def bndN_affine (N c : ℕ) (a : List ℕ) : List ℕ :=
  (List.range N).map fun n ↦ (if n = 0 then 1 else 0) + c * a.getD n 0

/-- The series `1`, truncated. -/
def bndN_one (N : ℕ) : List ℕ := (List.range N).map fun n ↦ if n = 0 then 1 else 0

/-- Truncated powers. -/
def bndN_pow (N : ℕ) (a : List ℕ) : ℕ → List ℕ
  | 0 => bndN_one N
  | k + 1 => bndN_mul N (bndN_pow N a k) a

/-- `Σ_{r ≥ 1} x^r (1 + r c A)^P` from the truncated powers `pw = [1, A, A², …, A^P]`, by the
binomial formula: `[x^n] = Σ_{r=1}^{n} Σ_{k ≤ P} (r c)^k binom(P, k) [x^(n-r)] A^k`. -/
def bndN_lightL (N c P : ℕ) (pw : List (List ℕ)) : List ℕ :=
  (List.range N).map fun n ↦ ((List.range n).map fun i ↦
    ((List.range (P + 1)).map fun k ↦
      ((i + 1) * c) ^ k * P.choose k * (pw.getD k []).getD (n - (i + 1)) 0).sum).sum

/-- An entry of a list `(List.range N).map f`. -/
theorem bndN_getD_range {N n : ℕ} (f : ℕ → ℕ) (h : n < N) :
    ((List.range N).map f).getD n 0 = f n := by
  simp [List.getD_eq_getElem?_getD, h]

/-- An entry of a list of lists `(List.range N).map f`. -/
theorem bndN_getD_range_list {N n : ℕ} (f : ℕ → List ℕ) (h : n < N) :
    ((List.range N).map f).getD n [] = f n := by
  simp [List.getD_eq_getElem?_getD, h]

/-- A list sum over `List.range n` is a finset sum. -/
theorem bndN_sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
                 simp

/-- A sum over `Icc 1 n` as a sum over `range n`. -/
theorem bndN_sum_Icc (n : ℕ) (g : ℕ → ℤ) :
    ∑ r ∈ Finset.Icc 1 n, g r = ∑ i ∈ Finset.range n, g (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- A list models its own series. -/
theorem bndN_agree_ps (N : ℕ) (l : List ℕ) : bndN_agree N l (bndN_ps l) := by
  intro n _
  simp [bndN_ps]

/-- Two series modelled by the same list agree modulo `x^N`. -/
theorem bndN_dvd_of_agree {N : ℕ} {l : List ℕ} {f g : PowerSeries ℤ} (hf : bndN_agree N l f)
    (hg : bndN_agree N l g) : PowerSeries.X ^ N ∣ f - g := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  rw [map_sub, hf n hn, hg n hn, sub_self]

/-- A list modelling `g` models every `f ≡ g` modulo `x^N`. -/
theorem bndN_agree_of_dvd {N : ℕ} {l : List ℕ} {f g : PowerSeries ℤ}
    (h : PowerSeries.X ^ N ∣ f - g) (hg : bndN_agree N l g) : bndN_agree N l f := by
  intro n hn
  have := PowerSeries.X_pow_dvd_iff.mp h n hn
  rw [map_sub, sub_eq_zero] at this
  rw [this, hg n hn]

/-- The model of a product. -/
theorem bndN_agree_mul {N : ℕ} {a b : List ℕ} {f g : PowerSeries ℤ} (ha : bndN_agree N a f)
    (hb : bndN_agree N b g) : bndN_agree N (bndN_mul N a b) (f * g) := by
  intro n hn
  rw [bndN_mul, bndN_getD_range _ hn, bndN_sum_range, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [ha i (by omega), hb (n - i) (by omega), Nat.cast_mul]

/-- The model of `1`. -/
theorem bndN_agree_one (N : ℕ) : bndN_agree N (bndN_one N) 1 := by
  intro n hn
  rw [bndN_one, bndN_getD_range _ hn, PowerSeries.coeff_one]
  split_ifs <;> simp

/-- The model of a power. -/
theorem bndN_agree_pow {N : ℕ} {a : List ℕ} {f : PowerSeries ℤ} (ha : bndN_agree N a f)
    (k : ℕ) : bndN_agree N (bndN_pow N a k) (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact bndN_agree_one N
  | succ k ih => rw [pow_succ]; exact bndN_agree_mul ih ha

/-- The model of a product by `x`. -/
theorem bndN_agree_shift {N : ℕ} {a : List ℕ} {f : PowerSeries ℤ} (ha : bndN_agree N a f) :
    bndN_agree N (bndN_shift N a) (PowerSeries.X * f) := by
  intro n hn
  rw [bndN_shift, bndN_getD_range _ hn]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, ha n (by omega)]
    simp

/-- The model of a sum. -/
theorem bndN_agree_add {N : ℕ} {a b : List ℕ} {f g : PowerSeries ℤ} (ha : bndN_agree N a f)
    (hb : bndN_agree N b g) : bndN_agree N (bndN_add N a b) (f + g) := by
  intro n hn
  rw [bndN_add, bndN_getD_range _ hn, map_add, ha n hn, hb n hn, Nat.cast_add]

/-- The model of `1 + c f`. -/
theorem bndN_agree_affine {N : ℕ} (c : ℕ) {a : List ℕ} {f : PowerSeries ℤ}
    (ha : bndN_agree N a f) :
    bndN_agree N (bndN_affine N c a) (1 + PowerSeries.C (c : ℤ) * f) := by
  intro n hn
  rw [bndN_affine, bndN_getD_range _ hn, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, ha n hn]
  split_ifs <;> push_cast <;> ring

/-- The coefficients of `bndN_light (C c) A P` by the binomial formula. -/
theorem bndN_coeff_light (c : ℤ) (A : PowerSeries ℤ) (P n : ℕ) :
    PowerSeries.coeff n (bndN_light (PowerSeries.C c) A P) =
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range (P + 1),
        (((i + 1 : ℕ) : ℤ) * c) ^ k * (P.choose k : ℤ) *
          PowerSeries.coeff (n - (i + 1)) (A ^ k) := by
  rw [bndN_light, PowerSeries.coeff_mk,
    bndN_sum_Icc n fun r ↦ PowerSeries.coeff (n - r) ((1 + (r : PowerSeries ℤ) *
      PowerSeries.C c * A) ^ P)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have e : (1 + ((i + 1 : ℕ) : PowerSeries ℤ) * PowerSeries.C c * A) =
      PowerSeries.C (((i + 1 : ℕ) : ℤ) * c) * A + 1 := by
    rw [map_mul, map_natCast]; ring
  rw [e, add_pow, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, mul_pow, ← map_pow, ← map_natCast (PowerSeries.C (R := ℤ)),
    mul_comm, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul]
  ring

/-- The model of `Σ_r x^r (1 + r c A)^P`, given models of the powers `A^k`, `k ≤ P`. -/
theorem bndN_agree_light {N : ℕ} (c P : ℕ) {pw : List (List ℕ)} {A : PowerSeries ℤ}
    (hpw : ∀ k ≤ P, bndN_agree N (pw.getD k []) (A ^ k)) :
    bndN_agree N (bndN_lightL N c P pw) (bndN_light (PowerSeries.C (c : ℤ)) A P) := by
  intro n hn
  rw [bndN_coeff_light, bndN_lightL, bndN_getD_range _ hn, bndN_sum_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [bndN_sum_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [hpw k (by omega) (n - (i + 1)) (by omega)]
  push_cast
  ring

/-! ### The checks and what they give -/

/-- The list of truncated powers `[1, a, …, a^P]`. -/
def bndN_pows (N : ℕ) (a : List ℕ) (P : ℕ) : List (List ℕ) :=
  (List.range (P + 1)).map (bndN_pow N a)

/-- The truncated powers model the powers. -/
theorem bndN_agree_pows {N : ℕ} {a : List ℕ} {f : PowerSeries ℤ} (ha : bndN_agree N a f)
    (P : ℕ) : ∀ k ≤ P, bndN_agree N ((bndN_pows N a P).getD k []) (f ^ k) := by
  intro k hk
  rw [bndN_pows, bndN_getD_range_list _ (by omega)]
  exact bndN_agree_pow ha k

/-- The four finite checks at `z = c`: the lists `(A_L, A_H, B_H)` are a fixed point of the
truncated system, and `B_L` is `Σ_r x^r (1 + r c A_H)^6`, all to `x`-degree `< 35`. -/
def bndN_sysOK (c : ℕ) (AL AH BH BL : List ℕ) : Prop :=
  AL = bndN_lightL 35 c 5 (bndN_pows 35 AH 5) ∧
    AH = bndN_add 35 (bndN_shift 35 (bndN_pow 35 (bndN_affine 35 c AL) 5))
      (bndN_shift 35 (bndN_mul 35 (bndN_pow 35 (bndN_affine 35 c AL) 6) AH)) ∧
    BH = bndN_shift 35 (bndN_mul 35 (bndN_pow 35 (bndN_affine 35 c AL) 6) (bndN_affine 35 1 BH)) ∧
    BL = bndN_lightL 35 c 6 (bndN_pows 35 AH 6)

/-- The polynomial `P_m = [x^m] B_L + [x^m] B_H ∈ ℤ[z]`, so that `Maj_m = P_m / 2`. -/
def bndN_P (m : ℕ) : ℤ[X] :=
  PowerSeries.coeff m (bnd_light bnd_sys.2.1 6) + PowerSeries.coeff m bnd_sys.2.2

/-- **Soundness of the checks.** If the checks hold at `z = c`, then `P_m(c)` is the sum of the
`m`-th entries of the lists for `B_L` and `B_H`, for `m < 35`. -/
theorem bndN_eval_P {c : ℕ} {AL AH BH BL : List ℕ} (h : bndN_sysOK c AL AH BH BL) {m : ℕ}
    (hm : m < 35) : (bndN_P m).eval (c : ℤ) = ((BL.getD m 0 + BH.getD m 0 : ℕ) : ℤ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  set w : PowerSeries ℤ := PowerSeries.C (c : ℤ)
  have hQ := bndN_agree_affine c (bndN_agree_ps 35 AL)
  -- the lists are a fixed point of the system modulo `x^35`
  have ht : bndN_close 35 (bndN_ps AL, bndN_ps AH, bndN_ps BH)
      (bndN_map w (bndN_ps AL, bndN_ps AH, bndN_ps BH)) := by
    refine ⟨?_, ?_, ?_⟩
    · refine bndN_dvd_of_agree (bndN_agree_ps 35 AL) ?_
      rw [h1]
      exact bndN_agree_light c 5 (bndN_agree_pows (bndN_agree_ps 35 AH) 5)
    · refine bndN_dvd_of_agree (bndN_agree_ps 35 AH) ?_
      simp only [bndN_map, mul_assoc]
      have := bndN_agree_add (bndN_agree_shift (bndN_agree_pow hQ 5))
        (bndN_agree_shift (bndN_agree_mul (bndN_agree_pow hQ 6) (bndN_agree_ps 35 AH)))
      rwa [← h2] at this
    · refine bndN_dvd_of_agree (bndN_agree_ps 35 BH) ?_
      simp only [bndN_map, mul_assoc]
      have hB := bndN_agree_affine 1 (bndN_agree_ps 35 BH)
      rw [Nat.cast_one, map_one, one_mul] at hB
      have := bndN_agree_shift (bndN_agree_mul (bndN_agree_pow hQ 6) hB)
      rwa [← h3] at this
  have hc := bndN_close_fix w 35 (bndN_solEval_fix (c : ℤ)) ht
  -- the evaluated `B_H` and `B_L`
  have hBH : bndN_agree 35 BH (bndN_solEval (c : ℤ)).2.2 :=
    bndN_agree_of_dvd (dvd_sub_comm.mp hc.2.2) (bndN_agree_ps 35 BH)
  have hBL : bndN_agree 35 BL (bndN_light w (bndN_solEval (c : ℤ)).2.1 6) := by
    have hd := bndN_light_close w 35 6 _ _ (dvd_sub_comm.mp hc.2.1)
    refine bndN_agree_of_dvd ((pow_dvd_pow _ (Nat.le_succ 35)).trans hd) ?_
    rw [h4]
    exact bndN_agree_light c 6 (bndN_agree_pows (bndN_agree_ps 35 AH) 6)
  have e1 : (PowerSeries.coeff m (bnd_light bnd_sys.2.1 6)).eval (c : ℤ) =
      PowerSeries.coeff m (bndN_light w (bndN_solEval (c : ℤ)).2.1 6) := by
    rw [← Polynomial.coe_evalRingHom, ← PowerSeries.coeff_map, bndN_light_bnd, bndN_map_light,
      bndN_map_z]
    rfl
  have e2 : (PowerSeries.coeff m bnd_sys.2.2).eval (c : ℤ) =
      PowerSeries.coeff m (bndN_solEval (c : ℤ)).2.2 := by
    rw [← Polynomial.coe_evalRingHom, ← PowerSeries.coeff_map]
    rfl
  rw [bndN_P, Polynomial.eval_add, e1, e2, hBL m hm, hBH m hm, Nat.cast_add]

/-! ### Coefficients from two evaluations -/

/-- A nonnegative coefficient is at most the value at `1` of a polynomial with nonnegative
coefficients. -/
theorem bndN_coeff_le_eval_one (p : ℤ[X]) (hp : ∀ j, 0 ≤ p.coeff j) (j : ℕ) :
    p.coeff j ≤ p.eval 1 := by
  rw [Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hj : j ≤ p.natDegree
  · exact Finset.single_le_sum (fun i _ ↦ hp i) (Finset.mem_range.mpr (by omega))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Finset.sum_nonneg fun i _ ↦ hp i

/-- **Base-`B` digits.** If `p` has nonnegative coefficients and `p(1) < B`, its `j`-th
coefficient is the `j`-th base-`B` digit of `p(B)`. -/
theorem bndN_coeff_eq_digit (B : ℤ) (hB : 0 < B) (j : ℕ) :
    ∀ p : ℤ[X], (∀ i, 0 ≤ p.coeff i) → p.eval 1 < B → p.coeff j = p.eval B / B ^ j % B := by
  induction j with
  | zero =>
    intro p hp h1
    rw [pow_zero, Int.ediv_one]
    have e := congrArg (Polynomial.eval B) (Polynomial.divX_mul_X_add p)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at e
    rw [← e, Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod_of_dvd _ (dvd_refl _),
      Int.emod_eq_of_lt (hp 0) (lt_of_le_of_lt (bndN_coeff_le_eval_one p hp 0) h1)]
  | succ j ih =>
    intro p hp h1
    have hq : ∀ i, 0 ≤ (Polynomial.divX p).coeff i := fun i ↦ by
      rw [Polynomial.coeff_divX]; exact hp _
    have e1 := congrArg (Polynomial.eval 1) (Polynomial.divX_mul_X_add p)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      mul_one] at e1
    have hq1 : (Polynomial.divX p).eval 1 < B := by linarith [hp 0]
    have e := congrArg (Polynomial.eval B) (Polynomial.divX_mul_X_add p)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at e
    have h0 : 0 ≤ p.coeff 0 := hp 0
    have h0' : p.coeff 0 < B := lt_of_le_of_lt (bndN_coeff_le_eval_one p hp 0) h1
    have ed : p.eval B / B = (Polynomial.divX p).eval B := by
      rw [← e, Int.add_comm, Int.add_mul_ediv_right _ _ hB.ne', Int.ediv_eq_zero_of_lt h0 h0',
        zero_add]
    rw [← Polynomial.coeff_divX, ih _ hq hq1, ← ed, pow_succ', Int.ediv_ediv_of_nonneg hB.le]

/-! ### The moment bound -/

/-- `4 μ_j`, a natural number. -/
def bndN_mom4 (j : ℕ) : ℕ :=
  if j % 2 = 0 then 4 * j.choose (j / 2)
  else 4 * (j - 1).choose ((j - 1) / 2) + (j + 1).choose ((j + 1) / 2)

/-- `bnd_moment j = bndN_mom4 j / 4`. -/
theorem bndN_moment_eq (j : ℕ) : bnd_moment j = (bndN_mom4 j : ℚ) / 4 := by
  rw [bnd_moment, bndN_mom4]
  split_ifs <;> push_cast <;> ring

/-- `4 · 2 μ_m` computed from the base-`B` digits of `V = 2 Maj_m(B)`, `j < 35`. -/
def bndN_muSum (B V : ℕ) : ℕ :=
  ((List.range 35).map fun j ↦ V / B ^ j % B * bndN_mom4 j).sum

/-- `4 P₅` as a natural number. -/
def bndN_P5x4 : ℕ := 4 * (999999937 * 999999929 * 999999893 * 999999883 * 999999797)

/-- **Assembly.** From the checks at `z = 1` and `z = B` and the digit bound for the index `m`,
`2 μ_m < P₅`. -/
theorem bndN_mu_lt_of_checks {B : ℕ} (hB : 0 < B) {AL1 AH1 BH1 BL1 ALB AHB BHB BLB : List ℕ}
    (h1 : bndN_sysOK 1 AL1 AH1 BH1 BL1) (hBc : bndN_sysOK B ALB AHB BHB BLB) {m : ℕ}
    (hm : m < 35) (hS : BL1.getD m 0 + BH1.getD m 0 < B)
    (hV : BLB.getD m 0 + BHB.getD m 0 < B ^ 35)
    (hμ : bndN_muSum B (BLB.getD m 0 + BHB.getD m 0) < bndN_P5x4) :
    2 * bnd_mu m < (bndN_P5x4 : ℚ) / 4 := by
  set V := BLB.getD m 0 + BHB.getD m 0
  have hP1 := bndN_eval_P h1 hm
  have hPB := bndN_eval_P hBc hm
  rw [Nat.cast_one] at hP1
  -- the coefficients of `P_m`
  have hmaj : ∀ j, (bnd_maj m).coeff j = 1 / 2 * ((bndN_P m).coeff j : ℚ) := by
    intro j
    rw [bnd_maj, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_map, smul_eq_mul, eq_intCast]
    rfl
  have hnn : ∀ j, 0 ≤ (bndN_P m).coeff j := by
    intro j
    have := bnd_maj_coeff_nonneg m j
    rw [hmaj] at this
    exact_mod_cast (by linarith : (0 : ℚ) ≤ ((bndN_P m).coeff j : ℚ))
  have hdig : ∀ j, (bndN_P m).coeff j = ((V / B ^ j % B : ℕ) : ℤ) := by
    intro j
    rw [bndN_coeff_eq_digit (B : ℤ) (by exact_mod_cast hB) j _ hnn
      (by rw [hP1]; exact_mod_cast hS), hPB]
    push_cast
    rfl
  have hzero : ∀ j, 35 ≤ j → (bndN_P m).coeff j = 0 := by
    intro j hj
    rw [hdig j, Nat.div_eq_of_lt (lt_of_lt_of_le hV (Nat.pow_le_pow_right hB hj))]
    simp
  have hdeg : (bnd_maj m).natDegree ≤ 34 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hmaj, hzero j (by exact_mod_cast hj)]
    simp
  have hsum : 2 * bnd_mu m = ((bndN_muSum B V : ℕ) : ℚ) / 4 := by
    rw [bnd_mu, Finset.sum_subset (Finset.range_subset_range.mpr (by omega : _ + 1 ≤ 35))]
    · rw [bndN_muSum, bndN_sum_range, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hmaj, hdig, bndN_moment_eq, Int.cast_natCast, Nat.cast_mul]
      ring
    · intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hsum]
  have : ((bndN_muSum B V : ℕ) : ℚ) < (bndN_P5x4 : ℚ) := by exact_mod_cast hμ
  linarith

end

end Ising3D
