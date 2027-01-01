import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAA: Lemma `field:newton` (Newton coefficients of `1/(2k-1)!!` in `ℤ_[2]`)

Formalisation of Lemma `field:newton` of `cubic_ising_onsager.tex` (tex 4034-4051, inventory
entry J120), "Finite-precision correction of the magnetic multiplicity".

The paper puts `d_k = (2k-1)!!` (`d_0 = 1`), `f(k) = d_k⁻¹` in the 2-adic integers,
`Δf(k) = f(k+1) - f(k)` and `α_j = (Δ^j f)(0)`, so that Newton's formula reads
`f(k) = Σ_{j ≤ k} α_j binom(k, j)`. The lemma states `v₂(α_j) ≥ ⌈j/2⌉`, `v₂(α_{2j}) = j`, and
"modulo `2^p` only `j ≤ 2p - 2` are needed".

## Definitions

* `exAA_dfact k = (2k-1)!!` (natural number, `exAA_dfact 0 = 1`);
* `exAA_newtonF k : ℚ`, `exAA_newtonAlpha j : ℚ`: the rational sequence `1/(2k-1)!!` and its
  Newton coefficients `(Δ^j f)(0)` (Mathlib's forward difference `fwdDiff 1`);
* `exAA_newtonF2 k : ℤ_[2]`, `exAA_newtonAlpha2 j : ℤ_[2]`: the same objects in the 2-adic integers,
  as in the paper (`Ring.inverse` of the unit `d_k`). The casts to `ℚ_[2]` agree
  (`exAA_newtonF2_cast`, `exAA_newtonAlpha2_cast`).

## Results

Valuations are stated as divisibility by powers of `2` in `ℤ_[2]` (never as `padicValRat` of a
number that might vanish): `⌈j/2⌉` is written `(j + 1) / 2`.

* `exAA_newton_generic`: the divisibility statements in any commutative ring, for any sequence
  with `(2k+1) f(k+1) = f(k)`;
* `exAA_newton_dvd`: `2^⌈j/2⌉ ∣ α_j`;
* `exAA_newton_even`, `exAA_newton_even_valuation`: `α_{2j} = 2^j · unit`, valuation exactly `j`;
* `exAA_newton_formula`, `exAA_newton_formula_rat`: Newton's formula;
* `exAA_newton_trunc`: modulo `2^p` only `j ≤ 2p - 2` are needed;
* `exAA_newton_zmod`, `exAA_newton_zmod_weight`: the same statements in `ZMod (2^p)`.

Proof route (different from the paper's module of sequences `f·ℛ`, same mathematics): the product
rule for forward differences gives, for weights `w, w'`, that `2^N` divides `Δ^n (r s)` as soon as
`2^{w i} ∣ Δ^i r`, `2^{w' j} ∣ Δ^j s` and `N ≤ w i + w' j` for `i + j = n`. Then
`Δf = -2 k · Sf` gives the lower bound by strong induction, and
`Δ²f - 2f = -4 (k+1)(k+2) · S²f` gives sharpness (`S` the shift).
-/

set_option autoImplicit false

namespace Ising3D

open scoped Nat

/-- The magnetic multiplicity `d_k = (2k-1)!!` of tex 4027 (the number of perfect pairings of `2k`
field stubs), with `d_0 = 1` (natural subtraction: `2 * 0 - 1 = 0` and `0‼ = 1`). -/
def exAA_dfact (k : ℕ) : ℕ := (2 * k - 1)‼

/-- `d_0 = 1`. -/
theorem exAA_dfact_zero : exAA_dfact 0 = 1 := by
  rfl

/-- `d_{k+1} = (2k+1) d_k`. -/
theorem exAA_dfact_succ (k : ℕ) : exAA_dfact (k + 1) = (2 * k + 1) * exAA_dfact k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h1 : 2 * (k + 1 + 1) - 1 = (2 * k + 1) + 2 := by omega
    have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [exAA_dfact, exAA_dfact, h1, h2, Nat.doubleFactorial_add_two]
    ring

/-- Each `d_k` is odd (tex 4034). -/
theorem exAA_dfact_odd (k : ℕ) : Odd (exAA_dfact k) := by
  induction k with
  | zero => rw [exAA_dfact_zero]; exact odd_one
  | succ k ih => rw [exAA_dfact_succ]; exact (odd_two_mul_add_one k).mul ih

/-- The rational sequence `f(k) = 1/(2k-1)!!`. -/
def exAA_newtonF (k : ℕ) : ℚ := 1 / (exAA_dfact k : ℚ)

/-- The rational Newton coefficients `α_j = (Δ^j f)(0)` of `f(k) = 1/(2k-1)!!` (tex 4035-4038). -/
def exAA_newtonAlpha (j : ℕ) : ℚ := (fwdDiff (1 : ℕ))^[j] exAA_newtonF 0

/-- The 2-adic sequence `f(k) = d_k⁻¹ ∈ ℤ_[2]` of tex 4034 (`d_k` is a unit of `ℤ_[2]`, see
`exAA_newtonF2_mul`). -/
noncomputable def exAA_newtonF2 (k : ℕ) : ℤ_[2] := Ring.inverse (exAA_dfact k : ℤ_[2])

/-- The 2-adic Newton coefficients `α_j = (Δ^j f)(0) ∈ ℤ_[2]` of tex 4035-4038. -/
noncomputable def exAA_newtonAlpha2 (j : ℕ) : ℤ_[2] := (fwdDiff (1 : ℕ))^[j] exAA_newtonF2 0

/-- The odd number `d_k = (2k-1)!!` is a unit of `ℤ_[2]`. -/
theorem exAA_nw_isUnit_dfact (k : ℕ) : IsUnit (exAA_dfact k : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (exAA_dfact_odd k).coprime_two_left

/-- `d_k · f(k) = 1` in `ℤ_[2]`: `f(k)` is the inverse of `d_k`. -/
theorem exAA_newtonF2_mul (k : ℕ) : (exAA_dfact k : ℤ_[2]) * exAA_newtonF2 k = 1 := by
  exact Ring.mul_inverse_cancel _ (exAA_nw_isUnit_dfact k)

/-- The 2-adic `f(k)` is the image of the rational number `1/(2k-1)!!`. -/
theorem exAA_newtonF2_cast (k : ℕ) :
    ((exAA_newtonF2 k : ℤ_[2]) : ℚ_[2]) = ((exAA_newtonF k : ℚ) : ℚ_[2]) := by
  have h := congrArg (fun z : ℤ_[2] ↦ (z : ℚ_[2])) (exAA_newtonF2_mul k)
  simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_one] at h
  have hd : ((exAA_dfact k : ℕ) : ℚ_[2]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (exAA_dfact_odd k).pos.ne'
  rw [exAA_newtonF, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, eq_div_iff hd, mul_comm]
  exact h

/-- An additive homomorphism `g` commutes with iterated forward differences:
`g ((Δ^n f)(k)) = (Δ^n (g ∘ f))(k)`. -/
theorem exAA_nw_map_iter {G H F : Type*} [AddCommGroup G] [AddCommGroup H] [FunLike F G H]
    [AddMonoidHomClass F G H] (g : F) (n : ℕ) :
    ∀ (f : ℕ → G) (k : ℕ),
      g ((fwdDiff (1 : ℕ))^[n] f k) = (fwdDiff (1 : ℕ))^[n] (fun i ↦ g (f i)) k := by
  induction n with
  | zero => intro f k; rfl
  | succ n ih =>
    intro f k
    have h : (fun i ↦ g (fwdDiff (1 : ℕ) f i)) = fwdDiff (1 : ℕ) (fun i ↦ g (f i)) := by
      funext i
      simp only [fwdDiff, map_sub]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h]

/-- The 2-adic `α_j` is the image of the rational `α_j`: the rational Newton coefficients have odd
denominators and map into `ℤ_[2]`. -/
theorem exAA_newtonAlpha2_cast (j : ℕ) :
    ((exAA_newtonAlpha2 j : ℤ_[2]) : ℚ_[2]) = ((exAA_newtonAlpha j : ℚ) : ℚ_[2]) := by
  have h1 := exAA_nw_map_iter (PadicInt.Coe.ringHom (p := 2)) j exAA_newtonF2 0
  have h2 := exAA_nw_map_iter (Rat.castHom ℚ_[2]) j exAA_newtonF 0
  simp only [PadicInt.Coe.ringHom_apply, Rat.coe_castHom] at h1 h2
  rw [exAA_newtonAlpha2, exAA_newtonAlpha, h1, h2]
  simp only [exAA_newtonF2_cast]

/-- Product rule for the forward difference of a pointwise product:
`Δ(r s)(k) = Δr(k) s(k) + r(k+1) Δs(k)`. -/
theorem exAA_nw_fwdDiff_mul {A : Type*} [CommRing A] (r s : ℕ → A) :
    fwdDiff (1 : ℕ) (fun i ↦ r i * s i) =
      (fun i ↦ fwdDiff (1 : ℕ) r i * s i) + (fun i ↦ r (i + 1) * fwdDiff (1 : ℕ) s i) := by
  funext i
  simp only [fwdDiff, Pi.add_apply]
  ring

/-- Weighted divisibility for differences of a product: if `t^{w i} ∣ Δ^i r` and
`t^{v j} ∣ Δ^j s` for `i, j ≤ n`, and `N ≤ w i + v j` whenever `i + j = n`, then
`t^N ∣ Δ^n (r s)`. -/
theorem exAA_nw_dvd_iter_mul {A : Type*} [CommRing A] (t : A) (n : ℕ) :
    ∀ (r s : ℕ → A) (w v : ℕ → ℕ) (N : ℕ),
      (∀ i ≤ n, ∀ k, t ^ (w i) ∣ (fwdDiff (1 : ℕ))^[i] r k) →
      (∀ j ≤ n, ∀ k, t ^ (v j) ∣ (fwdDiff (1 : ℕ))^[j] s k) →
      (∀ i j, i + j = n → N ≤ w i + v j) →
      ∀ k, t ^ N ∣ (fwdDiff (1 : ℕ))^[n] (fun i ↦ r i * s i) k := by
  induction n with
  | zero =>
    intro r s w v N hr hs hN k
    have h1 := hr 0 le_rfl k
    have h2 := hs 0 le_rfl k
    have h3 := pow_dvd_pow t (hN 0 0 rfl)
    rw [pow_add] at h3
    exact dvd_trans h3 (mul_dvd_mul h1 h2)
  | succ n ih =>
    intro r s w v N hr hs hN k
    rw [Function.iterate_succ_apply, exAA_nw_fwdDiff_mul, fwdDiff_iter_add, Pi.add_apply]
    refine dvd_add ?_ ?_
    · refine ih (fwdDiff (1 : ℕ) r) s (fun i ↦ w (i + 1)) v N ?_ ?_ ?_ k
      · intro i hi k
        rw [← Function.iterate_succ_apply]
        exact hr (i + 1) (by omega) k
      · intro j hj k
        exact hs j (by omega) k
      · intro i j hij
        exact hN (i + 1) j (by omega)
    · refine ih (fun i ↦ r (i + 1)) (fwdDiff (1 : ℕ) s) w (fun j ↦ v (j + 1)) N ?_ ?_ ?_ k
      · intro i hi k
        rw [fwdDiff_iter_comp_add]
        exact hr i (by omega) (k + 1)
      · intro j hj k
        rw [← Function.iterate_succ_apply]
        exact hs (j + 1) (by omega) k
      · intro i j hij
        exact hN i (j + 1) (by omega)

/-- If the `m`-th forward difference of `r` is a constant function, then all higher differences
`Δ^i r`, `i > m`, vanish. -/
theorem exAA_nw_iter_eq_zero {A : Type*} [CommRing A] (r : ℕ → A) (m : ℕ) (c : A)
    (h : (fwdDiff (1 : ℕ))^[m] r = fun _ ↦ c) (i : ℕ) (hi : m < i) (k : ℕ) :
    (fwdDiff (1 : ℕ))^[i] r k = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, i = d + 1 + m := ⟨i - m - 1, by omega⟩
  rw [Function.iterate_add_apply, h, Function.iterate_succ_apply, fwdDiff_const,
    Function.iterate_fixed (fwdDiff_const (1 : ℕ) (0 : A))]

/-- Forward differences are linear: `Δ^n (a - c b) = Δ^n a - c Δ^n b` for a constant `c`. -/
theorem exAA_nw_iter_sub_mul {A : Type*} [CommRing A] (c : A) (n : ℕ) :
    ∀ a b : ℕ → A, (fwdDiff (1 : ℕ))^[n] (fun i ↦ a i - c * b i) =
      fun k ↦ (fwdDiff (1 : ℕ))^[n] a k - c * (fwdDiff (1 : ℕ))^[n] b k := by
  induction n with
  | zero => intro a b; rfl
  | succ n ih =>
    intro a b
    have h : fwdDiff (1 : ℕ) (fun i ↦ a i - c * b i) =
        fun i ↦ fwdDiff (1 : ℕ) a i - c * fwdDiff (1 : ℕ) b i := by
      funext i
      simp only [fwdDiff]
      ring
    simp only [Function.iterate_succ_apply, h, ih]

/-- The relation `(2k+1) f(k+1) = f(k)` gives `Δf(k) = -2 k f(k+1)`. -/
theorem exAA_nw_fwdDiff_eq {A : Type*} [CommRing A] (f : ℕ → A)
    (hf : ∀ k : ℕ, ((2 * k + 1 : ℕ) : A) * f (k + 1) = f k) :
    fwdDiff (1 : ℕ) f = (-2 : A) • (fun i : ℕ ↦ (i : A) * f (i + 1)) := by
  funext k
  have h := hf k
  push_cast at h
  simp only [fwdDiff, Pi.smul_apply, smul_eq_mul]
  linear_combination h

/-- First clause of the generic lemma: if `(2k+1) f(k+1) = f(k)` then `2^⌈n/2⌉ ∣ (Δ^n f)(k)`. -/
theorem exAA_nw_lower {A : Type*} [CommRing A] (f : ℕ → A)
    (hf : ∀ k : ℕ, ((2 * k + 1 : ℕ) : A) * f (k + 1) = f k) :
    ∀ n k : ℕ, (2 : A) ^ ((n + 1) / 2) ∣ (fwdDiff (1 : ℕ))^[n] f k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => intro k; simp
    | succ n =>
      intro k
      have hid : (fwdDiff (1 : ℕ))^[1] (fun i : ℕ ↦ (i : A)) = fun _ ↦ 1 := by
        funext i
        simp [fwdDiff]
      have h1 : ∀ i ≤ n, ∀ k, (2 : A) ^ (if i ≤ 1 then 0 else n) ∣
          (fwdDiff (1 : ℕ))^[i] (fun i : ℕ ↦ (i : A)) k := by
        intro i _ k
        by_cases hi : i ≤ 1
        · simp only [hi, ↓reduceIte, pow_zero]
          exact one_dvd _
        · rw [exAA_nw_iter_eq_zero _ 1 1 hid i (by omega) k]
          exact dvd_zero _
      have h2 : ∀ j ≤ n, ∀ k, (2 : A) ^ ((j + 1) / 2) ∣
          (fwdDiff (1 : ℕ))^[j] (fun i ↦ f (i + 1)) k := by
        intro j hj k
        rw [fwdDiff_iter_comp_add]
        exact ih j (by omega) (k + 1)
      have h3 : ∀ i j, i + j = n → n / 2 ≤ (if i ≤ 1 then 0 else n) + (j + 1) / 2 := by
        intro i j hij
        split_ifs <;> omega
      obtain ⟨c, hc⟩ := exAA_nw_dvd_iter_mul (2 : A) n _ _ _ _ _ h1 h2 h3 k
      have e : (n + 1 + 1) / 2 = n / 2 + 1 := by omega
      rw [Function.iterate_succ_apply, exAA_nw_fwdDiff_eq f hf,
        fwdDiff_iter_const_smul (1 : ℕ) (-2 : A), Pi.smul_apply, smul_eq_mul, hc, e, pow_succ]
      exact ⟨-c, by ring⟩

/-- The polynomial sequence `r(i) = (i+1)(i+2)` has `2 ∣ r(i)`, `Δr(i) = 2(i+2)`, `Δ²r = 2` and
`Δ^i r = 0` for `i ≥ 3`; in particular `2 ∣ Δ^i r` for `i ≤ 2` and `2^n ∣ Δ^i r` for `i ≥ 3`. -/
theorem exAA_nw_quad_dvd {A : Type*} [CommRing A] (n i k : ℕ) :
    (2 : A) ^ (if i ≤ 2 then 1 else n) ∣
      (fwdDiff (1 : ℕ))^[i] (fun i : ℕ ↦ ((i : A) + 1) * ((i : A) + 2)) k := by
  have hd1 : fwdDiff (1 : ℕ) (fun i : ℕ ↦ ((i : A) + 1) * ((i : A) + 2)) =
      fun i : ℕ ↦ 2 * ((i : A) + 2) := by
    funext i
    simp only [fwdDiff]
    push_cast
    ring
  have hd2 : fwdDiff (1 : ℕ) (fun i : ℕ ↦ 2 * ((i : A) + 2)) = fun _ ↦ 2 := by
    funext i
    simp only [fwdDiff]
    push_cast
    ring
  have hd : (fwdDiff (1 : ℕ))^[2] (fun i : ℕ ↦ ((i : A) + 1) * ((i : A) + 2)) = fun _ ↦ 2 := by
    rw [Function.iterate_succ_apply, hd1, Function.iterate_one, hd2]
  by_cases hi : i ≤ 2
  · simp only [hi, ↓reduceIte, pow_one]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · obtain ⟨m, hm⟩ := Nat.even_mul_succ_self (k + 1)
      refine ⟨(m : A), ?_⟩
      have h := congrArg (fun x : ℕ ↦ (x : A)) hm
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
      simp only [Function.iterate_zero, id_eq]
      linear_combination h
    · rw [Function.iterate_one, hd1]
      exact dvd_mul_right _ _
    · rw [hd]
  · simp only [hi, ↓reduceIte]
    rw [exAA_nw_iter_eq_zero _ 2 2 hd i (by omega) k]
    exact dvd_zero _

/-- If `2^⌈n/2⌉ ∣ Δ^n f` for all `n`, then also `2^⌈n/2⌉ ∣ Δ^n h` for
`h(i) = (i+1)(i+2) f(i+2)`. -/
theorem exAA_nw_quad_mul_dvd {A : Type*} [CommRing A] (f : ℕ → A)
    (hlow : ∀ n k : ℕ, (2 : A) ^ ((n + 1) / 2) ∣ (fwdDiff (1 : ℕ))^[n] f k) (n k : ℕ) :
    (2 : A) ^ ((n + 1) / 2) ∣
      (fwdDiff (1 : ℕ))^[n] (fun i : ℕ ↦ ((i : A) + 1) * ((i : A) + 2) * f (i + 2)) k := by
  have h2 : ∀ j ≤ n, ∀ k, (2 : A) ^ ((j + 1) / 2) ∣
      (fwdDiff (1 : ℕ))^[j] (fun i ↦ f (i + 2)) k := by
    intro j _ k
    rw [fwdDiff_iter_comp_add]
    exact hlow j (k + 2)
  have h3 : ∀ i j, i + j = n → (n + 1) / 2 ≤ (if i ≤ 2 then 1 else n) + (j + 1) / 2 := by
    intro i j hij
    split_ifs <;> omega
  exact exAA_nw_dvd_iter_mul (2 : A) n _ _ _ _ _ (fun i _ k ↦ exAA_nw_quad_dvd n i k) h2 h3 k

/-- The relation `(2k+1) f(k+1) = f(k)` gives `Δ²f - 2f = -4 (k+1)(k+2) f(k+2)`, hence the
recursion `e_{j+1} = Δ² e_j - 2^{j+2} h` for `e_j = Δ^{2j} f - 2^j f` and
`h(i) = (i+1)(i+2) f(i+2)`. -/
theorem exAA_nw_err_succ {A : Type*} [CommRing A] (f : ℕ → A)
    (hf : ∀ k : ℕ, ((2 * k + 1 : ℕ) : A) * f (k + 1) = f k) (j : ℕ) :
    (fun i ↦ (fwdDiff (1 : ℕ))^[2 * (j + 1)] f i - 2 ^ (j + 1) * f i) =
      fun i ↦ (fwdDiff (1 : ℕ))^[2]
          (fun i ↦ (fwdDiff (1 : ℕ))^[2 * j] f i - 2 ^ j * f i) i -
        2 ^ (j + 2) * (((i : A) + 1) * ((i : A) + 2) * f (i + 2)) := by
  funext i
  have e : 2 * (j + 1) = 2 + 2 * j := by ring
  have h0 := hf i
  have h1 := hf (i + 1)
  push_cast at h0 h1
  have h2 : (fwdDiff (1 : ℕ))^[2] f i = f (i + 1 + 1) - f (i + 1) - (f (i + 1) - f i) := rfl
  simp only [exAA_nw_iter_sub_mul]
  rw [← Function.iterate_add_apply, ← e, h2]
  linear_combination (2 ^ j : A) * h0 + (2 ^ j * (2 * (i : A) + 3)) * h1

/-- Second clause of the generic lemma: if `(2k+1) f(k+1) = f(k)` then
`2^{j+1+⌈n/2⌉} ∣ Δ^n (Δ^{2j} f - 2^j f)(k)`. -/
theorem exAA_nw_sharp {A : Type*} [CommRing A] (f : ℕ → A)
    (hf : ∀ k : ℕ, ((2 * k + 1 : ℕ) : A) * f (k + 1) = f k) :
    ∀ j n k : ℕ, (2 : A) ^ (j + 1 + (n + 1) / 2) ∣
      (fwdDiff (1 : ℕ))^[n] (fun i ↦ (fwdDiff (1 : ℕ))^[2 * j] f i - 2 ^ j * f i) k := by
  intro j
  induction j with
  | zero =>
    intro n k
    have h0 : (fun i ↦ (fwdDiff (1 : ℕ))^[2 * 0] f i - 2 ^ 0 * f i) = fun _ ↦ (0 : A) := by
      funext i
      simp
    rw [h0, Function.iterate_fixed (fwdDiff_const (1 : ℕ) (0 : A))]
    exact dvd_zero _
  | succ j ih =>
    intro n k
    rw [exAA_nw_err_succ f hf j, exAA_nw_iter_sub_mul]
    beta_reduce
    rw [← Function.iterate_add_apply]
    refine dvd_sub ?_ ?_
    · have e : j + 1 + 1 + (n + 1) / 2 = j + 1 + (n + 2 + 1) / 2 := by omega
      rw [e]
      exact ih (n + 2) k
    · have e : j + 1 + 1 + (n + 1) / 2 = j + 2 + (n + 1) / 2 := by omega
      rw [e, pow_add]
      exact mul_dvd_mul_left _ (exAA_nw_quad_mul_dvd f (exAA_nw_lower f hf) n k)

/-- **Generic form of Lemma `field:newton`.** Let `A` be a commutative ring and `f : ℕ → A` a
sequence with `(2k+1) f(k+1) = f(k)` for all `k`. Then for all `n, k`:
`2^⌈n/2⌉ ∣ (Δ^n f)(k)`, and for all `j, n, k`:
`2^{j+1+⌈n/2⌉} ∣ Δ^n (Δ^{2j} f - 2^j f)(k)`. (At `n = 0` the second clause reads
`Δ^{2j} f(k) ≡ 2^j f(k)` modulo `2^{j+1}`.) -/
theorem exAA_newton_generic {A : Type*} [CommRing A] (f : ℕ → A)
    (hf : ∀ k : ℕ, ((2 * k + 1 : ℕ) : A) * f (k + 1) = f k) :
    (∀ n k : ℕ, (2 : A) ^ ((n + 1) / 2) ∣ (fwdDiff (1 : ℕ))^[n] f k) ∧
    (∀ j n k : ℕ, (2 : A) ^ (j + 1 + (n + 1) / 2) ∣
      (fwdDiff (1 : ℕ))^[n] (fun i ↦ (fwdDiff (1 : ℕ))^[2 * j] f i - 2 ^ j * f i) k) := by
  exact ⟨exAA_nw_lower f hf, exAA_nw_sharp f hf⟩

/-- The 2-adic sequence `f(k) = d_k⁻¹` satisfies `(2k+1) f(k+1) = f(k)`. -/
theorem exAA_nw_newtonF2_rec (k : ℕ) :
    ((2 * k + 1 : ℕ) : ℤ_[2]) * exAA_newtonF2 (k + 1) = exAA_newtonF2 k := by
  have h0 := exAA_newtonF2_mul k
  have h1 := exAA_newtonF2_mul (k + 1)
  rw [exAA_dfact_succ, Nat.cast_mul] at h1
  linear_combination (-(((2 * k + 1 : ℕ) : ℤ_[2]) * exAA_newtonF2 (k + 1))) * h0 +
    exAA_newtonF2 k * h1

/-- **Lower bound of Lemma `field:newton` (tex 4040-4042):** `v₂(α_j) ≥ ⌈j/2⌉` for all `j ≥ 0`,
stated as `2^⌈j/2⌉ ∣ α_j` in `ℤ_[2]`. -/
theorem exAA_newton_dvd (j : ℕ) : (2 : ℤ_[2]) ^ ((j + 1) / 2) ∣ exAA_newtonAlpha2 j := by
  exact (exAA_newton_generic exAA_newtonF2 exAA_nw_newtonF2_rec).1 j 0

/-- **Sharpness in Lemma `field:newton` (tex 4041):** `α_{2j} = 2^j · u` with `u` a unit of
`ℤ_[2]`, that is `v₂(α_{2j}) = j`. -/
theorem exAA_newton_even (j : ℕ) :
    ∃ u : ℤ_[2]ˣ, exAA_newtonAlpha2 (2 * j) = 2 ^ j * (u : ℤ_[2]) := by
  obtain ⟨c, hc⟩ := (exAA_newton_generic exAA_newtonF2 exAA_nw_newtonF2_rec).2 j 0 0
  have hf0 : exAA_newtonF2 0 = 1 := by
    rw [exAA_newtonF2, exAA_dfact_zero, Nat.cast_one, Ring.inverse_one]
  have e : j + 1 + (0 + 1) / 2 = j + 1 := by omega
  rw [Function.iterate_zero, id_eq, hf0, e] at hc
  have h2 : (2 * -c : ℤ_[2]) ∈ nonunits ℤ_[2] := by
    rw [PadicInt.mem_nonunits, PadicInt.norm_lt_one_iff_dvd, Nat.cast_ofNat]
    exact dvd_mul_right _ _
  have hu := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ h2
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, exAA_newtonAlpha2]
  linear_combination hc

/-- **Sharpness in Lemma `field:newton`, valuation form:** `α_{2j} ≠ 0` and `v₂(α_{2j}) = j`. -/
theorem exAA_newton_even_valuation (j : ℕ) :
    exAA_newtonAlpha2 (2 * j) ≠ 0 ∧ (exAA_newtonAlpha2 (2 * j)).valuation = j := by
  obtain ⟨u, hu⟩ := exAA_newton_even j
  have hu0 : (u : ℤ_[2]) ≠ 0 := u.ne_zero
  have hv := PadicInt.valuation_mul hu0 (u⁻¹).ne_zero
  rw [Units.mul_inv, PadicInt.valuation_one] at hv
  have h2 : ((2 : ℕ) : ℤ_[2]) = 2 := Nat.cast_ofNat
  constructor
  · rw [hu]
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) hu0
  · rw [hu, ← h2, PadicInt.valuation_p_pow_mul _ _ hu0]
    omega

/-- **Newton's formula (tex 4035-4038)** in `ℤ_[2]`: `f(k) = Σ_{j=0}^{k} α_j binom(k, j)`. -/
theorem exAA_newton_formula (k : ℕ) :
    exAA_newtonF2 k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ_[2]) * exAA_newtonAlpha2 j := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) exAA_newtonF2 k 0
  simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at h
  exact h

/-- Newton's formula for the rational sequence: `1/(2k-1)!! = Σ_{j=0}^{k} α_j binom(k, j)`. -/
theorem exAA_newton_formula_rat (k : ℕ) :
    exAA_newtonF k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) * exAA_newtonAlpha j := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) exAA_newtonF k 0
  simp only [smul_eq_mul, mul_one, zero_add, nsmul_eq_mul] at h
  exact h

/-- **Last clause of Lemma `field:newton` (tex 4041):** modulo `2^p` only `j ≤ 2p - 2` are needed:
`f(k) ≡ Σ_{j ≤ 2p-2} α_j binom(k, j)` modulo `2^p` in `ℤ_[2]`, for every `k` (the sum is over
`j < 2p - 1`; for `p = 0` it is empty and the statement is trivial). -/
theorem exAA_newton_trunc (p k : ℕ) :
    (2 : ℤ_[2]) ^ p ∣ exAA_newtonF2 k -
      ∑ j ∈ Finset.range (2 * p - 1), (k.choose j : ℤ_[2]) * exAA_newtonAlpha2 j := by
  have h1 : exAA_newtonF2 k = ∑ j ∈ Finset.range (max (k + 1) (2 * p - 1)),
      (k.choose j : ℤ_[2]) * exAA_newtonAlpha2 j := by
    rw [exAA_newton_formula k]
    refine Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _)) ?_
    intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  rw [h1, ← Finset.sum_Ico_eq_sub _ (le_max_right _ _)]
  refine Finset.dvd_sum fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  exact Dvd.dvd.mul_left (dvd_trans (pow_dvd_pow 2 (by omega)) (exAA_newton_dvd j)) _

/-- The truncated Newton sum inverts `d_k = (2k-1)!!` in `ZMod (2^p)`:
`d_k · Σ_{j ≤ 2p-2} binom(k, j) (α_j mod 2^p) = 1`. This is the form in which the correction
removes the factor `d_k` "exactly modulo `2^p`" (tex 4053). -/
theorem exAA_newton_zmod (p k : ℕ) :
    ((exAA_dfact k : ℕ) : ZMod (2 ^ p)) * ∑ j ∈ Finset.range (2 * p - 1),
      (k.choose j : ZMod (2 ^ p)) * PadicInt.toZModPow p (exAA_newtonAlpha2 j) = 1 := by
  have h1 : PadicInt.toZModPow p (exAA_newtonF2 k -
      ∑ j ∈ Finset.range (2 * p - 1), (k.choose j : ℤ_[2]) * exAA_newtonAlpha2 j) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_ofNat]
    exact exAA_newton_trunc p k
  rw [map_sub, map_sum, sub_eq_zero] at h1
  have h2 := congrArg (PadicInt.toZModPow p) (exAA_newtonF2_mul k)
  rw [map_mul, map_natCast, map_one, h1] at h2
  simpa only [map_mul, map_natCast] using h2

/-- A correction weight `α_j (-2)^D` vanishes modulo `2^p` unless `⌈j/2⌉ + D ≤ p - 1`
(tex 4053, "a nonzero contribution satisfies `⌈|U|/2⌉ + |D| ≤ p - 1`"). -/
theorem exAA_newton_zmod_weight (p j D : ℕ) (h : p ≤ (j + 1) / 2 + D) :
    PadicInt.toZModPow p (exAA_newtonAlpha2 j) * (-2 : ZMod (2 ^ p)) ^ D = 0 := by
  obtain ⟨c, hc⟩ := exAA_newton_dvd j
  have h2 : (2 : ZMod (2 ^ p)) ^ p = 0 := by
    have h := ZMod.natCast_self (2 ^ p)
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
  calc PadicInt.toZModPow p (exAA_newtonAlpha2 j) * (-2 : ZMod (2 ^ p)) ^ D
      = (2 : ZMod (2 ^ p)) ^ ((j + 1) / 2 + D) * (PadicInt.toZModPow p c * (-1) ^ D) := by
        rw [hc, map_mul, map_pow, map_ofNat, neg_pow, pow_add]
        ring
    _ = 0 := by rw [he, pow_add, h2, zero_mul, zero_mul]

end Ising3D
