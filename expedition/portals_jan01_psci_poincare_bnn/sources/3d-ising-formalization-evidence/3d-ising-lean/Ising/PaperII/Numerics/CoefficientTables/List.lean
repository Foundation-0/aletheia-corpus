import Ising.Shared.Criticality.BubbleDivergence.Average
import Ising.PaperII.ClosedForms.Criteria.Definitions
import Ising.PaperII.Results.Definitions.Model
import Ising.PaperII.Arithmetic.FoldedAlgebra.Roots
import Ising.PaperII.Numerics.WalkRecursion.Definitions
import Ising.PaperII.Numerics.WalkRecursion.Series
import Ising.PaperII.Numerics.CoefficientTables.Model

/-!
# The table rows `B_n`, `n ≤ 9`, from the walk-tree recursion: TbnKList

Part of the extension of C54 (the order-32 table equals `Bpoly n`) beyond `n = 3`. Route: the
library's walk-tree recursion (`sawT_main_trunc`, `sawT_C_eq`) evaluated at the integer
`Y = B = 2^{8N}` by a computable list model `tbnK_R`; the height bound `exAF_height` turns the
integer identity into the polynomial identity. Design (17 December 2026):
`IsingNonDFinite_data/evidence/paper2_2026_12_18/design_tableBn/PLAN.md`.
-/

set_option autoImplicit false

open Polynomial
open scoped PowerSeries

namespace Ising3D

/-! ## Missing lemmas: the list model is the recursion -/

/-- `l` lists the values at `Y = B` of the coefficients of `z^0, …, z^{L-1}` of `f`. -/
def tbnK_Agree (B : ℤ) (L : ℕ) (l : List ℤ) (f : (ℤ[X])⟦X⟧) : Prop :=
  l.length = L ∧ ∀ k < L, l.getD k 0 = (PowerSeries.coeff k f).eval B

/-- `tbnK_dot` as a finite sum over the length of the second list. -/
theorem tbnK_aux_l_dot (a c : List ℤ) :
    tbnK_dot a c = ∑ i ∈ Finset.range c.length, a.getD i 0 * c.getD i 0 := by
  induction a generalizing c with
  | nil => cases c <;> simp [tbnK_dot]
  | cons x as ih =>
    cases c with
    | nil => simp [tbnK_dot]
    | cons y cs => simp [tbnK_dot, ih, Finset.sum_range_succ', add_comm]

/-- The entries of `tbnK_mulAux`: the dot product with the reversed prefix. -/
theorem tbnK_aux_l_mulAux (a : List ℤ) (bs brev : List ℤ) :
    (tbnK_mulAux a bs brev).length = bs.length ∧ ∀ k < bs.length,
      (tbnK_mulAux a bs brev).getD k 0 = tbnK_dot a ((bs.take (k + 1)).reverse ++ brev) := by
  induction bs generalizing brev with
  | nil => simp [tbnK_mulAux]
  | cons x bs ih =>
    refine ⟨by simp [tbnK_mulAux, (ih (x :: brev)).1], fun k hk ↦ ?_⟩
    cases k with
    | zero => simp [tbnK_mulAux]
    | succ k =>
      simp only [List.length_cons] at hk
      rw [tbnK_mulAux, List.getD_cons_succ, (ih (x :: brev)).2 k (by omega)]
      simp

/-- An entry of a reversed prefix. -/
theorem tbnK_aux_l_getD_rev_take (b : List ℤ) {k i : ℕ} (hk : k < b.length) (hi : i < k + 1) :
    ((b.take (k + 1)).reverse).getD i 0 = b.getD (k - i) 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
    List.getElem_reverse, List.getElem_take]
  congr 1
  simp only [List.length_take]
  omega

/-- The equation `(1 + R) F = 1 + c R` gives the recursion of the coefficients of `F`. -/
theorem tbnK_aux_l_rec {R F : ℤ⟦X⟧} {c : ℤ} (h0 : PowerSeries.constantCoeff R = 0)
    (h : (1 + R) * F = 1 + PowerSeries.C c * R) :
    PowerSeries.coeff 0 F = 1 ∧ ∀ m : ℕ, PowerSeries.coeff (m + 1) F =
      c * PowerSeries.coeff (m + 1) R - ∑ i ∈ Finset.range (m + 1),
        PowerSeries.coeff (i + 1) R * PowerSeries.coeff (m - i) F := by
  have hR0 : PowerSeries.coeff 0 R = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  constructor
  · have h1 := congrArg PowerSeries.constantCoeff h
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [h0] using h1
  · intro m
    have h1 := congrArg (PowerSeries.coeff (m + 1)) h
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i R * PowerSeries.coeff j F),
      Finset.sum_range_succ', map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one] at h1
    simp only [hR0, zero_mul, add_zero, Nat.add_sub_add_right, Nat.add_one_ne_zero,
      ite_false] at h1
    linarith

/-- The recursion `tbnK_factorAux` computes the coefficients `F` of a series satisfying
`F_{m+1} = c r_{m+1} - Σ_{i ≤ m} r_{i+1} F_{m-i}`, given the reversed prefix `rev`. -/
theorem tbnK_aux_l_factorAux (c : ℤ) (Rt : List ℤ) (r F : ℕ → ℤ) (L : ℕ)
    (hRt : ∀ j, j + 1 < L → Rt.getD j 0 = r (j + 1))
    (hF : ∀ m, F (m + 1) = c * r (m + 1) - ∑ i ∈ Finset.range (m + 1), r (i + 1) * F (m - i))
    (rs rev : List ℤ) (hn : 1 ≤ rev.length) (hL : rev.length + rs.length ≤ L)
    (hrev : ∀ i < rev.length, rev.getD i 0 = F (rev.length - 1 - i))
    (hrs : ∀ i < rs.length, rs.getD i 0 = r (rev.length + i)) :
    (tbnK_factorAux c Rt rs rev).length = rs.length ∧
      ∀ i < rs.length, (tbnK_factorAux c Rt rs rev).getD i 0 = F (rev.length + i) := by
  induction rs generalizing rev with
  | nil => simp [tbnK_factorAux]
  | cons x rs ih =>
    simp only [List.length_cons] at hL hrs
    have hx : x = r rev.length := by simpa using hrs 0 (by omega)
    have hhead : c * x - tbnK_dot Rt rev = F rev.length := by
      obtain ⟨m, hm⟩ : ∃ m, rev.length = m + 1 := ⟨rev.length - 1, by omega⟩
      rw [hx, tbnK_aux_l_dot, hm, hF m]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [hRt i (by omega), hrev i (by omega), hm, show m + 1 - 1 - i = m - i by omega]
    have ih' := ih (F rev.length :: rev) (by simp) (by simp; omega)
      (fun i hi ↦ by
        cases i with
        | zero => simp
        | succ i =>
          simp only [List.length_cons] at hi ⊢
          rw [List.getD_cons_succ, hrev i (by omega)]
          congr 1
          omega)
      (fun i hi ↦ by
        have := hrs (i + 1) (by omega)
        rw [List.getD_cons_succ] at this
        rw [this, List.length_cons]
        congr 1
        omega)
    rw [tbnK_factorAux, hhead]
    refine ⟨by simp [ih'.1], fun i hi ↦ ?_⟩
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons] at hi
      rw [List.getD_cons_succ, ih'.2 i (by omega), List.length_cons]
      congr 1
      omega

/-- The list factor computes any series `F` with `(1 + R) F = 1 + c R`, `R(0) = 0`. -/
theorem tbnK_aux_l_factorL_of {B : ℤ} {L : ℕ} {l : List ℤ} {R F : (ℤ[X])⟦X⟧}
    (c : ℤ[X])
    (h : tbnK_Agree B L l R) (h0 : PowerSeries.constantCoeff R = 0)
    (hF : (1 + R) * F = 1 + PowerSeries.C c * R) :
    tbnK_Agree B L (tbnK_factorL (c.eval B) l) F := by
  have hmap := congrArg (PowerSeries.map (Polynomial.evalRingHom B)) hF
  simp only [map_mul, map_add, map_one, PowerSeries.map_C] at hmap
  have h0' : PowerSeries.constantCoeff (PowerSeries.map (Polynomial.evalRingHom B) R) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero]
  obtain ⟨hF0, hrec⟩ := tbnK_aux_l_rec h0' hmap
  simp only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom] at hF0 hrec
  obtain ⟨hlen, hl⟩ := h
  cases l with
  | nil =>
    subst hlen
    exact ⟨rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
  | cons l0 Rt =>
    simp only [List.length_cons] at hlen
    have key := tbnK_aux_l_factorAux (c.eval B) Rt (fun k ↦ (PowerSeries.coeff k R).eval B)
      (fun k ↦ (PowerSeries.coeff k F).eval B) L
      (fun j hj ↦ by simpa using hl (j + 1) hj) hrec Rt [1] (by simp) (by simp; omega)
      (fun i hi ↦ by
        obtain rfl : i = 0 := by simpa using hi
        simpa using hF0.symm)
      (fun i hi ↦ by
        have := hl (i + 1) (by omega)
        rw [List.getD_cons_succ] at this
        rw [this, List.length_singleton, add_comm])
    refine ⟨by simp [tbnK_factorL, key.1]; omega, fun k hk ↦ ?_⟩
    rw [tbnK_factorL]
    cases k with
    | zero => simpa using hF0.symm
    | succ k =>
      rw [List.getD_cons_succ, key.2 k (by omega), List.length_singleton, add_comm]

/-- The inverse recursion is the factor recursion with `B = 0`. -/
theorem tbnK_aux_l_invAux_eq (Rt rs rev : List ℤ) :
    tbnK_invAux Rt rs rev = tbnK_factorAux 0 Rt rs rev := by
  induction rs generalizing rev with
  | nil => simp [tbnK_invAux, tbnK_factorAux]
  | cons x rs ih => simp [tbnK_invAux, tbnK_factorAux, ih]

/-- (M1a) Truncated products. -/
theorem tbnK_mulT_agree {B : ℤ} {L : ℕ} {a b : List ℤ} {f g : (ℤ[X])⟦X⟧}
    (ha : tbnK_Agree B L a f) (hb : tbnK_Agree B L b g) :
    tbnK_Agree B L (tbnK_mulT a b) (f * g) := by
  obtain ⟨hal, ha⟩ := ha
  obtain ⟨hbl, hb⟩ := hb
  obtain ⟨h1, h2⟩ := tbnK_aux_l_mulAux a b []
  refine ⟨by rw [tbnK_mulT, h1, hbl], fun k hk ↦ ?_⟩
  have hlen : ((b.take (k + 1)).reverse).length = k + 1 := by simp; omega
  rw [tbnK_mulT, h2 k (by omega), List.append_nil, tbnK_aux_l_dot, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g),
    ← Polynomial.coe_evalRingHom, map_sum, hlen]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [map_mul, Polynomial.coe_evalRingHom, tbnK_aux_l_getD_rev_take b (by omega) hi,
    ha i (by omega), hb (k - i) (by omega)]

/-- (M1b) The factor `(1 + Y R)/(1 + R)`, `R(0) = 0`. -/
theorem tbnK_factorL_agree {B : ℤ} {L : ℕ} {l : List ℤ} {R : (ℤ[X])⟦X⟧}
    (h : tbnK_Agree B L l R) (h0 : PowerSeries.constantCoeff R = 0) :
    tbnK_Agree B L (tbnK_factorL B l) (sawT_factor R) := by
  have h' := tbnK_aux_l_factorL_of (F := sawT_factor R) (X : ℤ[X]) h h0 (by
    rw [sawT_factor, sawT_Y, mul_comm, mul_assoc, mul_comm _ (1 + R),
      PowerSeries.mul_invOfUnit _ _ (by simp [h0]), mul_one])
  simpa using h'

/-- (M1c) The inverse `1/(1 + R)`, `R(0) = 0`. -/
theorem tbnK_invL_agree {B : ℤ} {L : ℕ} {l : List ℤ} {R : (ℤ[X])⟦X⟧}
    (h : tbnK_Agree B L l R) (h0 : PowerSeries.constantCoeff R = 0) :
    tbnK_Agree B L (tbnK_invL l) (PowerSeries.invOfUnit (1 + R) 1) := by
  have h' := tbnK_aux_l_factorL_of (F := PowerSeries.invOfUnit (1 + R) 1) (0 : ℤ[X]) h h0 (by
    rw [map_zero, zero_mul, add_zero]
    exact PowerSeries.mul_invOfUnit (1 + R) 1 (by simp [h0]))
  rw [Polynomial.eval_zero] at h'
  cases l with
  | nil => exact h'
  | cons l0 Rt =>
    rw [tbnK_invL, tbnK_aux_l_invAux_eq]
    exact h'

/-- (M1d) Multiplication by the activity `z Y^a`, truncated to the same length. -/
theorem tbnK_act_agree {B : ℤ} {L : ℕ} {l : List ℤ} {f : (ℤ[X])⟦X⟧} (a : ℕ)
    (h : tbnK_Agree B L l f) :
    tbnK_Agree B L ((0 :: l.map (fun x => B ^ a * x)).take L) (sawT_act a * f) := by
  obtain ⟨hl, hv⟩ := h
  refine ⟨by simp [hl], fun k hk ↦ ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  cases k with
  | zero => simp [sawT_act, mul_assoc]
  | succ k =>
    have := hv k (by omega)
    rw [List.getD_eq_getElem?_getD] at this
    rw [List.getElem?_cons_succ, List.getElem?_map, sawT_act, mul_assoc,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, Polynomial.eval_mul, ← this,
      List.getElem?_eq_getElem (by omega)]
    simp

/-- (M1e) Padding by a zero coefficient. -/
theorem tbnK_pad_agree {B : ℤ} {r : ℕ} {l : List ℤ} {f : (ℤ[X])⟦X⟧}
    (h : tbnK_Agree B (r + 1) l f) (hz : PowerSeries.coeff (r + 1) f = 0) :
    tbnK_Agree B (r + 2) (l ++ [0]) f := by
  obtain ⟨hl, hv⟩ := h
  refine ⟨by simp [hl], fun k hk ↦ ?_⟩
  rcases Nat.lt_or_ge k (r + 1) with h1 | h1
  · rw [List.getD_append _ _ _ _ (by omega), hv k h1]
  · obtain rfl : k = r + 1 := by omega
    rw [List.getD_append_right _ _ _ _ (by omega), hz]
    simp [hl]

/-- (M1f) The recursion `tbnK_go` is the left fold over the direction indices `6 - k, …, 5`
(the form in which `sawT_foldl_rel` applies after `sawT_dirs = [0, …, 5].map (sawT_dirs.getD · 0)`,
`List.foldl_map`). The kernel runs `tbnK_go`: the `List.foldl` form with a pair state was
measured 50% slower (`N = 7`: 22.9 s against 15.3 s). -/
theorem tbnK_go_eq_foldl (B : ℤ) (child : ℕ → ℕ → ℕ → List ℤ) (u P k D : ℕ) (acc : List ℤ)
    (hk : k ≤ 6) :
    tbnK_go B child u P k D acc = ((List.range' (6 - k) k).foldl
      (fun (st : ℕ × List ℤ) (i : ℕ) ↦ if tbnK_tb P (tbnK_nb u i) then st
        else (st.1 + 2 ^ (4 * tbnK_nb u i),
          tbnK_mulT st.2 (tbnK_factorL B (child P st.1 (tbnK_nb u i) ++ [0])))) (D, acc)).2 := by
  induction k generalizing D acc with
  | zero => simp [tbnK_go]
  | succ k ih =>
    have h1 : 6 - (k + 1) = 5 - k := by omega
    have h2 : 5 - k + 1 = 6 - k := by omega
    rw [h1, List.range'_succ, h2, List.foldl_cons, tbnK_go]
    split_ifs <;> exact ih _ _ (by omega)

end Ising3D
