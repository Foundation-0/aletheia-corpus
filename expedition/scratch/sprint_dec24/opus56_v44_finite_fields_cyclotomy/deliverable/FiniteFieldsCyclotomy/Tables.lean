import FiniteFieldsCyclotomy.TableData

/-!
# Tables of cyclotomic polynomials and of small finite fields

The entries are listed in `TableData.lean`. Here the kernel checks them, and the soundness theorems
turn them into statements about `Phi n` and about the fields `F_p[x] / (P)`.
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind Poly

/-! ## Cyclotomic polynomials -/

/-- The listed coefficients of `Φ_n`. -/
def phiAt (n : Nat) : List Int := phiTable.getD (n - 1) []

theorem phiTable_ok : ((List.range' 1 105).all fun n => cycOk phiAt n) = true := by decide +kernel

/-- **The table is right:** for `1 ≤ n ≤ 105` the polynomial `Φ_n` has the listed coefficients. -/
theorem Phi_eq_table (n : Nat) (h0 : 0 < n) (h1 : n ≤ 105) : Phi n = polyInt (phiAt n) :=
  cycOk_sound (S := fun d => 0 < d ∧ d ≤ 105)
    (fun _ _ hd he => ⟨Nat.pos_of_dvd_of_pos he hd.1, Nat.le_trans (Nat.le_of_dvd hd.1 he) hd.2⟩)
    (fun _ hd => hd.1)
    (fun d hd => List.all_eq_true.1 phiTable_ok d (List.mem_range'_1.2 ⟨hd.1, by omega⟩)) n ⟨h0, h1⟩

theorem Phi_coeff_table (n k : Nat) (h0 : 0 < n) (h1 : n ≤ 105) : (Phi n).coeff k = (phiAt n).getD k 0 := by
  rw [Phi_eq_table n h0 h1, polyInt, coeff_toPoly]; rfl

theorem small_getD {l : List Int} (h : (l.all fun c => decide (c.natAbs ≤ 1)) = true) (k : Nat) :
    (l.getD k 0).natAbs ≤ 1 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[k]? with
  | none => exact Nat.zero_le 1
  | some c => exact of_decide_eq_true (List.all_eq_true.1 h c (List.mem_of_getElem? e))

theorem phiTable_small :
    ((List.range' 1 104).all fun n => (phiAt n).all fun c => decide (c.natAbs ≤ 1)) = true := by decide +kernel

/-- **Below 105 every coefficient of every cyclotomic polynomial is `-1`, `0` or `1`.** -/
theorem Phi_coeff_small (n k : Nat) (h0 : 0 < n) (h1 : n < 105) :
    (Phi n).coeff k = -1 ∨ (Phi n).coeff k = 0 ∨ (Phi n).coeff k = 1 := by
  rw [Phi_coeff_table n k h0 (by omega)]
  have := small_getD (List.all_eq_true.1 phiTable_small n (List.mem_range'_1.2 ⟨h0, by omega⟩)) k
  omega

/-- **`Φ_105` is the first exception:** its coefficient at `x^k` is `-2` exactly for `k = 7` and `k = 41`,
and all others are `-1`, `0` or `1`. -/
theorem Phi_105_coeff (k : Nat) :
    ((Phi 105).coeff k = -2 ↔ k = 7 ∨ k = 41) ∧ ((Phi 105).coeff k = -2 ∨ ((Phi 105).coeff k).natAbs ≤ 1) := by
  rw [Phi_coeff_table 105 k (by omega) (by omega)]
  by_cases hk : k < 49
  · exact (by decide +kernel : ∀ k, k < 49 → (((phiAt 105).getD k 0 = -2 ↔ k = 7 ∨ k = 41) ∧
      ((phiAt 105).getD k 0 = -2 ∨ ((phiAt 105).getD k 0).natAbs ≤ 1))) k hk
  · have h : (phiAt 105).getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
      · rfl
      · rw [(by decide +kernel : (phiAt 105).length = 49)]; omega
    rw [h]
    exact ⟨⟨fun e => absurd e (by decide), fun e => by omega⟩, .inr (Nat.zero_le 1)⟩

/-- The degree of `Φ_105` is `48`. -/
theorem totient_105 : totient 105 = 48 := by decide +kernel

/-! ## Fields with 4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 125 and 128 elements -/

theorem fieldTable_sizes : (fieldTable.map fun r => r.1 ^ r.2.1) =
    [4, 8, 9, 16, 25, 27, 32, 49, 64, 81, 125, 128] := by decide +kernel

/-- The certificate that belongs to a row of the table. -/
def fieldCert (r : Nat × Nat × List Int) : CertPkg :=
  ⟨3, [r.1, r.2.1, r.1 ^ r.2.1 - 1], [r.2.2, [0, 1], (primeDivs (r.1 ^ r.2.1 - 1)).map Int.ofNat]⟩

theorem fieldTable_ok : (fieldTable.all fun r => (check (fieldCert r)).code == 0) = true := by decide +kernel

/-- **The table of fields.** For every row `(p, n, P)` the polynomial `P` is monic of degree `n` and
irreducible modulo the prime `p`, the field `F_p[x] / (P)` has `p^n` elements, and the class of `x` has
multiplicative order `p^n - 1`. -/
theorem fieldTable_valid (r : Nat × Nat × List Int) (hr : r ∈ fieldTable) :
    ∃ _ : IsPrime r.1, ∃ hP : MonicOf (polyMod r.1 r.2.2) r.2.1, Irred (polyMod r.1 r.2.2) ∧
      @size (Adj (polyMod r.1 r.2.2)) (adjFintype hP) = r.1 ^ r.2.1 ∧
      IsOrder (Adj.root (polyMod r.1 r.2.2)) (r.1 ^ r.2.1 - 1) := by
  have h := List.all_eq_true.1 fieldTable_ok r hr
  rw [beq_iff_eq, code_eq_zero] at h
  obtain ⟨hp, hP, ho⟩ := check_sound _ h
  refine ⟨hp, hP.1, hP.2, ?_, ?_⟩
  · rw [size_adj hP.1]; congr 1; exact size_fin r.1
  · have e : element r.1 r.2.2 [0, 1] = Adj.root (polyMod r.1 r.2.2) := by
      have h0 : (C (modHom r.1 0) : Poly (Fin r.1)) = 0 := by rw [(modHom r.1).map_zero]; rfl
      have h1 : (C (modHom r.1 1) : Poly (Fin r.1)) = 1 := by rw [(modHom r.1).map_one]; rfl
      rw [element, Adj.root, show polyMod r.1 [0, 1] = X by
        rw [polyMod, toPoly, toPoly, toPoly, h0, h1]; grind]
    rw [← e]; exact ho

/-! ## Rows of the comparison with the second checker -/

/-- A kind, the numbers, the lists, and the verdict code. -/
abbrev Row := Nat × List Nat × List (List Int) × Nat

/-- The Lean checker gives the recorded verdict. -/
def rowOk (r : Row) : Bool := (check ⟨r.1, r.2.1, r.2.2.1⟩).code == r.2.2.2

end FiniteFieldsCyclotomy
