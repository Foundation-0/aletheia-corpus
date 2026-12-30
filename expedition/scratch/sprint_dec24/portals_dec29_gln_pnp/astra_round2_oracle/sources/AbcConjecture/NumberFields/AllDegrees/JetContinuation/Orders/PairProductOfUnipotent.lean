import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.ActionStatement
import Mathlib.RingTheory.WittVector.TeichmullerSeries

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb)

namespace PairProductOfUnipotent

variable {p : ℕ} [Fact p.Prime]

theorem frobeniusEquiv_symm_iterate_pow (j : ℕ) (s : Kb p) : (frobeniusEquiv (Kb p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def, frobeniusEquiv_symm_apply_frobenius]

theorem coeff_frobenius_iterate (k j : ℕ) (x : Witt p) :
    ((WittVector.frobenius : Witt p →+* Witt p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, ← pow_succ]

theorem rootLetter_digit {m D j : ℕ} (hj : j ≤ m) {x z : Witt p}
    (hx : (WittVector.frobenius : Witt p →+* Witt p)^[D + m] x = z) :
    rootLetter D ((frobeniusEquiv (Kb p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [rootLetter, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    coeff_frobenius_iterate, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, frobeniusEquiv_symm_iterate_pow]

theorem val_prime_pow {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : Witt p) = (p : Witt p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem isFrame_pairRow [NeZero p] (y : Witt p) : IsFrame (pairRow y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [pairRow] at h0

variable [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ξ : CombOver W n} {V : Bool → NameSampleSpace → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → Lvl W.M}

theorem near_prod (hU : PairUnipotent ξ V L) (a : Unit × Fin n → ℝ≥0) (l : List (ZMod (p ^ n) × Kb p)) (y : Witt p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Near (ofUnit (l.map fun q => torusConjUnipotent L D q.1 (rootLetter D q.2)).prod • ξ V (pairRow y) a)
      (ξ V (pairRow (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : Witt p)).sum)) a) (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using Near.refl _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : Witt p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D hD₁ hD₂
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : Witt p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (hD₁.smul _).trans hD₂

end PairProductOfUnipotent

open PairProductOfUnipotent in
theorem pairProductOfUnipotent : PairProductOfUnipotent := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → Kb p := fun j => (frobeniusEquiv (Kb p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := near_prod hU a (List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : Witt p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : Witt p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [val_prime_pow j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : Witt p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have row_eq : ξ V (pairRow (y + z)) a = ξ V (pairRow (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : Witt p) ^ i)) a := by
    refine hT.congr V _ _ a hV (isFrame_pairRow _) fun _ b => ?_
    cases b
    · simp [pairRow]
    · simpa [pairRow, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [row_eq, ← sum_eq]
  convert hD using 3
  rw [mkU, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, rootLetter_digit (Nat.lt_succ_iff.1 j.2) hx, Nat.add_sub_cancel]

end AbcNumberFields.DegreeFree.Continued
