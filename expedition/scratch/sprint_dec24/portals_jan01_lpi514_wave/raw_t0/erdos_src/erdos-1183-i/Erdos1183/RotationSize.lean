import Erdos1183.Rotation

/-! Concrete gap and drift thresholds. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}


theorem product_defect {q : ℕ} (hp : ∀ i, q ≤ p i) (s : Finset (Fin m)) :
    (q : ℤ) * ∏ i ∈ s, ((p i - 1 : ℕ) : ℤ) ≥
      ((q : ℤ) - s.card) * ∏ i ∈ s, (p i : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    let V : ℤ := ∏ j ∈ s, ((p j-1 : ℕ) : ℤ)
    let P : ℤ := ∏ j ∈ s, (p j : ℤ)
    have hV : 0 ≤ V := by unfold V; exact prod_nonneg fun i _ => Int.natCast_nonneg _
    have hP : 0 ≤ P := by unfold P; exact prod_nonneg fun i _ => Int.natCast_nonneg _
    have hv : V ≤ P := by
      exact prod_le_prod₀ (fun _ _ => Int.natCast_nonneg _)
        (fun i _ => by exact_mod_cast Nat.sub_le (p i) 1)
    have h1 : (q:ℤ)*V ≤ (p i:ℤ)*P := mul_le_mul (by exact_mod_cast hp i) hv hV
      (Int.natCast_nonneg _)
    have h2 : (p i : ℤ)-1 ≤ ((p i-1 : ℕ) : ℤ) := by omega
    change ((q:ℤ)-s.card) * P ≤ (q:ℤ)*V at ih
    change ((q:ℤ)-(s.card+1)) * ((p i:ℤ)*P) ≤ (q:ℤ)*(((p i-1:ℕ):ℤ)*V)
    linarith only [h1,mul_le_mul_of_nonneg_left ih (Int.natCast_nonneg (p i)),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (Int.natCast_nonneg q) hV)]

theorem volume_half {q : ℕ} (hq : 0 < q) (hm : 2*m ≤ q) (hp : ∀ i, q ≤ p i) :
    radix p ≤ 2 * volume p := by
  have he := product_defect hp univ
  rw [card_univ,Fintype.card_fin] at he
  have h : ((q:ℤ)-m) * (radix p : ℤ) ≤ (q:ℤ) * (volume p : ℤ) := by
    simp only [radix,volume,Nat.cast_prod]; exact he
  have hh : (q:ℤ) ≤ 2*((q:ℤ)-m) := by omega
  apply Nat.le_of_mul_le_mul_left _ hq
  have hu : (q:ℤ)*(radix p : ℤ) ≤ (q:ℤ)*(2*(volume p:ℤ)) := by
    linarith only [h,mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg (radix p))]
  exact_mod_cast hu

def gapSize (P q L m : ℕ) : ℕ := P / (q * (4*L)^m)

theorem gap_expense (P q m : ℕ) {L : ℕ} (hl : 0 < L) :
    q * ((2*L+1)^m * (2*gapSize P q L m)) ≤ 2*P := by
  have h := Nat.pow_le_pow_left (by omega : 2*L+1 ≤ 4*L) m
  calc
    _ ≤ q * ((4*L)^m * (2*gapSize P q L m)) := by gcongr
    _ = 2 * (gapSize P q L m * (q * (4*L)^m)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)

theorem small_expense {a u m P v : ℕ} (hu : a * (2*u+1)*3*2^m ≤ v)
    (hv : 0 < v) (hp : v ≤ P) :
    a * ((2*u+1)*(2*(P/v)+1)*2^m) ≤ P := by
  have h : 1 ≤ P/v := (Nat.le_div_iff_mul_le hv).mpr (by simpa)
  calc
    _ ≤ a * ((2*u+1)*(3*(P/v))*2^m) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (by omega)))
    _ = P/v * (a * (2*u+1)*3*2^m) := by ring
    _ ≤ P/v * v := Nat.mul_le_mul_left _ hu
    _ ≤ _ := Nat.div_mul_le_self _ _

theorem expense_fits {a u L w q v : ℕ} (ha : 28 ≤ a) (hq : a ≤ q)
    (hL : 0 < L) (hw : 0 < w) (hm : 2*m ≤ q) (hp : ∀ i, q ≤ p i)
    (hu : a * (2*u+1)*3*2^m ≤ v) (hv : 0 < v) (hr : v ≤ radix p) :
    2 * expense m L w (gapSize (radix p) q L m) (gapSize (radix p) q w m)
      (gapSize (radix p) q w m) u (radix p/v) ≤ volume p := by
  have hc := volume_half (by omega : 0 < q) hm hp
  have h1 := small_expense hu hv hr
  have h2 := (Nat.mul_le_mul_right _ hq).trans (gap_expense (radix p) q m hL)
  have h3 := (Nat.mul_le_mul_right _ hq).trans (gap_expense (radix p) q m hw)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a by omega)
  unfold expense
  linarith only [h1,h2,h3,hc,Nat.mul_le_mul_right (volume p) ha]

theorem standard_small {a : ℕ} (ha : 512 ≤ a) (hm : 2^m ≤ a) :
    a * (2*a^6+1)*3*2^m ≤ a^80 := by
  have h0 : 1 ≤ a^6 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ a * (3*a^6)*3*a := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (by omega))) hm
    _ = 9*a^8 := by ring
    _ ≤ a*a^8 := Nat.mul_le_mul_right _ (by omega)
    _ = a^9 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

end
end Erdos1183.Slot
