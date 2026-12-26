import TenExact
namespace EvenRows
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

/-- Only a codegree of exactly two can contribute a positive difference. -/
theorem two_three (a : Nat) : B a 2 ≤ B a 3 * 3 + (if a = 2 then 1 else 0) := by
  have z (x : Nat) : B (x+3) 2 ≤ B (x+3) 3 * 3 := by
    induction x with
    | zero => decide
    | succ x ih =>
      have t := tangent 1 (x+3) 1
      rw [one, show B 1 (1+1) = 0 by decide, show 1+1 = (2 : Nat) by rfl] at t
      have w := up 2 (show 3 ≤ x+3 by omega)
      rw [show B 3 2 = 3 by decide] at w
      rw [show x.succ+3 = x+3+1 by omega,
        show B (x+3+1) 3 = B (x+3) 3 + B (x+3) 2 by rw [B],
        show B (x+3+1) 2 = B (x+3) 2 + (x+3) by rw [B,one]]
      omega
  match a with
  | 0 | 1 | 2 => decide
  | x+3 => exact Nat.le_trans (z x) (Nat.le_add_right _ _)

/-- On odd widths at least k(k−1) pairs have unequal red and blue codegrees. -/
theorem nextBound (k : Nat) (x : Grid) (h : x.length % 2 = 1) :
    copies k 0 x + massK k ≤ copies k 1 x * 3 + slots k := by
  let d := fun j => S x (fun i => I (i j))
  let g := fun j => decide (2*d j > x.length)
  let r := fun p : Nat × Nat => S x (fun i => I (i p.1 && i p.2))
  let b := fun p : Nat × Nat => S x (fun i => I (!i p.1 && !i p.2))
  have pt (p : Nat × Nat) : B (r p) 2 + B (b p) 2 + same g p ≤
      (B (r p) 3 + B (b p) 3)*3 + 2 := by
    have eq : d p.1 + d p.2 + b p = r p + x.length := by
      have e : ∀ a b, I a + I b + I (!a && !b) = I (a && b) + 1 := by decide
      unfold d r b; simp only [← add, e]; rw [add, con, Nat.mul_one]
    have t := two_three (r p)
    have u := two_three (b p)
    simp only [same, I, g, beq_iff_eq, decide_eq_decide]
    repeat' first | omega | split | split at t | split at u
  have z := mono (l := P (rows k)) fun p _ => pt p
  have v := (balance (l := rows k) (k := k) List.length_range g).1
  unfold r b at z
  simp only [add, mul, con, lenP, show (rows k).length = k+k by simp [rows]] at z
  simp only [copies, loads, L, app, W, smap, slots, show 0+1+1 = (2 : Nat) by rfl,
    show 1+1+1 = (3 : Nat) by rfl]
  omega

namespace Ten

def rectangles (n : Nat) :=
  max (10*splitMin n - 2*B n 2) (20*splitMin n - 6*B n 2)

theorem tiny (x : Grid) (h : x.length < 10) : rectangles x.length ≤ copies 5 0 x := by
  let f := fun j (i : Nat → Bool) => i j
  have bal (u : (Nat → Bool) → Bool) :
      splitMin x.length ≤ S (P x) (same u) := by
    have d := wt_sum x u
    have e : ∀ a b, I (a == b) = I (a && b) + I (!a && !b) := by decide
    unfold same
    simp only [e, add, ← two x u, ← two x (fun i => !u i)]
    have z : ∀ a b : Fin 10, a.val+b.val < 10 →
        splitMin (a.val+b.val) ≤ B a.val 2 + B b.val 2 := by decide +kernel
    rw [← d]
    exact z ⟨wt x u,by omega⟩ ⟨wt x (fun i => !u i),by omega⟩ (by simp; omega)
  have m : 10*splitMin x.length ≤ S (L (rows 5) x f) id := by
    have e : ∀ a b, I (a == b) = I (a && b) + I (!a && !b) := by decide
    simp only [L, app, W, smap, id_eq]
    rw [← add]
    simp only [← add, ← e]
    rw [swap, show 10 = (rows 5).length by decide, ← con]
    exact mono fun i _ => bal (f i)
  have line (a : Nat) : id a ≤ B a 2 + 1 := by
    have w := tangent 1 a 1
    rw [one, show B 1 (1+1) = 0 by decide, show 1+1 = (2 : Nat) by rfl] at w
    unfold id; omega
  have line' (a : Nat) : id a * 2 ≤ B a 2 + 3 := by
    have w := tangent 2 a 1
    rw [one, show B 2 (1+1) = 1 by decide, show 1+1 = (2 : Nat) by rfl] at w
    unfold id; omega
  have u := mono (l := L (rows 5) x f) fun i _ => line i
  have v := mono (l := L (rows 5) x f) fun i _ => line' i
  rw [add, con, Nat.mul_one] at u
  rw [mul, add, con] at v
  simp only [L, app, W, List.length_append, List.length_map, lenP] at m u v
  unfold copies loads L
  change _ ≤ S _ (B · 2)
  rw [app, dual, dual x (rows 5) (fun i j => !i j)]
  simp only [W, f, rectangles] at *
  omega

def short (n : Nat) : Grid :=
  let data : List (List Nat) := [[],[31],[31,992],[31,481,614],[31,481,614,920],
    [31,227,364,692,849],[31,227,364,692,849,906],[31,227,364,692,713,817,838],
    [31,227,364,436,569,709,850,906],[31,227,364,436,472,625,653,810,838]]
  data[n]!.map Nat.testBit

theorem smallSeeds : ∀ i : Fin 10, (short i.val).length = i.val ∧
    copies 5 0 (short i.val) = rectangles i.val ∧
    copies 5 1 (short i.val) = (if i.val = 9 then 12 else 0) ∧
    (loads 5 (short i.val)).all (fun x => decide (x ≤ 3)) := by decide +kernel

def answer (n t : Nat) :=
  if n < 10 then
    if t = 0 then rectangles n else if t = 1 ∧ n = 9 then 12 else 0
  else score n t
def best (n : Nat) := if n < 10 then short n else build n

/-- All widths including zero, simultaneously for all target sizes t+2. -/
theorem exactTenAll (n t : Nat) : (best n).length = n ∧
    copies 5 t (best n) = answer n t ∧
    ∀ x : Grid, x.length = n → answer n t ≤ copies 5 t x := by
  by_cases h : n < 10
  · simp only [best, answer, ite_eq_left h]
    obtain ⟨l,m,v,w⟩ := smallSeeds ⟨n,h⟩
    refine ⟨l,?_⟩
    match t with
    | 0 =>
      simp only [ite_true]
      exact ⟨m,fun x hx => hx ▸ tiny x (by omega)⟩
    | 1 =>
      simp only [show (1:Nat) ≠ 0 by decide, ite_false, true_and]
      refine ⟨v, fun x hx => ?_⟩
      split
      · rename_i e
        subst n
        have p := tiny x (by omega)
        have u := nextBound 5 x (by omega)
        rw [show x.length = 9 by omega, show rectangles 9 = 104 by decide] at p
        rw [show massK 5 = 20 by decide, show slots 5 = 90 by decide] at u
        omega
      · omega
    | t+2 =>
      simp only [show t+2 ≠ 0 by omega, show t+2 ≠ 1 by omega, ite_false, false_and,
        Nat.zero_le, implies_true, and_true]
      apply Nat.eq_zero_of_le_zero
      rw [show 0 = S (loads 5 (short n)) (fun _ => 0) by rw [con, Nat.mul_zero]]
      apply mono
      intro i hi
      have a : i ≤ 3 := of_decide_eq_true (List.all_eq_true.mp w i hi)
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> simp [B]
  · simp only [best, answer, ite_eq_right h]
    exact exactTen n t (by omega)

#print axioms exactTenAll
end Ten
end EvenRows
