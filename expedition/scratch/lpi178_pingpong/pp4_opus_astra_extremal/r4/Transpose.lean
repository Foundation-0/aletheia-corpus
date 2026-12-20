import Algebra
namespace EvenRows
set_option maxHeartbeats 4000000

theorem triangular (q : Nat) : B q 2 + B (q+1) 2 = q*q := by
  have h := pairMass q
  unfold massK at h
  rw [B, one, show 1+1 = (2 : Nat) by rfl] at h ⊢
  rw [Nat.succ_mul] at h
  omega

/-- A rectangle lower bound obtained by counting pairs of columns first. -/
theorem transposeBound (k n q : Nat) (x : Grid) (hn : x.length = n) :
    (k+k)*splitMin n*q ≤ copies k 0 x + (B n 2+B n 2)*B (q+1) 2 := by
  let f := fun j (i : Nat → Bool) => i j
  have bal (u : (Nat → Bool) → Bool) :
      splitMin n ≤ S (P x) (same u) := by
    have d := (wt_sum x u).trans hn
    have e : ∀ a b, I (a == b) = I (a && b) + I (!a && !b) := by decide
    unfold same
    simp only [e, add, ← two x u, ← two x (fun i => !u i)]
    have z (a b : Nat) (h : a+b = n) : splitMin n ≤ B a 2 + B b 2 := by
      have l := tangent (n/2) a 1
      have r := tangent (n/2) b 1
      rw [one, show 1+1 = (2 : Nat) by rfl] at l r
      have m := congrArg (· * (n/2)) h
      rw [Nat.add_mul] at m
      unfold splitMin
      rcases (show n = n/2+n/2 ∨ n = n/2+(n/2+1) by omega) with p|p
      · have w := congrArg (· * (n/2)) p
        rw [Nat.add_mul] at w
        rw [show n-n/2 = n/2 by omega]
        omega
      · have w := congrArg (· * (n/2)) p
        rw [Nat.add_mul, Nat.succ_mul] at w
        rw [show n-n/2 = n/2+1 by omega, B, one, show 1+1 = (2 : Nat) by rfl]
        omega
    exact z _ _ d
  have m : (k+k)*splitMin n ≤ S (L (rows k) x f) id := by
    have e : ∀ a b, I (a == b) = I (a && b) + I (!a && !b) := by decide
    simp only [L, app, W, smap, id_eq]
    rw [← add]
    simp only [← add, ← e]
    rw [swap, ← show (rows k).length = k+k by simp [rows], ← con]
    exact mono fun i _ => bal (f i)
  have line (a : Nat) : id a * q ≤ B a 2 + B (q+1) 2 := by
    have w := tangent q a 1
    rw [one, show 1+1 = (2 : Nat) by rfl] at w
    unfold id
    have := triangular q
    omega
  have u := mono (l := L (rows k) x f) fun i _ => line i
  rw [mul, add, con] at u
  have z := Nat.le_trans (Nat.mul_le_mul_right q m) u
  unfold copies loads L
  change _ ≤ S _ (B · 2) + _
  rw [app, dual, dual x (rows k) (fun i j => !i j)]
  simpa only [L, app, W, f, List.length_append, List.length_map, lenP, hn] using z

theorem boundaryLower (d q : Nat) (x : Grid) (h : x.length = 2*d+1) :
    slots (d+1) * B q 2 + (2*d+1) * massK (d+1) * q + (2*d+1)*q*(q+1) ≤
      copies (d+1) 0 x + slots (d+1)*q*q + massK (d+1)*q := by
  have z := transposeBound (d+1) (2*d+1) q x h
  have e : splitMin (2*d+1) = d*d := by
    unfold splitMin
    rw [show (2*d+1)/2 = d by omega, show 2*d+1-d = d+1 by omega, triangular]
  have m : B (2*d+1) 2 + B (2*d+1) 2 = (2*d+1)*(2*d) := pairMass _
  rw [e, m] at z
  rw [pairMass, pairSlots]
  have a := triangular q
  have b : B (q+1) 2 = B q 2 + q := by rw [B, one]
  have aux :
      (d+1)*(4*d+2)*B q 2 + (2*d+1)*((d+1)*d)*q + (2*d+1)*q*(q+1) +
        (2*d+1)*(2*d)*B (q+1) 2 =
      (d+1+(d+1))*(d*d)*q + (d+1)*(4*d+2)*q*q + (d+1)*d*q := by
    grind
  omega

theorem boundaryGap (d q : Nat) (hd : 2 ≤ d)
    (hq : 2*q = d ∨ 2*q+1 = d)
    (x : Grid) (h : x.length = 2*d+1) :
    formula (d+1) (2*d+1) 0 + q*(d-q) ≤ copies (d+1) 0 x + q%2*(1-d%2) := by
  have z := boundaryLower d q x h
  let k := d+1
  let n := 2*d+1
  have hK : massK k = k*d := pairMass _
  have hN : slots k = k*(4*d+2) := pairSlots _
  have pos : 0 < slots k := by rw [hN]; exact Nat.mul_pos (by unfold k; omega) (by omega)
  have hn : n%2 = 1 := by unfold n; omega
  have small : massK k ≤ k*n := by rw [hK]; exact Nat.mul_le_mul_left _ (by unfold n; omega)
  have twice : slots k = k*n+k*n := by rw [hN]; unfold n; grind
  have line : slots k * B q 2 + n*massK k*q + n*q*(q+1) ≤
      copies k 0 x + slots k*q*q + massK k*q := z
  change formula k n 0 + _ ≤ copies k 0 x + _
  rcases hq with eq|eq
  · have massEq : n*massK k = q*slots k := by rw [hK,hN]; unfold n; grind
    have div : n*massK k / slots k = q := by rw [massEq, Nat.mul_div_cancel _ pos]
    have md : n*massK k % slots k = 0 := by rw [massEq, Nat.mul_mod_left]
    have hk : 0 < massK k := by rw [hK]; exact Nat.mul_pos (by unfold k; omega) (by omega)
    have a : anchor k n = q-1 := by simp [anchor, div, md, hn, hk]
    have b : bump k (q-1+1) = q%2*2 := by
      unfold bump k
      split <;> omega
    have g : gain k n (q-1) = k*q+q%2 := by
      unfold gain
      rw [ite_eq_left hn, b, show q-1+1=q by omega, massEq, Nat.mul_comm (slots k) q,
        show massK k = k*q*2 by rw [hK]; grind]
      omega
    have ans : formula k n 0 = slots k * B q 2 + (k*q+q%2) := by
      unfold formula value
      rw [a,g,one, show 0+1+1 = (2 : Nat) by rfl, show B (q-1) 0 = 1 by simp [B], Nat.mul_one]
      have inc : B q 2 = B (q-1) 2 + (q-1) := by
        have z' : B (q-1+1) 2 = B (q-1) 2 + (q-1) := by rw [B,one]
        rwa [show q-1+1=q by omega] at z'
      have back : n*massK k - slots k*(q-1) = slots k := by
        have l : n*massK k = slots k*(q-1) + slots k := by
          rw [← Nat.mul_succ, show (q-1).succ=q by omega, massEq, Nat.mul_comm]
        omega
      rw [back,inc,Nat.mul_add]
    rw [ans, show d%2=0 by omega, show d-q=q by omega]
    have c : n*q*(q+1) = massK k*q + k*q + q*q := by rw [hK]; unfold k n; grind
    rw [massEq, c, show q*slots k*q = slots k*q*q by grind] at line
    omega
  · have massEq : n*massK k = k*n + slots k*q := by rw [hK,hN]; unfold n; grind
    have lt : k*n < slots k := by omega
    have div : n*massK k / slots k = q := by
      rw [massEq, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lt, Nat.zero_add]
    have md : n*massK k % slots k = k*n := by
      rw [massEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    have a : anchor k n = q := by simp [anchor, div, md, Nat.not_lt_of_ge small]
    have b : bump k (q+1) = 0 := by simp [bump, show k%2=0 by unfold k; omega]
    have g : gain k n q = 0 := by
      unfold gain
      rw [ite_eq_left hn, b, Nat.mul_succ, massEq]
      omega
    unfold formula value
    rw [a,g,one, show 0+1+1 = (2 : Nat) by rfl, Nat.zero_mul, Nat.add_zero,
      show n*massK k - slots k*q = k*n by omega, show d%2=1 by omega,
      show d-q=q+1 by omega]
    have c : n*q*(q+1) = massK k*q + q*(q+1) := by rw [hK]; unfold k n; grind
    rw [massEq, c, Nat.add_mul] at line
    omega

/-- At width one less than the number of rows the row formula is strictly
    below every rectangle count, starting with eight rows. -/
theorem boundaryObstruction (k : Nat) (hk : 4 ≤ k) (x : Grid) (h : x.length = 2*k-1) :
    formula k (2*k-1) 0 < copies k 0 x := by
  let d := k-1
  let q := d/2
  have z := boundaryGap d q (by omega) (by omega) x (by omega)
  rw [show d+1=k by omega, show 2*d+1=2*k-1 by omega] at z
  have lo : 2 ≤ q*(d-q) := Nat.mul_le_mul (show 1 ≤ q by omega) (show 2 ≤ d-q by omega)
  have hi : q%2*(1-d%2) ≤ 1 :=
    Nat.mul_le_mul (show q%2 ≤ 1 by omega) (show 1-d%2 ≤ 1 by omega)
  omega

end EvenRows
