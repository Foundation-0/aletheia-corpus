import EvenRowBipartiteRamsey
namespace EvenRows

theorem pairMass (d : Nat) : massK (d+1) = (d+1)*d := by
  induction d with
  | zero => decide
  | succ d ih =>
    unfold massK at *
    rw [B, one]
    grind

theorem pairSlots (d : Nat) : slots (d+1) = (d+1)*(4*d+2) := by
  change massK ((d+1)+(d+1)) = _
  rw [show d+1+(d+1) = (d+d+1)+1 by omega, pairMass]
  grind

theorem residueMass (d u j : Nat) :
    ((4*d+2)*u+4*j+1)*massK (d+1) + 2*((d+1)*j) =
    slots (d+1)*(d*u+j) + massK (d+1) := by
  rw [pairMass, pairSlots]
  grind

/-- Explicit correction on the interior residues 4j+1. Here d = k−1 and
    the Lean target parameter t denotes the size t+2. -/
theorem residueBound (d u j t : Nat) (hj : 1 ≤ j) (hd : j < d)
    (x : Grid) (hn : x.length = (4*d+2)*u+4*j+1) :
    let k := d+1
    let m := d*u+j
    let q := x.length * massK k / slots k
    let c := k * min j (d-j) + (if k%2 = 1 ∧ j%2 = 1 then 1 else 0)
    slots k * B q (t+2) + (x.length * massK k - slots k * q) * B q (t+1) +
      c * B (m-1) t ≤ copies k t x := by
  let k := d+1
  let m := d*u+j
  let a := m-1
  let eps := if k%2 = 1 ∧ j%2 = 1 then 1 else 0
  let hi := k*(d-j)+eps
  let lo := k*j+eps
  have hm : m = a+1 := by unfold a m; omega
  have hb : bump k m = eps*2 := by
    unfold bump eps
    by_cases p : k%2 = 1
    · have w : d%2 = 0 := by unfold k at p; omega
      have h : m%2 = j%2 := by unfold m; rw [Nat.add_mod, Nat.mul_mod, w]; simp
      rw [h]; split <;> decide
    · simp [p]
  have aux : k*(d-j)+k*j = massK k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hd)]
    exact (pairMass d).symm
  have hN : massK k < slots k := by
    rw [pairMass, pairSlots]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have diff : x.length*massK k + lo = slots k*m + hi := by
    have h := residueMass d u j
    rw [hn]
    unfold lo hi m
    unfold k at *
    omega
  have prev : slots k*m = slots k*a + slots k := by rw [hm, Nat.mul_succ]
  have ha : slots k*a ≤ x.length*massK k := by unfold lo hi at diff; omega
  have he : slots k*(a+1) + hi*2 ≤ x.length*massK k + massK k + bump k (a+1) := by
    rw [← hm, hb]
    unfold hi lo at *
    omega
  have odd : x.length%2 = 1 := by
    have z : (4*d+2)*u%2 = 0 := by rw [Nat.mul_mod, show (4*d+2)%2 = 0 by omega]; simp
    omega
  have lb := (universal k x.length a hi t ha (.inr ⟨odd,he⟩) x rfl).1
  change slots k * B (x.length*massK k/slots k) (t+2) +
    (x.length*massK k - slots k * (x.length*massK k/slots k)) *
    B (x.length*massK k/slots k) (t+1) + (k*min j (d-j)+eps)*B a t ≤ _
  have pos : 0 < slots k := by omega
  by_cases h : j ≤ d-j
  · have w := Nat.mul_le_mul_left k h
    have ge : slots k*m ≤ x.length*massK k := by unfold hi lo at diff; omega
    have lt : x.length*massK k < slots k*(m+1) := by
      rw [Nat.mul_succ]
      unfold hi lo at diff
      omega
    have q : x.length*massK k/slots k = m := by
      have v := (Nat.le_div_iff_mul_le pos).2 (by rwa [Nat.mul_comm m] : m * slots k ≤ x.length*massK k)
      have z := (Nat.div_lt_iff_lt_mul pos).2 (by rwa [Nat.mul_comm (m+1)] : x.length*massK k < (m+1)*slots k)
      omega
    rw [q, Nat.min_eq_left h]
    have back : x.length*massK k - slots k*a = slots k + (x.length*massK k - slots k*m) := by omega
    have inc : hi = (x.length*massK k - slots k*m) + lo := by omega
    apply Nat.le_trans _ lb
    unfold value
    rw [back, inc, hm, B, B]
    unfold lo
    grind
  · have w := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge h) (show 0 < k by unfold k; omega)
    have lt : x.length*massK k < slots k*(a+1) := by
      rw [← hm]
      unfold hi lo at diff
      omega
    have q : x.length*massK k/slots k = a := by
      have v := (Nat.le_div_iff_mul_le pos).2 (by rwa [Nat.mul_comm a] : a * slots k ≤ x.length*massK k)
      have z := (Nat.div_lt_iff_lt_mul pos).2 (by rwa [Nat.mul_comm (a+1)] : x.length*massK k < (a+1)*slots k)
      omega
    rw [q, Nat.min_eq_right (by omega : d-j ≤ j)]
    exact lb

end EvenRows
