import Algebra
namespace EvenRows
set_option maxHeartbeats 4000000

/-- A period raises the anchor by k−1 and leaves the hinge excess unchanged. -/
theorem period (d n : Nat) :
    let k := d+1
    let p := 4*d+2
    anchor k (p+n) = d + anchor k n ∧
      gain k (p+n) (anchor k (p+n)) = gain k n (anchor k n) := by
  let k := d+1
  let p := 4*d+2
  have pos : 0 < slots k := by
    rw [pairSlots]
    exact Nat.mul_pos (by omega) (by omega)
  have massEq : (p+n)*massK k = n*massK k + slots k*d := by
    rw [pairMass, pairSlots]
    unfold p
    grind
  have par : (p+n)%2 = n%2 := by unfold p; omega
  have step : anchor k (p+n) = d + anchor k n := by
    unfold anchor
    rw [par,massEq,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pos]
    dsimp only
    split
    · rename_i h
      have hpos : 0 < n*massK k / slots k := by
        apply Classical.byContradiction
        intro hz
        have hlt := (Nat.div_lt_iff_lt_mul pos).1 (show n*massK k / slots k < 1 by omega)
        rw [Nat.one_mul] at hlt
        have back : massK k ≤ n*massK k := by
          simpa using Nat.mul_le_mul_right (massK k) (show 1 ≤ n by omega)
        rw [Nat.mod_eq_of_lt hlt] at h
        omega
      omega
    · omega
  refine ⟨step, ?_⟩
  change gain k (p+n) (anchor k (p+n)) = gain k n (anchor k n)
  have b : bump k (d + anchor k n + 1) = bump k (anchor k n + 1) := by
    unfold bump k
    split <;> split <;> omega
  unfold gain
  rw [step, b, par, massEq, Nat.add_assoc d (anchor k n) 1, Nat.mul_add]
  split <;> omega

theorem extendLaw {d n : Nat} {x y : Grid} (h : lawProfile (d+1) n x)
    (l : y.length = 4*d+2) (z : (loads (d+1) y).all (fun i => i == d)) :
    lawProfile (d+1) (4*d+2+n) (y++x) := by
  have e : slots (d+1)*d = (4*d+2)*massK (d+1) := by rw [pairSlots, pairMass]; grind
  have t := extend h l z e
  unfold lawProfile
  rw [(period d n).2, (period d n).1]
  exact t

theorem optimal_of_sharp {k n : Nat} (hp : 0 < anchor k n)
    {w : Grid} (hw : w.length = n) (he : copies k 0 w = formula k n 0)
    (x : Grid) (hx : x.length = n) :
    (∀ y : Grid, y.length = n → copies k 0 x ≤ copies k 0 y) ↔
    (∀ t, ∀ y : Grid, y.length = n → copies k t x ≤ copies k t y) := by
  refine ⟨fun H => ?_, fun H => H 0⟩
  have p := H _ hw
  rw [he] at p
  have eq := (all_iff_rectangles k n hp x hx).2
    (Nat.le_antisymm p (formulaBound k n 0 x hx).1)
  intro t y hy
  rw [eq t]
  exact (formulaBound k n t y hy).1

end EvenRows
