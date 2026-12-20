import Init

namespace Valuation

/-- Exponents in one copy of each paired cyclic summand. -/
def layer (n : Nat) (es : List Nat) : Nat :=
  (es.map (fun e => min n e)).sum

def width (n : Nat) (es : List Nat) : Nat :=
  (es.filter (fun e => n < e)).length

theorem layer_step (n : Nat) (es : List Nat) :
    layer (n+1) es = layer n es + width n es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold layer width at *
    by_cases h : n < e <;> simp [h]   <;> omega

theorem plateau (n : Nat) (es : List Nat) :
    layer (n+1) es = layer n es ↔ es.sum = layer n es := by
  induction es with
  | nil => simp [layer]
  | cons e es ih =>
    have step := layer_step n es
    have bound : layer n es ≤ es.sum := by
      clear ih step
      induction es with
      | nil => exact Nat.le_refl 0
      | cons a xs h =>
        unfold layer at *
        simp
        omega
    unfold layer at *
    simp
    omega

theorem width_decreases (n : Nat) (es : List Nat) :
    width (n+1) es ≤ width n es := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    unfold width at *
    by_cases h : n+1 < e <;> by_cases k : n < e <;> simp [h,k] <;> omega

theorem selmer_index (n rank tor loss image sel : Nat) (es : List Nat)
    (h : sel = n*rank + tor + 2*layer n es)
    (i : image + loss = n*rank + tor) :
    sel = image + loss + 2*layer n es := by omega

theorem exact_parity (x c t h : Int) (a : x + 2*t = 2*h + c) :
    x - c = 2*(h-t) := by omega

theorem isogeny_obstruction (x y t u w c rd idx : Int)
    (a : 2*y - 2*x = 2*idx - rd - w - c + 2*(u-t)) :
    w+c+rd = 2*(idx+u-t+x-y) := by omega

theorem quadratic_defect (z x y ker cok : Int)
    (a : 2*z + ker = 2*x + 2*y + cok) :
    cok - ker = 2*(z-x-y) := by omega

theorem slope_balance (b chi d h fixed n : Int)
    (geo : chi+d=b-h) (cofactor : n=fixed-h) :
    b+n=chi+d+fixed := by omega

/-- Input counts are the valuations of the finite groups in each degree. -/
theorem cyclic_euler (k0 k1 k2 c0 c1 c2 : Int) :
    -k0+(c0+k1)-(c1+k2)+c2 = (c0-k0)-(c1-k1)+(c2-k2) := by omega

def torsionVectors : List (Nat × Nat × Nat × Nat) :=
  [(0,0,0,0),(1,0,0,0),(0,1,0,0),(2,0,0,0),(0,0,1,0),(1,1,0,0),
   (0,0,0,1),(3,0,0,0),(0,2,0,0),(1,0,1,0),(2,1,0,0),
   (2,0,0,0),(3,0,0,0),(2,1,0,0),(4,0,0,0)]

theorem torsion_envelope : torsionVectors.length = 15 ∧
    torsionVectors.all (fun (a,b,c,d) =>
      2*a ≤ 8 && 2*b ≤ 4 && 2*c ≤ 2 && 2*d ≤ 2) = true := by decide

inductive Additive where
  | cusp | pair | triple | starZero | starPositive

def localOrders : Additive → List Nat
  | .cusp => [1]
  | .pair => [2]
  | .triple => [1,3]
  | .starZero => [1,2,4]
  | .starPositive => [2,4]

theorem additive_envelope (a : Additive) (c : Nat) (h : c ∈ localOrders a) :
    c ∣ 12 ∧ c ≤ 4 := by
  cases a <;> simp [localOrders] at h <;>
    (have hh : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
     rcases hh with rfl | rfl | rfl | rfl <;> decide)

end Valuation

namespace Valuation

def pairedOrder (p : Nat) (es : List Nat) : Nat :=
  (es.map (fun e => p^e * p^e)).prod

theorem paired_square (p : Nat) (es : List Nat) :
    pairedOrder p es = (p^es.sum)^2 := by
  induction es with
  | nil => simp [pairedOrder]
  | cons e es ih =>
    unfold pairedOrder at *
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, Nat.pow_add,
      Nat.pow_two]
    ac_rfl

theorem bounded_tail (es : List Nat) (n b : Nat)
    (bound : ∀ e ∈ es, e ≤ n+b) :
    es.sum ≤ layer n es + b * width n es := by
  induction es with
  | nil => simp [layer,width]
  | cons e es ih =>
    have h := bound e (by simp)
    have h' := ih (fun a ha => bound a (by simp [ha]))
    unfold layer width at *
    by_cases k : n < e <;> simp [k,Nat.mul_add] <;> omega

theorem no_upper_from_growth (n k : Nat) :
    layer n [n+1+k] = n ∧ layer (n+1) [n+1+k] = n+1 ∧
    k < [n+1+k].sum := by
  simp [layer]
  omega

theorem defect_reconstruction (sel image loss comp tor excess : Int)
    (exactIndex : sel - image = loss + excess) :
    comp - 2*tor + excess = comp - 2*tor + sel - image - loss := by omega

theorem sharp_square_window (m x : Nat) (h : m*m ≤ x*x)
    (h' : x*x < (m+1)*(m+1)) : x = m := by
  have lower : m ≤ x := by
    apply Classical.byContradiction
    intro h0
    exact (Nat.not_lt_of_ge h) (Nat.mul_self_lt_mul_self (by omega))
  have upper : x < m+1 := by
    apply Classical.byContradiction
    intro h0
    exact (Nat.not_le_of_gt h') (Nat.mul_le_mul (by omega) (by omega))
  omega

end Valuation
