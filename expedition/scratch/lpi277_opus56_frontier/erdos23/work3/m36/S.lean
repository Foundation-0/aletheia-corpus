import G
namespace Erdos23E2E
--BEGIN

/-! ## The blow-up of the seven-cycle -/

/-- `g 0 + ... + g (n - 1)`. -/
def tsum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => g 0 + tsum (fun k => g (k + 1)) n

theorem lsum_finRange (n : Nat) : ∀ g : Nat → Int, lsum (List.finRange n) (fun u => g u.val) = tsum g n := by
  induction n with
  | zero => intro g; rfl
  | succ n ih =>
    intro g
    rw [List.finRange_succ]
    simp only [lsum, lsum_map, tsum, Fin.val_succ, ← ih]
    rfl

/-- Every residue class modulo 7 has `m` members below `7 * m`. -/
theorem class_size (i : Nat) (hi : i < 7) (m : Nat) :
    (lsum (List.finRange (7 * m)) fun u => if u.val % 7 = i then 1 else 0) = (m : Int) := by
  rw [lsum_finRange (7 * m) fun k => if k % 7 = i then 1 else 0]
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : 7 * (m + 1) = 7 * m + 7 := by omega
    rw [e]
    simp only [tsum]
    have p : (fun k : Nat => if (k + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 7 = i then (1 : Int) else 0)
        = fun k => if k % 7 = i then 1 else 0 := by
      funext k
      have : (k + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 7 = k % 7 := by omega
      rw [this]
    rw [p, ih]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> subst h <;> simp <;> omega

/-- Monochromatic pairs between two classes of size `m` with `x` and `y` members on the first side. -/
def mm (m x y : Int) : Int := x * y + (m - x) * (m - y)

/-- A path of three edges is at least as costly as a direct edge between its ends. -/
theorem mm_path {m x y z w : Int} (hm : 0 < m) (x0 : 0 ≤ x) (x1 : x ≤ m) (y0 : 0 ≤ y) (y1 : y ≤ m)
    (z0 : 0 ≤ z) (z1 : z ≤ m) (w0 : 0 ≤ w) (w1 : w ≤ m) : mm m x w ≤ mm m x y + mm m y z + mm m z w := by
  have e : (m * m) * (mm m x y + mm m y z + mm m z w - mm m x w)
      = 2 * (m * (x * y * z) + x * y * ((m - z) * (m - w)) + x * (m - y) * ((m - z) * (m - w))
        + m * ((m - x) * (m - y) * (m - z)) + (m - x) * (m - y) * (z * w) + (m - x) * y * (z * w)) := by
    unfold mm; grind
  have x2 : 0 ≤ m - x := by omega
  have y2 : 0 ≤ m - y := by omega
  have z2 : 0 ≤ m - z := by omega
  have w2 : 0 ≤ m - w := by omega
  have k : ∀ {a b : Int}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b := Int.mul_nonneg
  have h : 0 ≤ (m * m) * (mm m x y + mm m y z + mm m z w - mm m x w) := by
    rw [e]
    have a1 := k (Int.le_of_lt hm) (k (k x0 y0) z0)
    have a2 := k (k x0 y0) (k z2 w2)
    have a3 := k (k x0 y2) (k z2 w2)
    have a4 := k (Int.le_of_lt hm) (k (k x2 y2) z2)
    have a5 := k (k x2 y2) (k z0 w0)
    have a6 := k (k x2 y0) (k z0 w0)
    omega
  have := Int.nonneg_of_mul_nonneg_right h (Int.mul_pos hm hm)
  omega

theorem mm_triangle {m x y z : Int} (hm : 0 < m) (x0 : 0 ≤ x) (x1 : x ≤ m) (y0 : 0 ≤ y) (y1 : y ≤ m)
    (z0 : 0 ≤ z) (z1 : z ≤ m) : m * m ≤ mm m x y + mm m y z + mm m z x := by
  have e : m * (mm m x y + mm m y z + mm m z x - m * m)
      = 2 * (x * y * z + (m - x) * (m - y) * (m - z)) := by unfold mm; grind
  have k : ∀ {a b : Int}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b := Int.mul_nonneg
  have h : 0 ≤ m * (mm m x y + mm m y z + mm m z x - m * m) := by
    rw [e]
    have a1 := k (k x0 y0) z0
    have a2 := k (k (show 0 ≤ m - x by omega) (show 0 ≤ m - y by omega)) (show 0 ≤ m - z by omega)
    omega
  have := Int.nonneg_of_mul_nonneg_right h hm
  omega

/-- Number of members of class `i` coloured `b`. -/
def cls {m : Nat} (S : Fin (7 * m) → Bool) (i : Nat) (b : Bool) (u : Fin (7 * m)) : Int :=
  if u.val % 7 = i ∧ S u = b then 1 else 0

theorem lsum_prod {α β : Type} (l : List α) (k : List β) (f : α → Int) (g : β → Int) :
    (lsum l fun a => lsum k fun b => f a * g b) = lsum l f * lsum k g := by
  have h : ∀ a, lsum k (fun b => f a * g b) = lsum k g * f a := fun a => by rw [lsum_mul, Int.mul_comm]
  rw [lsum_ext l _ _ h, lsum_mul, Int.mul_comm]

/-- Contribution of the pairs from class `i` to class `j`. -/
def link {m : Nat} (S : Fin (7 * m) → Bool) (i j : Nat) (u v : Fin (7 * m)) : Int :=
  cls S i true u * cls S j true v + cls S i false u * cls S j false v

theorem c7_pair {m : Nat} (S : Fin (7 * m) → Bool) (u v : Fin (7 * m)) :
    ind (c7Blowup m u v && (S u == S v)) =
      ((link S 0 1 u v + link S 1 0 u v) + (link S 1 2 u v + link S 2 1 u v)
      + (link S 2 3 u v + link S 3 2 u v) + (link S 3 4 u v + link S 4 3 u v)
      + (link S 4 5 u v + link S 5 4 u v) + (link S 5 6 u v + link S 6 5 u v)
      + (link S 6 0 u v + link S 0 6 u v)) := by
  simp only [link, cls, c7Blowup]
  have hu : u.val % 7 < 7 := Nat.mod_lt _ (by omega)
  have hv : v.val % 7 < 7 := Nat.mod_lt _ (by omega)
  generalize u.val % 7 = i at *
  generalize v.val % 7 = j at *
  generalize S u = p
  generalize S v = q
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hi with h | h | h | h | h | h | h <;> subst h <;>
    rcases hj with h | h | h | h | h | h | h <;> subst h <;> cases p <;> cases q <;> rfl

theorem c7_total {m : Nat} (hm : 0 < m) (S : Fin (7 * m) → Bool) :
    2 * ((m : Int) * m) ≤ lsum (List.finRange (7 * m)) fun u => lsum (List.finRange (7 * m)) fun v =>
      ind (c7Blowup m u v && (S u == S v)) := by
  let l := List.finRange (7 * m)
  let p : Nat → Int := fun i => lsum l (cls S i true)
  have hq : ∀ i, i < 7 → lsum l (cls S i false) = m - p i := by
    intro i hi
    have := class_size i hi m
    have e : (lsum l fun u => if u.val % 7 = i then (1 : Int) else 0) = p i + lsum l (cls S i false) := by
      show _ = lsum l (cls S i true) + _
      rw [← lsum_add]
      apply lsum_ext; intro u
      unfold cls
      by_cases h : u.val % 7 = i <;> cases S u <;> simp [h]
    have e' : (lsum l fun u => if u.val % 7 = i then (1 : Int) else 0) = m := this
    omega
  have hnn : ∀ i b, 0 ≤ lsum l (cls S i b) := fun i b => lsum_nonneg _ _ fun u => by
    unfold cls; split <;> omega
  have hp0 : ∀ i, 0 ≤ p i := fun i => hnn i true
  have hp1 : ∀ i, i < 7 → p i ≤ m := fun i hi => by
    have := hnn i false; rw [hq i hi] at this; omega
  have hl : ∀ i j, i < 7 → j < 7 → (lsum l fun u => lsum l fun v => link S i j u v) = mm m (p i) (p j) := by
    intro i j hi hj
    unfold link mm
    simp only [lsum_add, lsum_prod, hq i hi, hq j hj]
    rfl
  have hc : ∀ x y : Int, mm m x y = mm m y x := fun x y => by unfold mm; grind
  have e : (lsum l fun u => lsum l fun v => ind (c7Blowup m u v && (S u == S v)))
      = 2 * (mm m (p 0) (p 1) + mm m (p 1) (p 2) + mm m (p 2) (p 3) + mm m (p 3) (p 4)
        + mm m (p 4) (p 5) + mm m (p 5) (p 6) + mm m (p 6) (p 0)) := by
    simp only [c7_pair, lsum_add]
    rw [hl 0 1, hl 1 0, hl 1 2, hl 2 1, hl 2 3, hl 3 2, hl 3 4, hl 4 3, hl 4 5, hl 5 4, hl 5 6, hl 6 5,
      hl 6 0, hl 0 6] <;> try omega
    rw [hc (p 1) (p 0), hc (p 2) (p 1), hc (p 3) (p 2), hc (p 4) (p 3), hc (p 5) (p 4), hc (p 6) (p 5),
      hc (p 0) (p 6)]
    omega
  have hm' : (0 : Int) < m := by omega
  have s1 := mm_path hm' (hp0 0) (hp1 0 (by omega)) (hp0 1) (hp1 1 (by omega)) (hp0 2) (hp1 2 (by omega))
    (hp0 3) (hp1 3 (by omega))
  have s2 := mm_path hm' (hp0 3) (hp1 3 (by omega)) (hp0 4) (hp1 4 (by omega)) (hp0 5) (hp1 5 (by omega))
    (hp0 6) (hp1 6 (by omega))
  have s3 := mm_triangle hm' (hp0 0) (hp1 0 (by omega)) (hp0 3) (hp1 3 (by omega)) (hp0 6) (hp1 6 (by omega))
  show _ ≤ (lsum l fun u => lsum l fun v => ind (c7Blowup m u v && (S u == S v)))
  rw [e]
  omega
--END
end Erdos23E2E
