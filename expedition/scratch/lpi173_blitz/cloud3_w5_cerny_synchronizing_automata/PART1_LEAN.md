1. **Theorem — Exact reset thresholds under arbitrary forward interval maps and bounded rotations.**
2. Let \(k,d,r\ge1\) and \(n=k+rd\).
3. The state space is \(Q=\mathbb Z/n\mathbb Z\), represented by \(0,\ldots,n-1\).
4. Include every rotation \(a_s(x)=(x+s)\bmod n\), where \(0\le s\le d\).
5. Include every transformation satisfying \(x\le f(x)\le k\) for \(x<k\), fixing \(x\ge k\).
6. Define \(b(x)=\max(x,k)\) and \(m=\lfloor(n-2)/k\rfloor\).
7. **Exact threshold:** \(\displaystyle\boxed{\operatorname{rt}(n,k,d)=1+\left\lfloor\frac{n-2}{k}\right\rfloor\left(1+\frac{n-k}{d}\right)}\).
8. An optimal reset word is \(W=b(a_d^rb)^m\), synchronizing to \(k\).
9. Every reset word requires at least \(m+1\) interval letters.
10. Every reset word requires total rotation displacement at least \(m(n-k)\).
11. The trajectory invariant is \(G=0\lor\exists t:\ G\le tk+\min(q,k),\ t(n-k)+(q-k)_+\le A\).
12. Choosing \(x\equiv y+1-A\pmod n\) forces accumulated interval displacement \(G\ge n-1\).
13. For fixed \(k,d\), the threshold is \(n^2/(kd)+O(n)\).
14. **Novelty candidate:** exact threshold invariance under arbitrary permitted nonmonotone interval maps, extending the \(k=d=1\) Černý benchmark. Publication priority remains unconfirmed.
15. **Verified:** Lean 4.36.0, `Init` only, compiler exit 0, zero proof holes or declared axioms. Standard foundational dependencies are `propext`, `Classical.choice`, `Quot.sound`.

```lean
import Init

abbrev Letter (n k d : Nat) := Fin (d+1) ⊕ (Fin n → Fin (k+1))
variable {n k d : Nat}

def step (c : Letter n k d) (x : Fin n) : Fin n :=
  let j := match c with
    | .inl s => s.val
    | .inr f => min (k-x.val) (f x).val
  ⟨(x.val+j)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

-- The head is applied last.
def run : List (Letter n k d) → Fin n → Fin n
  | [], x => x
  | c::w, x => step c (run w x)

def reset (w : List (Letter n k d)) :=
  ∃ y, ∀ x, run w x = y

def dist : List (Letter n k d) → Nat
  | [] => 0
  | .inl s::w => dist w + s.val
  | .inr _::w => dist w

def gates : List (Letter n k d) → Nat
  | [] => 0
  | .inl _::w => gates w
  | .inr _::w => gates w + 1

theorem cost (w : List (Letter n k d)) :
    dist w + gates w*d ≤ w.length*d := by
  induction w with
  | nil => simp [dist, gates]
  | cons c w ih =>
    cases c <;> simp only [dist, gates, List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega

def budget (n k a g q : Nat) : Prop :=
  g = 0 ∨ ∃ t : Nat, g ≤ t*k + min q k ∧ t*(n-k) + (q-k) ≤ a

theorem track (hk : k < n) (hd : d ≤ n-k)
    (w : List (Letter n k d)) (x : Fin n) :
    ∃ g, (run w x).val = (x.val + dist w + g)%n ∧
      g ≤ gates w*k ∧ budget n k (dist w) g (run w x).val := by
  induction w with
  | nil => exact ⟨0, (Nat.mod_eq_of_lt x.isLt).symm, Nat.zero_le _, Or.inl rfl⟩
  | cons c w ih =>
    obtain ⟨g,e,b,u⟩ := ih
    let q := (run w x).val
    have hq : q < n := (run w x).isLt
    change q = _ at e
    change budget n k _ _ q at u
    cases c with
    | inl s =>
      refine ⟨g, ?_, b, ?_⟩
      · change (q+s.val)%n = (x.val+(dist w+s.val)+g)%n
        rw [e, Nat.mod_add_mod, show x.val+dist w+g+s.val = x.val+(dist w+s.val)+g by omega]
      · change budget n k (dist w+s.val) g ((q+s.val)%n)
        rcases u with z | ⟨t,h,j⟩
        · exact Or.inl z
        right
        by_cases l : q+s.val < n
        · rw [Nat.mod_eq_of_lt l]
          exact ⟨t, by omega, by omega⟩
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          refine ⟨t+1, ?_, ?_⟩ <;> rw [Nat.succ_mul] <;> omega
    | inr f =>
      let v := min (k-q) (f (run w x)).val
      have hv : v ≤ k-q := Nat.min_le_left _ _
      refine ⟨g+v, ?_, ?_, ?_⟩
      · change (q+v)%n = (x.val+dist w+(g+v))%n
        rw [e, Nat.mod_add_mod, Nat.add_assoc]
      · rw [gates, Nat.succ_mul]
        omega
      · change budget n k (dist w) (g+v) ((q+v)%n)
        rw [Nat.mod_eq_of_lt (by omega)]
        rcases u with z | ⟨t,h,j⟩
        · by_cases a : v = 0
          · exact Or.inl (by omega)
          · exact Or.inr ⟨0, by simp only [Nat.zero_mul]; omega, by simp only [Nat.zero_mul]; omega⟩
        · exact Or.inr ⟨t, by omega, by omega⟩

theorem lower (hk : k < n) (hp : 0 < k) (hd : 0 < d)
    (r : Nat) (hr : r*d = n-k) (hs : d ≤ n-k)
    (w : List (Letter n k d)) (hw : reset w) :
    (n-2)/k * (r+1) + 1 ≤ w.length := by
  obtain ⟨y,hy⟩ := hw
  have hn : 0 < n := by omega
  let a := dist w
  let x : Fin n := ⟨(y.val+1+(n-a%n))%n, Nat.mod_lt _ hn⟩
  obtain ⟨g,e,b,u⟩ := track hk hs w x
  rw [hy] at e
  have h : n-1 ≤ g := by
    change y.val = ((y.val+1+(n-a%n))%n+a+g)%n at e
    rw [← Nat.mod_add_mod _ n g, Nat.mod_add_mod _ n a, ← Nat.add_mod_mod (y.val+1+(n-a%n)) a n, Nat.add_assoc (y.val+1),
        Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt a hn)), Nat.mod_add_mod,
        Nat.add_right_comm (y.val+1) n g, Nat.add_mod_right] at e
    apply Classical.byContradiction
    intro bad
    by_cases l : y.val+1+g < n
    · rw [Nat.mod_eq_of_lt l] at e
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
      omega
  let m := (n-2)/k
  have hm : m*k ≤ n-2 := Nat.div_mul_le_self _ _
  have bg : m+1 ≤ gates w := by
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul_right k (show gates w ≤ m by omega)
    omega
  rcases u with z | ⟨t,hg,ha⟩
  · omega
  have ht : m ≤ t := by
    apply Classical.byContradiction
    intro bad
    have p := Nat.mul_le_mul_right k (show t+1 ≤ m by omega)
    rw [Nat.succ_mul] at p
    omega
  have v := Nat.mul_le_mul_right (n-k) ht
  have j := Nat.mul_le_mul_right d bg
  have c := cost w
  change m*(r+1)+1 ≤ _
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [Nat.mul_add m, Nat.mul_one, Nat.add_assoc, Nat.add_mul, Nat.mul_assoc m r, hr]
  omega

def word (n k d r : Nat) : Nat → List (Letter n k d)
  | 0 => [.inr (fun _ => ⟨k, Nat.lt_succ_self k⟩)]
  | m+1 => word n k d r m ++ List.replicate r (.inl ⟨d, Nat.lt_succ_self d⟩)
      ++ [.inr (fun _ => ⟨k, Nat.lt_succ_self k⟩)]

theorem app (v w : List (Letter n k d)) (x : Fin n) :
    run (v++w) x = run v (run w x) := by
  induction v <;> simp_all [run]

theorem spin (x : Fin n) (r : Nat) :
    (run (k:=k) (List.replicate r (.inl (⟨d, Nat.lt_succ_self d⟩ : Fin (d+1)))) x).val =
      (x.val+r*d)%n := by
  induction r with
  | zero => simp [run, Nat.mod_eq_of_lt x.isLt]
  | succ r ih =>
    rw [List.replicate_succ, run]
    simp only [step, ih, Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc]

theorem win (hk : k < n) (r : Nat) (hr : r*d = n-k)
    (m : Nat) (x : Fin n) (h : x.val ≤ m*k+k) :
    (run (word n k d r m) x).val = k := by
  have fold (z : Fin n) :
      (run (word n k d r 0) z).val = max k z.val := by
    change (z.val + min (k-z.val) k)%n = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  induction m generalizing x with
  | zero =>
    rw [fold]
    simp only [Nat.zero_mul] at h
    omega
  | succ m ih =>
    rw [word, app, app]
    apply ih
    rw [spin]
    change ((run (word n k d r 0) x).val+r*d)%n ≤ _
    rw [fold, hr, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.succ_mul] at h
    omega

theorem threshold (hk : k < n) (hp : 0 < k) (hd : 0 < d)
    (r : Nat) (hr : r*d = n-k) :
    let m := (n-2)/k
    reset (word n k d r m) ∧ (word n k d r m).length = m*(r+1)+1 ∧
    ∀ w : List (Letter n k d), reset w → m*(r+1)+1 ≤ w.length := by
  dsimp only
  refine ⟨⟨⟨k,hk⟩, fun x => Fin.ext (win hk r hr _ x ?_)⟩, ?_, ?_⟩
  · have := Nat.lt_div_mul_add (a:=n-2) hp
    omega
  · generalize (n-2)/k = m
    induction m with
    | zero => simp [word]
    | succ m ih => simp only [word, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil, ih, Nat.succ_mul]; omega
  · apply lower hk hp hd r hr
    have : 1 ≤ r := by
      cases r with
      | zero => rw [Nat.zero_mul] at hr; omega
      | succ => omega
    have := Nat.mul_le_mul_right d this
    omega
```