1. **Erdős #1157 — exact three-edge extremal thresholds.**
2. Let \(P(v,w,u)\) be the maximum number of distinct \(w\)-sets on \(v\) points with triple intersections of size at most \(u\).
3. Complementation gives \(P(v,w,u)=\operatorname{ex}_{v-w}(v,\mathcal F(v-u-1,3;v-w))\).
4. Define \(L(b,w,u)=\left\lfloor((b-1)(b-2)u+2w)/4\right\rfloor\).
5. **General bound:** \(12v\ge b(5w-L(b,w,u))\).
6. For every integer \(t\ge0\), put \(w=10+15t,\ u=1+t\).
7. \(P(v,w,u)=6\) whenever \(20+35t\le v\le22+35t\).
8. \(P(v,w,u)=7\) whenever \(23+35t\le v\le23+38t\).
9. \(P(v,w,u)\ge8\) whenever \(v\ge24+38t\).
10. Equality holds in line 9 when \(24v<558+963t+9(t\bmod2)\).
11. **Exact minimum orders:** \(V_7(t)=23+35t,\quad V_8(t)=24+38t\).
12. In particular, \(P(22,10,1)=6,\ P(23,10,1)=7,\ P(24,10,1)\ge9\).
13. Both exclusions strengthen the published [generalised second Johnson bound](https://arxiv.org/abs/2410.22607).
14. These are candidate original threshold theorems. Priority remains unconfirmed and unrestricted #1157 remains open.
15. No disk file was present. The complete retained source below passed Lean 4.28.0-pre WebAssembly elaboration. Native 4.36.0 verification remains outstanding.

```lean
import Init

namespace ThreeEdges

abbrev L := List Nat

def S : L → (Nat → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + S l f

theorem addS (l : L) (f g : Nat → Nat) :
    S l (fun x => f x + g x) = S l f + S l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [S] at *
    omega

theorem mulS (l : L) (c : Nat) (f : Nat → Nat) :
    S l (fun x => c * f x) = c * S l f := by
  induction l with
  | nil => exact (Nat.mul_zero c).symm
  | cons a l ih =>
    simp only [S, Nat.mul_add] at *
    rw [ih]

theorem constS (l : L) (c : Nat) :
    S l (fun _ => c) = l.length * c := by
  induction l with
  | nil => exact (Nat.zero_mul c).symm
  | cons a l ih =>
    simp only [S, List.length_cons,
      Nat.succ_mul] at *
    omega

theorem monoS (l : L) (f g : Nat → Nat)
    (h : ∀ a ∈ l, f a ≤ g a) : S l f ≤ S l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    exact Nat.add_le_add (h a (by simp))
      (ih (fun y hy => h y (List.mem_cons_of_mem a hy)))

theorem swapS (l m : L) (f : Nat → Nat → Nat) :
    S l (fun x => S m (f x)) = S m (fun y => S l (fun x => f x y)) := by
  induction l with
  | nil =>
    change 0 = S m (fun _ => 0)
    rw [constS, Nat.mul_zero]
  | cons a l ih =>
    change S m (f a) + S l (fun x => S m (f x)) =
      S m (fun y => f a y + S l (fun x => f x y))
    rw [addS, ih]

theorem eraseS (l : L) (a : Nat) (ha : a ∈ l) (f : Nat → Nat) :
    S (l.erase a) f + f a = S l f := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    by_cases e : b = a
    · subst b
      rw [List.erase_cons_head]
      exact Nat.add_comm _ _
    · have h : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm e)
      have t := ih h
      simp only [List.erase_cons, beq_iff_eq, e, if_false, S] at t ⊢
      omega

def hit (i x : Nat) := x / (2 ^ i) % 2
def deg (r : L) (x : Nat) := S r (fun i => hit i x)
def cost (d : Nat) := (d - 1) * (d - 2)
def fee (d : Nat) := (cost d + 2) / 4

def Good (r xs : L) (k u : Nat) : Prop :=
  ∀ i ∈ r, S xs (hit i) = k ∧
    ∀ j ∈ r.erase i, ∀ h ∈ (r.erase i).erase j,
      S xs (fun x => hit i x * (hit j x * hit h x)) ≤ u

theorem binary (i x : Nat) : hit i x = 0 ∨ hit i x = 1 := by
  unfold hit
  omega

theorem point (d : Nat) : 5 * d ≤ 12 + fee d * d := by
  by_cases h : d < 6
  · have e : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases e with e|e|e|e|e|e <;> subst d <;> decide
  · have t : 5 * 4 ≤ cost d :=
      Nat.mul_le_mul (by omega : 5 ≤ d - 1) (by omega : 4 ≤ d - 2)
    have w : 5 ≤ fee d := by unfold fee; omega
    exact Nat.le_trans (Nat.mul_le_mul_right d w) (Nat.le_add_left _ _)

theorem pairs (l : L) (x : Nat) :
    S l (fun j => hit j x * deg (l.erase j) x) =
      (deg l x - 1) * deg l x := by
  have e : ∀ j ∈ l, hit j x * deg (l.erase j) x =
      (deg l x - 1) * hit j x := by
    intro j hj
    have t : deg (l.erase j) x + hit j x = deg l x :=
      eraseS l j hj (fun i => hit i x)
    rcases binary j x with z|z
    · simp [z]
    · rw [z] at t ⊢
      rw [Nat.one_mul, Nat.mul_one]
      omega
  rw [← show S l (fun j => (deg l x - 1) * hit j x) =
        (deg l x - 1) * deg l x from mulS l _ (fun j => hit j x)]
  exact Nat.le_antisymm (monoS _ _ _ (fun j h => Nat.le_of_eq (e j h)))
    (monoS _ _ _ (fun j h => Nat.le_of_eq (e j h).symm))

theorem link (r xs : L) (i : Nat) (hi : i ∈ r) :
    S xs (fun x => cost (deg r x) * hit i x) =
    S (r.erase i) (fun j => S ((r.erase i).erase j) (fun h =>
      S xs (fun x => hit i x * (hit j x * hit h x)))) := by
  symm
  have flip (j : Nat) := swapS ((r.erase i).erase j) xs
    (fun h x => hit i x * (hit j x * hit h x))
  simp only [flip]
  rw [swapS (r.erase i) xs]
  have e : ∀ x, S (r.erase i) (fun j => S ((r.erase i).erase j)
      (fun h => hit i x * (hit j x * hit h x))) = cost (deg r x) * hit i x := by
    intro x
    simp only [mulS]
    change hit i x * S (r.erase i) (fun j => hit j x * deg ((r.erase i).erase j) x)
      = cost (deg r x) * hit i x
    rw [pairs]
    have t : deg (r.erase i) x + hit i x = deg r x :=
      eraseS r i hi (fun j => hit j x)
    rcases binary i x with z|z
    · simp [z]
    · rw [z] at t ⊢
      have a : deg (r.erase i) x = deg r x - 1 := by omega
      have b : deg (r.erase i) x - 1 = deg r x - 2 := by omega
      rw [Nat.one_mul, Nat.mul_one, b, a, Nat.mul_comm]
      rfl
  exact congrArg (S xs) (funext e)

def budget (b k u : Nat) := (cost b * u + 2 * k) / 4

theorem row {r xs : L} {k u : Nat} (g : Good r xs k u)
    (i : Nat) (hi : i ∈ r) :
    S xs (fun x => fee (deg r x) * hit i x) ≤ budget r.length k u := by
  have cap : S xs (fun x => cost (deg r x) * hit i x) ≤ cost r.length * u := by
    rw [link r xs i hi]
    have e : cost r.length * u =
        S (r.erase i) (fun _ => (r.length - 2) * u) := by
      rw [constS, List.length_erase_of_mem hi, ← Nat.mul_assoc]
      rfl
    rw [e]
    apply monoS
    intro j hj
    have a := monoS ((r.erase i).erase j)
      (fun h => S xs (fun x => hit i x * (hit j x * hit h x)))
      (fun _ => u) ((g i hi).2 j hj)
    rw [constS, List.length_erase_of_mem hj,
        List.length_erase_of_mem hi] at a
    exact a
  have p := monoS xs
    (fun x => 4 * (fee (deg r x) * hit i x))
    (fun x => cost (deg r x) * hit i x + 2 * hit i x)
    (by
      intro x _
      change 4 * (fee (deg r x) * hit i x) ≤ cost (deg r x) * hit i x + 2 * hit i x
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by unfold fee; omega))
  rw [mulS, addS, mulS xs 2 (hit i), (g i hi).1] at p
  unfold budget
  omega

theorem bound {r xs : L} {k u : Nat} (g : Good r xs k u) :
    5 * (r.length * k) ≤ xs.length * 12 + r.length * budget r.length k u := by
  have a := monoS xs (fun x => 5 * deg r x)
    (fun x => 12 + fee (deg r x) * deg r x) (fun x _ => point _)
  rw [mulS, addS, constS] at a
  have h : r.length * k ≤ S xs (deg r) := by
    unfold deg
    rw [swapS, ← constS r k]
    exact monoS _ _ _ (fun i hi => Nat.le_of_eq (g i hi).1.symm)
  have t := monoS r (fun i => S xs (fun x => fee (deg r x) * hit i x))
    (fun _ => budget r.length k u) (row g)
  rw [swapS, constS] at t
  simp only [mulS] at t
  exact Nat.le_trans (Nat.mul_le_mul_left 5 h)
    (Nat.le_trans a (Nat.add_le_add_left t _))

def Realises (v b k u : Nat) (xs : L) : Prop :=
  xs.length = v ∧ Good (List.range b) xs k u ∧
    ∀ i ∈ List.range b, ∀ j ∈ (List.range b).erase i,
      ∃ x ∈ xs, hit i x ≠ hit j x

def Opt (v b k u : Nat) : Prop :=
  (∃ xs, Realises v b k u xs) ∧ ∀ m xs, Realises v m k u xs → m ≤ b

theorem upper {v b k u : Nat}
    (e : v * 12 + (b + 1) * budget (b + 1) k u < 5 * ((b + 1) * k))
    (m : Nat) (xs : L) (p : Realises v m k u xs) : m ≤ b := by
  by_cases h : b + 1 ≤ m
  · have s := List.range_sublist.mpr h
    have a : Good (List.range (b + 1)) xs k u := by
      intro i hi
      have t := p.2.1 i (s.subset hi)
      exact ⟨t.1, fun j hj z hz =>
        t.2 j ((s.erase i).subset hj) z (((s.erase i).erase j).subset hz)⟩
    have t := bound a
    rw [List.length_range, p.1] at t
    exact False.elim ((Nat.not_le_of_gt e) t)
  · omega

theorem appendS (xs ys : L) (f : Nat → Nat) :
    S (xs ++ ys) f = S xs f + S ys f := by
  induction xs with
  | nil => simp [S]
  | cons a l ih => simp [S, ih, Nat.add_assoc]

theorem extend {v b k u w d h : Nat} {xs ys : L}
    (p : Realises v b k u xs) (len : ys.length = w)
    (q : Good (List.range b) ys d h) :
    Realises (v+w) b (k+d) (u+h) (xs ++ ys) := by
  refine ⟨by rw [List.length_append, p.1, len], ?_, ?_⟩
  · intro i hi
    have a := p.2.1 i hi
    have c := q i hi
    refine ⟨by rw [appendS, a.1, c.1], ?_⟩
    intro j hj z hz
    rw [appendS]
    exact Nat.add_le_add (a.2 j hj z hz) (c.2 j hj z hz)
  · intro i hi j hj
    obtain ⟨x, hx, he⟩ := p.2.2 i hi j hj
    exact ⟨x, List.mem_append.mpr (.inl hx), he⟩

theorem build {a b c : Nat} {xs ys : L}
    (p : Realises a b 10 1 xs) (len : ys.length = c)
    (q : Good (List.range b) ys 15 1)
    (t v : Nat) (hv : a + c*t ≤ v) :
    ∃ l, Realises v b (10+15*t) (t+1) l := by
  have base (n : Nat) : ∃ l, Realises (a+c*n) b (10+15*n) (n+1) l := by
    induction n with
    | zero => exact ⟨xs, by simpa using p⟩
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨l ++ ys, by simpa only [Nat.mul_succ, Nat.add_assoc] using extend hl len q⟩
  have pad (n : Nat) : ∃ l, Realises (a+c*t+n) b (10+15*t) (t+1) l := by
    induction n with
    | zero => exact base t
    | succ n ih =>
      obtain ⟨l, hl⟩ := ih
      have z : Good (List.range b) [0] 0 0 := by
        intro i _
        constructor
        · simp [S, hit]
        · intro j _ w _
          simp [S, hit]
      have step := extend hl (show ([0] : L).length = 1 from rfl) z
      exact ⟨l ++ [0], step⟩
  have g := pad (v - (a+c*t))
  rwa [Nat.add_sub_of_le hv] at g

def A : L := [7,11,19,35,13,21,37,25,41,49,14,22,38,26,42,50,28,44,52,56]
def B : L := [21,37,69,25,41,73,49,81,97,22,38,70,26,42,74,50,82,98,44,76,84,56,15]
def C : L := [23,46,92,113,139,184,197,226,13,26,52,67,104,134,161,208,
  25,35,50,70,100,140,145,200]
def T : L := [7,11,19,35,67,13,21,37,69,25,41,73,49,81,97,14,22,38,70,
  26,42,74,50,82,98,28,44,76,52,84,100,56,88,104,112]
def U : L := [85,170,51,204,15,240,67,131,37,133,25,41,73,137,145,97,161,
  193,22,38,70,134,26,74,82,146,98,194,28,44,52,148,100,164,56,88,152,104]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem six (t v : Nat) (lo : 20+35*t ≤ v) (hi : v ≤ 22+35*t) :
    Opt v 6 (10+15*t) (t+1) := by
  have p : Realises 20 6 10 1 A := by unfold Realises Good; decide +kernel
  have q : Good (List.range 6) T 15 1 := by unfold Good; decide +kernel
  refine ⟨build p (show T.length = 35 from rfl) q t v lo, upper ?_⟩
  unfold budget cost
  omega

theorem seven (t v : Nat) (lo : 23+35*t ≤ v) (hi : v ≤ 23+38*t) :
    Opt v 7 (10+15*t) (t+1) := by
  have p : Realises 23 7 10 1 B := by unfold Realises Good; decide +kernel
  have q : Good (List.range 7) T 15 1 := by unfold Good; decide +kernel
  refine ⟨build p (show T.length = 35 from rfl) q t v lo, upper ?_⟩
  unfold budget cost
  omega

theorem eightLower (t v : Nat) (lo : 24+38*t ≤ v) :
    ∃ l, Realises v 8 (10+15*t) (t+1) l := by
  have p : Realises 24 8 10 1 C := by unfold Realises Good; decide +kernel
  have q : Good (List.range 8) U 15 1 := by unfold Good; decide +kernel
  exact build p (show U.length = 38 from rfl) q t v lo

theorem eight (t v : Nat) (lo : 24+38*t ≤ v) (hi : 24*v < 558+963*t+9*(t%2)) :
    Opt v 8 (10+15*t) (t+1) := by
  refine ⟨eightLower t v lo, upper ?_⟩
  unfold budget cost
  have par : t = 2*(t/2) ∨ t = 2*(t/2)+1 := by omega
  generalize t/2 = z at par
  rcases par with h|h <;> subst t <;> omega

theorem jump : ∃ l, Realises 24 9 10 1 l := by
  refine ⟨[78,432,149,360,291,216,113,390,170,325,284,195,
           393,54,338,45,228,27,7,73,56,146,448,292], ?_⟩
  unfold Realises Good
  decide +kernel

end ThreeEdges
```