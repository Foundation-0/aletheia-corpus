## 1. Target B — Sharp singleton obstruction for binary Gram completion

**Verification status:** Lean 4.36.0 passed. Three independent Python executions passed. The theorem is an original candidate derived here. Publication-level novelty remains unconfirmed.

1. Consider a binary two-row matrix partitioned into an even number \(k\) of column blocks.
2. Block \(i\) has width \(n_i\) and prescribed row weights \(a_i+x,b_i+y\).
3. The common integer shifts satisfy \(0\le x\le t,\ 0\le y\le u\), where \(t,u\ge1\).
4. Assume \(0\le a_i\le n_i-t,\ 0\le b_i\le n_i-u\).
5. Define \(L(z)=\sum_i|a_i-b_i+z|\).
6. Define \(H(z)=\sum_i(n_i-|n_i-a_i-b_i-z|)\).
7. Put \(\ell=\min_{-u\le z\le t}L(z)\), \(h=\max_{0\le z\le t+u}H(z)\).
8. Put \(E=\max(H(0),H(2))\), \(O=\min(L(-1),L(1))\).
9. **Exact theorem:** Hamming distance \(d\) is realizable precisely when
\[
\boxed{\ell\le d\le h,\quad d\equiv L(0)\pmod2,\quad d\notin(E,O).}
\]
10. Writing \(S=\#\{i:n_i=1\}\), the obstruction satisfies \(O-E\le S\).
11. Consequently the number of missing parity-compatible distances is at most \(\max(0,\lfloor S/2\rfloor-1)\).
12. **Sharpness:** Take \(t=u=1,\ S=2s+e,\ e\in\{0,1\}\), with the explicit family below.
13. Its spectrum is exactly \(2\mathbb Z\cap([2r,4r+2e]\cup[4r+2s+2e,6r+2s+2e])\).
14. Thus the bound is attained for every singleton count, with arbitrarily large nonsingleton parts.
15. Under sign encoding the Gram off-diagonal is \(N-2d\). Odd block counts and higher-row completion remain outside this theorem.

## 2. Complete Lean 4.36.0 source

The four nonnegative multiplicities in `Mat` encode the actual binary column types \(11,10,01,00\). The proof establishes existence in both directions.

```lean
import Init

structure Block where
  n : Int
  a : Int
  b : Int

abbrev DataSet := List Block

def Fits (q : DataSet) (t u : Int) :=
  ∀ c ∈ q, 0 ≤ c.a ∧ c.a+t ≤ c.n ∧ 0 ≤ c.b ∧ c.b+u ≤ c.n

def Mat : DataSet → Int → Int → Int → Prop
  | [], _, _, d => d = 0
  | c::q, x, y, d =>
    ∃ i j k l : Int, 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 0 ≤ l ∧
      i+j+k+l = c.n ∧ i+j = c.a+x ∧ i+k = c.b+y ∧ Mat q x y (d-j-k)

def L : DataSet → Int → Int
  | [], _ => 0
  | c::q, z => max (c.a-c.b+z) (c.b-c.a-z) + L q z

def H : DataSet → Int → Int
  | [], _ => 0
  | c::q, z => min (c.a+c.b+z) (2*c.n-c.a-c.b-z) + H q z

def S (q : DataSet) : Int := (q.filter fun c => c.n == 1).length

theorem bounds (q : DataSet) (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (f : Fits q x y) :
    L q (x-y) ≤ H q (x+y) ∧ H q (x+y) % 2 = L q (x-y) % 2 ∧
    ∀ d, Mat q x y d ↔
      L q (x-y) ≤ d ∧ d ≤ H q (x+y) ∧ d%2 = L q (x-y)%2 := by
  induction q with
  | nil => simp [L,H,Mat]; omega
  | cons c q ih =>
    obtain ⟨a,b,e,g⟩ := f c (by simp)
    obtain ⟨p,r,w⟩ := ih (fun v h => f v (by simp [h]))
    simp only [L,H,Mat,w,Int.max_def,Int.min_def]
    refine ⟨by omega, by omega, fun d => ⟨?_, ?_⟩⟩
    · rintro ⟨i,j,k,l,h⟩
      omega
    · intro h
      let i := max 0 (max (c.a+x+c.b+y-c.n)
        ((c.a+x+c.b+y+(L q (x-y))-d)/2))
      refine ⟨i,c.a+x-i,c.b+y-i,c.n-(c.a+x)-(c.b+y)+i,?_⟩
      unfold i
      simp only [Int.max_def]
      omega

theorem par (q : DataSet) (z : Int) :
    L q z % 2 = (L q 0 + (q.length : Int)*z)%2 := by
  induction q with
  | nil => simp [L]
  | cons c q ih =>
    simp only [L,List.length_cons,Int.natCast_add,Int.add_mul,
      Int.natCast_one,Int.one_mul,Int.max_def]
    omega

theorem bridge (q : DataSet) (f : Fits q 1 1) :
    L q 0 ≤ H q 1 ∧
    L q 1 + L q (-1) ≤ H q 0 + H q 2 + 2*S q ∧
    (0 < S q → ∃ c ∈ q, c.n = 1) := by
  induction q with
  | nil => simp [L,H,S]
  | cons c q ih =>
    obtain ⟨a,b,e,g⟩ := f c (by simp)
    obtain ⟨p,r,w⟩ := ih (fun v h => f v (by simp [h]))
    have eq : S (c::q) = (if c.n = 1 then 1 else 0) + S q := by
      by_cases h : c.n = 1 <;> simp [S,h,Int.add_comm]
    rw [eq]
    refine ⟨?_,?_,?_⟩
    · simp only [L,H,Int.max_def,Int.min_def]; omega
    · simp only [L,H,Int.max_def,Int.min_def]; omega
    · intro h
      by_cases j : c.n = 1
      · exact ⟨c,by simp,j⟩
      obtain ⟨v,m,n⟩ := w (by omega)
      exact ⟨v,by simp [m],n⟩

theorem descend (P : Int → Prop) (m : Int)
    (step : ∀ s, 2 ≤ s → s ≤ m → (P s ↔ P (s-2)))
    (s : Int) (a : 0 ≤ s) (b : s ≤ m) : P s ↔ P (s%2) := by
  generalize h : s.toNat = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases i : 2 ≤ s
    · rw [step s i b,ih (s-2).toNat (by omega) (s-2) (by omega) (by omega) rfl,
          show (s-2)%2 = s%2 by omega]
    · conv => rhs; rw [show s%2 = s by omega]

def Realized (q : DataSet) (t u d : Int) :=
  ∃ x y, 0 ≤ x ∧ x ≤ t ∧ 0 ≤ y ∧ y ≤ u ∧ Mat q x y d

def Inside (q : DataSet) (t u d : Int) :=
  d%2 = L q 0%2 ∧ (∃ z, -u ≤ z ∧ z ≤ t ∧ L q z ≤ d) ∧
    (∃ z, 0 ≤ z ∧ z ≤ t+u ∧ d ≤ H q z)

def E (q : DataSet) := max (H q 0) (H q 2)
def O (q : DataSet) := min (L q 1) (L q (-1))

theorem classify (q : DataSet) (t u d : Int)
    (ht : 1 ≤ t) (hu : 1 ≤ u) (f : Fits q t u) (ev : (q.length : Int)%2 = 0) :
    (Realized q t u d ↔ Inside q t u d ∧ (d ≤ E q ∨ O q ≤ d)) ∧
    O q - E q ≤ S q ∧ E q%2 = L q 0%2 ∧ O q%2 = L q 0%2 := by
  have fp : ∀ x y, x ≤ t → y ≤ u → Fits q x y := by
    intro x y a b c h
    specialize f c h
    omega
  obtain ⟨join,cap,small⟩ := bridge q (fp 1 1 ht hu)
  have pl (z : Int) : L q z%2 = L q 0%2 := by
    have m : ((q.length : Int)*z)%2 = 0 := by rw [Int.mul_emod,ev]; simp
    rw [par q z]
    omega
  have b0 := bounds q 0 0 (by decide) (by decide) (fp 0 0 (by omega) (by omega))
  have b2 := bounds q 1 1 (by decide) (by decide) (fp 1 1 ht hu)
  have aux : O q - E q ≤ S q ∧ E q%2 = L q 0%2 ∧ O q%2 = L q 0%2 := by
    have := pl 1
    have h := pl (-1)
    simp only [E,O,Int.max_def,Int.min_def]
    have c0 : H q 0%2 = L q 0%2 := b0.2.1
    have c2 : H q 2%2 = L q 0%2 := b2.2.1
    split <;> split <;> omega
  clear b0 b2 cap
  refine ⟨⟨?_,?_⟩,aux⟩
  · rintro ⟨x,y,a,b,c,e,w⟩
    obtain ⟨l,r,p⟩ := (bounds q x y a c (fp x y b e)).2.2 d |>.mp w
    refine ⟨⟨p.trans (pl _),⟨x-y,by omega,by omega,l⟩,⟨x+y,by omega,by omega,r⟩⟩,?_⟩
    by_cases h : 0 < S q
    · obtain ⟨v,m,n⟩ := small h
      specialize f v m
      simp only [E,O,Int.max_def,Int.min_def]
      have w : x-y = 1 ∨ x-y = -1 ∨ x+y = 0 ∨ x+y = 2 := by omega
      rcases w with w|w|w|w <;> simp only [w] at l r <;> omega
    · omega
  · rintro ⟨⟨p,⟨z,a,b,l⟩,⟨v,c,e,r⟩⟩,outside⟩
    apply Classical.byContradiction
    intro miss
    have cut (x y : Int) (i : 0 ≤ x) (j : x ≤ t) (k : 0 ≤ y) (m : y ≤ u) :
        L q (x-y) ≤ d ↔ H q (x+y) < d := by
      obtain ⟨valid,_,w⟩ := bounds q x y i k (fp x y j m)
      have no : ¬Mat q x y d := fun h => miss ⟨x,y,i,j,k,m,h⟩
      rw [w] at no
      have := pl (x-y)
      omega
    have step (s : Int) (i : 2 ≤ s) (j : s ≤ t+u) :
        H q s < d ↔ H q (s-2) < d := by
      let x := min t (s-1)
      have h : 1 ≤ x ∧ x ≤ t ∧ 1 ≤ s-x ∧ s-x ≤ u := by
        simp only [x,Int.min_def]; omega
      have m := cut x (s-x) (by omega) (by omega) (by omega) (by omega)
      have n := cut (x-1) (s-x-1) (by omega) (by omega) (by omega) (by omega)
      rw [show x+(s-x) = s by omega] at m
      rw [show x-1-(s-x-1) = x-(s-x) by omega,show x-1+(s-x-1) = s-2 by omega] at n
      exact m.symm.trans n
    have side := descend (fun s => H q s < d) (t+u) step
    have w0 : L q 0 ≤ d ↔ H q 0 < d := cut 0 0 (by omega) (by omega) (by omega) (by omega)
    have w1 : L q 1 ≤ d ↔ H q 1 < d := cut 1 0 (by omega) ht (by omega) (by omega)
    have wm : L q (-1) ≤ d ↔ H q 1 < d := cut 0 1 (by omega) (by omega) (by omega) hu
    have w2 : H q 2 < d ↔ H q 0 < d := step 2 (by decide) (by omega)
    have low : H q 0 < d ∨ H q 1 < d := by
      let x := max z 0
      have h : 0 ≤ x ∧ x ≤ t ∧ 0 ≤ x-z ∧ x-z ≤ u := by
        simp only [x,Int.max_def]; omega
      have n := cut x (x-z) h.1 h.2.1 h.2.2.1 h.2.2.2
      rw [show x-(x-z) = z by omega] at n
      have g := (side (x+(x-z)) (by omega) (by omega)).mp (n.mp l)
      rcases show (x+(x-z))%2 = 0 ∨ (x+(x-z))%2 = 1 by omega with i|i
      · rw [i] at g; exact .inl g
      · rw [i] at g; exact .inr g
    have high : d ≤ H q 0 ∨ d ≤ H q 1 := by
      have g := side v c e
      rcases show v%2 = 0 ∨ v%2 = 1 by omega with i|i <;> rw [i] at g <;> omega
    simp only [E,O,Int.max_def,Int.min_def] at outside
    omega

def family : Nat → Nat → Nat → DataSet
  | 0, 0, e => if e = 0 then [] else [⟨1,0,0⟩,⟨2,0,0⟩]
  | 0, s+1, e => ⟨1,0,0⟩ :: ⟨1,0,0⟩ :: family 0 s e
  | r+1, s, e => ⟨2,0,0⟩ :: ⟨2,1,1⟩ :: ⟨2,1,0⟩ :: ⟨2,0,1⟩ :: family r s e

theorem sharp (r s e : Nat) (he : e ≤ 1) (d : Int) :
    let q := family r s e
    S q = 2*s + (e : Int) ∧
    (Realized q 1 1 d ↔ d%2 = 0 ∧
      (2*(r:Int) ≤ d ∧ d ≤ 4*r+2*e ∨ 4*r+2*s+2*e ≤ d ∧ d ≤ 6*r+2*s+2*e)) := by
  have stats : let q := family r s e
      Fits q 1 1 ∧ (q.length : Int)%2 = 0 ∧ S q = 2*(s:Int)+e ∧
      L q 0 = 2*(r:Int) ∧ L q 1 = 4*r+2*s+2*e ∧ L q (-1) = 4*r+2*s+2*e ∧
      H q 0 = 4*r ∧ H q 2 = 4*r+2*e ∧ H q 1 = 6*r+2*s+2*e := by
    induction r with
    | zero =>
      induction s with
      | zero =>
        rcases show e = 0 ∨ e = 1 by omega with h|h <;> subst e <;>
          simp [family,Fits,L,H,S] <;> decide
      | succ s ih =>
        simp [family,Fits,S,L,H,Int.max_def,Int.min_def] at ih ⊢
        exact ⟨ih.1,by omega⟩
    | succ r ih =>
      simp [family,Fits,S,L,H,Int.max_def,Int.min_def] at ih ⊢
      exact ⟨ih.1,by omega⟩
  let q := family r s e
  obtain ⟨f,ev,sz,l,a,b,h,k,m⟩ := stats
  refine ⟨sz,?_⟩
  rw [(classify q 1 1 d (by decide) (by decide) f ev).1]
  unfold Inside E O
  rw [a,b,h,k,l]
  unfold q
  simp only [Int.max_def,Int.min_def]
  constructor
  · rintro ⟨⟨p,⟨z,i,j,w⟩,⟨v,o,t,g⟩⟩,out⟩
    have low : 2*(r:Int) ≤ d := by
      rcases show z = 0 ∨ z = 1 ∨ z = -1 by omega with u|u|u <;> rw [u] at w <;> omega
    rcases show v = 0 ∨ v = 1 ∨ v = 2 by omega with u|u|u <;> rw [u] at g <;> omega
  · intro w
    exact ⟨⟨by omega,⟨0,by decide,by decide,by omega⟩,
      ⟨1,by decide,by decide,by omega⟩⟩,by omega⟩
```

Lean exited successfully with zero errors and warnings. The source introduces no additional axioms. The dependency audit returned only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

## 3. Independent exact Python oracle

The oracle enumerates actual binary words using XOR and population counts, independently computing attainable distances before comparing them with the theorem.

```python
from functools import lru_cache
from itertools import combinations_with_replacement as multisets, product

@lru_cache(None)
def local(n, a, b):
    return {(i ^ j).bit_count() for i in range(1 << n) if i.bit_count() == a
            for j in range(1 << n) if j.bit_count() == b}

def check(q, t, u):
    actual = set()
    for x, y in product(range(t+1), range(u+1)):
        ds = {0}
        for n, a, b in q:
            ds = {v+w for v in ds for w in local(n, a+x, b+y)}
        actual.update(ds)
    def L(z):
        return sum(abs(a-b+z) for n, a, b in q)
    def H(z):
        return sum(n-abs(n-a-b-z) for n, a, b in q)
    lo = min(map(L, range(-u, t+1)))
    hi = max(map(H, range(t+u+1)))
    E, O = max(H(0), H(2)), min(L(-1), L(1))
    s = sum(n == 1 for n, a, b in q)
    hull = set(range(lo, hi+1, 2))
    if actual != {d for d in hull if d <= E or O <= d} or O-E > s:
        raise ValueError((q, t, u, actual, E, O))
    if len(hull-actual) > max(0, s//2-1):
        raise ValueError(q)
    return actual

count = neg = 0
for t, u in product(range(1, 4), repeat=2):
    types = [(n, a, b) for n in range(max(t, u), 5)
             for a in range(n-t+1) for b in range(n-u+1)]
    for k in (2, 4):
        for q in multisets(types, k):
            check(q, t, u)
            count += 1
for r, s, e in product(range(9), range(13), range(2)):
    q = [(2, a, b) for a, b in product(range(2), repeat=2)]*r
    q += [(1, 0, 0)]*(2*s+e) + [(2, 0, 0)]*e
    ds = check(q, 1, 1)
    end = 4*r+2*e
    if ds != set(range(2*r, end+1, 2)) | set(range(end+2*s, end+2*s+2*r+1, 2)):
        raise ValueError((r, s, e))
    for d in range(end+2, end+2*s, 2):
        if d in ds:
            raise ValueError((q, d))
        neg += 1
if neg < 10:
    raise ValueError(neg)
print("PASS", count, "multisets", neg, "negative controls")
```

**Observed execution results**

| Python mode | General cases | Sharp-family cases | Negative controls | Result |
|---|---:|---:|---:|---|
| Normal | 64,951 | 234 | 1,188 | PASS |
| `-O` | 64,951 | 234 | 1,188 | PASS |
| `-OO` | 64,951 | 234 | 1,188 | PASS |

Zero floating-point operations and zero bare assertions. I used three optimization levels with distinct hash seeds because a separate R4 specification was unavailable.

## 4. Headliner JSON

```json
{
  "title": "Sharp singleton obstruction for binary Gram completion",
  "tex": "D=([\\ell,h]\\cap(L(0)+2\\mathbb Z))\\setminus(E,O),\\quad O-E\\le S",
  "text": "For an even number of binary column blocks with independently shifting row weights, every parity-compatible distance is attainable except possibly one interval. The maximum number of missing distances is exactly max(0,floor(S/2)-1), attained for every singleton count S.",
  "evidence": "Lean 4.36.0 import Init verified, including the infinite sharp family. Three exact Python passes, each covering 64951 multisets, 234 construction cases and 1188 negative controls. Publication priority unconfirmed.",
  "problem": "Characterize the exact integer Gram spectrum of two binary rows under common block-weight shifts and determine the sharp obstruction caused by singleton blocks."
}
```

**Scope of the claim:** The exact characterization and sharp infinite construction are machine-verified. A focused literature search found adjacent work on binary matrix completion and subblock-constrained codes, but did not establish whether this particular result is unprecedented. I cannot honestly certify groundbreaking novelty from that search alone.