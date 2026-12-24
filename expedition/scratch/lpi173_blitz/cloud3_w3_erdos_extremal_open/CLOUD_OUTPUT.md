## Theorem — Exact distinct-variable Rado thresholds

**Target B. Lean 4.36.0 verified. Python 3/3 PASS.**

Let \(R_2^\ne(k)\) be the least \(N\) such that every two-colouring of \([1,N]\) contains pairwise distinct monochromatic \(x,y,z,w\) satisfying
\[
x+y=z+kw.
\]
For every integer \(t\ge3\), put \(k=4t-1\). Then
\[
\boxed{R_2^\ne(4t-1)=4t^2+2t+1
=\frac{k^2+4k+7}{4}.}
\]
The sharp colouring of \([1,4t^2+2t]\) has red set
\[
\boxed{[1,2t]\cup\{4t-1,8t-2\}.}
\]
All remaining integers are blue.  
The upper bound uses 66 parametrically valid equations on at most 21 integers.  
The restriction \(t\ge3\) is sharp. At \(t=2\), the proposed threshold 21 admits an avoiding colouring.  
**Novelty:** This proves an infinite subfamily of [Towell's fourth conjecture, March 2026](https://doi.org/10.5281/zenodo.19154853).  
**Scope:** The complementary residue class \(k\equiv1\pmod4\) remains untreated here. I cannot certify worldwide priority.  
**Verification:** Official Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, exit code 0.  
The filesystem was read-only, so both complete sources are reproduced below.

## `Theorem.lean`

```lean
import Init
set_option maxHeartbeats 40000000
set_option maxRecDepth 4096

def Good (k n x y z w : Nat) :=
  0 < x ∧ x ≤ n ∧ 0 < y ∧ y ≤ n ∧ 0 < z ∧ z ≤ n ∧ 0 < w ∧ w ≤ n ∧
  x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ x+y = z+k*w

def Hit (k n : Nat) (C : Nat → Bool) :=
  ∃ x y z w, Good k n x y z w ∧ C x = C y ∧ C y = C z ∧ C z = C w

def paint (t v : Nat) := decide (v ≤ 2*t ∨ v = 4*t-1 ∨ v = 2*(4*t-1))

theorem lower (t : Nat) (ht : 3 ≤ t) :
    ¬ Hit (4*t-1) (4*(t*t)+2*t) (paint t) := by
  rintro ⟨x,y,z,w,G,X,Y,Z⟩
  unfold Good at G
  by_cases B : paint t w = true
  · have U := X.trans (Y.trans (Z.trans B))
    have V := Y.trans (Z.trans B)
    have W := Z.trans B
    simp only [paint, decide_eq_true_eq] at U V W
    have L : w ≤ 3 := by
      apply Classical.byContradiction
      intro h
      have H := Nat.mul_le_mul_left (4*t-1) (show 4 ≤ w by omega)
      omega
    have E : w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases E with rfl | rfl | rfl <;> omega
  · have D : ¬ (w ≤ 2*t ∨ w = 4*t-1 ∨ w = 2*(4*t-1)) := by
      simpa [paint] using B
    have F : paint t z ≠ true := by rw [Z]; exact B
    simp [paint] at F
    have H := Nat.mul_le_mul_left (4*t-1) (show 2*t+1 ≤ w by omega)
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc,
      Nat.mul_left_comm t 2] at H
    omega
def Mix (a b c d : Bool) := (a=true ∨ b=true ∨ c=true ∨ d=true) ∧
  (a=false ∨ b=false ∨ c=false ∨ d=false)
local macro "ed " F:ident x:ident y:ident z:ident w:ident T:ident : tactic =>
  `(tactic| have := $F $x $y $z $w (by
    simp only [Good, $w:ident, Nat.sub_mul, Nat.mul_add, Nat.mul_sub,
      Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm $T 2]
    omega))

theorem upper (v : Nat) (hv : 3 ≤ v) (C : Nat → Bool) :
    Hit (4*v-1) (4*(v*v)+2*v+1) C := by
  apply Classical.byContradiction
  intro H
  let N := 4*(v*v)+2*v+1
  have L := Nat.mul_le_mul_right v hv
  have F : ∀ x y z w, Good (4*v-1) N x y z w → Mix (C x) (C y) (C z) (C w) := by
    intro x y z w G
    have A : ¬(C x = C y ∧ C y = C z ∧ C z = C w) := fun h =>
      H ⟨x,y,z,w,G,h⟩
    unfold Mix
    cases hx : C x <;> cases hy : C y <;> cases hz : C z <;> cases hw : C w <;> grind
  let a := 1
  let b := 2
  let c := v
  let d := v+1
  let e := v+2
  let f := 2*v-1
  let g := 2*v
  let h := 2*v+1
  let i := 2*v+2
  let j := 3*v+1
  let k := 4*v
  let l := 5*v-1
  let m := 5*v+1
  let n := N-4*v-1
  let o := N-4*v+1
  let p := N-3*v-1
  let q := N-3*v+1
  let r := N-2*v
  let s := N-2
  let t := N-1
  let u := N
  ed F i s e d v
  ed F k r m c v
  ed F b s j c v
  ed F l q e d v
  ed F n r a g v
  ed F l m i b v
  ed F g o e c v
  ed F m n q a v
  ed F k l d b v
  ed F f i b a v
  ed F c s p a v
  ed F a r e c v
  ed F r t b h v
  ed F n q j f v
  ed F f j d a v
  ed F g s l c v
  ed F p u o d v
  ed F f q h c v
  ed F k t u a v
  ed F j s h d v
  ed F q s j g v
  ed F g q i c v
  ed F c l g a v
  ed F h n d c v
  ed F p q b g v
  ed F d l h a v
  ed F l u b e v
  ed F p u j g v
  ed F f t l c v
  ed F c t a d v
  ed F n s f g v
  ed F e n b c v
  ed F c u b d v
  ed F c j b a v
  ed F b s o a v
  ed F n o h f v
  ed F l o q a v
  ed F l r h d v
  ed F p r d g v
  ed F c u q a v
  ed F e s q a v
  ed F k t j d v
  ed F d n a c v
  ed F r s k g v
  ed F f o d c v
  ed F h k i a v
  ed F n r k f v
  ed F i s m c v
  ed F o p j f v
  ed F q s o d v
  ed F t u i h v
  ed F h s r a v
  ed F g h b a v
  ed F d s k c v
  ed F n q o c v
  ed F p s n d v
  ed F h t e d v
  ed F g s c d v
  ed F l s p b v
  ed F m n b d v
  ed F o s h g v
  ed F d t q a v
  ed F k t o b v
  ed F l n p a v
  ed F g k h a v
  ed F j n h c v
  clear F H
  unfold Mix at *
  have splitC (x : Nat) : C x = true ∨ C x = false := by cases C x <;> simp
  have := splitC l
  have := splitC p
  have := splitC r
  have := splitC q
  have := splitC o
  have := splitC b
  have := splitC f
  have := splitC k
  have := splitC i
  have := splitC j
  have := splitC m
  have := splitC u
  have := splitC e
  have := splitC g
  have := splitC h
  have := splitC t
  have := splitC s
  have := splitC n
  have := splitC d
  have := splitC c
  have := splitC a
  grind (splits := 40) only

theorem sharp (t : Nat) (ht : 3 ≤ t) :
    (∀ C, Hit (4*t-1) (4*(t*t)+2*t+1) C) ∧
    ¬ Hit (4*t-1) (4*(t*t)+2*t) (paint t) :=
  ⟨upper t ht, lower t ht⟩
```

The dependency audit returned exactly `[propext, Classical.choice, Quot.sound]`, the standard Lean foundational dependencies. There are zero additional declarations of assumptions or unfinished proofs.

## `oracle.py`

The independent oracle regenerates equations directly from their arithmetic definition and uses exhaustive Boolean search with forced-colour propagation. It does not consume the Lean certificate.

```python
from itertools import combinations
from fractions import Fraction

def check(ok, data):
    if not ok:
        raise ValueError(data)

def edges(k, points):
    s = set(points)
    for w in sorted(s):
        if k*w >= 2*max(s):
            break
        for x, y in combinations(s, 2):
            z = x+y-k*w
            if z in s and len({x,y,z,w}) == 4:
                yield (x,y,z,w)

def avoids(k, n, red):
    return all(0 < len(red.intersection(e)) < 4
               for e in edges(k, range(1,n+1)))

def possible(E, red=0, blue=0):
    while True:
        old = red | blue
        free = 0
        for e in E:
            if e & red and e & blue:
                continue
            u = e & ~(red | blue)
            if not u:
                return False
            if u & (u-1):
                free |= u
            elif e & red:
                blue |= u
            else:
                red |= u
        if old == red | blue:
            break
    if not free:
        return True
    b = free & -free
    return possible(E, red|b, blue) or possible(E, red, blue|b)

def run():
    check(avoids(7,21,{1,2,3,4,7,21}), "t=2")
    for t in range(3,9):
        k = 4*t-1
        n = 4*t*t+2*t+1
        check(Fraction(k*k+4*k+7,4) == n, t)
        R = set(range(1,2*t+1)) | {k,2*k}
        check(avoids(k,n-1,R), ("lower",t))
        for S in (R, R|{n}):
            check(not avoids(k,n,S), ("extension",t,S))
        P = {a+b for a in (0,t,2*t,3*t,4*t,5*t,n-4*t,n-3*t,n-2*t,n)
             for b in range(-2,3) if 1 <= a+b <= n}
        bit = {x:1<<i for i,x in enumerate(sorted(P))}
        E = sorted({sum(bit[x] for x in e) for e in edges(k,P)})
        check(not possible(E), ("upper",t))
    print("PASS: 6 thresholds, 12 extensions, k=7 exception")

for _ in range(3):
    run()
```

### Executed verification

```text
PASS: 6 thresholds, 12 extensions, k=7 exception
PASS: 6 thresholds, 12 extensions, k=7 exception
PASS: 6 thresholds, 12 extensions, k=7 exception
```

| Check | Result |
|---|---|
| Lean universal upper bound | PASS |
| Lean sharp construction | PASS |
| Exact integer/rational oracle | PASS ×3 |
| Endpoint negative controls | 12/12 per run |
| Excluded parameter obstruction | PASS |
| Python bare assertions and floats | 0 |

I interpreted R4 as four verification categories covering arithmetic, construction, upper bound and boundary controls. The infinite-family guarantee comes from Lean.

## Headliner

```json
{
  "title": "Exact distinct-variable Rado thresholds for k congruent to 3 modulo 4",
  "tex": "R_2^{\\ne}(4t-1)=4t^2+2t+1,\\quad t\\ge3",
  "text": "Every two-colouring at the threshold forces four distinct monochromatic integers satisfying x+y=z+(4t-1)w. The bound is sharp.",
  "evidence": "Lean 4.36.0 Init-only kernel verification, 66 parametric equations, explicit extremal colouring, three independent-oracle passes and twelve endpoint controls per pass.",
  "problem": "Infinite subfamily of Towell's fourth distinct-variable Rado conjecture, DOI 10.5281/zenodo.19154853. Priority not independently established."
}
```