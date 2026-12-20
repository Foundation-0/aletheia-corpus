## 1. Theorem and novelty — Option B

1. **Two infinite families of exact three-term Egyptian-fraction thresholds.**
2. Define \(M(n)=\min\{z:1\le x<y<z,\ \frac1x+\frac1y+\frac1z=\frac3n\}\).
3. Let \(p>7\) be any prime.
4. **Family I:** \(\boxed{M(p(p-2))=p(p-1)}\).
5. **Family II:** \(\boxed{M(2p(p-1))=p(2p-1)}\).
6. More generally, if \(t\ge2,\ p>3,\ p\nmid2t(2t-3)\), then \(M(pt)\ge pt+p\).
7. The obstruction uses the exact inequality \(x+y+z\ge3pt\).
8. Below the proposed endpoint, the only possible multiples of \(p\) are \(pt-p,pt\).
9. Cancelling one factor of \(p\) forces a second divisible denominator, contradicting that inequality.
10. Matching witnesses are \((n-p+2,n,n+p)\) and \((n-p+1,n,n+p)\), respectively.
11. **Verified:** Lean 4.36.0, warnings as errors, 182 exact cases, 1,785 obstruction cases, three composite controls.
12. The modular obstruction and sharp families were derived here. Publication novelty remains unconfirmed.

## 2. Complete Pure-`Init` Lean 4.36.0

Compiled successfully with `lean -DwarningAsError=true --stdin`. Both theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.

```lean
import Init

def Prime (p : Nat) := 1 < p ∧ ∀ {a b : Nat}, p ∣ a*b → p ∣ a ∨ p ∣ b

def Rep (n N : Nat) := ∃ x y z : Nat, 0 < x ∧ x < y ∧ y < z ∧ z ≤ N ∧
  n*(x*y+x*z+y*z) = 3*x*y*z

theorem barrier {p t N : Nat} (hp : Prime p) (hp3 : 3 < p) (ht : 2 ≤ t)
    (h₀ : ¬ p ∣ 2*t) (h₁ : ¬ p ∣ 2*t-3) (w : Rep (p*t) N) :
    p*t+p ≤ N := by
  obtain ⟨x,y,z,hx,xy,yz,hz,e⟩ := w
  apply Nat.le_of_not_lt
  intro hn
  have s : 3*(p*t) ≤ x+y+z := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt xy)
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt yz)
    have h : 3*(p*t)*(x*y+x*z+y*z) + u*u*z + v*v*x + (u+v)*(u+v)*y =
        (x+y+z)*(x*y+x*z+y*z) := by grind
    have := Nat.mul_pos hx (show 0 < y by omega)
    apply Nat.le_of_mul_le_mul_right (c := x*y+x*z+y*z) <;> omega
  have slot (a : Nat) (l : x ≤ a) (r : a ≤ z) (d : p ∣ a) :
      (a = p*t ∨ a+p = p*t) ∧ ∃ q, a = p*q ∧ (q = t ∨ q+1 = t) := by
    obtain ⟨q,rfl⟩ := d
    have lo : t < q+2 := Nat.lt_of_mul_lt_mul_left (a := p) (by
      rw [Nat.mul_add, Nat.mul_two]; omega)
    have hi : q < t+1 := Nat.lt_of_mul_lt_mul_left (a := p) (by
      rw [Nat.mul_succ]; omega)
    have h : q = t ∨ q+1 = t := by omega
    exact ⟨by grind,q,rfl,h⟩
  have nz : ¬ p ∣ z := fun d => by have := slot z (by omega) (by omega) d; omega
  have force (a b : Nat) (ha : p ∣ a) (l : x ≤ a) (r : a ≤ z)
      (eq : p*t*(a*b+a*z+b*z) = 3*a*b*z) : p ∣ b := by
    obtain ⟨_,q,rfl,hq⟩ := slot a l r ha
    have H : t*(p*q*b+p*q*z+b*z) = 3*q*b*z :=
      Nat.eq_of_mul_eq_mul_left (show 0 < p by omega) (by grind)
    have hd : p ∣ (3*q-t)*(b*z) := by
      refine ⟨t*q*(b+z), ?_⟩
      have he : 3*q-t+t = 3*q := by omega
      grind
    rcases hp.2 hd with d | d
    · rcases hq with h | h
      · exact absurd d (by rwa [show 3*q-t = 2*t by omega])
      · exact absurd d (by rwa [show 3*q-t = 2*t-3 by omega])
    exact (hp.2 d).resolve_right nz
  have d : p ∣ 3*(x*(y*z)) := ⟨t*(x*y+x*z+y*z), by grind⟩
  have dv := (hp.2 d).resolve_left fun h => Nat.not_le_of_lt hp3 (Nat.le_of_dvd (by decide) h)
  have g : p ∣ x ∨ p ∣ y := (hp.2 dv).imp_right fun h => (hp.2 h).resolve_right nz
  have dx := g.elim id fun h => force y x h (by omega) (by omega) (by grind)
  have dy := force x y dx (by omega) (by omega) e
  have := slot x (by omega) (by omega) dx
  have := slot y (by omega) (by omega) dy
  omega

theorem sharp {p t N : Nat} (hp : Prime p) (h : 7 < p)
    (family : t+2 = p ∨ t+2 = 2*p) : Rep (p*t) N ↔ p*t+p ≤ N := by
  have ht : 2 ≤ t := by omega
  constructor
  · have gap (a : Nat) (h₀ : 0 < a) (h₁ : a ≤ 7) : ¬ p ∣ a :=
      fun d => by have := Nat.le_of_dvd h₀ d; omega
    have d : p ∣ 2*t+4 := by
      rcases family with f | f
      · exact ⟨2, by omega⟩
      · exact ⟨4, by omega⟩
    apply barrier hp (by omega) ht <;> intro u <;>
      exact gap _ (by omega) (by omega) (Nat.dvd_sub d u)
  · intro hN
    have := Nat.mul_le_mul_left p ht
    rw [Nat.mul_two] at this
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show p ≤ p*t by omega)
    rcases family with f | f
    · exact ⟨a+2,p*t,p*t+p,by omega,by omega,by omega,hN,by grind⟩
    · exact ⟨a+1,p*t,p*t+p,by omega,by omega,by omega,hN,by grind⟩
```

## 3. Independent exact Python oracle

The exhaustive search eliminates \(y\) using
\[
y=\frac{nxz}{3xz-n(x+z)},\qquad
\left\lceil\frac{nz}{3z-2n}\right\rceil\le x<n<z.
\]
It uses no modular pruning from the Lean proof. All arithmetic is exact.

```python
from fractions import Fraction as F
from math import isqrt

def triples(n, cap):
    for z in range(n + 1, cap + 1):
        lo = 1 + (n*z - 1) // (3*z - 2*n)
        for x in range(lo, n):
            den = 3*x*z - n*(x + z)
            if den > 0:
                y, r = divmod(n*x*z, den)
                if not r and x < y < z:
                    yield x, y, z

def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))

def check(ok, case):
    if not ok:
        raise ValueError(case)

count = 0
for p in range(11, 501):
    if prime(p):
        for k in (1, 2):
            n = p*(k*p - 2)
            w = (n - p + 3 - k, n, n + p)
            check(sum(F(1, a) for a in w) == F(3, n), w)
            check(next(triples(n, n+p))[-1] == n+p, (p, k))
            count += 1

for p in range(5, 80):
    if prime(p):
        for t in range(2, 100):
            if (2*t) % p and (2*t-3) % p:
                check(not any(triples(p*t, p*t+p-1)), (p, t))

for p in (6, 9, 30):
    n = p*(p-2)
    check(next(triples(n, n+p-1), None) is not None, p)
print(count, "prime cases, 3 composite controls")
```

**Observed output under `python3 -O`**

```text
182 prime cases, 3 composite controls
```

The composite controls genuinely defeat the proposed extension. For example, \(p=9\) gives \(n=63\) and
\[
\frac1{55}+\frac1{66}+\frac1{70}=\frac3{63},
\qquad 70<72.
\]

## 4. Headliner JSON

```json
{
  "title": "Two sharp prime-indexed Egyptian fraction threshold families",
  "tex": "M(p(p-2))=p(p-1),\\quad M(2p(p-1))=p(2p-1)\\quad(p>7\\text{ prime})",
  "text": "A prime-divisibility obstruction forces an additive denominator gap of p, attained by explicit distinct three-term unit-fraction representations.",
  "evidence": "Pure Init Lean 4.36.0 compiled with warnings as errors. Exact Python verification passed 182 threshold cases, 1785 general obstruction cases and 3 composite negative controls. Publication priority unconfirmed.",
  "problem": "Minimize the largest of three distinct positive denominators representing 3/n."
}
```