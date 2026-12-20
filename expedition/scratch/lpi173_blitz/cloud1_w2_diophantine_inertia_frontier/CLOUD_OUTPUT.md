## Avenue B — Exact valuations of quadratic-orbit Hankel minors

**Result.** I obtained a sharp infinite-family theorem and verified its integer factorization in Lean 4.36.0.

Let \(q,v\) be nonzero integers and define \(u_0=v,\quad u_{n+1}=qu_n(1+u_n)\).  
Choose arbitrary nonnegative indices \(i<j<k\) and \(r<s<t\).  
Write \(I=(i,j,k)\), \(J=(r,s,t)\), and define
\[
D=\det(u_{\alpha+\beta})_{\alpha\in I,\beta\in J},
\qquad E=3i+2j+k+3r+2s+t.
\]
For **every common divisor** \(d\mid q,v\), some integer \(m\) satisfies
\[
\boxed{D=q^Ev^6(dm-2).}
\]
Consequently, for every odd prime \(p\mid\gcd(q,v)\), and also for \(p=2\) when \(4\mid\gcd(q,v)\),
\[
\boxed{\nu_p(D)=E\nu_p(q)+6\nu_p(v)+\nu_p(2).}
\]
The residual factor has valuation zero at those odd primes and exactly one at 2.  
Every such minor is nonsingular whenever \(\gcd(q,v)>2\).  
The dyadic hypothesis matters. For \(q=6,v=2,I=J=(0,1,2)\), the actual valuation is 19 instead of 15.  
For \(q=4\), this covers the Chebyshev orbit \(1+2u_n=T_{2^n}(1+2v)\).

| Verification | Result |
|---|---|
| Lean 4.36.0, `import Init` | PASS |
| Axiom audit | `propext`, `Classical.choice`, `Quot.sound` |
| Python `-I -B` | 4,800 congruences, 4,400 valuations, 12 rejected controls |
| Python `-I -O -B` | Identical PASS |
| Python `-I -B -W error` | Identical PASS |

**Novelty audit.** Targeted scholarly searches found related work on generalized Vandermonde determinants, dilated Hankel determinants and Chebyshev dynamics. I found no matching weighted-index valuation law. Independent discovery is established here, but publication priority remains unverified.

**Delivery limitation.** The read-only sandbox rejected persistent file creation. Both complete sources were compiled or executed in memory and are reproduced below.

## Theorem.lean

```lean
import Init

inductive P where
  | X
  | C (a : Int)
  | add (f g : P)
  | mul (f g : P)
open P
instance : Add P := ⟨P.add⟩
instance : Mul P := ⟨P.mul⟩

@[simp] def ev (t : Int) : P → Int
  | X => t
  | C a => a
  | add f g => ev t f + ev t g
  | mul f g => ev t f * ev t g

def d (x : Int) : P → P
  | X => C 1
  | C _ => C 0
  | add f g => d x f + d x g
  | mul f g => d x f * g + C (ev x f) * d x g

theorem diff (x z : Int) (p : P) :
    ev z p = ev x p + (z-x)*ev z (d x p) := by
  induction p <;> simp [d] <;> grind

def run : List Int → Int → Int
  | [], t => t
  | a::s, t => run s (a*t*(1+t))

theorem block (q a : Int) (s : List Int) (p : P) :
    ∃ r : P, ∀ t, run (q*a::s) (ev t p) =
      (q*a::s).prod * ev t p * (1 + ev t p * (1 + q*ev t r)) := by
  induction s generalizing q a p with
  | nil => exact ⟨C 0, by intro t; simp [run]⟩
  | cons b s ih =>
    obtain ⟨r,h⟩ := ih 1 b (C (q*a)*p*(C 1+p))
    refine ⟨C a*(C 1+p)*(C 1+p)*(C 1+r), ?_⟩
    intro t
    have e := h t
    simp at e
    rw [run, e, List.prod_cons, List.prod_cons]
    simp
    grind

def D (x y z u v w a b c : Int) :=
  x*(v*c-w*b) + y*(w*a-u*c) + z*(u*b-v*a)

def det (f g : Int → Int) (x y z : Int) :=
  D x y z (f x) (f y) (f z) (g x) (g y) (g z)

def area (u v : Int → Int) (x y z : Int) :=
  (u y-u x)*(v z-v x) - (u z-u x)*(v y-v x)

theorem rows (A B : Int) (f g u v : Int → Int)
    (h : ∀ t, f t = A*t*(1+u t)) (j : ∀ t, g t = B*(f t + A^2*t*v t))
    (x y z : Int) :
    det f g x y z = A^3*B*x*y*z*area u v x y z := by
  simp only [det, D, area, j, h]
  grind

theorem extractQ (q x y : Int) (r s : P) :
    ∃ w : P, ∀ z,
    area (fun t => t+q*ev t r) (fun t => t*(1+t)^2+q*ev t s) x y z =
      (y-x)*(z-x)*(z-y)*(2+x+y+z+q*ev z w) := by
  let a := ev y (d x r)
  let b := 1+2*(x+y)+x^2+x*y+y^2+q*ev y (d x s)
  refine ⟨C a*(C (2+x+y)+X)+C (1+q*a)*d y (d x s)+C (-b)*d y (d x r), ?_⟩
  intro z
  simp only [area, ev, a, b]
  rw [diff x y r, diff x z r, diff x y s, diff x z s,
      diff y z (d x r), diff y z (d x s)]
  grind

def scale (l m : List Int) (x y z : Int) :=
  l.prod^3*m.prod*(x*y*z*((y-x)*(z-x)*(z-y)))

theorem factor (q a b x y : Int) (s t : List Int) :
    let l := q*a::s
    let m := q*b::t
    ∃ w : P, ∀ z, det (run l) (fun i => run m (run l i)) x y z =
      scale l m x y z * (2+x+y+z+q*ev z w) := by
  intro l m
  obtain ⟨r,h⟩ := block q a s X
  let R := X*r
  let U := X+C q*R
  let T := C l.prod*X*(C 1+U)
  have H (i) : run l i = l.prod*i*(1+(i+q*ev i R)) := by
    have e := h i
    simp only [ev] at e
    rw [e]
    simp [R]; grind
  obtain ⟨p,j⟩ := block q b t T
  let S := X*(R*(C 2+X+U)+(C 1+U)*(C 1+U)*p)
  have J (i) : run m (run l i) =
      m.prod*(run l i + l.prod^2*i*(i*(1+i)^2+q*ev i S)) := by
    have e := j i
    have f : ev i T = run l i := by simp [T, U, H]
    rw [f] at e
    rw [e, H]
    simp [S,U]; grind
  obtain ⟨w,hw⟩ := extractQ q x y R S
  refine ⟨w, fun z => ?_⟩
  rw [rows _ _ _ _ _ _ H J, hw]
  unfold scale
  grind

def orb (q v : Int) : Nat → Int
  | 0 => v
  | n+1 => q*orb q v n*(1+orb q v n)

theorem walk (q v : Int) (i n : Nat) :
    run (List.replicate n q) (orb q v i) = orb q v (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, run, ← orb, ih, show i+1+n=i+(n+1) by omega]

theorem prodQ (q : Int) (n : Nat) : (List.replicate n q).prod = q^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.prod_cons, ih, Int.pow_succ, Int.mul_comm]

def R (d x a : Int) := ∃ k : Int, x = a*(1+d*k)

theorem R.mul {d x a y b : Int} (h : R d x a) (g : R d y b) : R d (x*y) (a*b) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  exact ⟨u+v+d*u*v, by grind⟩

theorem term (d q b : Int) (n : Nat) : R d (orb q (d*b) n) (q^n*(d*b)) := by
  induction n with
  | zero => exact ⟨0, by simp [orb]⟩
  | succ n ih =>
    obtain ⟨u,h⟩ := ih
    refine ⟨u+q^n*b*(1+d*u)^2, ?_⟩
    rw [orb, h, Int.pow_succ]
    grind

theorem gap (d a b : Int) {i j : Nat} (h : i < j) :
    let q := d*a
    R d (orb q (d*b) j - orb q (d*b) i) (-(q^i*(d*b))) := by
  intro q
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨u,f⟩ := term d q b i
  obtain ⟨v,g⟩ := term d q b j
  refine ⟨u-a*q^m*(1+d*v), ?_⟩
  rw [f,g,e,Int.pow_add,Int.pow_succ]
  unfold q
  grind

theorem hankel (d a b : Int) {i j k r s t : Nat}
    (ij : i < j) (jk : j < k) (rs : r < s) (st : s < t) :
    let q := d*a
    let v := d*b
    let u := orb q v
    ∃ m : Int, D (u (i+r)) (u (j+r)) (u (k+r))
      (u (i+s)) (u (j+s)) (u (k+s)) (u (i+t)) (u (j+t)) (u (k+t)) =
      q^(3*i+2*j+k+3*r+2*s+t)*v^6*(d*m-2) := by
  intro q v u
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le rs
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le st
  let x := u (i+r)
  let y := u (j+r)
  let z := u (k+r)
  obtain ⟨w,H⟩ := factor q 1 1 x y (List.replicate p q) (List.replicate l q)
  have e := H z
  simp only [Int.mul_one, ← List.replicate_succ, scale, prodQ, det, x,y,z,u,walk,
    Nat.add_assoc, show r+(p+1) = s by omega, show s+(l+1) = t by omega] at e
  have X := term d q b (i+r)
  have Y := term d q b (j+r)
  have Z := term d q b (k+r)
  have G := (gap d a b (show i+r < j+r by omega)).mul
    (gap d a b (show i+r < k+r by omega)) |>.mul (gap d a b (show j+r < k+r by omega))
  obtain ⟨h,Hh⟩ := ((X.mul Y).mul Z).mul G
  have div (n) : d ∣ u n := by
    cases n <;> simp [u,orb,v,q,Int.mul_assoc]
  have hd : d ∣ x+y+z+q*ev z w :=
    Int.dvd_add (Int.dvd_add (Int.dvd_add (div _) (div _)) (div _))
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_right d a))
  obtain ⟨c,C⟩ := hd
  have W : 2+x+y+z+q*ev z w = 2+d*c := by rw [← C]; grind
  refine ⟨-2*h-c-d*h*c, ?_⟩
  rw [e,Hh,W,show 3*i+2*j+k+3*r+2*s+t =
      (p+1)*3+(l+1)+(i+r)*3+(j+r)*2+(k+r) by omega]
  simp only [Int.pow_add, Int.pow_mul]
  grind

#print axioms factor
#print axioms hankel
```

## oracle.py

```python
from itertools import combinations, permutations, product
from math import gcd, prod

def check(ok):
    if not ok:
        raise RuntimeError("prediction failed")

def minor(u, I, J):
    return sum((-1)**sum(p[i] > p[j] for i,j in pairs)
               * prod(u[i+J[k]] for i,k in zip(I,p))
               for p in permutations(range(3)))

def val(x,p):
    check(x != 0)
    n = 0
    while x % p == 0:
        x //= p
        n += 1
    return n

def dot(A,B):
    return sum(x*y for x,y in zip(A,B))

def verify(W):
    check(sum(n != dot(I,W)*a + b for I,a,b,n in data) == 0)

pairs = list(combinations(range(3),2))
W = (3,2,1)*2
data = []
total = rejected = 0
for q,v in [(4,4),(-4,12),(8,-16),(3,-6),(-9,27),(5,10),
            (7,-7),(12,24),(-30,60),(6,2),(2,-2),(5,3)]:
    u = [v]
    for _ in range(10):
        u.append(q*(u[-1]+u[-1]**2))
    d = gcd(q,v)
    if (q,v) == (6,2):
        check(val(minor(u,range(3),range(3)),2) == 19)
    for I,J in product(combinations(range(6),3), repeat=2):
        D = minor(u,I,J)
        K = q**dot(I+J,W)*v**6
        check((D+2*K) % (d*K) == 0)
        total += 1
        for p in (2,3,5,7):
            if d % (4 if p == 2 else p) == 0:
                data.append((I+J,val(q,p),6*val(v,p)+val(2,p),val(D,p)))
verify(W)
for i,s in product(range(6),(-1,1)):
    try:
        verify(W[:i]+(W[i]+s,)+W[i+1:])
    except RuntimeError:
        rejected += 1
    else:
        raise RuntimeError("mutant survived")
check((total,len(data),rejected) == (4800,4400,12))
print(total,len(data),rejected)
```

## Draft headliner JSON

```json
{
  "title": "Exact weighted-index valuations of every third-order quadratic-orbit Hankel minor",
  "tex": "D=q^{3i+2j+k+3r+2s+t}v^6(dm-2),\\qquad d\\mid\\gcd(q,v)",
  "text": "For the integer orbit u₀=v and uₙ₊₁=quₙ(1+uₙ), every third-order Hankel minor with arbitrary increasing row and column triples admits an exact residual factorization. This determines its valuation at every odd common prime and at 2 whenever both parameters are multiples of four.",
  "evidence": "Pure Init Lean 4.36.0 kernel-checked factorization. Only the three permitted foundational dependencies. Three independent exact-integer oracle runs, each covering 4800 congruences, 4400 valuations and 12 rejected mutations. Publication priority remains unverified.",
  "problem": "Determine the exact prime-power divisibility of arbitrary third-order Hankel minors generated by nonlinear quadratic iteration."
}
```