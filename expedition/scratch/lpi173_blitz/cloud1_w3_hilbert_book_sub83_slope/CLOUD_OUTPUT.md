# Strike successful — eventual exact slope 2

**The construction reaches \(2r+3\) arms**, matching the integer consequence of the universal lower bound in [Foundation-0/math0#203](https://github.com/Foundation-0/math0/pull/203).

## 1. Theorem — Three-moment rational realization

1. For every integer \(r\ge1369\), put \(R=\lfloor\sqrt r\rfloor+2\).
2. Set \(d=32R^2r^2,\ C=Rr^2d,\ D=RC\).
3. Index coordinates by \(0\le i,j<r\).
4. Construct \(A\in\mathbb Z^{(2r+3)\times r}\) by stacking the following rows.
5. The first \(r\) rows form \(DI_r\).
6. The next \(r\) rows form \(M_{ij}=(D+1)\delta_{ij}+2(i-j)^2-2\).
7. The final three rows have entries \(C+dj,\ C+dj^2,\ C-d(j+j^2)\), respectively.
8. Every entry is nonnegative and every row has squared norm at most \(D^2\).
9. For all integer vectors \(x\) and integers \(t\),
   \[
   \boxed{\|Ax-t\mathbf1\|^2\ge(2D^2+2D-12)\|x\|^2+2t^2.}
   \]
10. Homogeneity and continuity extend this inequality to real arguments.
11. Minimizing over \(t\) and taking correlations \(F=-A/D\) gives
   \[
   S_F(x)\le-\frac{D-6}{D^2}\|x\|^2.
   \]
12. Consequently, #203's `feasibleDim_of_rows` gives \(n_{\min}(r)\le2r+3\).
13. Its `feasible_lower_bounds` gives \(n_{\min}(r)>2r+2\).
14. Therefore **\(\boxed{n_{\min}(r)=2r+3\quad(r\ge1369)}\)**.
15. The key innovation is a squared-distance perturbation whose entire defect is controlled by three moments \(S=\sum x_i,\ T=\sum ix_i,\ U=\sum i^2x_i\).

**Verification scope.** The self-contained Lean theorem below establishes the integer energy inequality and sufficient row-norm bounds. The geometric conclusion subsequently uses #203's existing results. I have not independently established literature priority.

**Executed successfully:** Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with `-DwarningAsError=true`. The dependency audit returned only `[propext, Classical.choice, Quot.sound]`.

The Cloud filesystem denied writes to `/tmp/deliverable`. I ran the compiler and both sources in memory. The complete sources follow.

## 2. `Theorem.lean`

```lean
import Init
set_option maxHeartbeats 2000000

private theorem mulR {a b c : Int} (h : a ≤ b) (k : 0 ≤ c) : a*c ≤ b*c :=
  Int.mul_le_mul_of_nonneg_right h k

def sm : Nat → (Int → Int) → Int
  | 0, _ => 0
  | n+1, f => sm n f + f n

def b (i x S T U : Int) := x + (2*i^2-2)*S - 4*i*T + 2*U
def pair (D t i x S T U : Int) :=
  (D*x-t)^2 + (D*x+b i x S T U-t)^2

theorem step (D t i x S T U B : Int) (hi : 0 ≤ i) (hj : i ≤ B) (hb : 1 ≤ B) :
    (8*D^2+8*D-48)*x^2 - 16*D*x*t + 7*t^2 +
    8*D*x*((2*i^2-2)*S-4*i*T+2*U) - 768*B^4*(S^2+T^2+U^2)
    ≤ 4*pair D t i x S T U := by
  have h := Int.mul_le_mul hj hj hi (by omega)
  have g := Int.mul_le_mul hb hb (by decide) (by omega)
  have m : i ≤ B^2 := by
    have := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ B by omega)
    grind
  have aux (a y : Int) (ha : -4*B^2 ≤ a) (ha' : a ≤ 4*B^2) :
      (a*y)^2 ≤ 16*B^4*y^2 := by
    have := mulR
      (Int.mul_nonneg (show 0 ≤ 4*B^2-a by omega) (show 0 ≤ 4*B^2+a by omega))
      (Int.sq_nonneg y)
    grind
  have hi2 := Int.sq_nonneg i
  have h1 := aux (2*i^2-2) S (by grind) (by grind)
  have h2 := aux (-4*i) T (by grind) (by grind)
  have h3 := aux 2 U (by grind) (by grind)
  have four (a c d e : Int) : (a+c+d+e)^2 ≤ 4*(a^2+c^2+d^2+e^2) := by
    have := Int.sq_nonneg (a-c)
    have := Int.sq_nonneg (d-e)
    have := Int.sq_nonneg (a+c-d-e)
    grind
  have h4 := four x ((2*i^2-2)*S) (-4*i*T) (2*U)
  have h5 := Int.sq_nonneg (4*b i x S T U-t)
  unfold pair
  unfold b at *
  grind

theorem bulk (n : Nat) (x : Int → Int) (D t S T U B : Int)
    (hn : (n : Int) ≤ B) (hb : 1 ≤ B) :
    (8*D^2+8*D-48)*sm n (fun i => x i ^ 2) - 16*D*sm n x*t + 7*n*t^2 +
    8*D*((2*sm n (fun i => i^2*x i)-2*sm n x)*S -
      4*sm n (fun i => i*x i)*T+2*sm n x*U) -
    768*n*B^4*(S^2+T^2+U^2) ≤ 4*sm n (fun i => pair D t i (x i) S T U) := by
  induction n with
  | zero => simp [sm]
  | succ n ih =>
    have := ih (by omega)
    have := step D t n (x n) S T U B (by omega) (by omega) hb
    simp only [sm, Int.natCast_succ]
    grind

def tail3 (C d t S T U : Int) :=
  (C*S+d*T-t)^2 + (C*S+d*U-t)^2 + (C*S-d*(T+U)-t)^2

theorem finish (r R B C d D Q S T U t E : Int)
    (hd : 6 < D) (hc : 4*d^2 ≤ C^2)
    (he : 32*D+768*r*B^4 ≤ 4*d^2) (hD : D = R*C)
    (hr : (12+8*R)^2 ≤ 11*(7*r+4))
    (h : (8*D^2+8*D-48)*Q - 16*D*S*t + 7*r*t^2 +
      8*D*((2*U-2*S)*S-4*T*T+2*S*U) -
      768*r*B^4*(S^2+T^2+U^2) ≤ 4*E) :
    (2*D^2+2*D-12)*Q+2*t^2 ≤ E + tail3 C d t S T U := by
  subst D
  have j := mulR hc (Int.sq_nonneg S)
  have k := mulR he
    (show 0 ≤ S^2+T^2+U^2 by
      have := Int.sq_nonneg S
      have := Int.sq_nonneg T
      have := Int.sq_nonneg U
      omega)
  have l := mulR hr (Int.sq_nonneg t)
  have m := Int.sq_nonneg (11*C*S-(12+8*R)*t)
  have p := Int.mul_nonneg (show 0 ≤ R*C by omega) (Int.sq_nonneg (S+U))
  have q := Int.mul_nonneg (show 0 ≤ R*C by omega) (Int.sq_nonneg U)
  have w := Int.sq_nonneg (d*(T+U))
  unfold tail3
  grind

theorem sqUp {x y : Int} (h : 0 ≤ x) (k : x ≤ y) : x^2 ≤ y^2 := by
  have := Int.mul_le_mul k k h (by omega)
  grind

theorem strike (n : Nat) (hn : 1369 ≤ n) :
    let r : Int := n
    let R : Int := n.sqrt + 2
    let d := 32*R^2*r^2
    let C := R*r^2*d
    let D := R*C
    6 < D ∧ 0 < d ∧ 2*r^2*d ≤ C ∧
    r*(C+r^2*d)^2 ≤ D^2 ∧ (D-1)^2+r*(2*r^2)^2 ≤ D^2 ∧
    ∀ (x : Int → Int) (t : Int),
      let Q := sm n (fun i => x i ^ 2)
      let S := sm n x
      let T := sm n (fun i => i*x i)
      let U := sm n (fun i => i^2*x i)
      (2*D^2+2*D-12)*Q+2*t^2 ≤
        sm n (fun i => pair D t i (x i) S T U) + tail3 C d t S T U := by
  intro r R d C D
  have lo := Int.ofNat_le.mpr (Nat.sqrt_le n)
  have hi := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt n)
  simp only [Int.natCast_mul, Int.natCast_succ] at lo hi
  have hR : 39 ≤ R := by
    by_cases h : (n.sqrt:Int) ≤ 36
    · have := sqUp (show 0 ≤ (n.sqrt:Int)+1 by omega) (show (n.sqrt:Int)+1 ≤ 37 by omega)
      grind
    omega
  have hr : 1 ≤ r := by omega
  have low : (R-2)^2 ≤ r := by unfold r R; grind
  have hi' : r ≤ (R-1)^2 := by unfold r R; grind
  have a : 1 ≤ r^2 := by have := sqUp (by decide) hr; grind
  have b : 1 ≤ r^4 := by have := sqUp (by decide) a; grind
  have c : r ≤ R^2 := by grind
  have e := mulR c (show 0 ≤ r^4 by omega)
  have f := Int.mul_le_mul hr b (by decide) (by omega)
  have g := Int.mul_le_mul c a (by decide) (by omega)
  have i := mulR (sqUp (by omega) c) (show 0 ≤ r^4 by omega)
  have o := mulR hr (show 0 ≤ r by omega)
  have p := mulR (show r ≤ r^2 by grind) (show 0 ≤ r^4 by omega)
  have j : 0 < d := by unfold d; grind
  have k := mulR (show 2 ≤ R by omega)
    (Int.mul_nonneg (show 0 ≤ r^2 by omega) (show 0 ≤ d by omega))
  have l := mulR a (show 0 ≤ d by omega)
  have m : 2*d ≤ C := by unfold C; grind
  have u := sqUp (show 0 ≤ 2*d by omega) m
  have v := Int.mul_nonneg (show 0 ≤ R by omega) (show 0 ≤ 13*R-500 by omega)
  have w := mulR hi' (Int.sq_nonneg (C+r^2*d))
  have z := sqUp (Int.mul_nonneg (show 0 ≤ R-1 by omega)
    (show 0 ≤ C+r^2*d by grind))
    (show (R-1)*(C+r^2*d) ≤ D by unfold D C; grind)
  have ii : r*r^4 ≤ R^4*r^4 := by grind
  have de : D = 32*(R^4*r^4) := by unfold D C d; grind
  have dd : d^2 = 32*D := by unfold D C d; grind
  have bd : 32*(r*r^4) ≤ D := by omega
  have hd : 6 < D := by omega
  refine ⟨hd, j, by unfold C; grind, by grind, by grind, ?_⟩
  intro x t Q S T U
  exact finish r R r C d D Q S T U t _ hd (by grind) (by grind) rfl
    (by grind) (bulk n x D t S T U r (by omega) hr)
```

## 3. `oracle.py`

The independent oracle uses the rank-three factorization \(M=(D+1)I+VHV^\top\), with \(V_i=(1,i,i^2)\), and checks the resulting exact \(3\times3\) Schur correction by Sylvester's criterion.

```python
from math import isqrt

def check(r, mode=0):
    R = isqrt(r)+2
    d = 32*R**2*r**2
    C = R*r*r*d
    D = R*C
    if mode == 1:
        C = D
    if mode == 2:
        d = C
    if mode == 3:
        d = 0
    if mode == 4:
        C = 2*r*r*d
    u = r-1
    if C < d*u*(u+1) or r*(C+d*u*u)**2 > D*D:
        return False
    if (D-1)**2 + 4*r*u**4 > D*D:
        return False
    L = [(C,d,0),(C,0,d),(C,-d,-d)]
    if 5 <= mode <= 7:
        L[mode-5] = (0,0,0)
    if 8 <= mode <= 10:
        L[mode-8] = (C,0,0)
    s = u*r//2
    v = s*(2*r-1)//3
    p = [r,s,v,s*s,v*(3*r*r-3*r-1)//5]
    H = [(-2,0,2),(0,-4,0),(2,0,0)]
    J = range(3)
    W = [[sum(H[i][k]*p[k+j] for k in J) for j in J] for i in J]
    z = [W[i][0]+sum(l[i] for l in L) for i in J]
    z[0] += 2*D+1
    def K(i,j):
        q = 2*(D+1)*H[i][j]+sum(W[i][k]*H[k][j] for k in J)
        return (2*r+1)*(q+sum(l[i]*l[j] for l in L))-z[i]*z[j]
    a,b,c,e,f,g = [K(i,j) for i in J for j in range(i,3)]
    return a>0 and a*e>b*b and (a*e-b*b)*g+2*b*c*f>a*f*f+e*c*c

for r in range(1369,50001):
    if not check(r):
        raise ArithmeticError(r)
for m in range(1,11):
    if check(1369,m):
        raise ArithmeticError(("accepted",m))
print("PASS 48632 ranks, 10 rejections")
```

### Executed verification

| Check | Result |
|---|---|
| Lean 4.36.0 warning-as-error | PASS |
| Python `-I -B` | PASS |
| Python `-I -O -B` | PASS |
| Python `-I -B -W error` | PASS |
| Exact ranks per run | 48,632 |
| Negative controls per run | 10/10 rejected |
| AST `Assert` nodes | 0 |
| Direct Gram cross-check | PASS |

## 4. Headliner JSON

```json
{
  "title": "Three-moment rational realization reaches the sharp eventual slope two",
  "tex": "n_{\\min}(r)=2r+3\\quad(r\\ge1369)",
  "text": "A squared-distance perturbation of duplicated coordinate rows requires only three global moment-correction rows. The resulting rational realization matches the existing signed universal lower barrier.",
  "evidence": "Lean 4.36.0 Pure Init integer energy certificate compiled with warnings as errors. Independent exact-integer Schur oracle passed 48632 ranks and rejected 10 negative controls in each of three execution modes. Geometric equality uses Foundation-0/math0#203.",
  "problem": "Sharp asymptotic Hilbert-Book signed-inertia realization count"
}
```