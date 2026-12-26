1. **The four-orbit super-Vandermonde theorem.** Let \(f_q(x)=qx(1+x)\), \(q\ge1\), and \(X=(a,b,c,d)\in\mathbb Z_{>0}^4\).
2. Define \(D_q(X)=\det[f_q^{\circ j}(x_i)]_{1\le i\le4,\;0\le j\le3}\).
3. Put \(\Delta(X)=\prod_{i<j}(x_j-x_i)\) and \(B_q(X)=q^{10}abcd\,\Delta(X)\).
4. Let \(h_r^{(i)}=h_r(x_1,\ldots,x_i)\) denote complete homogeneous symmetric polynomials, with \(h_1^{(0)}=0\).
5. Set \(H_q(s,h,k)=6+4q+(2+6q)s+4qh+qk\).
6. Define \(R_q(X)=10+2q+\sum_{i=1}^4x_i(2+h_1^{(i-1)})H_q(h_1^{(i)},h_2^{(i)},h_3^{(i)})\).
7. **Exact factorization:** \(\boxed{D_q(X)=B_q(X)R_q(X)},\quad R_q(X)>0\).
8. **Universal nonsingularity:** \(D_q(X)\ne0\iff\Delta(X)\ne0\). Every positive quadratic-orbit order-four Hankel determinant is strictly positive.
9. For distinct nodes, \(\boxed{v_p(D)=10v_p(q)+\sum_i v_p(x_i)+v_p(\Delta)+v_p(R)}\).
10. If \(g\mid\gcd(X)\), then \(R_q(X)\equiv L_q(X):=10+2q+(12+8q)\sum_i x_i\pmod{g^2}\).
11. Writing \(N=v_p(B)\), for every \(k\le2v_p(g)\), \(p^{N+k}\mid D\iff p^k\mid L_q(X)\).
12. For odd \(p\mid\gcd(X)\), fix \(X\) and define \(r_0=0,\quad r_{j+1}=r_j+\frac{p-1}{2}R_{r_j}(X)\).
13. **All-depth classification:** \(\boxed{p^{N+k}\mid D_q(X)\iff q\equiv r_k\pmod{p^k}}\) for every \(k\ge0\).
14. **Sharp boundary:** At \(p=5\), Hankel pairs \((q,u_0)=(5,40),(15,30)\) yield \((N,v_5(D),v_5(L))=(30,32,3),(30,33,2)\), defeating cubic extension in both directions.
15. **Novelty:** The explicit positive residual, sharp congruence and lifting classification extend classical generalized Vandermonde methods. Lean 4.36.0 verified, with absolute research priority unconfirmed.

```lean
import Init

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

structure Row where
  x : Int
  y : Int
  z : Int
  w : Int

def minor (a b c : Row) :=
  a.y*(b.z*c.w-b.w*c.z) - a.z*(b.y*c.w-b.w*c.y) + a.w*(b.y*c.z-b.z*c.y)

def det (a b c d : Row) :=
  a.x*minor b c d - b.x*minor a c d + c.x*minor a b d - d.x*minor a b c

def f (q x : Int) := q*x*(1+x)
def orbit (q x : Int) : Row := ⟨x, f q x, f q (f q x), f q (f q (f q x))⟩
def D (q a b c d : Int) := det (orbit q a) (orbit q b) (orbit q c) (orbit q d)

def liftRow (q t : Int) (r : Row) : Row :=
  let y := q*(r.x+r.y)
  let z := q*y+q^3*(r.y+r.z)
  ⟨t*r.x,t*y,t*z,t*(q*z+q^5*(r.y+r.z+q*r.w))⟩

def red (q x : Int) : Row :=
  ⟨1,x,x^2*(2+x),x^2*(1+x)^3*(2+q*x*(1+x))⟩

theorem step (q x : Int) : orbit q x = liftRow q x (red q x) := by
  unfold orbit f liftRow red
  dsimp only
  congr 1 <;> grind only

theorem cols (q a b c d : Int) (A B C E : Row) :
    det (liftRow q a A) (liftRow q b B) (liftRow q c C) (liftRow q d E) =
    q^10*a*b*c*d*det A B C E := by
  unfold det minor liftRow
  dsimp only
  grind only

def H (q s h k : Int) := 6+4*q+(2+6*q)*s+4*q*h+q*k

def R (q a b c d : Int) :=
  let s := a+b
  let h := a^2+b*s
  let k := a^3+b*h
  let t := s+c
  let i := h+c*t
  let j := k+c*i
  let u := t+d
  let l := i+d*u
  10+2*q+2*a*H q a (a^2) (a^3)+b*(2+a)*H q s h k+
    c*(2+s)*H q t i j+d*(2+t)*H q u l (j+d*l)

def V (a b c d : Int) := (b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c)

theorem rows (q a b c d : Int) :
    det (red q a) (red q b) (red q c) (red q d) = V a b c d * R q a b c d := by
  unfold det minor red V R H
  dsimp only
  grind only

def B (q a b c d : Int) := q^10*a*b*c*d*V a b c d

theorem factor (q a b c d : Int) : D q a b c d = B q a b c d * R q a b c d := by
  unfold D B
  rw [step, step, step, step, cols, rows, ← Int.mul_assoc]

theorem positive (q a b c d : Int) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) : 0 < R q a b c d := by
  unfold R H
  dsimp only
  repeat first | assumption | apply Int.add_pos | apply Int.mul_pos | apply Int.pow_pos | decide

theorem regular (q a b c d : Int) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) : D q a b c d ≠ 0 ↔ V a b c d ≠ 0 := by
  rw [factor]
  have hr := positive q a b c d hq ha hb hc hd
  simp [B, Int.mul_eq_zero, Int.pow_ne_zero (Int.ne_of_gt hq),
    Int.ne_of_gt ha, Int.ne_of_gt hb, Int.ne_of_gt hc, Int.ne_of_gt hd, Int.ne_of_gt hr]

def Exact (p : Int) (n : Nat) (x : Int) := p^n ∣ x ∧ ¬ p^(n+1) ∣ x

def Prime (p : Int) := 1 < p ∧ ∀ x y : Int, p ∣ x*y → p ∣ x ∨ p ∣ y

theorem shift {p x : Int} {n : Nat} (hp : Prime p) (hx : Exact p n x)
    (y : Int) (k : Nat) : p^(n+k) ∣ x*y ↔ p^k ∣ y := by
  obtain ⟨h, e⟩ := hx
  obtain ⟨u, rfl⟩ := h
  have h0 : p ≠ 0 := Int.ne_of_gt (Int.lt_trans (by decide) hp.1)
  rw [Int.pow_succ, Int.mul_dvd_mul_iff_left (Int.pow_ne_zero h0)] at e
  rw [Int.pow_add, Int.mul_assoc, Int.mul_dvd_mul_iff_left (Int.pow_ne_zero h0)]
  suffices ∀ z : Int, p^k ∣ u*z → p^k ∣ z from
    ⟨this y, Int.dvd_mul_of_dvd_right⟩
  induction k with
  | zero => intro z _; simp
  | succ k ih =>
    intro z hz
    rw [Int.pow_succ, Int.mul_comm (p^k)] at hz ⊢
    obtain ⟨t, rfl⟩ := (hp.2 u z (Int.dvd_trans (Int.dvd_mul_right p _) hz)).resolve_left e
    rw [Int.mul_left_comm, Int.mul_dvd_mul_iff_left h0] at hz
    exact Int.mul_dvd_mul (Int.dvd_refl p) (ih t hz)

theorem valuation {q a b c d p : Int} {n : Nat} (hp : Prime p)
    (hx : Exact p n (B q a b c d)) (k : Nat) :
    Exact p (n+k) (D q a b c d) ↔ Exact p k (R q a b c d) := by
  unfold Exact
  rw [factor, Nat.add_assoc, shift hp hx, shift hp hx]

def L (q a b c d : Int) := 10+2*q+(12+8*q)*(a+b+c+d)

theorem jet (q g a b c d : Int) :
    g^2 ∣ R q (g*a) (g*b) (g*c) (g*d) - L q (g*a) (g*b) (g*c) (g*d) := by
  let s := a+b
  let h := a^2+b*s
  let k := a^3+b*h
  let t := s+c
  let i := h+c*t
  let j := k+c*i
  let u := t+d
  let l := i+d*u
  let F := fun (x y z w v : Int) =>
    x*(y*(6+4*q)+(2+g*y)*((2+6*q)*z+4*q*g*w+q*g^2*v))
  refine ⟨F a 0 a (a^2) (a^3) + F b a s h k + F c s t i j + F d t u l (j+d*l), ?_⟩
  unfold L R H
  dsimp only [F,l,u,j,i,t,k,h,s]
  grind only

theorem law {q a b c d p g : Int} {n : Nat} (hp : Prime p)
    (hx : Exact p n (B q (g*a) (g*b) (g*c) (g*d))) (k : Nat) (hk : p^k ∣ g^2) :
    p^(n+k) ∣ D q (g*a) (g*b) (g*c) (g*d) ↔ p^k ∣ L q (g*a) (g*b) (g*c) (g*d) := by
  rw [factor, shift hp hx]
  exact Int.dvd_iff_dvd_of_dvd_sub (Int.dvd_trans hk (jet q g a b c d))

def hank (G : Int → Int → Int → Int → Int → Int) (q x : Int) :=
  G q x (f q x) (f q (f q x)) (f q (f q (f q x)))

theorem sharp :
    Exact 5 30 (hank B 5 40) ∧ Exact 5 32 (hank D 5 40) ∧
    Exact 5 3 (hank L 5 40) ∧ Exact 5 33 (hank D 15 30) ∧
    Exact 5 30 (hank B 15 30) ∧ Exact 5 2 (hank L 15 30) := by
  unfold Exact
  decide +kernel

def root (F : Int → Int) (m : Int) : Nat → Int
  | 0 => 0
  | k+1 => let r := root F m k; r + m*F r

theorem liftLaw (F : Int → Int) (m p S : Int) (hp : Prime p)
    (hs : p ∣ 1+m*S) (hf : ∀ x y, F x = F y + S*(x-y)) (q : Int) (k : Nat) :
    p^k ∣ F q ↔ p^k ∣ q-root F m k := by
  have hu : Exact p 0 S := by
    simp only [Exact, Nat.zero_add, Int.pow_zero, Int.pow_one, Int.one_dvd, true_and]
    intro h
    have := (Int.dvd_add_left (Int.dvd_mul_of_dvd_right (b := m) h)).mp hs
    have h1 := hp.1
    exact absurd (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega)) (by decide)
  have hr : p^k ∣ F (root F m k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let r := root F m k
      have e : F (r+m*F r) = F r*(1+m*S) := by rw [hf _ r]; grind only
      rw [root, e, Int.pow_succ]
      exact Int.mul_dvd_mul ih hs
  have h := shift hp hu (q-root F m k) k
  rw [Nat.zero_add] at h
  rw [hf q (root F m k), Int.dvd_add_right hr, h]

theorem allDepths {p m a b c d q : Int} {n : Nat} (hp : Prime p) (hm : p = 1+2*m)
    (hx : Exact p n (B q (p*a) (p*b) (p*c) (p*d))) (k : Nat) :
    p^(n+k) ∣ D q (p*a) (p*b) (p*c) (p*d) ↔
    p^k ∣ q-root (fun z => R z (p*a) (p*b) (p*c) (p*d)) m k := by
  rw [factor, shift hp hx]
  let F := fun z => R z (p*a) (p*b) (p*c) (p*d)
  apply liftLaw F m p (F 1-F 0) hp
  · obtain ⟨u, hu⟩ := jet 1 p a b c d
    obtain ⟨v, hv⟩ := jet 0 p a b c d
    refine ⟨1+m*(8*(a+b+c+d)+p*(u-v)), ?_⟩
    unfold L at hu hv
    dsimp only [F]
    grind only
  · intro x y
    unfold F R H
    dsimp only
    grind only
```