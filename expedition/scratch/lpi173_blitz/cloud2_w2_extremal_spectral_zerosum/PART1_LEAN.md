1. **Theorem — Exact three-support Davenport spectrum of integer rectangles.**
2. Let \(2\le m\le n\) and \(R=([-m,m]\times[-n,n])\cap\mathbb Z^2\).
3. Let \(D^{(3)}(R)\) denote the maximum length of a minimal zero-sum sequence supported on exactly three vectors.
4. Define \(A=\{(i,j)\in\mathbb Z_{>0}^2:\gcd(i,m)=\gcd(j,n)=\gcd(2m-i,2n-j)=1\}\).
5. Put \(\delta(m,n)=\min_{(i,j)\in A}ij\).
6. **Exact extremum:** \(\boxed{D^{(3)}(R)=4mn-\delta(m,n)}\).
7. **Sharp spectrum:** Every \(L>4mn-2m\) occurs precisely when \(L=4mn-ij\) for some \((i,j)\in A\).
8. The witness \((2m-1,1)\) guarantees \(1\le\delta(m,n)\le2m-1\).
9. Extremal supports have normalized form \((-m,n-j),(m-i,-n),(m,n)\).
10. Their multiplicities are \(n(2m-i),m(2n-j),ni+mj-ij\).
11. The decisive determinant identity is \(gL+(z-y)(w-u)=(z-x)(w-v)\).
12. [Girard–Plagne](https://arxiv.org/abs/2610.16562) establishes the square extremum \(4m^2-q(m)\).
13. For \(m<n\), the new lower bound \(4mn-2m+1\) strictly improves both the inscribed-square and radius-one strip bounds.
14. No matching rectangular spectrum theorem was located. Publication priority remains unconfirmed.
15. **Lean 4.36.0 PASS** for normalized rank-two circuits, with dependencies restricted to `[propext, Classical.choice, Quot.sound]`. Normalization and collinear reduction remain informal.

```lean
import Init

def Circuit (m n l : Int) : Prop :=
  ∃ x y z u v w a b c p q r : Int,
    -m ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ m ∧
    -n ≤ u ∧ u ≤ w ∧ w ≤ n ∧ -n ≤ v ∧ v ≤ n ∧
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x*v-y*u ∧ l = a+b+c ∧
    a*x+b*y+c*z = 0 ∧ a*u+b*v+c*w = 0 ∧
    p*a+q*b+r*l = 1

def Test (m n l : Int) : Prop :=
  ∃ i j p q r : Int,
    0 < i ∧ 0 < j ∧ l = 2*m*(2*n)-i*j ∧ p*(n*(2*m-i))+q*(m*(2*n-j))+r*l = 1

theorem band {m n l : Int} (hm : 2 ≤ m) (hn : m ≤ n)
    (hl : 2*m*(2*n)-2*m < l) : Circuit m n l ↔ Test m n l := by
  constructor
  · rintro ⟨x,y,z,u,v,w,a,b,c,p,q,r,hx,hxy,hyz,hz,hu,huw,hw,hv,_,ha,hb,hc,hd,e,hx0,hy0,H⟩
    let g := p*(y*w-z*v)+q*(z*u-x*w)+r*(y*w-z*v+(z*u-x*w)+(x*v-y*u))
    have A : y*w-z*v = g*a := by grind
    have B : z*u-x*w = g*b := by grind
    have C : x*v-y*u = g*c := by grind
    have hg := Int.pos_of_mul_pos_left (show 0 < g*c by omega) hc
    have E : g*l+(z-y)*(w-u) = (z-x)*(w-v) := by grind
    have := Int.mul_nonneg (show 0 ≤ z-y by omega) (show 0 ≤ w-u by omega)
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ g by omega) (show 0 ≤ l by omega)
    have := Int.mul_le_mul_of_nonneg_left (show w-v ≤ 2*n by omega) (show 0 ≤ z-x by omega)
    have X : z-x = 2*m := by
      have t : (2*m-1)*(2*n) < (z-x)*(2*n) := by rw [Int.sub_mul, Int.one_mul]; omega
      have := Int.lt_of_mul_lt_mul_right t (by omega)
      omega
    rw [X] at E
    have t : 2*m*(2*n-1) < 2*m*(w-v) := by rw [Int.mul_sub, Int.mul_one]; omega
    have := Int.lt_of_mul_lt_mul_left t (by omega)
    have ends : x = -m ∧ z = m ∧ v = -n ∧ w = n := by omega
    rw [show w-v = 2*n by omega] at E
    have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ 2*n by omega) (show 0 ≤ 2*m by omega)
    have := Int.lt_of_mul_lt_mul_right (show g*l < 2*l by omega) (by omega)
    have D : g = 1 := by omega
    refine ⟨m-y,n-u,p,q,r,?_,?_,by grind,by grind⟩
    · by_cases h : y = m
      · have := Int.le_of_dvd (show (0:Int) < 1 by omega)
          (show m ∣ 1 from ⟨2*n*p+(n+u)*q+4*n*r,by grind⟩)
        omega
      omega
    · by_cases h : u = n
      · have := Int.le_of_dvd (show (0:Int) < 1 by omega)
          (show n ∣ 1 from ⟨(m+y)*p+2*m*q+4*m*r,by grind⟩)
        omega
      omega
  · rintro ⟨i,j,p,q,r,hi,hj,e,H⟩
    have s := Int.mul_pos hi hj
    have := Int.le_of_dvd s (show i ∣ i*j from ⟨j,rfl⟩)
    have := Int.le_of_dvd s (show j ∣ i*j from ⟨i,Int.mul_comm _ _⟩)
    have A := Int.mul_pos (show 0 < n by omega) (show 0 < 2*m-i by omega)
    have B := Int.mul_pos (show 0 < m by omega) (show 0 < 2*n-j by omega)
    have C : 0 < n*i+m*j-i*j := by
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ i by omega) (show 0 ≤ n by omega)
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) (show 0 ≤ m by omega)
      omega
    have T : -m*(-n)-(m-i)*(n-j) = n*i+m*j-i*j := by grind
    refine ⟨-m,m-i,m,n-j,-n,n,_,_,_,p,q,r,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      A,B,C,?_,by grind,by grind,by grind,H⟩ <;> omega

def Peak (m n : Int) : Prop :=
  ∃ l, 2*m*(2*n)-2*m < l ∧ Circuit m n l ∧ Test m n l ∧ ∀ k, Circuit m n k ∨ Test m n k → k ≤ l

theorem climb {m n l : Int} (hm : 2 ≤ m) (hn : m ≤ n)
    (hl : 2*m*(2*n)-2*m < l) (t : Test m n l) : Peak m n := by
  by_cases h : ∃ k, l < k ∧ Test m n k
  · obtain ⟨k,hk,tk⟩ := h
    exact climb hm hn (by omega) tk
  refine ⟨l,hl,(band hm hn hl).2 t,t,fun k s => ?_⟩
  by_cases e : l < k
  · rw [band hm hn (show 2*m*(2*n)-2*m < k by omega)] at s
    exact False.elim (h ⟨k,e,s.elim id id⟩)
  omega
termination_by (2*m*(2*n)-l).toNat
decreasing_by
  obtain ⟨i,j,_,_,_,hi,hj,_,_⟩ := tk
  have := Int.mul_pos hi hj
  omega

theorem sharp {m n : Int} (hm : 2 ≤ m) (hn : m ≤ n) : Peak m n := by
  apply climb (l := 2*m*(2*n)-2*m+1) hm hn (by omega)
  exact ⟨2*m-1,1,0,-2,1,by omega,by omega,by grind,by grind⟩

#print axioms band
#print axioms sharp
```