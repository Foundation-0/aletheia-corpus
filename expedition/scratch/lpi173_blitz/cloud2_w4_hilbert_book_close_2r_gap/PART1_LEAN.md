1. **Theorem — Optimal additive constant three for Hilbert-Book matrices.**
2. Let \(A\in\mathbb Z_{\ge0}^{n\times r}\), \(D>0\), and \(r\ge1\).
3. Assume \(\sum_j A_{ij}^2\le D^2\) for every row.
4. Assume \(\|Ax-t\mathbf1\|^2>2D^2\|x\|^2\) whenever \((x,t)\ne(0,0)\).
5. **Universal conclusion:** \(\boxed{n\ge\max(9,2r+3)}\).
6. More sharply, \(n(r-1)>2r^2\) for every \(r\ge2\).
7. The proof uses only coordinate tests \(x=ke_j,\ t=D\).
8. Set \(Q=\sum_{ij}A_{ij}^2\) and \(P=D\sum_{ij}A_{ij}\).
9. Entrywise nonnegativity and row control imply \(Q\le P\) and \(Q\le nD^2\).
10. Summation gives \(2rk^2D^2<k^2Q-2kP+nrD^2\).
11. Consequently \(2rk^2<n(k^2-2k+r)\) for every integer \(k\ge2\).
12. Choosing \(k=r\) yields \(n>2r+2+2/(r-1)\) for \(r\ge2\).
13. Choosing \(k=2\) yields \(n>8\) universally.
14. Combined with the supplied upper bound, \(n_{\min}(r)=2r+3\) for \(r\ge1369\).
15. Lean 4.36.0 verified the universal obstruction with zero axiom dependencies. The separate rank-37 construction remains analytically proved, pending Lean formalization.

```lean
import Init

namespace Book

theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem turn (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← assoc, Nat.mul_comm a b, assoc]

theorem cancel {a b c : Nat} (h : a*c < b*c) : a < b :=
  (Nat.lt_or_ge a b).elim id fun e =>
    False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right c e) h)

def S : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m+1, f => S m f + f m

theorem mono {m : Nat} (f g : Nat → Nat)
    (h : ∀ i, i < m → f i ≤ g i) :
    S m f ≤ S m g := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    exact Nat.add_le_add
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h m (Nat.lt_succ_self m))

theorem item {m j : Nat} (f : Nat → Nat) (hj : j < m) :
    f j ≤ S m f := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ m ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with
    | inl e => rw [e]; exact Nat.le_add_left _ _
    | inr e => exact Nat.le_trans (ih e) (Nat.le_add_right _ _)

theorem plus (m : Nat) (f g : Nat → Nat) :
    S m (fun i => f i + g i) = S m f + S m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [S, ih, S, S, ← Nat.add_assoc,
        Nat.add_right_comm (S m f) (S m g), Nat.add_assoc]

theorem swap (n r : Nat) (f : Nat → Nat → Nat) :
    S r (fun j => S n (fun i => f i j)) =
      S n (fun i => S r (f i)) := by
  induction r with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  | succ r ih =>
    rw [S, ih]
    exact (plus n (fun i => S r (f i)) (fun i => f i r)).symm

theorem total {r a b c : Nat} (f : Nat → Nat)
    (h : ∀ j, j < r → a ≤ b*f j+c) :
    r*a ≤ b*S r f+r*c := by
  induction r with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ r ih =>
    have p := Nat.add_le_add
      (ih fun j hj => h j (Nat.lt_succ_of_lt hj))
      (h r (Nat.lt_succ_self r))
    rw [Nat.succ_mul, S, Nat.mul_add, Nat.succ_mul r c,
        ← Nat.add_assoc, Nat.add_right_comm (b*S r f),
        Nat.add_assoc]
    exact p

def sq (v : Nat → Nat) (j : Nat) := v j * v j

def col (n : Nat) (A : Nat → Nat → Nat) (j : Nat) :=
  S n (fun i => sq (A i) j)

def Rows (n r D : Nat) (A : Nat → Nat → Nat) :=
  ∀ i, i < n → S r (sq (A i)) ≤ D*D

def Tests (n r D k : Nat) (A : Nat → Nat → Nat) :=
  ∀ j, j < r →
    2*k*S n (fun i => A i j*D) + 2*(k*k)*(D*D) <
    k*k*col n A j + n*(D*D)

variable {n r D : Nat} {A : Nat → Nat → Nat}

theorem mass (h : Rows n r D A) :
    S r (col n A) ≤ n*(D*D) := by
  unfold col
  rw [swap n r (fun i => sq (A i))]
  induction n with
  | zero => rw [Nat.zero_mul]; exact Nat.le_refl _
  | succ n ih =>
    rw [S, Nat.succ_mul]
    exact Nat.add_le_add
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (h n (Nat.lt_succ_self n))

theorem cap (h : Rows n r D A) (j : Nat) (hj : j < r) :
    col n A j ≤ S n (fun i => A i j*D) := by
  apply mono
  intro i hi
  apply Nat.mul_le_mul_left
  have e : A i j*A i j ≤ D*D :=
    Nat.le_trans (item (sq (A i)) hj) (h i hi)
  cases Nat.lt_or_ge D (A i j) with
  | inr b => exact b
  | inl b =>
    have u := Nat.mul_lt_mul_of_pos_left b
      (Nat.lt_of_le_of_lt (Nat.zero_le D) b)
    exact False.elim (Nat.not_lt_of_ge e
      (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_right D (Nat.le_of_lt b)) u))

theorem budget (m : Nat) (h : Rows n r D A)
    (t : Tests n r D (m+2) A) :
    r*(2*((m+2)*(m+2))*(D*D)+1) ≤
      (m*(m+2)+r)*n*(D*D) := by
  let k := m+2
  have b (j : Nat) (hj : j < r) :
      2*(k*k)*(D*D)+1 ≤ m*k*col n A j+n*(D*D) := by
    have u := Nat.lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_left (2*k) (cap h j hj))
      (2*(k*k)*(D*D))) (t j hj)
    have e : k*k = 2*k+m*k := by
      rw [← dist, Nat.add_comm 2 m]
    change 2*k*col n A j+2*(k*k)*(D*D) <
      k*k*col n A j+n*(D*D) at u
    have v : k*k*col n A j+n*(D*D) =
        2*k*col n A j+(m*k*col n A j+n*(D*D)) := by
      rw [e, dist, Nat.add_assoc]
    rw [v] at u
    exact Nat.lt_of_add_lt_add_left u
  have a := total (col n A) b
  have c := Nat.add_le_add_right
    (Nat.mul_le_mul_left (m*k) (mass h)) (r*(n*(D*D)))
  rw [assoc (m*(m+2)+r), dist (m*(m+2)) r]
  exact Nat.le_trans a c

theorem scale (hr : 0 < r) (m : Nat) (h : Rows n r D A)
    (t : Tests n r D (m+2) A) :
    r*(2*((m+2)*(m+2))) < (m*(m+2)+r)*n := by
  apply cancel (c := D*D)
  rw [assoc]
  exact Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hr)
    (budget m h t)

theorem sharp (m : Nat) (h : Rows n (m+2) D A)
    (t : Tests n (m+2) D (m+2) A) :
    2*((m+2)*(m+2)) < (m+1)*n := by
  have p := scale (Nat.zero_lt_succ _) m h t
  rw [← Nat.succ_mul, assoc, turn (m+1)] at p
  apply cancel (c := m+2)
  rw [Nat.mul_comm _ (m+2), Nat.mul_comm ((m+1)*n)]
  exact p

theorem lower (hr : 0 < r) (h : Rows n r D A)
    (t : ∀ k, Tests n r D k A) :
    9 ≤ n ∧ 2*r+3 ≤ n := by
  have a := scale hr 0 h (t 2)
  rw [Nat.zero_mul, Nat.zero_add r,
      Nat.mul_comm r, Nat.mul_comm r n] at a
  have z : 9 ≤ n := cancel a
  refine ⟨z, ?_⟩
  match r with
  | 0 => exact Nat.le_trans (show 2*0+3 ≤ 9 by decide) z
  | 1 => exact Nat.le_trans (show 2*1+3 ≤ 9 by decide) z
  | m+2 =>
    have p := sharp m h (t _)
    have e : (m+1)*(2*(m+2)+2)+2 =
        2*((m+2)*(m+2)) := by
      rw [← Nat.mul_succ, turn, ← Nat.mul_succ,
          Nat.succ_mul (m+1) (m+2),
          Nat.mul_succ (m+1) (m+2)]
      rfl
    cases Nat.lt_or_ge (2*(m+2)+2) n with
    | inl b => exact b
    | inr b =>
      rw [← e] at p
      exact False.elim (Nat.not_lt_of_ge
        (Nat.le_trans (Nat.mul_le_mul_left (m+1) b)
          (Nat.le_add_right _ 2)) p)

end Book

#print axioms Book.budget
#print axioms Book.scale
#print axioms Book.sharp
#print axioms Book.lower
```