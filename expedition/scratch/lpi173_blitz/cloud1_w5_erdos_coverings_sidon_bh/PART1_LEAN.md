1. **Theorem — Exact shifted distinct weighted Schur thresholds.**
2. Let \(k\ge2\) and \(s\ge1\) be arbitrary integers.
3. Define \(D_k(s)\) as the least \(N\) such that every two-coloring of \([s,N]\) admits
4. pairwise distinct monochromatic integers satisfying \(x+ky=z\).
5. **Exact formula:** \(\boxed{D_k(s)=(k^2+3k+1)s+k+2}\).
6. Consequently, \(\boxed{D_k(1)=(k+1)(k+3)}\).
7. Set \(p=(k+1)s+1\), \(m=(k+1)p+1\), and \(N=m+ks\).
8. **Lower bound:** color \([s,p-1]\cup[m,N-1]\) red.
9. Color \([p,m-1]\) blue, obtaining a sharp avoiding coloring.
10. **Upper bound:** the forcing certificate first establishes monochromaticity of \([s,2s]\).
11. It then forces \(q=p+1-k\) to share that color, yielding an endpoint contradiction.
12. Khamseh (2020) established the repetition-allowed benchmark \(k^2+3k+1\).
13. Distinctness therefore increases the ordinary threshold by exactly \(k+2\).
14. **Novelty:** independently derived two-parameter theorem. Publication priority remains unconfirmed.
15. **Verification:** Lean 4.36.0, `import Init` only, kernel-checked with zero proof gaps.

```lean
import Init

def Hit (k s n : Nat) (f : Nat → Bool) : Prop :=
  ∃ x y, s ≤ x ∧ s ≤ y ∧ x ≠ y ∧ x < x+k*y ∧ y < x+k*y ∧
    x+k*y ≤ n ∧ f x = f y ∧ f (x+k*y) = f x

def top (k s : Nat) := s + k*s + k*s + k*s + k*(k*s) + k + 2

variable {k s n : Nat} {f : Nat → Bool}

theorem two {a b c : Bool} (h : a ≠ b) (g : c ≠ b) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem step (K : 2 ≤ k) (S : 1 ≤ s) (H : ¬Hit k s n f)
    (x y : Nat) (a : s ≤ x) (b : s ≤ y) (e : x ≠ y)
    (u : x+k*y ≤ n) (h : f x = f y) : f (x+k*y) ≠ f x := by
  have := Nat.le_mul_of_pos_left y (show 0 < k by omega)
  exact fun g => H ⟨x,y,a,b,e,by omega,by omega,u,h,g⟩

macro "edge " F:term:max x:term:max y:term:max : term =>
  `($F $x $y (by omega) (by omega) (by omega) (by omega))

theorem small (K : 2 ≤ k) (S : 1 ≤ s) (H : ¬Hit k s (top k s) f)
    (b : Nat) (B : s < b) (U : b ≤ s+s) : f b = f s := by
  have F := step K S H
  by_cases bad : f b = f s
  · exact bad
  exfalso
  have pick (x : Nat) : f x = f s ∨ f x = f b := by
    by_cases e : f x = f s
    · exact .inl e
    · exact .inr (two e bad)
  have far (d : Nat) (D : s < d ∧ d ≠ b ∧ d ≠ s+b) (L : d+k*s+k*b ≤ top k s) :
      f d ≠ f (s+b) := by
    have := Nat.mul_le_mul_right s K
    have ab := Nat.mul_add k s b
    intro g
    have r := (edge F d (s+b)) g
    rw [Nat.mul_add, ← Nat.add_assoc] at r
    rcases pick d with h | h
    · have v := (edge F d s) h
      have w := (edge F (d+k*s) b) (two v (by rw [h]; exact bad))
      exact v (two (Ne.symm w) (Ne.symm r))
    · have v := (edge F d b) h
      have w := (edge F (d+k*b) s) (two v (by rw [h]; exact Ne.symm bad))
      rw [Nat.add_right_comm d] at r
      exact v (two (Ne.symm w) (Ne.symm r))
  have A := Nat.mul_le_mul_left k U
  rw [Nat.mul_add] at A
  have C := Nat.mul_le_mul_right s K
  have E := Nat.mul_le_mul_right (k*s) K
  have P := Nat.le_mul_of_pos_right k S
  let d := if b ≠ s+1 then s+1 else if s = 1 then 4 else s+2
  have D : s < d ∧ d ≠ b ∧ d ≠ s+b ∧ d ≤ s+3 := by
    unfold d
    split <;> try split
    all_goals omega
  have L : d+k*b+k*s+k*b ≤ top k s := by unfold top; omega
  have M := Nat.mul_le_mul_left k (Nat.le_of_lt B)
  have v := far d (by omega) (by omega)
  rcases pick d with h | h
  · exact (edge F d s) h (two (far (d+k*s) (by omega) (by omega)) v)
  · exact (edge F d b) h (two (far (d+k*b) (by omega) L) v)

theorem upper (K : 2 ≤ k) (S : 1 ≤ s) (f : Nat → Bool) :
    Hit k s (top k s) f := by
  apply Classical.byContradiction
  intro H
  have F := step K S H
  have G := small K S H
  have a := G (s+1) (by omega) (by omega)
  have c := G (s+s) (by omega) (by omega)
  let p := s+1+k*s
  let q := s+2+k*s-k
  have A := Nat.le_mul_of_pos_right k S
  have B := Nat.mul_le_mul_right s K
  have C := Nat.mul_le_mul_right (k*s) K
  have P : k*p = k*s+k+k*(k*s) := by
    simp [p, Nat.mul_add]
  have T : k*(s+s) = k*s+k*s := Nat.mul_add ..
  have Q : k*q+k*k = k*s+(k+k)+k*(k*s) := by
    rw [← Nat.mul_add, show q+k = s+2+k*s by unfold q; omega]
    simp [Nat.mul_add, Nat.mul_two]
  have D := Nat.mul_le_mul_left k K
  have L : top k s = s+k*s+k*s+k*s+k*(k*s)+k+2 := rfl
  have pp : p = s+1+k*s := rfl
  have qq : q+k = s+2+k*s := by unfold q; omega
  have st : k*(s+1) = k*s+k := by simp [Nat.mul_add]
  have u : f p ≠ f s := by
    rw [← a]
    exact (edge F (s+1) s) a
  have r : f q = f s := by
    by_cases h : f q = f s
    · exact h
    exfalso
    have j := (edge F p q) (two u h)
    have i := two j (Ne.symm u)
    have w : f (p+k*s) ≠ f s := by
      intro e
      by_cases X : s = 1
      · have W := (edge F (p+k*s) (s+s)) (e.trans c.symm)
        have eq : q = s+s+s := by unfold q; rw [X, Nat.mul_one]; omega
        rw [show p+k*s+k*(s+s) = p+k*q by rw [eq, Nat.mul_add k (s+s)]; omega] at W
        exact W (i.trans e.symm)
      · have W := (edge F (s+1) (s+s)) (a.trans c.symm)
        rw [show s+1+k*(s+s) = p+k*s by unfold p; omega] at W
        exact W (e.trans a.symm)
    have l := (edge F (p+k*s) q) (two w h)
    have R := (edge F (p+k*q) s) i
    rw [Nat.add_right_comm p] at R
    exact R ((two l (Ne.symm w)).trans i.symm)
  have b : f (s+2) = f s := by
    by_cases X : s = 1
    · rw [show s+2 = q by unfold q; rw [X, Nat.mul_one]; omega]
      exact r
    · exact G _ (by omega) (by omega)
  have v := (edge F (s+2) s) b
  rw [b] at v
  have z := (edge F q (s+1)) (r.trans a.symm)
  rw [r, show q+k*(s+1) = s+2+k*s+k*s by
    rw [Nat.mul_add, Nat.mul_one]; unfold q; omega] at z
  have m := (edge F (s+2+k*s) p) (two v u)
  have t := (edge F (s+2+k*s+k*s) p) (two z u)
  have i := two m (Ne.symm v)
  have o := two t (Ne.symm z)
  have R := (edge F (s+2+k*s+k*p) s) i
  rw [Nat.add_right_comm (s+2+k*s)] at R
  exact R (o.trans i.symm)

theorem sharp (k s : Nat) (K : 2 ≤ k) (S : 1 ≤ s) :
    (∀ f, Hit k s (top k s) f) ∧ ∃ f, ¬Hit k s (top k s-1) f := by
  refine ⟨upper K S, ?_⟩
  let p := s+1+k*s
  let m := s+2+k*s+k*p
  refine ⟨fun x => decide (p ≤ x ∧ x < m), ?_⟩
  rintro ⟨x,y,X,Y,E,_,_,L,h,g⟩
  have P : k*p = k*s+k+k*(k*s) := by simp [p, Nat.mul_add]
  have N : top k s = m+k*s := by unfold top m; omega
  have D : p = s+1+k*s := rfl
  have M : m = s+2+k*s+k*p := rfl
  have A := Nat.mul_le_mul_left k Y
  have B := Nat.mul_le_mul_right s K
  have C := Nat.mul_le_mul_right y K
  have I : s < y → k*s+k ≤ k*y := by
    intro e
    simpa [Nat.mul_add] using Nat.mul_le_mul_left k e
  have J : p < y → k*p+k ≤ k*y := by
    intro e
    simpa [Nat.mul_add] using Nat.mul_le_mul_left k e
  have O : y < p → k*y ≤ k*p := fun e => Nat.mul_le_mul_left k (Nat.le_of_lt e)
  have YP : p ≤ y → k*p ≤ k*y := Nat.mul_le_mul_left k
  simp only [decide_eq_decide] at h g
  omega
```