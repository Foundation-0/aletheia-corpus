1. **Theorem — Towell’s distinct-variable Rado number, \(k\equiv1\pmod4\).**
2. Let \(k=4t+1\), where \(t\ge2\).
3. Consider pairwise distinct monochromatic solutions of \(x+y=z+kw\).
4. The exact number is \(\boxed{R_2^{\neq}(4t+1)=4t^2+6t+3}\).
5. Equivalently, \(\displaystyle R_2^{\neq}(k)=\frac{k^2+4k+7}{4}\).
6. The sharp avoiding interval is \([1,4t^2+6t+2]\).
7. Its red set is \([1,2t+1]\cup\{4t+1,8t+2\}\).
8. Its blue set is the complementary interval subset.
9. The upper bound uses 23 parametrically defined integer positions.
10. The forcing certificate comprises 66 ordered equations.
11. All 66 individual edge-deletion negative controls passed.
12. The sharp threshold is \(t_0=2\), since \(R_2^{\neq}(5)=14\).
13. Combined with the supplied complementary theorem, this covers every odd \(k\ge9\).
14. The newly derived certificate passed three Python runs. Publication priority remains unchecked.
15. **Lean status:** Pure-`Init` proof candidate, uncompiled because Lean was unavailable.

```lean
import Init

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace TowellOne

def M (a b c d : Bool) : Prop :=
  a = b ∧ b = c ∧ c = d

def Valid (N x y z w : Nat) : Prop :=
  1 ≤ x ∧ x ≤ N ∧
  1 ≤ y ∧ y ≤ N ∧
  1 ≤ z ∧ z ≤ N ∧
  1 ≤ w ∧ w ≤ N ∧
  x ≠ y ∧ x ≠ z ∧ x ≠ w ∧
  y ≠ z ∧ y ≠ w ∧ z ≠ w

def Hit (k N : Nat) (C : Nat → Bool) : Prop :=
  ∃ x y z w : Nat,
    Valid N x y z w ∧
    x + y = z + k * w ∧
    M (C x) (C y) (C z) (C w)

def Exact (k N : Nat) : Prop :=
  (∀ C : Nat → Bool, Hit k N C) ∧
  (∃ C : Nat → Bool, ¬ Hit k (N - 1) C)

def paint (m k x : Nat) : Bool :=
  decide (x ≤ m ∨ x = k ∨ x = 2 * k)

theorem monoCases (a b c d : Bool) :
    M a b c d ↔
      (a = true ∧ b = true ∧ c = true ∧ d = true) ∨
      (a = false ∧ b = false ∧ c = false ∧ d = false) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [M]

theorem force
    (a b c d e f g h i j k l m n o p q r s t u v w : Bool) :
    M a s v k ∨
    M a r b l ∨
    M a h v l ∨
    M b h t a ∨
    M j t d k ∨
    M j g c l ∨
    M k u f j ∨
    M k u w a ∨
    M k r s a ∨
    M k h q a ∨
    M k g d l ∨
    M l m v b ∨
    M l s d k ∨
    M l s o j ∨
    M l u m j ∨
    M l h o k ∨
    M v s e k ∨
    M v u b l ∨
    M i e b a ∨
    M i p f a ∨
    M i q w a ∨
    M i r p j ∨
    M c d b a ∨
    M c m d b ∨
    M c m o a ∨
    M c p m a ∨
    M c r o k ∨
    M d f o a ∨
    M d m e b ∨
    M d w o j ∨
    M d u v l ∨
    M d r e l ∨
    M e u t a ∨
    M n m p a ∨
    M n q f k ∨
    M n u k v ∨
    M n r q b ∨
    M o w d l ∨
    M o q b v ∨
    M o u g a ∨
    M o r e v ∨
    M f s l v ∨
    M f r m l ∨
    M m s g a ∨
    M m q d v ∨
    M m h g b ∨
    M p u h b ∨
    M w s h j ∨
    M w h l c ∨
    M w h s l ∨
    M w g v c ∨
    M s u r k ∨
    M s r v c ∨
    M s h d c ∨
    M s h o i ∨
    M s g e c ∨
    M q u l c ∨
    M q u s l ∨
    M q r d c ∨
    M u h a d ∨
    M u h m i ∨
    M u g b d ∨
    M r h v d ∨
    M r h g l ∨
    M r g t v ∨
    M h g e d := by
  simp only [monoCases]
  grind (splits := 512) only

theorem liftEdge
    {K N x y z w : Nat}
    (C : Nat → Bool)
    (hm : M (C x) (C y) (C z) (C w))
    (hv : Valid N x y z w)
    (he : x + y = z + K * w) :
    Hit K N C :=
  ⟨x, y, z, w, hv, he, hm⟩

theorem upperShift (S : Nat) (C : Nat → Bool) :
    Hit (4 * S + 9)
      (4 * (S * S) + 22 * S + 31) C := by
  let a : Nat := 1
  let b : Nat := 2
  let c := 2 * S + 5
  let d := 2 * S + 6
  let e := 2 * S + 7
  let f := 8 * S + 18
  let g := 4 * (S * S) + 22 * S + 31
  let h := 4 * (S * S) + 22 * S + 30
  let i := 2 * S + 4
  let j := S + 1
  let k := S + 2
  let l := S + 3
  let m := 8 * S + 19
  let n := 6 * S + 13
  let o := 6 * S + 15
  let p := 10 * S + 23
  let q := 4 * (S * S) + 19 * S + 23
  let r := 4 * (S * S) + 21 * S + 28
  let s := 4 * (S * S) + 18 * S + 21
  let t := 4 * (S * S) + 18 * S + 23
  let u := 4 * (S * S) + 20 * S + 25
  let v := S + 4
  let w := 4 * (S * S) + 17 * S + 18
  have H := force
    (C a) (C b) (C c) (C d) (C e) (C f)
    (C g) (C h) (C i) (C j) (C k) (C l)
    (C m) (C n) (C o) (C p) (C q) (C r)
    (C s) (C t) (C u) (C v) (C w)
  repeat' (apply Or.elim H <;> clear H <;> intro H)
  all_goals
    refine liftEdge C H ?_ ?_
    · clear H
      simp only [Valid, a, b, c, d, e, f, g, h, i, j,
        k, l, m, n, o, p, q, r, s, t, u, v, w]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · clear H
      simp only [a, b, c, d, e, f, g, h, i, j,
        k, l, m, n, o, p, q, r, s, t, u, v, w]
      grind

theorem redImpossible
    (m k x y z w : Nat)
    (hk : 2 * m = k + 1)
    (hm : 5 ≤ m)
    (hx : 1 ≤ x)
    (hy : 1 ≤ y)
    (hz : 1 ≤ z)
    (hw : 1 ≤ w)
    (hxy : x ≠ y)
    (hxz : x ≠ z)
    (hyz : y ≠ z)
    (rx : x ≤ m ∨ x = k ∨ x = 2 * k)
    (ry : y ≤ m ∨ y = k ∨ y = 2 * k)
    (rz : z ≤ m ∨ z = k ∨ z = 2 * k)
    (he : x + y = z + k * w) :
    False := by
  have hs : x + y ≤ 3 * k := by omega
  have hw2 : w ≤ 2 := by
    by_cases h : 3 ≤ w
    · have hh := Nat.mul_le_mul_left k h
      omega
    · omega
  have hw' : w = 1 ∨ w = 2 := by omega
  cases hw' with
  | inl h =>
    subst w
    rw [Nat.mul_one] at he
    omega
  | inr h =>
    subst w
    rw [Nat.mul_comm k 2] at he
    omega

theorem blueImpossible
    (m k B x y z w : Nat)
    (hk : 1 ≤ k)
    (hb : k * (m + 1) + m + 2 = 2 * B + 1)
    (hx : x ≤ B)
    (hy : y ≤ B)
    (hxy : x ≠ y)
    (hzw : z ≠ w)
    (bz : m < z)
    (bw : m < w)
    (he : x + y = z + k * w) :
    False := by
  have hsum : x + y < 2 * B := by omega
  by_cases h : w = m + 1
  · rw [h] at he
    omega
  · have hw : m + 2 ≤ w := by omega
    have hh := Nat.mul_le_mul_left k hw
    have heq : k * (m + 2) = k * (m + 1) + k := by
      rw [Nat.mul_succ]
    omega

theorem lowerGeneral
    (m k B : Nat)
    (hm : 5 ≤ m)
    (hk : 2 * m = k + 1)
    (hb : k * (m + 1) + m + 2 = 2 * B + 1) :
    ¬ Hit k B (paint m k) := by
  intro H
  obtain ⟨x, y, z, w, hv, he, hc⟩ := H
  obtain ⟨hx, hX, hy, hY, hz, _hZ, hw, _hW,
    hxy, hxz, _hxw, hyz, _hyw, hzw⟩ := hv
  rw [monoCases] at hc
  cases hc with
  | inl red =>
    obtain ⟨rx, ry, rz, _rw⟩ := red
    simp [paint] at rx ry rz
    exact redImpossible m k x y z w hk hm
      hx hy hz hw hxy hxz hyz rx ry rz he
  | inr blue =>
    obtain ⟨_bx, _by, bz, bw⟩ := blue
    simp [paint] at bz bw
    exact blueImpossible m k B x y z w
      (by omega) hb hX hY hxy hzw
      (by omega) (by omega) he

theorem exactShift (S : Nat) :
    Exact (4 * S + 9)
      (4 * (S * S) + 22 * S + 31) := by
  constructor
  · exact upperShift S
  · refine ⟨paint (2 * S + 5) (4 * S + 9), ?_⟩
    apply lowerGeneral
    · omega
    · omega
    · have hb :
          (4 * S + 9) * (2 * S + 5 + 1) +
            (2 * S + 5) + 2 =
          2 * (4 * (S * S) + 22 * S + 30) + 1 := by
        grind
      omega

theorem exactOne (t : Nat) (ht : 2 ≤ t) :
    Exact (4 * t + 1) (4 * (t * t) + 6 * t + 3) := by
  obtain ⟨S, hS⟩ := Nat.exists_eq_add_of_le ht
  subst t
  have hk : 4 * (2 + S) + 1 = 4 * S + 9 := by
    omega
  have hn :
      4 * ((2 + S) * (2 + S)) + 6 * (2 + S) + 3 =
      4 * (S * S) + 22 * S + 31 := by
    grind
  rw [hk, hn]
  exact exactShift S

def paintFive (x : Nat) : Bool :=
  decide (x ≤ 3 ∨ x = 5 ∨ x = 9 ∨ x = 10)

theorem thresholdControl :
    ¬ Hit 5 13 paintFive := by
  intro H
  obtain ⟨x, y, z, w, hv, he, hc⟩ := H
  obtain ⟨hx, hX, hy, hY, hz, hZ, hw, hW,
    hxy, hxz, hxw, hyz, hyw, hzw⟩ := hv
  rw [monoCases] at hc
  cases hc with
  | inl red =>
    obtain ⟨rx, ry, rz, rw'⟩ := red
    simp [paintFive] at rx ry rz rw'
    omega
  | inr blue =>
    obtain ⟨bx, by', bz, bw⟩ := blue
    simp [paintFive] at bx by' bz bw
    omega

end TowellOne
```