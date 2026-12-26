import EvenRows
namespace EvenRows

def anchor (k n : Nat) :=
  let q := n * massK k / slots k
  if n%2 = 1 ∧ n * massK k % slots k < massK k then q-1 else q

def gain (k n a : Nat) :=
  if n%2 = 1 then (n * massK k + massK k + bump k (a+1) - slots k * (a+1))/2 else 0

def formula (k n t : Nat) :=
  value k n (anchor k n) (gain k n (anchor k n)) t

def lawProfile (k n : Nat) (x : Grid) :=
  profile k n (anchor k n) (gain k n (anchor k n)) x

theorem anchor_le (k n : Nat) : slots k * anchor k n ≤ n * massK k := by
  have w : anchor k n ≤ n * massK k / slots k := by unfold anchor; dsimp; split; exact Nat.sub_le _ _; exact Nat.le_refl _
  exact Nat.le_trans (Nat.mul_le_mul_left _ w) (Nat.mul_div_le _ _)

theorem gain_le (k n a : Nat) :
    gain k n a = 0 ∨ (n%2 = 1 ∧ slots k * (a+1) + gain k n a * 2 ≤
        n * massK k + massK k + bump k (a+1)) := by
  unfold gain
  split <;> omega

theorem formulaBound (k n t : Nat) (x : Grid) (hn : x.length = n) :
    formula k n t ≤ copies k t x ∧ (lawProfile k n x → copies k t x = formula k n t) :=
  universal _ _ _ _ _ (anchor_le k n) (gain_le k n _) x hn

theorem support_eq {x a : Nat}
    (h : floorCost a 0 x = B x (0+1+1) + a * B a (0+1)) :
    a ≤ x ∧ x ≤ a+2 := by
  simp only [floorCost, over, show 0+1+1 = (2 : Nat) by rfl, show 0+1 = (1 : Nat) by rfl,
    one, show ∀ n, B n 0 = 1 by intro n; simp [B], Nat.mul_one] at h
  have u := sharp_tangent a x
  have v := tangent (a+2) x 1
  rw [show 1+1 = (2 : Nat) by rfl, one, B, one, B, one] at v
  simp only [Nat.mul_add, Nat.add_mul, show 1+1 = (2 : Nat) by rfl] at v
  omega

/-- Exactness for rectangles forces the same colouring to work for all t+2. -/
theorem iffProfile (k n a e : Nat) (hp : 0 < a) (ha : slots k * a ≤ n * massK k)
    (he : e = 0 ∨ (n%2 = 1 ∧ slots k * (a+1) + e*2 ≤ n * massK k + massK k + bump k (a+1)))
    (x : Grid) (hn : x.length = n) :
    copies k 0 x = value k n a e 0 ↔ profile k n a e x := by
  refine ⟨?_, (universal _ _ _ _ _ ha he x hn).2⟩
  intro equality
  have m : x.length * massK k ≤ S (loads k x) id :=
    (mass x (rows k) (fun i j => i j) (List.length_range)).1
  rw [hn] at m
  have ex : e ≤ S (loads k x) (over (a+1)) := by
    rcases he with h|⟨ho,h⟩
    · omega
    have u := oddBound x (rows k) (fun i j => i j) (k := k) List.length_range
      (by omega) (a+1)
    rw [hn] at u
    unfold loads
    omega
  have pt := fun i (_ : i ∈ loads k x) => support a 0 i
  have q := mono pt
  have full : S (loads k x) (floorCost a 0) = S (loads k x) (fun i => B i (0+1+1) + a * B a (0+1)) ∧
      S (loads k x) id = n * massK k ∧ S (loads k x) (over (a+1)) = e := by
    have g := Nat.mul_le_mul_right a m
    have v := Nat.mul_le_mul_right a ha
    unfold copies value at equality
    change S (loads k x) (fun i => floorCost a 0 i) = _ ∧ _
    unfold floorCost at q ⊢
    simp only [add, con, mul, size, ← Nat.mul_assoc,
      Nat.sub_mul, show 0+1 = (1 : Nat) by rfl, one, show ∀ n, B n 0 = 1 by intro n; simp [B],
      Nat.mul_one] at q equality ⊢
    unfold id at m g ⊢
    have back : S (loads k x) (fun i => i) * a ≤ n * massK k * a := by omega
    have u := Nat.le_of_mul_le_mul_right back hp
    omega
  simp only [profile, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨hn,full.2.1⟩,full.2.2⟩, fun i hi => ?_⟩
  exact support_eq (rigid pt full.1 i hi)

theorem all_iff_rectangles (k n : Nat) (hp : 0 < anchor k n) (x : Grid) (hn : x.length = n) :
    (∀ t, copies k t x = formula k n t) ↔ copies k 0 x = formula k n 0 := by
  refine ⟨fun h => h 0, fun h t => ?_⟩
  apply (formulaBound k n t x hn).2
  exact (iffProfile k n _ _ hp (anchor_le k n) (gain_le k n _) x hn).1 h

#print axioms formulaBound
#print axioms iffProfile
#print axioms all_iff_rectangles
end EvenRows
