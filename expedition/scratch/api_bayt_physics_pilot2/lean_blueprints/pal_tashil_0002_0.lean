def sexaDM (d m : Nat) : Nat := d * 60 + m

theorem sexaDM_sub_same_degree (d m1 m2 : Nat) (h : m2 ≤ m1) :
    sexaDM d m1 - sexaDM d m2 = m1 - m2 := by
  unfold sexaDM
  omega

theorem sexaDM_lt_same_degree (d m1 m2 : Nat) (h : m2 < m1) :
    sexaDM d m2 < sexaDM d m1 := by
  unfold sexaDM
  omega

theorem thabit_obliquity_revision :
    sexaDM 23 51 = 1431 ∧ sexaDM 23 33 = 1413 ∧
    sexaDM 23 51 - sexaDM 23 33 = 18 ∧
    sexaDM 23 33 < sexaDM 23 51 ∧
    sexaDM 23 51 * 20 = 477 * 60 ∧
    sexaDM 23 33 * 20 = 471 * 60 := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩
  · exact sexaDM_sub_same_degree 23 51 33 (by decide)
  · exact sexaDM_lt_same_degree 23 51 33 (by decide)
