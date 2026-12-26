structure V2 where
  x : Int
  y : Int

def V2.add (u v : V2) : V2 := ⟨u.x + v.x, u.y + v.y⟩

theorem epicycle_eccentric_equivalence (D E : V2) : V2.add D E = V2.add E D := by
  cases D with
  | mk dx dy =>
    cases E with
    | mk ex ey =>
      show (⟨dx + ex, dy + ey⟩ : V2) = ⟨ex + dx, ey + dy⟩
      rw [Int.add_comm dx ex, Int.add_comm dy ey]

