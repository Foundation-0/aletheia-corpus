import Init
def update {V : Type} [DecidableEq V] (a : V → Bool) (v : V) (b : Bool) : V → Bool :=
  fun u => if decide (u = v) then b else a u
theorem update_comm {V : Type} [DecidableEq V] (a : V → Bool) {u v : V} (hu : u ≠ v)
    (bu bv : Bool) :
    update (update a v bv) u bu = update (update a u bu) v bv := by
  funext w
  by_cases hwu : w = u
  · have hwv : w ≠ v := fun h => hu (hwu.symm.trans h)
    have huv : decide (u = v) = false := decide_eq_false hu
    simp [update, hwu, hwv, huv]
  · by_cases hwv : w = v
    · have hvu : decide (v = u) = false := decide_eq_false (fun h => hu h.symm)
      simp [update, hwu, hwv, hvu]
    · simp [update, hwu, hwv]
