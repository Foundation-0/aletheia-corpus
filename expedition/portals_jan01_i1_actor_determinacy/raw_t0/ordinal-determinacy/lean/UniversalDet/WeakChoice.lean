import UniversalDet.WeakChoiceGraphs

/-!
# Same-side transfer from weak winners to ordinary winners

K uses Choice once to fix the referee. OldPlays applies twice, to the
ordinary play and to the internal sequence of states. There is no
requirement that the referee function itself belong to D.
-/
namespace UniversalDet.Weak
noncomputable section
open ZFSet
variable {D K X A : Z} {w : Program D X} {b : Seat}

namespace Device
variable (d : Device K w)

theorem stable (b : Seat) (x : Play (Letter X)) {n m i : ℕ} (h : i ≤ n) (k : i ≤ m) :
    d.run b (prefixAt x n) i = d.run b (prefixAt x m) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h' := Nat.le_of_succ_le h
    have k' := Nat.le_of_succ_le k
    rw [run,run,Search.prefix_take x h',Search.prefix_take x k',ih h' k']

theorem path_next (b : Seat) (x : Play (Letter X)) (i : ℕ) :
    d.path b x (i+1) = if turn i = b then
      (d.pick (prefixAt x i) (d.path b x i)).1 else d.path b x i := by
  unfold path current
  rw [Search.prefix_length,Search.prefix_length,run,Search.prefix_take x (Nat.le_succ i),
    d.stable b x (Nat.le_succ i) le_rfl]

theorem transcript (x : Play (Letter X)) (fl : Follows b (d.strategy b) x) :
    w.Transcript b x (d.path b x) := by
  refine ⟨rfl,?_⟩
  intro i
  rw [d.path_next]
  constructor
  · intro h
    rw [ite_eq_left h,fl i h]
    exact d.allowed _ _
  · exact fun h => ite_eq_right h

include d in
theorem wins (m : ModelsZF K) (sub : D ⊆ K) (old : OldPlays D K) (hx : X ∈ D)
    (win : w.Wins b A) : Companion.Wins K X A b := by
  refine ⟨d.strategy b,d.strategy_mem m (sub hx) (sub w.states) b,?_⟩
  intro x px fl
  have pr := d.path_mem m (sub hx) (sub w.states) b x px
  have o := win x (old X hx x px) _ (old w.state w.states _ pr) (d.transcript x fl)
  cases b <;> exact o

end Device

theorem Can.wins (can : Can D X A b) (m : ModelsZFC K) (sub : D ⊆ K)
    (old : OldPlays D K) (hx : X ∈ D) : Companion.Wins K X A b := by
  obtain ⟨w,win⟩ := can
  obtain ⟨d⟩ := Device.exists_device w m sub (sub hx)
  exact d.wins m.1 sub old hx win

theorem Determined.outer (h : Determined D X A) (m : ModelsZFC K) (sub : D ⊆ K)
    (old : OldPlays D K) (hx : X ∈ D) : WinnerIn K X A := by
  rcases h with h|h
  · exact .inl (h.wins m sub old hx)
  · exact .inr (h.wins m sub old hx)

theorem Universal.outer (u : Universal D) (m : ModelsZFC K)
    (sub : D ⊆ K) (old : OldPlays D K) : AllGroundGames D K :=
  fun X hx ne A ha => (u X hx ne A ha).outer m sub old hx

end
end UniversalDet.Weak
