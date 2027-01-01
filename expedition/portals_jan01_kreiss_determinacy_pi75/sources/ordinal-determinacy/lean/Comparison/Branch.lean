import Comparison.Tree

/-! An internal path supplies both an internal answer tape and an
internal sequence of witnesses, contradicting an Empty win. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tape
namespace Tuples
variable {R S P n k j x y p q r l G O E N : Z} {w : Weak.Program D X}


theorem shorter (u : Play (Letter X)) {k n : ℕ} (le : k ≤ n) :
    posZ (prefixAt u k) ⊆ posZ (prefixAt u n) := by
  intro z hz
  obtain ⟨i,h,rfl⟩ := (Match.history_mem _ _ _).mp hz
  exact history_at u (h.trans_le le)

theorem real_token (m : ModelsZF D) (hx : X ∈ D)
    (u : Tape.Stream w.state X) {n : ℕ} (h : pair (natZ n) (u n).val ∈ p) :
    Token D p (natZ n) (state w.start.val u (n+1)) (visible u n).val :=
  ⟨_,m.trans _ (m.product w.states hx) (u n).property,entry _ _ _,h⟩

theorem limit_valid (m : ModelsZF D) (hx : X ∈ D)
    {p t : ℕ → Z} (ha : a ∈ I) (all : ∀ n, Certified w I Y (p (n+1)) a (t (n+1)))
    (u : Tape.Stream w.state X) (old : ∀ n, posZ (prefixAt u n) ⊆ p n)
    (v : Play (Letter Y)) (hv : playZ v ∈ D) (inc : ∀ n, t n ⊆ playZ v) :
    Respects w .first u ∧ Shrinks (visible u) ∧ Realized D I Y (visible u) := by
  have each (i : ℕ) :
      ((turn i = .first → Allows w (posZ (prefixAt (visible u) i))
          (state w.start.val u i) (u i).val) ∧
        (turn i ≠ .first → state w.start.val u (i+1) = state w.start.val u i)) ∧
      (turn i = .first → (visible u (i+1)).val ⊆ (visible u i).val) ∧
      Fits (Positions D Y) a (playZ v) (visible u i).val := by
    have tok (j : ℕ) (lt : j < i+2) :=
      real_token (w := w) m hx u (old (i+2) (history_at u lt))
    obtain ⟨fit,next,ask⟩ := all (i+1) _ (natZ_in_omega i) _
      (state_mem w.start.property u _) _ (visible u i).property (tok i (by omega))
    have k := ask _ (posZ_internal m (m.product w.states hx) (prefixAt u i))
      (fun _ l => old (i+2) (shorter u (by omega) l))
      _ (posZ_internal m hx (prefixAt (visible u) i)) _ (state_mem w.start.property u i)
      ((view_iff u i).mpr ⟨rfl,rfl,rfl⟩)
    refine ⟨⟨?_,fun no => k.2 (fun e => no ((Weak.Device.round_iff m i).mp e))⟩,?_,?_⟩
    · intro e
      obtain ⟨_,_,_,_,rfl,rfl,h⟩ := k.1 ((Weak.Device.round_iff m i).mpr e)
      unfold Allows
      rw [entry u w.start.val i]
      exact h
    · intro e z hz
      exact (next _ (natZ_in_omega (i+1)) ((succ_iff _ _).mpr rfl) _
        (state_mem w.start.property u _) _ (visible u (i+1)).property (tok _ (by omega))).1
          ((Weak.Device.round_iff m i).mpr e) z hz
    · obtain ⟨_,hs,e,q⟩ := fit
      exact ⟨_,hs,e,fun z hz => inc _ (q z hz)⟩
  exact ⟨fun i => (each i).1,fun i => (each i).2.1,
    _,ha,_,all_sequences _ hv,fun i => (each i).2.2⟩

theorem no_path (c : Arena D I Y U) {w : Weak.Program D (moves D I Y U)}
    (win : w.Wins .first (game D I Y U)) :
    NoPath D (nodes D I Y w.state (moves D I Y U)) (children w I Y) := by
  intro d hd chain
  let p := fun n => (Companion.unpack (d n)).1
  let g := fun n => (Companion.unpack (d n)).2
  let i := fun n => (Companion.unpack (g n)).1
  let t := fun n => (Companion.unpack (g n)).2
  have e (n : ℕ) : (d n).val = pair (p n).val (g n).val := Companion.parts (d n)
  have f (n : ℕ) : (g n).val = pair (i n).val (t n).val := Companion.parts (g n)
  have step (n : ℕ) : (i n).val = (i (n+1)).val ∧
      Prolong (p n).val (p (n+1)).val ∧ Prolong (t n).val (t (n+1)).val ∧
      Certified w I Y (p (n+1)).val (i (n+1)).val (t (n+1)).val := by
    have k := chain n
    rw [e,e,f,f] at k
    exact child k
  have stable (n : ℕ) : (i 0).val = (i n).val := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (step n).1
  have m := c.zf
  have hx := moves_mem c
  have hp := positions_in m (m.product w.states hx)
  have ht := positions_in m c.domain
  have old := (countable_parts (range_small m (nodes_mem m c.index c.domain w.states hx)
    hd (fun n => (d n).property))).1
  rw [show (fun n => (d n).val) = (fun n => pair (p n).val (g n).val) from funext e] at old
  obtain ⟨pa,ga⟩ := components m hp (m.product c.index ht)
    (fun n => (p n).property) (fun n => (g n).property) old
  rw [show (fun n => (g n).val) = (fun n => pair (i n).val (t n).val) from funext f] at ga
  obtain ⟨_,ta⟩ := components m c.index ht (fun n => (i n).property) (fun n => (t n).property) ga
  obtain ⟨u,hu,_,a⟩ := tower m pa (fun n => (p n).property) (fun n => (step n).2.1)
  obtain ⟨v,hv,b,_⟩ := tower m ta (fun n => (t n).property) (fun n => (step n).2.2.1)
  have ok (n : ℕ) : Certified w I Y (p (n+1)).val (i 0).val (t (n+1)).val := by
    rw [stable (n+1)]
    exact (step n).2.2.2
  obtain ⟨h,s,r⟩ := limit_valid m hx (i 0).property ok u a v hv b
  have result := finish m hx w.states hx win (fun _ h => h) (fun _ h => h) u hu h
  exact (first (x := visible u) m result s).2 r

end Tuples

end
end UniversalDet.TA
