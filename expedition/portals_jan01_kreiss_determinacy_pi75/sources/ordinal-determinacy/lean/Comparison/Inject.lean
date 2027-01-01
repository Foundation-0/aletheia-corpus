import Comparison.Paths

/-! For the single restricted deterministic rule, a surviving
point determines all the answers and every bit. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
namespace Cut
variable {R S P n k j x y p q r l G K W E O : Z} {w : Weak.Program D X}

open Tape
variable {u v : Tape.Stream B C} {cut : Weak.Program D (Sets D I)}

theorem same_prefix {u v : Play (Letter X)} {n : ℕ} (h : ∀ i < n, u i = v i) :
    prefixAt u n = prefixAt v n := by
  unfold prefixAt
  exact congrArg List.ofFn (funext (fun i => h i.val i.isLt))

theorem same_visible {i : ℕ} (e : u i = v i) : visible u i = visible v i :=
  congrArg (fun a => (Companion.unpack a).2) e

theorem same_state {n : ℕ} (h : ∀ i < n, u i = v i) : state q u n = state q v n := by
  cases n with
  | zero => rfl
  | succ n => simp only [state,h n (Nat.lt_succ_self n)]

theorem same_tape (ne : I.Nonempty) (un : UniqueValues F)
    (p : Path D E F q I r u) (t : Path D E F q I s v)
    (a₁ : Matches a I (visible u)) (a₂ : Matches a I (visible v)) : u = v := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have st := same_state (q := q) ih
    apply Subtype.ext
    by_cases e : turn n = .first
    · have eq : prefixAt (visible u) n = prefixAt (visible v) n :=
        same_prefix fun i hi => same_visible (ih i hi)
      have h := (p n).1 e
      rw [eq,st] at h
      exact first_unique un (u n).property (v n).property h ((t n).1 e)
    · rw [(p n).2 e,(t n).2 e,st]
      cases n with
      | zero => exact (e rfl).elim
      | succ n =>
        have even : turn n = .first := Classical.byContradiction fun h => e ((Tuples.next_turn n).mpr h)
        have h := a₁ n even
        rw [same_visible (ih n (Nat.lt_succ_self _))] at h
        have bits := (p.bit ne e).symm.trans (h.symm.trans ((a₂ n even).trans (t.bit ne e)))
        by_cases c : natZ ((n+1)/2) ∈ r
        · rw [Bit,Bit,ite_eq_left c,ite_eq_left (bits.mp c)]
        rw [Bit,Bit,ite_eq_right c,ite_eq_right (fun e => c (bits.mpr e))]

theorem same_real (ne : I.Nonempty) (un : UniqueValues F) (hr : r ∈ Reals D) (hs : s ∈ Reals D)
    (p : Path D E F q I r u) (t : Path D E F q I s v)
    (a₁ : Matches a I (visible u)) (a₂ : Matches a I (visible v)) : r = s := by
  obtain rfl := same_tape ne un p t a₁ a₂
  ext i
  by_cases h : i ∈ omegaZ
  · obtain ⟨n,rfl⟩ := omegaZ_cases h
    have odd : turn (2*n+1) ≠ .first := by rw [show turn (2*n+1) = .second from player_turn .second n]; decide
    have e := (p.bit ne odd).symm.trans (t.bit ne odd)
    rwa [show (2*n+1)/2 = n by omega] at e
  · exact iff_of_false (fun k => h ((mem_powers.mp hr).2 k)) (fun k => h ((mem_powers.mp hs).2 k))

def Record (D ω zero O L P B C q E F I empty r y : Z) :=
  ∀ n ∈ ω, ∃ h ∈ D, Tuples.Sub h y ∧ ∃ z ∈ P, pair n z ∈ y ∧
    ∃ l ∈ D, ∃ a ∈ B, View zero P B C q h n l a ∧
      (n ∈ O → First D ω P E F l a z) ∧ (n ∉ O → Plays ω L I empty r n a z)

theorem record_iff (m : ModelsZF D) (hb : B ∈ D) (hc : C ∈ D) (hq : q ∈ B) :
    Record D omegaZ (natZ 0) (Weak.Device.rounds .first D) (rounds .second)
      (prod B C) B C q E F I ∅ r (playZ u) ↔ Path D E F q I r u := by
  have sub (n : ℕ) : posZ (prefixAt u n) ⊆ playZ u := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := (Match.history_mem _ _ _).mp hz
    exact (seqZ_apply _ _ _).mpr rfl
  constructor
  · intro h n
    obtain ⟨p,_,s,_,_,z,l,_,a,_,v,b,d⟩ := h _ (natZ_in_omega n)
    obtain rfl := (seqZ_apply _ _ _).mp z
    obtain rfl := Match.agree v.1 (Match.history u n) (isFunc_iff.mp (play_isFunc u)).2.1
      (fun _ e => s _ e) (sub n)
    obtain ⟨_,rfl,rfl⟩ := (view_iff u n).mp v
    exact ⟨fun k => b ((Weak.Device.round_iff m n).mpr k),
      fun k => (plays_iff k).mp (d (fun e => k ((Weak.Device.round_iff m n).mp e)))⟩
  · intro h i hi
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    refine ⟨_,posZ_internal m (m.product hb hc) (prefixAt u n),fun _ e => sub n e,
      _,(u n).property,(seqZ_apply _ _ _).mpr rfl,_,posZ_internal m hc (prefixAt (visible u) n),
      _,state_mem hq u n,(view_iff u n).mpr ⟨rfl,rfl,rfl⟩,
      fun k => (h n).1 ((Weak.Device.round_iff m n).mp k),?_⟩
    intro no
    have k : turn n ≠ .first := fun t => no ((Weak.Device.round_iff m n).mpr t)
    exact (plays_iff k).mpr ((h n).2 k)

def Shows (ω B C P y x : Z) := ∀ i ∈ ω, ∀ z ∈ P, pair i z ∈ y →
  ∃ b ∈ B, ∃ a ∈ C, z = pair b a ∧ pair i a ∈ x

theorem shows_iff {x : Play (Letter C)} :
    Shows omegaZ B C (prod B C) (playZ u) (playZ x) ↔ x = visible u := by
  constructor
  · intro h
    funext n
    obtain ⟨_,_,_,_,e,p⟩ := h _ (natZ_in_omega n) _ (u n).property ((seqZ_apply _ _ _).mpr rfl)
    exact Subtype.ext (((seqZ_apply _ _ _).mp p).trans (pair_inj.mp (e.symm.trans (parts (u n)))).2)
  · rintro rfl i hi z _ e
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain rfl := (seqZ_apply _ _ _).mp e
    exact ⟨_,(Companion.unpack (u n)).1.property,_,(visible u n).property,parts _,
      (seqZ_apply _ _ _).mpr rfl⟩
end Cut

end
end UniversalDet.TA
