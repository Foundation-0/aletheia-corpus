import Revised.Extras.Legal

/-! The ordinary strategy can be made legal even off its reachable
histories. Its win covers the entire ambient alphabet, including plays
where the opponent first errs. -/
namespace UniversalDet.Revised.Extras
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Search.Code.Small Companion Weak
variable {D X B C J A R : Z} {b : Seat}

def OrdinaryWin (D X A : Z) (b : Seat) (C : Z) : Prop :=
  ∃ t : Strategy (Letter X), strategyZ t ∈ D ∧
    (∀ l, (t l).val ∈ C) ∧
    ∀ x, playZ x ∈ D → Follows b t x → Companion.Outcome b A (playZ x)

theorem ordinary (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (hb : B ∈ CountableIn D X) (ne : B.Nonempty)
    (hc : C ∈ D) (sub : C ⊆ X) (alive : C.Nonempty)
    (pay : FirstIllegal D X A b C B) (win : Weak.Can D X A b) :
    OrdinaryWin D X A b C := by
  classical
  obtain ⟨s,hs,k⟩ := win_against m dc hx hb win
  obtain ⟨t,ht,safe,keep⟩ := totalize m hx hc sub alive hs
  refine ⟨t,ht,safe,?_⟩
  intro x h f
  by_cases legal : ∀ n, turn n ≠ b → (x n).val ∈ B
  · apply k x h _ legal
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro own
      have path : OnPath b s B x n := fun i a => ⟨ih i a,legal i⟩
      have good := legal_on_path m dc hx pay ne (countable_parts hb).2 hs k path own
      exact (f n own).trans (keep _ good)
  have bad : ∃ n, turn n ≠ b ∧ (x n).val ∉ B := by
    by_contra! all
    exact legal all
  obtain ⟨off,out⟩ := Nat.find_spec bad
  have before (i) (e : i < Nat.find bad) : Legal b C B i (x i).val := by
    refine ⟨fun p => ?_,fun p => ?_⟩
    · rw [f i p]
      exact safe _
    by_contra z
    exact Nat.find_min bad e ⟨p,z⟩
  have a := (pay x h _ before (fun z => out (z.2 off))).mpr off
  cases b <;> exact a

theorem winner (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (hb : B ∈ CountableIn D X) (ne : B.Nonempty)
    (hc : C ∈ D) (sub : C ⊆ X) (alive : C.Nonempty)
    (pay : FirstIllegal D X A b C B) (win : Weak.Can D X A b) :
    Companion.Wins D X A b := by
  obtain ⟨t,ht,_,v⟩ := ordinary m dc hx hb ne hc sub alive pay win
  exact ⟨t,ht,v⟩

open Boundary

/-- Literal tags for the two disjoint parts, relative to the player
whose referee is to be eliminated. -/
def tagged (i : ℕ) (U : Z) := im U (fun z => pair (natZ i) z)
def arena (C B : Z) := tagged 0 C ∪ tagged 1 B

theorem tag_disjoint {x : Z} (a : x ∈ tagged 0 C) (h : x ∈ tagged 1 B) : False := by
  obtain ⟨_,_,rfl⟩ := im_iff.mp a
  obtain ⟨_,_,e⟩ := im_iff.mp h
  exact Nat.one_ne_zero (natZ_inj.mp (pair_inj.mp e).1)

theorem tag_mem (m : ModelsZF D) (hc : C ∈ D) (i : ℕ) : tagged i C ∈ D := by
  have k := natZ_mem m i
  exact im_mem m hc (f := fun z => pair (natZ i) z) (by model)

theorem tag_ne (i : ℕ) (ne : C.Nonempty) : (tagged i C).Nonempty := by
  obtain ⟨x,h⟩ := ne
  exact ⟨_,im_iff.mpr ⟨x,h,rfl⟩⟩

theorem arena_mem (m : ModelsZF D) (hc : C ∈ D) (hb : B ∈ D) : arena C B ∈ D :=
  m.un (tag_mem m hc 0) (tag_mem m hb 1)

theorem opponent_count (m : ModelsZF D) (hb : B ∈ CountableIn D B) (C : Z) :
    tagged 1 B ∈ CountableIn D (arena C B) := by
  have k := natZ_mem m 1
  have s : tagged 1 B ∈ CountableIn D (tagged 1 B) :=
    im_count m hb (f := fun z => pair (natZ 1) z) (by model)
  exact subset_count m s (countable_parts s).1 (fun _ h => h) (fun _ h => mem_union.mpr (.inr h))

theorem tagged_winner (m : ModelsZF D) (dc : DC D) (hc : C ∈ D) (alive : C.Nonempty)
    (hb : B ∈ CountableIn D B) (ne : B.Nonempty)
    (pay : FirstIllegal D (arena C B) A b (tagged 0 C) (tagged 1 B))
    (win : Weak.Can D (arena C B) A b) :
    OrdinaryWin D (arena C B) A b (tagged 0 C) :=
  ordinary m dc (arena_mem m hc (countable_parts hb).1) (opponent_count m hb C) (tag_ne 1 ne)
    (tag_mem m hc 0) (fun _ h => mem_union.mpr (.inl h)) (tag_ne 0 alive) pay win

end
end UniversalDet.Revised.Extras
