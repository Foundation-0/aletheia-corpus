import UniversalDet.WeakProgram

/-! A finite first-order test for the two features needed of a
strategy name. The position may be arbitrary. Only the implication
for internally coded infinite plays is needed. -/
namespace UniversalDet.Weak
noncomputable section
open ZFSet Forcing Search.Code Iteration
variable {D M W X A P R G U B t p q τ H : Z} {b : Seat}
variable {F x z ω n : Z}

def Own (b : Seat) (W ω z i : Z) :=
  ∃ k ∈ ω, i ∈ k ∧ ∃ c ∈ W, Match.alt z k c ∧ Outcome b i c

theorem own_iff (m : ModelsZF W) (i : ℕ) :
    Own b W omegaZ (natZ 0) (natZ i) ↔ turn i = b := by
  constructor
  · rintro ⟨k,hk,h,c,_,p,r⟩
    obtain ⟨j,rfl⟩ := omegaZ_cases hk
    have eq := Match.alt_iff p i (natZ_lt.mp h)
    cases b
    · exact ite_eq_left (eq.mp r)
    · exact ite_eq_right (fun l => r (eq.mpr l))
  · intro eq
    refine ⟨_,natZ_in_omega (i+1),natZ_lt.mpr (Nat.lt_succ_self i),_,
      Match.ticks_mem m _,Match.ticks_alt _,?_⟩
    rw [← eq]
    unfold turn
    split
    · exact (Match.ticks_iff _ _).mpr ⟨Nat.lt_succ_self _,by assumption⟩
    · exact fun h => by have := ((Match.ticks_iff _ _).mp h).2; contradiction

def Obeys (b : Seat) (W ω z X F x : Z) :=
  ∀ i ∈ ω, Own b W ω z i →
    ∀ p ∈ W, IsFunc i X p → (∀ k ∈ p, k ∈ x) →
      ∀ y ∈ X, pair i y ∈ x → pair p y ∈ F

def Safe (b : Seat) (W ω z X A F : Z) :=
  (∀ i ∈ ω, ∀ p ∈ W, IsFunc i X p → ∃ y ∈ X, pair p y ∈ F) ∧
  ∀ x ∈ W, IsFunc ω X x → Obeys b W ω z X F x → Outcome b x A

set_option maxHeartbeats 1000000 in
theorem safe_code (s : Seat) : Expressible (fun W (v : Fin 5 → Z) =>
    Safe s W (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  cases s <;> unfold Safe Obeys Own Match.alt <;> simp only [Outcome] <;> firstOrder

theorem prefix_sub (x : Play (Letter X)) (n : ℕ) :
    posZ (prefixAt x n) ⊆ playZ x := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := (Match.history_mem _ _ _).mp hz
  exact (seqZ_apply _ _ _).mpr rfl

theorem obeys_iff (m : ModelsZF W) (hx : X ∈ W) (x : Play (Letter X)) :
    Obeys b W omegaZ (natZ 0) X F (playZ x) ↔
      ∀ i, turn i = b → pair (posZ (prefixAt x i)) (x i).val ∈ F := by
  constructor
  · intro h i hi
    exact h _ (natZ_in_omega i) ((own_iff m i).mpr hi) _ (posZ_internal m hx _)
      (Match.history _ _) (fun _ e => prefix_sub x i e) _ (x i).property ((seqZ_apply _ _ _).mpr rfl)
  · intro h n hn a p _ k sub y _ l
    obtain ⟨i,rfl⟩ := omegaZ_cases hn
    have e := Match.agree k (Match.history x i) (isFunc_unique (play_isFunc x))
      (fun _ z => sub _ z) (prefix_sub x i)
    rw [e,← (seqZ_apply _ _ _).mp l]
    exact h i ((own_iff m i).mp a)

theorem safe_of_wins (m : ModelsZF W) (hx : X ∈ W) {s : Strategy (Letter X)}
    (win : ∀ x, playZ x ∈ W → Follows b s x → Outcome b (playZ x) A) :
    Safe b W omegaZ (natZ 0) X A (strategyZ s) := by
  constructor
  · intro i hi p _ k
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain ⟨l,_,rfl⟩ := posZ_onto k
    exact ⟨_,(s l).property,(strategyZ_at _ _ _).mpr rfl⟩
  · intro y hy f a
    obtain ⟨x,rfl⟩ := isFunc_iff_play.mp f
    exact win x hy (fun i hi => Subtype.ext ((strategyZ_at _ _ _).mp
      ((obeys_iff m hx x).mp a i hi)).symm)

theorem Safe.reply (h : Safe b W omegaZ (natZ 0) X A F) (m : ModelsZF W)
    (hx : X ∈ W) (l : List (Letter X)) : ∃ y ∈ X, pair (posZ l) y ∈ F :=
  h.1 _ (natZ_in_omega _) _ (posZ_internal m hx l) (posZ_isFunc l)

theorem Safe.play (h : Safe b W omegaZ (natZ 0) X A F) (m : ModelsZF W)
    (hx : X ∈ W) (x : Play (Letter X)) (mem : playZ x ∈ W)
    (ok : ∀ i, turn i = b → pair (posZ (prefixAt x i)) (x i).val ∈ F) :
    Outcome b (playZ x) A :=
  h.2 _ mem (play_isFunc x) ((obeys_iff m hx x).mpr ok)

end
end UniversalDet.Weak
