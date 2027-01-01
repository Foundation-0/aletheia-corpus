import Expanded.Outer

/-!
One decoder for each seat works simultaneously against every internal
binary strategy in that seat. On the opponent's nth turn write the bit
for the nth value of the given enumeration. Repetitions are harmless.
-/
namespace UniversalDet.Revised.Opponent
noncomputable section
open Classical ZFSet Search.Code Search.Code.Small Forcing TA Boundary Companion
variable {W H e Y : Z}

abbrev X : Z := natZ 2

def bit (e Y n : Z) : Z := if ev e n ∈ Y then natZ 1 else natZ 0

def tape (e Y : Z) : Play (Letter X) :=
  fun n => ⟨bit e Y (natZ n),by
    unfold bit X
    split <;> exact natZ_lt.mpr (by decide)⟩

theorem tape_mem (m : ModelsZF W) (he : e ∈ W) (hy : Y ∈ W) :
    playZ (tape e Y) ∈ W := by
  have eq : playZ (tape e Y) = graphOn omegaZ (bit e Y) := by
    ext z
    rw [playZ,seqZ,mem_range,mem_graphOn]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨_,natZ_in_omega n,rfl⟩
    rintro ⟨i,h,rfl⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases h
    exact ⟨n,rfl⟩
  rw [eq]
  have zero := natZ_mem m 0
  have one := natZ_mem m 1
  apply graph_mem m m.omega_mem
  unfold bit
  model

def decode (H e : Z) (b : Seat) (p : Z) : Z :=
  H.sep fun h => ∃ n ∈ omegaZ, ∃ i ∈ omegaZ, pair n h ∈ e ∧
    pair n i ∈ rounds (other b) ∧ pair i (natZ 1) ∈ p

theorem decoded (onto : Onto omegaZ H e) (sub : Y ⊆ H) (b : Seat)
    (x : Play (Letter X)) (h : Follows (other b) (ClubGame.enumerator (tape e Y)) x) :
    decode H e b (playZ x) = Y := by
  have corr (n : ℕ) :
      pair (natZ (playerIndex (other b) n)) (natZ 1) ∈ playZ x ↔ ev e (natZ n) ∈ Y := by
    rw [playZ,seqZ_apply,h _ (player_turn _ _),ClubGame.enumerator]
    have len : (prefixAt x (playerIndex (other b) n)).length / 2 = n := by
      simp only [prefixAt,List.length_ofFn]
      cases other b <;> simp only [playerIndex] <;> omega
    rw [len]
    change bit e Y (natZ n) = natZ 1 ↔ _
    simp [bit,natZ_inj]
  ext z
  rw [decode,mem_sep]
  constructor
  · rintro ⟨_,n,hn,i,_,a,r,k⟩
    obtain ⟨l,rfl⟩ := omegaZ_cases hn
    obtain rfl := (rounds_at _ _ _).mp r
    exact ev_eq (isFunc_iff.mp onto.1).2.1 a ▸ (corr l).mp k
  intro t
  obtain ⟨n,hn,a⟩ := onto.2 z (sub t)
  obtain ⟨l,rfl⟩ := omegaZ_cases hn
  exact ⟨sub t,_,natZ_in_omega l,_,natZ_in_omega (playerIndex (other b) l),a,
    (rounds_at _ _ _).mpr rfl,(corr l).mpr ((ev_eq (isFunc_iff.mp onto.1).2.1 a).symm ▸ t)⟩

theorem reads (m : ModelsZF W) (hh : H ∈ W) (he : e ∈ W) (onto : Onto omegaZ H e)
    (b : Seat) (s : Strategy (Letter X)) (hs : strategyZ s ∈ W) :
    ∃ R ∈ W, IsFunc (sequences W X) (powers W H) R ∧
      ∀ Y ∈ powers W H, ∃ x : Play (Letter X),
        playZ x ∈ W ∧ Follows b s x ∧ pair (playZ x) Y ∈ R := by
  have hx := natZ_mem m 2
  have hc := sequences_in m hx
  have ho := m.omega_mem
  have hr := rounds_mem m (other b)
  have one := natZ_mem m 1
  have f : Fn W (decode H e b) := by unfold decode; model
  refine ⟨graphOn (sequences W X) (decode H e b),graph_mem m hc f,
    graph_fn (fun _ k => mem_powers.mpr ⟨f.val (m.trans _ hc k),sep_subset⟩),?_⟩
  intro Y h
  obtain ⟨hy,sub⟩ := mem_powers.mp h
  have ht := ClubGame.enum_mem m hx (tape e Y) (tape_mem m he hy)
  have play : ∃ x : Play (Letter X), playZ x ∈ W ∧ Follows b s x ∧
      Follows (other b) (ClubGame.enumerator (tape e Y)) x := by
    cases b with
    | first => exact ⟨_,Match.internal m hx hs ht,against_first _ _,against_second _ _⟩
    | second => exact ⟨_,Match.internal m hx ht hs,against_second _ _,against_first _ _⟩
  obtain ⟨x,old,k,q⟩ := play
  exact ⟨x,old,k,pair_graphOn.mpr ⟨all_sequences x old,(decoded onto sub b x q).symm⟩⟩

example (m : ModelsZF W) (hh : H ∈ W) (he : e ∈ W) (onto : Onto omegaZ H e)
    (b : Seat) (s : Strategy (Letter (natZ 2))) (hs : strategyZ s ∈ W) :
    ∃ R ∈ W, IsFunc (sequences W (natZ 2)) (powers W H) R ∧
      ∀ Y ∈ powers W H, ∃ x : Play (Letter (natZ 2)), playZ x ∈ W ∧
        Follows b s x ∧ pair (playZ x) Y ∈ R :=
  reads m hh he onto b s hs

end
end UniversalDet.Revised.Opponent
