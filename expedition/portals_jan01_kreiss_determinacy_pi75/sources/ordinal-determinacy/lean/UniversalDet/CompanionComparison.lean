import UniversalDet.CompanionStreams

/-! The comparison payoff and the interpretation of its winner. The
payoff is formed in D, but the moves, strategies and plays are tested
in W. Only the explicit OldPlays hypothesis identifies the play domains. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small
variable {D W X Y H A B : Z}

/-- The second player wins exactly when the output graph is total,
single-valued and matches the membership of the first player's input. -/
def Matches (W Y A B : Z) (z : Play (Letter (prod X H))) :=
  ∃ y : Play (Letter Y), playZ y ∈ W ∧ Sends z y ∧ (playZ (input z) ∈ A ↔ playZ y ∈ B)

def Rejects (w R Q T X H J U V A B z : Z) :=
  ¬ ∃ x ∈ U, ∃ y ∈ V,
    Reads w R T X H z x ∧ Writes w Q T X H J z y ∧ (x ∈ A ↔ y ∈ B)

def challenge (D X Y H A B : Z) :=
  (sequences D (prod X H)).sep (Rejects omegaZ (rounds .first) (rounds .second)
    (prod X H) X H (prod omegaZ Y) (sequences D X) (sequences D Y) A B)

set_option maxHeartbeats 1200000 in
theorem challenge_payoff (d : ModelsZF D) (hx : X ∈ D) (hy : Y ∈ D)
    (hh : H ∈ D) (ha : A ∈ D) (hb : B ∈ D) :
    IsPayoff D (prod X H) (challenge D X Y H A B) := by
  constructor
  · let v := ![omegaZ,rounds .first,rounds .second,prod X H,X,H,prod omegaZ Y,
      sequences D X,sequences D Y,A,B]
    have code : Expressible (fun _ (f : Option (Fin 11) → Z) =>
        Rejects (f (some 0)) (f (some 1)) (f (some 2)) (f (some 3)) (f (some 4))
          (f (some 5)) (f (some 6)) (f (some 7)) (f (some 8)) (f (some 9)) (f (some 10))
          (f none)) := by
      unfold Rejects Reads Writes InputAt Posted
      firstOrder
    exact code.sep d (sequences_in d (d.product hx hh)) v (by
      intro i
      fin_cases i
      · exact d.omega_mem
      · exact rounds_mem d _
      · exact rounds_mem d _
      · exact d.product hx hh
      · exact hx
      · exact hh
      · exact d.product d.omega_mem hy
      · exact sequences_in d hx
      · exact sequences_in d hy
      · exact ha
      · exact hb)
  intro p hp
  obtain ⟨z,_,e⟩ := as_play (sep_subset hp)
  exact ⟨z,e⟩

theorem challenge_at (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W)
    (hx : X ∈ D) (hy : Y ∈ D) (hh : H ∈ D)
    {z : Play (Letter (prod X H))} (hz : playZ z ∈ W) :
    playZ z ∈ challenge D X Y H A B ↔ ¬ Matches W Y A B z := by
  have hd := old _ (d.product hx hh) z hz
  have hm := input_mem d hx hh hd
  rw [challenge,mem_sep,and_iff_right ((play_mem z).mpr hd)]
  apply not_congr
  constructor
  · rintro ⟨u,hu,v,hv,r,s,q⟩
    obtain ⟨x,_,rfl⟩ := as_play hu
    obtain ⟨y,h,rfl⟩ := as_play hv
    obtain rfl := (reads_iff _ _).mp r
    exact ⟨y,sub h,(writes_iff _ _).mp s,q⟩
  rintro ⟨y,h,k,e⟩
  exact ⟨_,all_sequences _ hm,_,all_sequences _ (old _ hy y h),(reads_iff _ _).mpr rfl,
    (writes_iff _ _).mpr k,e⟩

def CompareGame (W X Y H A B : Z) :=
  (worldGames W (prod X H)).Determined (fun z => ¬ Matches W Y A B z)

theorem compare_game (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W)
    (games : AllGroundGames D W) (hx : X ∈ D) (ne : X.Nonempty) (hy : Y ∈ D)
    (ha : A ∈ D) (hb : B ∈ D) :
    CompareGame W X Y (packets D Y) A B := by
  obtain ⟨x,h⟩ := ne
  have hh := packets_in d hy
  have g := games _ (d.product hx hh) ⟨_,(move ⟨x,h⟩ (pass d Y)).property⟩ _
    (challenge_payoff d hx hy hh ha hb)
  rcases g with k|k
  · exact .inl (Scope.mono k fun _ hz => (challenge_at d sub old hx hy hh hz).mp)
  exact .inr (Scope.mono k fun _ hz w e => w ((challenge_at d sub old hx hy hh hz).mpr e))

end
end UniversalDet.Companion
