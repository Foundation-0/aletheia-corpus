import UniversalDet.CompanionScript

/-! The relation between a stream and the entire resulting play
is a set of W. This includes the script and the strategy as parameters. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small
variable {W B T : Z}

theorem as_play {p : Z} (h : p ∈ sequences W T) :
    ∃ x : Play (Letter T), playZ x ∈ W ∧ playZ x = p := by
  obtain ⟨a,f⟩ := mem_sep.mp h
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp f
  exact ⟨x,(mem_inter.mp a).2,rfl⟩

theorem play_mem (x : Play (Letter T)) :
    playZ x ∈ sequences W T ↔ playZ x ∈ W :=
  ⟨fun h => (mem_inter.mp (mem_sep.mp h).1).2,all_sequences _⟩

def Acts (w T H R t z : Z) :=
  ∀ i ∈ w, ∀ j ∈ w, pair i j ∈ R → ∃ p ∈ H, IsFunc j T p ∧ (∀ a ∈ p, a ∈ z) ∧
    ∃ u ∈ T, pair j u ∈ z ∧ pair p u ∈ t

theorem acts_iff (m : ModelsZF W) (ht : T ∈ W) (i : Seat)
    (t : Strategy (Letter T)) (z : Play (Letter T)) :
    Acts omegaZ T (Positions W T) (rounds i) (strategyZ t) (playZ z) ↔ Follows i t z := by
  have sub (j : ℕ) : posZ (prefixAt z j) ⊆ playZ z := by
    intro a ha
    obtain ⟨k,_,rfl⟩ := (Match.history_mem _ _ _).mp ha
    exact (at_nat z k).mpr rfl
  constructor
  · intro h j hj
    have r := (rounds_at i (j/2) (natZ j)).mpr (congrArg natZ (turn_index hj).symm)
    obtain ⟨p,_,f,b,u,_,a,c⟩ := h _ (natZ_in_omega _) _ (natZ_in_omega _) r
    have e := Match.agree f (Match.history z j) (isFunc_iff.mp (play_isFunc z)).2.1
      (fun _ k => b _ k) (sub j)
    subst p
    exact Subtype.ext (((at_nat _ _).mp a).trans ((strategyZ_at _ _ _).mp c).symm)
  intro h j hj k _ r
  obtain ⟨n,rfl⟩ := omegaZ_cases hj
  obtain rfl := (rounds_at _ _ _).mp r
  let l := playerIndex i n
  refine ⟨_,position m ht (prefixAt z l),Match.history z l,fun _ e => sub _ e,
    _,(z l).property,(at_nat z l).mpr rfl,(strategyZ_at _ _ _).mpr ?_⟩
  exact congrArg Subtype.val (h _ (player_turn i n)).symm

def Scripted (w T B J R S x z : Z) :=
  ∀ i ∈ w, ∀ j ∈ w, pair i j ∈ R → ∃ u ∈ T, pair j u ∈ z ∧ ScriptAt B J S x i u

theorem scripted_iff (i : Seat) (s : Script B T) (x : Play (Letter B)) (z : Play (Letter T)) :
    Scripted omegaZ T B (prod omegaZ B) (rounds i) (scriptZ s) (playZ x) (playZ z) ↔
      ∀ n, z (playerIndex i n) = s n (x n) := by
  constructor
  · intro h n
    obtain ⟨u,_,a,c⟩ := h _ (natZ_in_omega n) _ (natZ_in_omega (playerIndex i n))
      ((rounds_at _ _ _).mpr rfl)
    exact Subtype.ext (((at_nat _ _).mp a).trans ((script_entry _ _ _ _).mp c).symm)
  intro h j hj k _ r
  obtain ⟨n,rfl⟩ := omegaZ_cases hj
  obtain rfl := (rounds_at _ _ _).mp r
  exact ⟨_,(z (playerIndex i n)).property,(at_nat _ _).mpr rfl,
    (script_entry _ _ _ _).mpr (congrArg Subtype.val (h n).symm)⟩

def records (w T B J H R Q t S U V e : Z) :=
  ∃ x ∈ U, ∃ z ∈ V, e = pair x z ∧ Acts w T H R t z ∧ Scripted w T B J Q S x z

def runGraph (W : Z) (i : Seat) (t : Strategy (Letter T)) (s : Script B T) :=
  (prod (sequences W B) (sequences W T)).sep (records omegaZ T B (prod omegaZ B)
    (Positions W T) (rounds i) (rounds (other i)) (strategyZ t) (scriptZ s)
    (sequences W B) (sequences W T))

set_option maxHeartbeats 1000000 in
theorem runs_mem (m : ModelsZF W) (hb : B ∈ W) (ht : T ∈ W)
    {s : Script B T} (hs : scriptZ s ∈ W) (i : Seat)
    {t : Strategy (Letter T)} (ht' : strategyZ t ∈ W) : runGraph W i t s ∈ W := by
  let v := ![omegaZ,T,B,prod omegaZ B,Positions W T,rounds i,rounds (other i),strategyZ t,
    scriptZ s,sequences W B,sequences W T]
  have code : Expressible (fun _ (a : Option (Fin 11) → Z) =>
      records (a (some 0)) (a (some 1)) (a (some 2)) (a (some 3)) (a (some 4))
        (a (some 5)) (a (some 6)) (a (some 7)) (a (some 8)) (a (some 9)) (a (some 10))
        (a none)) := by unfold records Acts Scripted ScriptAt; firstOrder
  exact code.sep m (m.product (sequences_in m hb) (sequences_in m ht)) v (by
    intro j
    fin_cases j
    · exact m.omega_mem
    · exact ht
    · exact hb
    · exact m.product m.omega_mem hb
    · exact positions_in m ht
    · exact rounds_mem m _
    · exact rounds_mem m _
    · exact ht'
    · exact hs
    · exact sequences_in m hb
    · exact sequences_in m ht)

theorem runs_at (m : ModelsZF W) (ht : T ∈ W) {s : Script B T} {i : Seat}
    {t : Strategy (Letter T)} {x : Play (Letter B)} {z : Play (Letter T)}
    (hx : playZ x ∈ W) (hz : playZ z ∈ W) :
    pair (playZ x) (playZ z) ∈ runGraph W i t s ↔ Runs i t s x z := by
  rw [runGraph,mem_sep]
  constructor
  · rintro ⟨_,p,_,q,_,e,a,b⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨(acts_iff m ht _ _ _).mp a,(scripted_iff _ _ _ _).mp b⟩
  rintro ⟨a,b⟩
  have h := (play_mem x).mpr hx
  have k := (play_mem z).mpr hz
  exact ⟨pair_mem_prod.mpr ⟨h,k⟩,_,h,_,k,rfl,(acts_iff m ht _ _ _).mpr a,
    (scripted_iff _ _ _ _).mpr b⟩

end
end UniversalDet.Companion
