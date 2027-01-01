import UniversalDet.CompanionClub
import UniversalDet.CompanionRounds

/-! In a game on a countable alphabet the opponent can enumerate
all its letters in the given world, whichever seat they have. -/
namespace UniversalDet.ClubGame
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Successor Companion
variable {W X A U : Z}

def enumerator (x : Play (Letter X)) : Strategy (Letter X) :=
  fun l => x (l.length/2)

theorem enum_mem (m : ModelsZF W) (hx : X ∈ W) (x : Play (Letter X))
    (h : playZ x ∈ W) : strategyZ (enumerator x) ∈ W := by
  let data := ![omegaZ,X,Positions W X,rounds .first,rounds .second,playZ x]
  let test := fun (_ : Z) (v : Option (Fin 6) → Z) =>
    ∃ p ∈ v (some 2), ∃ y ∈ v (some 1), v none = pair p y ∧
      ∃ i ∈ v (some 0), IsFunc i (v (some 1)) p ∧
      ∃ n ∈ v (some 0), (pair n i ∈ v (some 3) ∨ pair n i ∈ v (some 4)) ∧
        pair n y ∈ v (some 5)
  have code : Expressible test := by unfold test; firstOrder
  have inside : InModel W data := by
    intro i; fin_cases i
    · exact m.omega_mem
    · exact hx
    · exact positions_in m hx
    · exact rounds_mem m _
    · exact rounds_mem m _
    · exact h
  have eq : strategyZ (enumerator x) = (prod (Positions W X) X).sep
      (fun z => test W (bindVar z data)) := by
    ext z
    rw [mem_sep]
    constructor
    · intro k
      obtain ⟨l,rfl⟩ := mem_range.mp k
      have len : pair (natZ (l.length/2)) (natZ l.length) ∈ rounds .first ∨
          pair (natZ (l.length/2)) (natZ l.length) ∈ rounds .second := by
        rw [rounds_at,rounds_at,natZ_inj,natZ_inj]
        simp only [playerIndex]
        omega
      exact ⟨pair_mem_prod.mpr ⟨position m hx l,(enumerator x l).property⟩,
        _,position m hx l,_,(enumerator x l).property,rfl,_,natZ_in_omega _,posZ_isFunc l,
        _,natZ_in_omega _,len,(seqZ_apply _ _ _).mpr rfl⟩
    rintro ⟨_,p,_,y,_,e,i,hi,fn,n,hn,step,entry⟩
    change z = pair p y at e
    change i ∈ omegaZ at hi
    change n ∈ omegaZ at hn
    obtain ⟨a,rfl⟩ := omegaZ_cases hi
    obtain ⟨b,rfl⟩ := omegaZ_cases hn
    change IsFunc (natZ a) X p at fn
    obtain ⟨l,lh,rfl⟩ := posZ_onto fn
    change pair (natZ b) (natZ a) ∈ rounds .first ∨
      pair (natZ b) (natZ a) ∈ rounds .second at step
    rw [rounds_at,rounds_at,natZ_inj,natZ_inj] at step
    simp only [playerIndex] at step
    rw [e,strategyZ_at,enumerator,lh,show a/2 = b by omega]
    exact (seqZ_apply _ _ _).mp entry
  rw [eq]
  exact code.sep m (m.product (positions_in m hx) hx) data inside

theorem enumerates {x y : Play (Letter X)} {i : Seat}
    (hy : Follows i (enumerator x) y)
    (onto : Onto omegaZ X (playZ x)) : Onto omegaZ X (playZ y) := by
  refine ⟨play_isFunc _,?_⟩
  intro z hz
  obtain ⟨n,hn,k⟩ := onto.2 _ hz
  obtain ⟨a,rfl⟩ := omegaZ_cases hn
  refine ⟨_,natZ_in_omega (playerIndex i a), (seqZ_apply _ _ _).mpr ?_⟩
  rw [hy _ (player_turn i a),enumerator]
  have len : (prefixAt y (playerIndex i a)).length / 2 = a := by
    simp only [prefixAt,List.length_ofFn]
    cases i <;> simp only [playerIndex] <;> omega
  rw [len]
  exact (seqZ_apply _ _ _).mp k

theorem fill (m : ModelsZF W) (small : X ∈ CountableIn W U) {i : Seat}
    (h : Local W A i X) : ∃ y ∈ W, Onto omegaZ X y ∧ Outcome i A y := by
  obtain ⟨⟨z,hz⟩,s,hs,win⟩ := h
  obtain ⟨g,hg,k,v⟩ := (mem_sep.mp small).2.resolve_left (fun a => a ⟨_,hz,rfl⟩)
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp k
  have hx := (countable_parts small).1
  have ht := enum_mem m hx x hg
  cases i with
  | first =>
    have hp := Match.internal m hx hs ht
    exact ⟨_,hp,enumerates (against_second _ _) ⟨k,v⟩,win _ hp (against_first _ _)⟩
  | second =>
    have hp := Match.internal m hx ht hs
    exact ⟨_,hp,enumerates (against_first _ _) ⟨k,v⟩,win _ hp (against_second _ _)⟩

end
end UniversalDet.ClubGame
