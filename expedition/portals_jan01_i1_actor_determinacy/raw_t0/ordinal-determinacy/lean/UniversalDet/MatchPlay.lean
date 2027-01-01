import UniversalDet.MatchHistory

/-! Closure under playing two internal strategies against each other.
The resulting infinite list is obtained by separation of a first-order
finite-history test. Neither countable closure nor choice is needed. -/
namespace UniversalDet
noncomputable section
open ZFSet
namespace Match
variable {X W : Z}

def test (W : Z) (v : Option (Fin 5) → Z) :=
  ∃ i ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair i y ∧
    ∃ n ∈ v (some 0), ∃ p ∈ W, ∃ c ∈ W, i ∈ n ∧ pair i y ∈ p ∧
      Certificate W (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) n p c

set_option maxHeartbeats 800000 in
theorem test_code : Expressible test := by
  unfold test Certificate alt
  firstOrder

theorem internal (m : ModelsZF W) (hX : X ∈ W)
    {s t : Strategy (Letter X)} (hs : strategyZ s ∈ W) (ht : strategyZ t ∈ W) :
    playZ (against s t) ∈ W := by
  let v : Fin 5 → Z := ![omegaZ,X,strategyZ s,strategyZ t,natZ 0]
  have hv : InModel W v := by
    intro i
    fin_cases i
    · exact m.omega_mem
    · exact hX
    · exact hs
    · exact ht
    · exact natZ_mem m _
  have eq : playZ (against s t) = (prod omegaZ X).sep
      (fun z => test W (bindVar z v)) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      refine ⟨(play_isFunc _).1 h,?_⟩
      obtain ⟨k,rfl⟩ := mem_range.mp h
      exact ⟨natZ k,natZ_in_omega k,(against s t k).val,(against s t k).property,rfl,
        natZ (k+1),natZ_in_omega _,_,posZ_internal m hX (prefixAt (against s t) (k+1)),
        _,ticks_mem m (k+1),natZ_lt.mpr (Nat.lt_succ_self k),
        (history_mem _ _ _).mpr ⟨k,Nat.lt_succ_self k,rfl⟩,cert_exists m hX s t (k+1)⟩
    · rintro ⟨_,i,_,y,_,rfl,n,hn,p,_,c,_,hi,hp,h⟩
      obtain ⟨k,rfl⟩ := omegaZ_cases hn
      obtain ⟨l,hl,rfl⟩ := natZ_cases hi
      have hy := (isFunc_iff.mp h.2.1).2.1 (cert_entry h l hl) hp
      exact (seqZ_apply _ _ _).mpr hy
  rw [eq]
  exact test_code.sep m (m.product m.omega_mem hX) v hv
end Match

/-- Determination with actual transitive-set membership on both sides.
Use the two alternatives from Neeman at a common collapse. -/
theorem world_determined {W E X A : Z} (m : ModelsZF E) (hX : X ∈ E)
    {U V : Type*} (t : PairTrees (Letter X) U V)
    (H H' : Play U → Prop) (K K' : Play V → Prop)
    (base : t.Represents (worldGames W X).play H K (fun x => playZ x ∈ A))
    (ext : t.Covers (worldGames E X).play H' K')
    (pos : (worldGames W X).Can .first (Projects t.positive H) ∨
      (worldGames E X).Can .second (fun x => ¬ Projects t.positive H' x))
    (neg : (worldGames W X).Can .second (Projects t.negative K) ∨
      (worldGames E X).Can .first (fun x => ¬ Projects t.negative K' x)) :
    WinnerIn W X A :=
  Scope.determined_from_collapse _ (worldGames E X) t _ H H' K K'
    (fun _ hs _ ht => Match.internal m hX hs ht) base ext pos neg

end
end UniversalDet
