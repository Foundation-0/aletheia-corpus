import UniversalDet.CompanionFinite

/-! Strategy restriction to an actual countable subalphabet. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Successor
variable {W X a A : Z}

def Positions (W X : Z) :=
  ((prod omegaZ X).powerset ∩ W).sep fun p => ∃ n ∈ omegaZ, IsFunc n X p

theorem positions_in (m : ModelsZF W) (hx : X ∈ W) : Positions W X ∈ W := by
  have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ n ∈ v (some 0), IsFunc n (v (some 1)) (v none)) := by firstOrder
  exact code.sep m (m.power _ (m.product m.omega_mem hx)) ![omegaZ,X]
    (by intro i; fin_cases i; exact m.omega_mem; exact hx)

theorem position (m : ModelsZF W) (hx : X ∈ W) (l : List (Letter X)) :
    posZ l ∈ Positions W X := by
  refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr ?_,posZ_internal m hx l⟩,
    _,natZ_in_omega _,posZ_isFunc l⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (posZ_mem_iff _ _).mp hz
  exact pair_mem_prod.mpr ⟨natZ_in_omega i,l[i].property⟩

theorem as_list {p : Z} (h : p ∈ Positions W X) : ∃ l : List (Letter X), posZ l = p := by
  obtain ⟨n,hn,k⟩ := (mem_sep.mp h).2
  obtain ⟨r,rfl⟩ := omegaZ_cases hn
  obtain ⟨l,_,e⟩ := posZ_onto k
  exact ⟨l,e⟩

def incl (sub : a ⊆ X) (z : Letter a) : Letter X := ⟨z.val,sub z.property⟩

theorem same_pos (sub : a ⊆ X) (l : List (Letter a)) :
    posZ (l.map (incl sub)) = posZ l := by
  unfold posZ
  rw [List.map_map]
  rfl

theorem restricts (m : ModelsZF W) (s : Strategy (Letter X)) (hs : strategyZ s ∈ W)
    (ha : a ∈ preserved W X (strategyZ s)) :
    ∃ t : Strategy (Letter a), strategyZ t ∈ W ∧
      ∀ l, (t l).val = (s (l.map (incl (countable_parts (sep_subset ha)).2))).val := by
  obtain ⟨h,cl⟩ := mem_sep.mp ha
  obtain ⟨am,sub⟩ := countable_parts h
  have hit (l : List (Letter a)) : (s (l.map (incl sub))).val ∈ a := by
    apply cl _ (natZ_in_omega _) _ (posZ_internal m am l) (posZ_isFunc l) _
      (s (l.map (incl sub))).property
    rw [← same_pos sub l]
    exact (strategyZ_at s _ _).mpr rfl
  let t : Strategy (Letter a) := fun l => ⟨_,hit l⟩
  have eq : strategyZ t = strategyZ s ∩ prod (Positions W a) a := by
    ext z
    rw [mem_inter]
    constructor
    · intro k
      obtain ⟨l,rfl⟩ := mem_range.mp k
      refine ⟨?_,pair_mem_prod.mpr ⟨position m am l,(t l).property⟩⟩
      rw [← same_pos sub l]
      exact (strategyZ_at s _ _).mpr rfl
    rintro ⟨e,u⟩
    obtain ⟨p,hp,y,_,rfl⟩ := mem_prod.mp u
    obtain ⟨l,rfl⟩ := as_list hp
    rw [← same_pos sub l] at e
    exact (strategyZ_at t l _).mpr ((strategyZ_at s _ _).mp e)
  exact ⟨t,eq ▸ m.intersection hs (m.product (positions_in m am) am),fun _ => rfl⟩

def Outcome (i : Seat) (A x : Z) := match i with
  | .first => x ∈ A
  | .second => x ∉ A

def Wins (W X A : Z) (i : Seat) :=
  (worldGames W X).Can i (fun x => Outcome i A (playZ x))

theorem local_wins (m : ModelsZF W) {i : Seat} (s : Strategy (Letter X))
    (hs : strategyZ s ∈ W) (win : ∀ x, playZ x ∈ W → Follows i s x → Outcome i A (playZ x))
    (ha : a ∈ preserved W X (strategyZ s)) :
    a.Nonempty ∧ Wins W a A i := by
  obtain ⟨t,ht,e⟩ := restricts m s hs ha
  refine ⟨⟨_,(t []).property⟩,t,ht,?_⟩
  intro x hx fl
  let sub := (countable_parts (sep_subset ha)).2
  let y := incl sub ∘ x
  have f : Follows i s y := by
    intro n hn
    have eq : prefixAt y n = (prefixAt x n).map (incl sub) := by
      simp [prefixAt,List.map_ofFn,y,Function.comp_def]
    rw [eq]
    apply Subtype.ext
    change (x n).val = _
    rw [fl n hn]
    exact e _
  exact win y hx f

theorem exclusive (m : ModelsZF W) (hx : X ∈ W)
    (h : Wins W X A .first) (k : Wins W X A .second) : False := by
  obtain ⟨s,hs,v⟩ := h
  obtain ⟨t,ht,u⟩ := k
  have g := Match.internal m hx hs ht
  exact u _ g (against_second _ _) (v _ g (against_first _ _))

end
end UniversalDet.Companion
