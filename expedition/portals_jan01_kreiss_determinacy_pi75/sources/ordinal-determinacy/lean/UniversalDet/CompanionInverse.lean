import UniversalDet.CompanionStable

/-! The second player wins the comparison game exactly when a
continuous reduction exists in W. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small
variable {D W X Y H F A B : Z}

set_option maxHeartbeats 1600000 in
theorem announce_mem (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W) (hx : X ∈ W)
    (hy : Y ∈ D) (hf : F ∈ W) (a : Letter X) :
    strategyZ (announce d hy W F a) ∈ W := by
  let H := packets D Y
  let T := prod X H
  have h := sub (packets_in d hy)
  have t := m.product hx h
  let v := ![omegaZ,rounds .first,T,X,Y,H,sequences W X,sequences W Y,F,
    prod omegaZ Y,a.val,Positions W T]
  let C := fun (_ : Z) (r : Option (Fin 12) → Z) =>
    ∃ p ∈ r (some 11), ∃ u ∈ r (some 2), r none = pair p u ∧
      Reports (r (some 0)) (r (some 1)) (r (some 2)) (r (some 3)) (r (some 4))
        (r (some 5)) (r (some 6)) (r (some 7)) (r (some 8)) (r (some 9))
        (r (some 10)) p u
  have code : Expressible C := by unfold C Reports Declared Stable Reads InputAt; firstOrder
  have e : strategyZ (announce d hy W F a) =
      (prod (Positions W T) T).sep fun z => C W (bindVar z v) := by
    ext z
    rw [mem_sep]
    constructor
    · intro k
      obtain ⟨l,rfl⟩ := mem_range.mp k
      have hl := position m t l
      have b := (announce d hy W F a l).property
      exact ⟨pair_mem_prod.mpr ⟨hl,b⟩,_,hl,_,b,rfl,(reports_iff d hy W F a l _).mpr rfl⟩
    rintro ⟨_,p,hp,u,_,eq,k⟩
    obtain ⟨l,rfl⟩ := as_list (show p ∈ Positions W T from hp)
    change z = _ at eq
    rw [eq]
    exact (strategyZ_at _ _ _).mpr ((reports_iff d hy W F a l u).mp k)
  rw [e]
  exact code.sep m (m.product (positions_in m t) t) v (by
    intro i
    fin_cases i
    · exact m.omega_mem
    · exact rounds_mem m _
    · exact t
    · exact hx
    · exact sub hy
    · exact h
    · exact sequences_in m hx
    · exact sequences_in m (sub hy)
    · exact hf
    · exact m.product m.omega_mem (sub hy)
    · exact m.trans _ hx a.property
    · exact positions_in m t)

theorem reads_prefix (z : Play (Letter (prod X H))) (k : ℕ) :
    Reads omegaZ (rounds .first) (prod X H) X H (posZ (prefixAt z k)) (playZ (input z)) := by
  intro i hi a ha b
  obtain ⟨j,hj,u,hu,q,hq,h,r,c,e⟩ := b
  apply (reads_iff z (input z)).mpr rfl _ hi _ ha
  refine ⟨_,hj,_,hu,_,hq,h,r,?_,e⟩
  obtain ⟨n,_,eq⟩ := (Match.history_mem _ _ _).mp c
  rw [eq]
  exact (at_nat _ _).mpr rfl

theorem reads_agree (z : Play (Letter (prod X H))) (k : ℕ) (x : Play (Letter X))
    (h : Reads omegaZ (rounds .first) (prod X H) X H (posZ (prefixAt z k)) (playZ x))
    (j : ℕ) (lt : playerIndex .first j < k) : input z j = x j := by
  apply Subtype.ext
  symm
  apply (at_nat x j).mp
  let u := z (playerIndex .first j)
  exact h _ (natZ_in_omega j) _ (input z j).property ⟨_,natZ_in_omega _,_,u.property,_,
    (unpack u).2.property,(input z j).property,(rounds_at _ _ _).mpr rfl,
    (Match.history_mem z k _).mpr ⟨_,lt,rfl⟩,parts _⟩

theorem announce_sends_sub (d : ModelsZF D) (hy : Y ∈ D) (a : Letter X)
    (f : F ⊆ prod (sequences W X) (sequences W Y)) (c : ContinuousOnPlays X Y F)
    {z : Play (Letter (prod X (packets D Y)))} (h : Follows .second (announce d hy W F a) z)
    {y : Play (Letter Y)} (e : pair (playZ (input z)) (playZ y) ∈ F) : Sends z y := by
  have step (i : ℕ) : message z i =
      partialGraph W X Y (packets D Y) F (posZ (prefixAt z (playerIndex .second i)))
        (playerIndex .second i) := by
    unfold message
    rw [h _ (player_turn _ _),announce,unpack_move]
    simp only [prefixAt,List.length_ofFn]
  obtain ⟨hu,hv⟩ := pair_mem_prod.mp (f e)
  intro b hb
  constructor
  · intro k
    obtain ⟨n,rfl⟩ := mem_range.mp k
    obtain ⟨l,dep⟩ := c _ _ e n
    refine ⟨l+n,?_⟩
    rw [step]
    have lt : n < playerIndex .second (l+n) := by simp only [playerIndex];omega
    refine mem_sep.mpr ⟨hb,⟨_,natZ_lt.mpr lt,_,(y n).property,rfl⟩,
      ⟨_,hu,_,hv,e,reads_prefix z _⟩,?_⟩
    intro x hx y' hy' g r
    obtain ⟨u,_,rfl⟩ := as_play hx
    obtain ⟨v,_,rfl⟩ := as_play hy'
    apply (at_nat v n).mpr
    apply congrArg Subtype.val
    symm
    apply dep u v g
    intro j hj
    apply reads_agree z _ _ r
    simp only [playerIndex]
    omega
  rintro ⟨i,k⟩
  rw [step] at k
  exact (mem_sep.mp k).2.2.2 _ hu _ hv e (reads_prefix z _)

theorem announce_sends (d : ModelsZF D) (hy : Y ∈ D) (a : Letter X)
    (f : MapsIn W X Y F) (c : ContinuousOnPlays X Y F)
    {z : Play (Letter (prod X (packets D Y)))} (h : Follows .second (announce d hy W F a) z)
    {y : Play (Letter Y)} (e : pair (playZ (input z)) (playZ y) ∈ F) : Sends z y :=
  announce_sends_sub d hy a f.2.1 c h e

theorem wadge_ii (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W)
    (hx : X ∈ W) (ne : X.Nonempty) (hy : Y ∈ D) (h : Wadge W X Y A B) :
    IIWins W X Y (packets D Y) A B := by
  obtain ⟨x,hx'⟩ := ne
  let a : Letter X := ⟨x,hx'⟩
  obtain ⟨F,f,c,b⟩ := h
  refine ⟨_,announce_mem m d sub hx hy f.1 a,?_⟩
  intro z hz w
  obtain ⟨y,hy',e⟩ := f.image (input_mem m hx (sub (packets_in d hy)) hz)
  exact ⟨_,hy',announce_sends d hy a f c w e,b _ _ e⟩

theorem wadge_iff (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W)
    (hx : X ∈ D) (ne : X.Nonempty) (hy : Y ∈ D) :
    Wadge W X Y A B ↔ IIWins W X Y (packets D Y) A B :=
  ⟨wadge_ii m d sub (sub hx) ne hy,ii_forward m d sub hx hy⟩

end
end UniversalDet.Companion
