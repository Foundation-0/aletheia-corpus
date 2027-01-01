import UniversalDet.CompanionRounds

/-! Playing a fixed strategy against a stream of externally supplied
letters. Each move of the stream player depends on the round number
and the current supplied letter. Both strategy graphs belong to W. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small
variable {W B T : Z}

def other : Seat → Seat
  | .first => .second
  | .second => .first

abbrev Script (B T : Z) := ℕ → Letter B → Letter T

def scriptZ (s : Script B T) :=
  ZFSet.range fun i : ℕ × Letter B =>
    pair (pair (natZ i.1) i.2.val) (s i.1 i.2).val

theorem script_at (s : Script B T) (i : ℕ) (x : Letter B) (z : Z) :
    pair (pair (natZ i) x.val) z ∈ scriptZ s ↔ (s i x).val = z := by
  constructor
  · intro h
    obtain ⟨⟨j,y⟩,e⟩ := mem_range.mp h
    obtain ⟨a,b⟩ := pair_inj.mp e
    obtain ⟨r,u⟩ := pair_inj.mp a
    obtain rfl : j = i := natZ_inj.mp r
    obtain rfl : y = x := Subtype.ext u
    exact b
  exact fun e => mem_range.mpr ⟨(i,x),congrArg _ e⟩

def ScriptAt (B J S x n u : Z) :=
  ∃ y ∈ B, ∃ p ∈ J, pair n y ∈ x ∧ p = pair n y ∧ pair p u ∈ S

theorem script_entry (s : Script B T) (x : Play (Letter B)) (n : ℕ) (u : Z) :
    ScriptAt B (prod omegaZ B) (scriptZ s) (playZ x) (natZ n) u ↔
      (s n (x n)).val = u := by
  constructor
  · rintro ⟨y,_,p,_,h,rfl,k⟩
    obtain rfl := (at_nat x n).mp h
    exact (script_at s n (x n) u).mp k
  exact fun e => ⟨_,(x n).property,_,pair_mem_prod.mpr ⟨natZ_in_omega n,(x n).property⟩,
    (at_nat x n).mpr rfl,rfl,(script_at s _ _ _).mpr e⟩

def prescribed (s : Script B T) (x : Play (Letter B)) : Strategy (Letter T) :=
  fun l => s (l.length/2) (x (l.length/2))

def ScriptStep (w T B R Q J S x p u : Z) :=
  ∃ n ∈ w, ∃ k ∈ w, (pair n k ∈ R ∨ pair n k ∈ Q) ∧ IsFunc k T p ∧ ScriptAt B J S x n u

theorem step_at (s : Script B T) (x : Play (Letter B)) (l : List (Letter T)) (u : Z) :
    ScriptStep omegaZ T B (rounds .first) (rounds .second)
      (prod omegaZ B) (scriptZ s) (playZ x) (posZ l) u ↔ (prescribed s x l).val = u := by
  constructor
  · rintro ⟨n,hn,k,hk,a,t,v⟩
    obtain ⟨i,rfl⟩ := omegaZ_cases hn
    obtain ⟨j,rfl⟩ := omegaZ_cases hk
    obtain ⟨r,e,f⟩ := posZ_onto t
    obtain rfl := posZ_injective f
    have hi : i = r.length/2 := by
      rcases a with a|a
      · have h : 2*i = j := natZ_inj.mp ((rounds_at _ _ _).mp a)
        omega
      · have h : 2*i+1 = j := natZ_inj.mp ((rounds_at _ _ _).mp a)
        omega
    rw [hi] at v
    exact (script_entry _ _ _ _).mp v
  intro e
  refine ⟨_,natZ_in_omega (l.length/2),_,natZ_in_omega l.length,?_,posZ_isFunc l,
    (script_entry _ _ _ _).mpr e⟩
  have h := turn_index (seat := turn l.length) (n := l.length) rfl
  cases k : turn l.length
  · exact .inl ((rounds_at _ _ _).mpr (congrArg natZ (k ▸ h.symm)))
  · exact .inr ((rounds_at _ _ _).mpr (congrArg natZ (k ▸ h.symm)))

set_option maxHeartbeats 800000 in
theorem prescribed_mem (m : ModelsZF W) (hb : B ∈ W) (ht : T ∈ W)
    {s : Script B T} (hs : scriptZ s ∈ W) {x : Play (Letter B)} (hx : playZ x ∈ W) :
    strategyZ (prescribed s x) ∈ W := by
  let v := ![omegaZ,T,B,rounds .first,rounds .second,prod omegaZ B,scriptZ s,playZ x,Positions W T]
  let C := fun (_ : Z) (f : Option (Fin 9) → Z) =>
    ∃ p ∈ f (some 8), ∃ u ∈ f (some 1), f none = pair p u ∧
      ScriptStep (f (some 0)) (f (some 1)) (f (some 2)) (f (some 3))
        (f (some 4)) (f (some 5)) (f (some 6)) (f (some 7)) p u
  have e : strategyZ (prescribed s x) =
      (prod (Positions W T) T).sep fun z => C W (bindVar z v) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      obtain ⟨l,rfl⟩ := mem_range.mp h
      have hl := position m ht l
      have a := (prescribed s x l).property
      exact ⟨pair_mem_prod.mpr ⟨hl,a⟩,_,hl,_,a,rfl,(step_at s x l _).mpr rfl⟩
    rintro ⟨_,p,hp,u,_,eq,g⟩
    obtain ⟨l,rfl⟩ := as_list (show p ∈ Positions W T from hp)
    change z = _ at eq
    rw [eq]
    exact (strategyZ_at _ _ _).mpr ((step_at s x l u).mp g)
  have code : Expressible C := by unfold C ScriptStep ScriptAt; firstOrder
  rw [e]
  exact code.sep m (m.product (positions_in m ht) ht) v (by
    intro i
    fin_cases i
    · exact m.omega_mem
    · exact ht
    · exact hb
    · exact rounds_mem m _
    · exact rounds_mem m _
    · exact m.product m.omega_mem hb
    · exact hs
    · exact hx
    · exact positions_in m ht)

def Runs (i : Seat) (t : Strategy (Letter T)) (s : Script B T)
    (x : Play (Letter B)) (z : Play (Letter T)) :=
  Follows i t z ∧ ∀ n, z (playerIndex (other i) n) = s n (x n)

theorem run_exists (m : ModelsZF W) (hb : B ∈ W) (ht : T ∈ W)
    {s : Script B T} (hs : scriptZ s ∈ W)
    (i : Seat) {t : Strategy (Letter T)} (ht' : strategyZ t ∈ W)
    {x : Play (Letter B)} (hx : playZ x ∈ W) :
    ∃ z, playZ z ∈ W ∧ Runs i t s x z := by
  have h := prescribed_mem m hb ht hs hx
  have step {z : Play (Letter T)} {j : Seat} (f : Follows j (prescribed s x) z) (n : ℕ) :
      z (playerIndex j n) = s n (x n) := by
    rw [f _ (player_turn _ _),prescribed,prefixAt,List.length_ofFn]
    rw [show playerIndex j n / 2 = n by cases j <;> simp [playerIndex]; omega]
  cases i
  · exact ⟨_,Match.internal m ht ht' h,against_first _ _,step (against_second _ _)⟩
  exact ⟨_,Match.internal m ht h ht',against_second _ _,step (against_first _ _)⟩

theorem Runs.prefix {s : Script B T} {i : Seat} {t : Strategy (Letter T)}
    {x y : Play (Letter B)} {z u : Play (Letter T)}
    (h : Runs i t s x z) (k : Runs i t s y u) (n : ℕ)
    (eq : ∀ j, playerIndex (other i) j < n → x j = y j) : ∀ j < n, z j = u j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases same : turn j = i
    · have e : prefixAt z j = prefixAt u j :=
        congrArg List.ofFn (funext fun l : Fin j => ih l.val l.isLt (l.isLt.trans hj))
      rw [h.1 _ same,k.1 _ same,e]
    have opp : turn j = other i := by cases i <;> cases a : turn j <;> simp_all [other]
    have e := turn_index opp
    have a := eq (j/2) (e ▸ hj : playerIndex (other i) (j/2) < n)
    exact (congrArg z e).trans ((h.2 _).trans
      ((congrArg (s _) a).trans ((k.2 _).symm.trans (congrArg u e.symm))))

end
end UniversalDet.Companion
