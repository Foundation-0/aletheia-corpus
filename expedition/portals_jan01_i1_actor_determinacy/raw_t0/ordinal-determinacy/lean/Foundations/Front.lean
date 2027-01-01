import UniversalDet.CompanionRestrict
import UniversalDet.SearchCofinal
import UniversalDet.Neeman

/-! Internal finite positions, plays and strategies after a leading move. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code Search.Code.Small Companion
variable {M X p q : Z}

def Front (M ω X zero a p q : Z) :=
  ∀ z ∈ M, z ∈ q ↔ Prepend ω X zero a p z

theorem front_pos (a : Letter X) (l : List (Letter X)) (z : Z) :
    z ∈ posZ (a :: l) ↔ Prepend omegaZ X (natZ 0) a.val (posZ l) z := by
  constructor
  · intro h
    obtain ⟨n,hn,rfl⟩ := (posZ_mem_iff _ _).mp h
    refine ⟨_,natZ_in_omega n,_,(a :: l)[n].property,rfl,?_⟩
    cases n with
    | zero => exact .inl ⟨rfl,rfl⟩
    | succ n =>
      exact .inr ⟨_,natZ_in_omega n,(succ_iff n _).mpr rfl,
        posZ_at l n (Nat.lt_of_succ_lt_succ hn)⟩
  · rintro ⟨i,_,y,_,rfl,⟨rfl,rfl⟩|⟨k,hk,s,e⟩⟩
    · exact posZ_at (a :: l) 0 (Nat.zero_lt_succ _)
    · obtain ⟨n,rfl⟩ := omegaZ_cases hk
      obtain rfl := (succ_iff n _).mp s
      obtain ⟨hn,rfl⟩ := (posZ_iff _ _ _).mp e
      exact posZ_at (a :: l) (n+1) (Nat.succ_lt_succ hn)

theorem front_iff (m : ModelsZF M) (hx : X ∈ M) (a : Letter X)
    (l : List (Letter X)) (hq : q ∈ M) :
    Front M omegaZ X (natZ 0) a.val (posZ l) q ↔ posZ (a :: l) = q := by
  constructor
  · intro h
    ext z
    constructor
    · intro hz
      exact (h z (m.trans _ (posZ_internal m hx _) hz)).mpr ((front_pos a l z).mp hz)
    · intro hz
      exact (front_pos a l z).mpr ((h z (m.trans _ hq hz)).mp hz)
  · rintro rfl z _
    exact front_pos a l z

def skip {A : Type*} (u : Play A) : Play A := fun i => u (i+1)

theorem skip_mem (m : ModelsZF M) (hx : X ∈ M) {x : Play (Letter X)}
    (h : Tracks M X x) : Tracks M X (skip x) := by
  let T := fun (_ : Z) (v : Option (Fin 3) → Z) =>
    ∃ i ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair i y ∧
      ∃ j ∈ v (some 0), Succ i j ∧ pair j y ∈ v (some 2)
  have c : Expressible T := by unfold T Succ; firstOrder
  let v := ![omegaZ,X,playZ x]
  have eq : playZ (skip x) = (prod omegaZ X).sep fun z => T M (bindVar z v) := by
    ext z
    rw [mem_sep]
    constructor
    · intro hz
      obtain ⟨n,rfl⟩ := mem_range.mp hz
      have hy := (x (n+1)).property
      exact ⟨pair_mem_prod.mpr ⟨natZ_in_omega n,hy⟩,_,natZ_in_omega n,_,hy,rfl,
        _,natZ_in_omega (n+1),(succ_iff n _).mpr rfl,(at_nat x (n+1)).mpr rfl⟩
    · rintro ⟨_,i,hi,y,_,rfl,j,_,s,e⟩
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      obtain rfl := (succ_iff n _).mp s
      exact (at_nat (skip x) n).mpr ((at_nat x (n+1)).mp e)
  change playZ (skip x) ∈ M
  rw [eq]
  exact c.sep m (m.product m.omega_mem hx) v (by
    intro i; fin_cases i; exact m.omega_mem; exact hx; exact h)

def afterMove (a : Letter X) (s : Strategy (Letter X)) : Strategy (Letter X) :=
  fun l => s (a :: l)

theorem afterMove_mem (m : ModelsZF M) (hx : X ∈ M) (a : Letter X)
    {s : Strategy (Letter X)} (hs : strategyZ s ∈ M) : strategyZ (afterMove a s) ∈ M := by
  let T := fun (D : Z) (v : Option (Fin 6) → Z) =>
    ∃ p ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair p y ∧
      ∃ q ∈ D, Front D (v (some 2)) (v (some 1)) (v (some 3)) (v (some 4)) p q ∧
        pair q y ∈ v (some 5)
  have c : Expressible T := by unfold T Front Prepend Succ; firstOrder
  let v := ![Positions M X,X,omegaZ,natZ 0,a.val,strategyZ s]
  have eq : strategyZ (afterMove a s) = (prod (Positions M X) X).sep fun z =>
      T M (bindVar z v) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      obtain ⟨l,rfl⟩ := mem_range.mp h
      have hp := position m hx l
      have hy := (s (a :: l)).property
      have hq := posZ_internal m hx (a :: l)
      exact ⟨pair_mem_prod.mpr ⟨hp,hy⟩,_,hp,_,hy,rfl,_,hq,(front_iff m hx a l hq).mpr rfl,
        (strategyZ_at s (a :: l) _).mpr rfl⟩
    · rintro ⟨_,p,hp,y,_,rfl,q,hq,f,e⟩
      obtain ⟨l,rfl⟩ := as_list (W := M) (X := X) hp
      obtain rfl := (front_iff m hx a l hq).mp f
      exact (strategyZ_at (afterMove a s) l _).mpr ((strategyZ_at s (a :: l) _).mp e)
  rw [eq]
  exact c.sep m (m.product (positions_in m hx) hx) v (by
    intro i; fin_cases i
    exact positions_in m hx
    exact hx
    exact m.omega_mem
    exact natZ_mem m 0
    exact m.trans _ hx a.property
    exact hs)

end
end UniversalDet.Foundations
