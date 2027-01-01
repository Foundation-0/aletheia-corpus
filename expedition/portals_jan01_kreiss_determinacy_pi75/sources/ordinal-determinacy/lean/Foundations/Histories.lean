import Foundations.Policy
import UniversalDet.WeakSafety
import UniversalDet.ResponseArity

/-! The arena of actual finite histories. -/
namespace UniversalDet.Foundations.Arena
noncomputable section
open ZFSet Search.Code Companion
variable {M X s t : Z}

def Extend (D ω X p a q : Z) :=
  ∃ n ∈ ω, IsFunc n X p ∧ ∃ k ∈ D, Succ n k ∧ IsFunc k X q ∧
    (∀ z ∈ p, z ∈ q) ∧ pair n a ∈ q

theorem extend_iff (m : ModelsZF M) (l : List (Letter X)) (a : Letter X) :
    Extend M omegaZ X (posZ l) a.val t ↔ posZ (l ++ [a]) = t := by
  constructor
  · rintro ⟨n,hn,p,k,_,r,q,sub,e⟩
    obtain ⟨j,rfl⟩ := omegaZ_cases hn
    obtain ⟨l',len,eq⟩ := posZ_onto p
    obtain rfl := posZ_injective eq
    obtain rfl := (succ_iff _ _).mp r
    subst j
    have h : IsFunc (natZ (l'.length+1)) X (posZ (l' ++ [a])) := by
      simpa using posZ_isFunc (l' ++ [a])
    exact Match.agree h q (isFunc_iff.mp q).2.1 (Response.append_sub _ _ (fun _ z => sub _ z) e)
      (fun _ z => z)
  · rintro rfl
    refine ⟨_,natZ_in_omega _,posZ_isFunc l,_,natZ_mem m (l.length+1),
      (succ_iff _ _).mpr rfl,?_,?_,?_⟩
    · simpa using posZ_isFunc (l ++ [a])
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := (posZ_mem_iff _ _).mp hz
      exact (posZ_iff _ _ _).mpr ⟨by simp; omega,by rw [List.getElem_append_left hi]⟩
    · exact (posZ_iff _ _ _).mpr ⟨by simp,by simp⟩

def edges (M X : Z) := (prod (Positions M X) (Positions M X)).sep fun z =>
  ∃ p ∈ M, ∃ q ∈ M, z = pair p q ∧ ∃ a ∈ X, Extend M omegaZ X p a q

theorem edges_mem (m : ModelsZF M) (hx : X ∈ M) : edges M X ∈ M := by
  have c : Expressible (fun D (v : Option (Fin 2) → Z) =>
    ∃ p ∈ D, ∃ q ∈ D, v none = pair p q ∧
      ∃ a ∈ v (some 0), Extend D (v (some 1)) (v (some 0)) p a q) := by
    unfold Extend Succ
    firstOrder
  have b := positions_in m hx
  exact c.sep m (m.product b b) ![X,omegaZ] (by intro i; fin_cases i; exact hx; exact m.omega_mem)

theorem edges_iff (m : ModelsZF M) (hx : X ∈ M) (l : List (Letter X)) :
    pair (posZ l) t ∈ edges M X ↔ ∃ a : Letter X, posZ (l ++ [a]) = t := by
  constructor
  · intro h
    obtain ⟨p,_,q,_,e,a,ha,k⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨⟨a,ha⟩,(extend_iff m l _).mp k⟩
  · rintro ⟨a,rfl⟩
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨position m hx _,position m hx _⟩,_,
      posZ_internal m hx _,_,posZ_internal m hx _,rfl,_,a.property,(extend_iff m l a).mpr rfl⟩

def owner (M X : Z) (i : Seat) := (Positions M X).sep fun p =>
  ∃ n ∈ omegaZ, IsFunc n X p ∧ Weak.Own i M omegaZ (natZ 0) n

theorem owner_mem (m : ModelsZF M) (hx : X ∈ M) (i : Seat) :
    owner M X i ∈ M := by
  have c : Expressible (fun D (v : Option (Fin 3) → Z) =>
    ∃ n ∈ v (some 0), IsFunc n (v (some 1)) (v none) ∧
      Weak.Own i D (v (some 0)) (v (some 2)) n) := by
    cases i <;> unfold Weak.Own Match.alt <;> simp only [Weak.Outcome] <;> firstOrder
  exact c.sep m (positions_in m hx) ![omegaZ,X,natZ 0] (by
    intro j; fin_cases j; exact m.omega_mem; exact hx; exact natZ_mem m _)

theorem owner_iff (m : ModelsZF M) (hx : X ∈ M) (i : Seat) (l : List (Letter X)) :
    posZ l ∈ owner M X i ↔ turn l.length = i := by
  constructor
  · intro h
    obtain ⟨n,hn,k,t⟩ := (mem_sep.mp h).2
    obtain ⟨j,rfl⟩ := omegaZ_cases hn
    obtain ⟨l',len,eq⟩ := posZ_onto k
    rw [← posZ_injective eq,len]
    exact (Weak.own_iff m _).mp t
  · exact fun h => mem_sep.mpr ⟨position m hx _,_,natZ_in_omega _,posZ_isFunc l,
      (Weak.own_iff m _).mpr h⟩

end
end UniversalDet.Foundations.Arena
