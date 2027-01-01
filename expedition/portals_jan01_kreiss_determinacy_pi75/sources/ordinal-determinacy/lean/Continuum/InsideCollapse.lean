import Continuum.FiniteRun
namespace CanonicalContinuum.Invariance
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open UniversalDet.Foundations
noncomputable section
variable {M N V W D B P R G H A X Y F J K T L U I p q x y z r i j f g : Z}
variable {κ δ α β γ ε : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "V₁" => extension M G

def Demand (P R A F i x : Z) :=
  ∀ D ∈ A, pair i D ∈ F → (∀ q ∈ P, ∃ y ∈ D, y ∈ P ∧ relates R y q) → x ∈ D

def plan (P R A F : Z) := filterPairs (prod omegaZ P) (Demand P R A F)

theorem organized (m : ModelsZF V) (h : P ∈ V) (r : R ∈ V) (a : A ∈ V) (f : F ∈ V) :
    plan P R A F ∈ V := by
  let c := fun j : Fin 4 => some (some (some j))
  have d : Expressible (fun _ (g : Forcing.Three (Fin 4) → Z) =>
      Demand (g (c 0)) (g (c 1)) (g (c 2)) (g (c 3)) (g (some none)) (g none)) := by
    unfold Demand; firstOrder
  have k : InModel V ![P,R,A,F] := by
    intro j; fin_cases j; exact h; exact r; exact a; exact f
  exact Long.filter_in m (m.product m.omega_mem h) d k (fun _ _ _ => Iff.rfl)

theorem dense (b : Base M P R) (u : UniqueValues F) :
    DenseAt omegaZ P R (plan P R A F) := by
  intro i z q l
  by_cases e : ∃ D ∈ A, pair i D ∈ F ∧ ∀ q ∈ P, ∃ y ∈ D, y ∈ P ∧ relates R y q
  · obtain ⟨D,_,f,h⟩ := e
    obtain ⟨y,t,p,v⟩ := h q l
    exact ⟨y,p,v,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨z,p⟩,
      fun _ _ s _ => u f s ▸ t⟩⟩
  exact ⟨q,l,b.reflexive l,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨z,l⟩,
    fun _ t p r => (e ⟨_,t,p,r⟩).elim⟩⟩

def upward (P R H : Z) := P.sep fun q => ∃ i ∈ omegaZ, ∃ x ∈ P, pair i x ∈ H ∧ relates R x q

theorem upward_mem (m : ModelsZF V) (h : P ∈ V) (r : R ∈ V) (a : H ∈ V) :
    upward P R H ∈ V := by
  have d : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ i ∈ v (some 0), ∃ x ∈ v (some 1),
        pair i x ∈ v (some 2) ∧ relates (v (some 3)) x (v none)) := by firstOrder
  exact d.sep m h ![omegaZ,P,H,R] (by
    intro j; fin_cases j; exact m.omega_mem; exact h; exact a; exact r)

theorem reaches (b : Base M P R) (v : ModelsZFC V) (s : M ⊆ V)
    (l : Lists V omegaZ (P.powerset ∩ M)) (k : p ∈ P) :
    ∃ H ∈ V, Forcing.Generic M P R H ∧ p ∈ H := by
  have a := s b.order.conditions
  have r := s b.order.order
  have b' : Base V P R :=
    ⟨v.1,a,r,b.order.domain,b.order.refl,b.order.trans⟩
  obtain ⟨F,f,u,c⟩ := l
  have e := organized v.1 a r (s (b.model.power _ b.order.conditions)) f
  obtain ⟨H,t,y,w⟩ := run b' v.1.omega_mem (Coding.history v v.1.omega_mem)
    (fun _ j _ _ => finite_bound b k j) e (dense b u) k
  have hit {i x} (j : i ∈ omegaZ) (q : pair i x ∈ H) : x ∈ upward P R H := by
    have z := (pair_mem_prod.mp (y.1 q)).2
    exact mem_sep.mpr ⟨z,i,j,x,z,q,b.reflexive z⟩
  obtain ⟨x,h,_⟩ := y.2 _ (natZ_in_omega 0)
  have j : p ∈ upward P R H := mem_sep.mpr ⟨k,_,natZ_in_omega 0,x,
    (pair_mem_prod.mp (y.1 h)).2,h,(w _ (natZ_in_omega 0) x h).1⟩
  refine ⟨_,upward_mem v.1 a r t,⟨⟨p,j⟩,fun _ o => (mem_sep.mp o).1,?_,?_,?_⟩,j⟩
  · intro q d z n g
    obtain ⟨_,i,l,x,m,f,b'⟩ := mem_sep.mp d
    exact mem_sep.mpr ⟨n,i,l,x,m,f,b.chain b' g⟩
  · intro p d q b'
    obtain ⟨_,i,l,x,m,f,u⟩ := mem_sep.mp d
    obtain ⟨_,j,o,z,n,t,v⟩ := mem_sep.mp b'
    have g := isOrdinal_toZFSet Ordinal.omega0
    rcases (g.mem l).mem_trichotomous (g.mem o) with r'|rfl|r'
    · exact ⟨_,hit o t,b.chain ((w _ o _ t).2.2 _ r' _ m f) u,v⟩
    · exact ⟨_,hit l f,u,isFunc_unique y t f ▸ v⟩
    exact ⟨_,hit l f,u,b.chain ((w _ l _ f).2.2 _ r' _ n t) v⟩
  intro D d n
  have o : D ∈ P.powerset ∩ M := mem_inter.mpr ⟨mem_powerset.mpr (fun _ z => n.1 _ z),d⟩
  obtain ⟨i,j,e⟩ := c D o
  obtain ⟨x,t,_⟩ := y.2 i j
  refine ⟨_,hit j t,(pair_filterPairs.mp (w _ j _ t).2.1).2 D o e ?_⟩
  intro q l
  obtain ⟨z,f,r⟩ := n.2.1 q l
  exact ⟨z,f,n.1 _ f,r⟩

end
end CanonicalContinuum.Invariance
