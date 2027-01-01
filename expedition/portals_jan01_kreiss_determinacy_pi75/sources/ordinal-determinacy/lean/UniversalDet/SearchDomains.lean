import UniversalDet.SearchVerdict
import UniversalDet.SearchTargets

/-! The ground supports and finite forcing tables. Repeating the one fixed
order under every order tag lets the same tree construction be used.
These supports are independent of the tower height, comparison maps,
and choice of the payoff formula. -/
namespace UniversalDet.Search.Code.Small
noncomputable section
open ZFSet Iteration
local notation "P₂" => ZFSet.pair
variable {M P R o Y U D p q : Z}

def sequences (M Y : Z) :=
  ((prod omegaZ Y).powerset ∩ M).sep (fun q => IsFunc omegaZ Y q)

theorem sequences_in (m : ModelsZF M) (hy : Y ∈ M) : sequences M Y ∈ M := by
  have e := Expressible.mapping (α := Option (Fin 2)) (some 0) (some 1) none
  exact e.sep m (m.power _ (m.product m.omega_mem hy)) ![omegaZ,Y]
    (by intro i; fin_cases i; exact m.omega_mem; exact hy)

theorem sequence_shape (M Y : Z) : SequenceSet omegaZ Y (sequences M Y) :=
  shape_of_playZ (fun _ h => isFunc_iff_play.mp (mem_sep.mp h).2)

theorem all_sequences (x : Play (El Y)) (h : old M x) : playZ x ∈ sequences M Y :=
  mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (play_isFunc x).1,h⟩,play_isFunc x⟩

def CountableIn (M U : Z) :=
  (U.powerset ∩ M).sep (fun a => (¬ ∃ z ∈ a, z = z) ∨
    ∃ f ∈ M, IsFunc omegaZ a f ∧ ∀ z ∈ a, ∃ i ∈ omegaZ, P₂ i z ∈ f)

theorem countable_in (m : ModelsZF M) (hu : U ∈ M) : CountableIn M U ∈ M := by
  have e : Expressible (fun W (v : Option (Fin 1) → Z) =>
      (¬ ∃ z ∈ v none, z = z) ∨ ∃ f ∈ W, IsFunc (v (some 0)) (v none) f ∧
        ∀ z ∈ v none, ∃ i ∈ v (some 0), P₂ i z ∈ f) := by firstOrder
  exact e.sep m (m.power _ hu) (fun _ => omegaZ) (fun _ => m.omega_mem)

def openSets (M P R : Z) :=
  (P.powerset ∩ M).sep (Dense (fun p => p ∈ P) (relates R))

theorem openSets_in (m : ModelsZF M) (hp : P ∈ M) (hr : R ∈ M) : openSets M P R ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      (∀ q ∈ v none, q ∈ v (some 0)) ∧
      (∀ q ∈ v (some 0), ∃ p ∈ v none, P₂ p q ∈ v (some 1)) ∧
        (∀ q ∈ v none, ∀ p ∈ v (some 0), P₂ p q ∈ v (some 1) → p ∈ v none)) := by
    firstOrder
  exact e.sep m (m.power _ hp) ![P,R] (by intro i; fin_cases i; exact hp; exact hr)

theorem openSets_iff :
    D ∈ openSets M P R ↔ D ∈ M ∧ Dense (fun p => p ∈ P) (relates R) D := by
  rw [openSets,mem_sep,mem_inter]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,
    fun h => ⟨⟨mem_powerset.mpr (fun {_} => h.2.1 _),h.1⟩,h.2⟩⟩

def hitTable (U : Z) := (prod U U).sep (fun a => ∃ d ∈ U, ∃ p ∈ U, a = P₂ d p ∧ p ∈ d)

theorem hit_in (m : ModelsZF M) (hu : U ∈ M) : hitTable U ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ d ∈ v (some 0), ∃ p ∈ v (some 0), v none = P₂ d p ∧ p ∈ d) := by firstOrder
  exact e.sep m (m.product hu hu) (fun _ => U) (fun _ => hu)

theorem hit_iff (d p : El U) : P₂ d.val p.val ∈ hitTable U ↔ p.val ∈ d.val := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,e,k⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact k
  · exact fun h => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨d.property,p.property⟩,_,d.property,
      _,p.property,rfl,h⟩

def belowTable (U R : Z) := (prod (prod U U) U).sep
  (fun a => ∃ r ∈ U, ∃ p ∈ U, ∃ q ∈ U, a = P₂ (P₂ r p) q ∧ P₂ p q ∈ R)

theorem below_in (m : ModelsZF M) (hu : U ∈ M) (hr : R ∈ M) : belowTable U R ∈ M := by
  have e : Expressible (fun V (v : Option (Fin 2) → Z) =>
      ∃ r ∈ v (some 0), ∃ p ∈ v (some 0), ∃ q ∈ v (some 0),
        ∃ b ∈ V, b = P₂ r p ∧ v none = P₂ b q ∧ P₂ p q ∈ v (some 1)) := by firstOrder
  let env := ![U,R]
  have hv : InModel M env := by intro i; fin_cases i; exact hu; exact hr
  have h := e.sep m (m.product (m.product hu hu) hu) env hv
  convert h using 1
  ext z
  rw [belowTable,mem_sep,mem_sep]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨r,hr',p,hp,q,hq,k,l⟩
    exact ⟨r,hr',p,hp,q,hq,_,m.ordered (m.trans _ hu hr') (m.trans _ hu hp),rfl,k,l⟩
  · rintro ⟨r,hr',p,hp,q,hq,_,_,rfl,k,l⟩
    exact ⟨r,hr',p,hp,q,hq,k,l⟩

theorem below_iff (r p q : El U) :
    P₂ (P₂ r.val p.val) q.val ∈ belowTable U R ↔ relates R p.val q.val := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,_,_,e,k⟩ := (mem_sep.mp h).2
    obtain ⟨u,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp u
    exact k
  · exact fun h => mem_sep.mpr ⟨pair_mem_prod.mpr
      ⟨pair_mem_prod.mpr ⟨r.property,p.property⟩,q.property⟩,
      _,r.property,_,p.property,_,q.property,rfl,h⟩

namespace Order
variable (a : Order M P R o Y)

def support := ((Y ∪ P) ∪ (P.powerset ∩ M)) ∪ a.names

theorem support_mem : a.support ∈ M :=
  a.m.un (a.m.un (a.m.un a.inside a.base.order.conditions)
    (a.m.power _ a.base.order.conditions)) a.names_mem

theorem letters : Y ⊆ a.support :=
  fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr (.inl h)))))

theorem points : P ⊆ a.support :=
  fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inl (mem_union.mpr (.inr h)))))

theorem names_sub : a.names ⊆ a.support := fun _ h => mem_union.mpr (.inr h)

theorem dense_sub : openSets M P R ⊆ a.support :=
  fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inr (mem_sep.mp h).1)))

end Order
end
end UniversalDet.Search.Code.Small
