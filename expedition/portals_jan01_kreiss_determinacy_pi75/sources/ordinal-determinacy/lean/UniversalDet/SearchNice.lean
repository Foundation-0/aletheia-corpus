import UniversalDet.TopSyntax
import UniversalDet.SearchLevy

/-!
# A bounded family of small names

For a name t, keep precisely those checked graph entries which some
condition forces to be in its value when that value is a play. Use
a constant default play otherwise. The family is defined internally
even though t ranges over all sets of the ground.
-/
namespace UniversalDet.Search.Code.Small
noncomputable section
open ZFSet Iteration
local notation "P₂" => ZFSet.pair
variable {M P R o Y g t : Z}

/-- One set order with a top and a nonempty input alphabet. -/
structure Order (M P R o Y : Z) where
  base : Forcing.Base M P R
  top : Forcing.IsTop P R o
  inside : Y ∈ M
  default : El Y

def Normalize (v : Fin 5 → Z) :=
  (IsFunc (v 1) (v 2) (v 0) → v 4 ∈ v 0) ∧
    (¬IsFunc (v 1) (v 2) (v 0) → v 4 ∈ v 3)

theorem normalize_code : Expressible (fun _ => Normalize) := by
  unfold Normalize
  firstOrder

def normalForm := normalize_code.choose

theorem normal_iff {V : Z} (hv : V.IsTransitive) {v : Fin 5 → Z} (h : InModel V v) :
    Holds V normalForm v ↔ Normalize v :=
  normalize_code.choose_spec _ hv _ _ h

theorem normal_force_code {α : Type} (p r q n w y d z : α) :
    Expressible (fun W v => Forcing.forces W (v p) (v r) (v q) normalForm
      ![v n,v w,v y,v d,v z]) := by
  have h := Forcing.forces_code normalForm p r q ![n,w,y,d,z]
  have eq (v : α → Z) : v ∘ ![n,w,y,d,z] = ![v n,v w,v y,v d,v z] := by
    funext i; fin_cases i <;> rfl
  simpa only [eq] using h

/-- A checked name b is the name of the candidate entry. The graph of
the check operation is in the ground. -/
def Keep (M P R A G ω Y d n u : Z) :=
  ∃ b ∈ A, ∃ q ∈ P, u = P₂ b q ∧ (∃ z ∈ M, P₂ z b ∈ G) ∧
    Forcing.forces M P R q normalForm ![n,ω,Y,d,b]

theorem keep_code {α : Type} (p r a h w y d n u : α) :
    Expressible (fun W v => Keep W (v p) (v r) (v a) (v h) (v w) (v y) (v d) (v n) (v u)) := by
  unfold Keep
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj
  · apply Expressible.ordered
  apply Expressible.conj
  · firstOrder
  apply normal_force_code

namespace Order
variable (a : Order M P R o Y)

abbrev m := a.base.model
abbrev checkGraph (_a : Order M P R o Y) := graphOn (prod omegaZ Y) (check o)
abbrev namesOfEntries (_a : Order M P R o Y) := ⋃₀ (⋃₀ (graphOn (prod omegaZ Y) (check o)))
abbrev defaultGraph (a : Order M P R o Y) := prod omegaZ {a.default.val}
abbrev space (a : Order M P R o Y) := prod a.namesOfEntries P

def keep (t u : Z) :=
  Keep M P R a.namesOfEntries a.checkGraph (check o omegaZ) (check o Y)
    (check o a.defaultGraph) t u

def normalize (t : Z) := a.space.sep (a.keep t)
def names := (a.space.powerset ∩ M).sep (fun T => ∃ t ∈ M, ∀ u ∈ a.space, u ∈ T ↔ a.keep t u)

include a in
theorem top_mem : o ∈ M := a.base.point a.top.1

theorem graph_mem : a.checkGraph ∈ M := by
  have h := a.m.product a.m.omega_mem a.inside
  have rec' := Forcing.check_recursive a.m a.top_mem
  exact rec'.graph h (fun _ hz => rec'.total (a.m.trans _ h hz))

theorem entries_mem : a.namesOfEntries ∈ M := a.m.union _ (a.m.union _ a.graph_mem)

theorem entry_in {z : Z} (hz : z ∈ prod omegaZ Y) : check o z ∈ a.namesOfEntries := by
  have h : P₂ z (check o z) ∈ a.checkGraph := pair_graphOn.mpr ⟨hz,rfl⟩
  exact mem_sUnion.mpr ⟨{z,check o z},mem_sUnion.mpr
    ⟨_,h,mem_pair.mpr (.inr rfl)⟩,mem_pair.mpr (.inr rfl)⟩

theorem default_mem : a.defaultGraph ∈ M :=
  a.m.product a.m.omega_mem (a.m.sing (a.m.trans _ a.inside a.default.property))

theorem default_eq : a.defaultGraph = playZ (fun _ => a.default) := by
  ext z
  constructor
  · intro h
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod.mp h
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact (at_nat _ _).mpr (mem_singleton.mp hx).symm
  · intro h
    obtain ⟨n,rfl⟩ := mem_range.mp h
    exact pair_mem_prod.mpr ⟨natZ_in_omega n,mem_singleton.mpr rfl⟩

theorem space_mem : a.space ∈ M := a.m.product a.entries_mem a.base.order.conditions

def env : Fin 8 → Z := ![P,R,a.namesOfEntries,a.checkGraph,check o omegaZ,check o Y,
    check o a.defaultGraph,a.space]

theorem env_in : InModel M a.env := by
  intro i
  fin_cases i
  · exact a.base.order.conditions
  · exact a.base.order.order
  · exact a.entries_mem
  · exact a.graph_mem
  · exact Forcing.check_mem a.m a.top_mem a.m.omega_mem
  · exact Forcing.check_mem a.m a.top_mem a.inside
  · exact Forcing.check_mem a.m a.top_mem a.default_mem
  · exact a.space_mem

theorem normalize_mem (ht : t ∈ M) : a.normalize t ∈ M := by
  let v : Fin 9 → Z := Fin.cases t a.env
  have hv : InModel M v := Fin.cases ht a.env_in
  have e := keep_code (α := Option (Fin 9)) (some 1) (some 2) (some 3) (some 4)
    (some 5) (some 6) (some 7) (some 0) none
  exact e.sep a.m a.space_mem v hv

theorem names_mem : a.names ∈ M := by
  have ep : Expressible (fun W (v : Option (Fin 8) → Z) =>
      ∃ t ∈ W, ∀ u ∈ v (some 7), u ∈ v none ↔
        Keep W (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3))
          (v (some 4)) (v (some 5)) (v (some 6)) t u) := by
    apply Expressible.bound
    apply Expressible.boundedAll
    apply Expressible.iff
    · apply Expressible.member
    apply keep_code
  exact ep.sep a.m (a.m.power _ a.space_mem) a.env a.env_in

theorem names_iff {T : Z} : T ∈ a.names ↔ ∃ t ∈ M, a.normalize t = T := by
  constructor
  · intro h
    obtain ⟨k,t,ht,e⟩ := mem_sep.mp h
    have sub := mem_powerset.mp (mem_inter.mp k).1
    refine ⟨t,ht,?_⟩
    ext z
    rw [normalize,mem_sep]
    exact ⟨fun l => (e _ l.1).mpr l.2,fun l => ⟨sub l,(e _ (sub l)).mp l⟩⟩
  · rintro ⟨t,ht,rfl⟩
    refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr sep_subset,a.normalize_mem ht⟩,
      t,ht,fun z hz => ?_⟩
    rw [normalize,mem_sep,and_iff_right hz]

end Order
end
end UniversalDet.Search.Code.Small
