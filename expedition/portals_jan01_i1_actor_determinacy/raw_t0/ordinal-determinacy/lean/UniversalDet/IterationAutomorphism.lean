import UniversalDet.IterationOrbit
import UniversalDet.IterationResult

/-! The orbit lemma applied to the explicit master of the bounded
iteration. The sets used for both prefixes are the sets of fixed points
of restriction at those cuts. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Search.Code
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G W : Z} {C : Coding D T}
    {b c δ : Ord} {q m : P} {j : Z → Z} {φ : P → P}

namespace Alphabet

variable (a : Alphabet C)

def relation : Z := a.O ∩ prod C.poset C.poset

def earlier (k : Ord) : Z :=
  C.poset.sep fun z => pair k.toZFSet z ∈ a.H

def fromWorld (G : Z) : Set P := {p | C.code p ∈ G}

theorem relates_code (s t : P) :
    relates a.relation (C.code s) (C.code t) ↔ s ≤ t := by
  rw [relates,relation,mem_inter,pair_mem_prod,a.le]
  exact and_iff_left ⟨a.contains s,a.contains t⟩

theorem groundOrder (d : ModelsZF D) : GroundOrder D C.poset a.relation where
  conditions := C.known
  order := d.intersection a.order (d.product C.known C.known)
  domain _ h := (mem_inter.mp h).2
  refl := by
    intro x hx
    obtain ⟨s,rfl⟩ := C.range x hx
    exact (a.relates_code _ _).mpr le_rfl
  trans := by
    intro x y z hxy hyz
    obtain ⟨hx,hy⟩ := pair_mem_prod.mp (mem_inter.mp hxy).2
    have hz := (pair_mem_prod.mp (mem_inter.mp hyz).2).2
    obtain ⟨s,rfl⟩ := C.range x hx
    obtain ⟨t,rfl⟩ := C.range y hy
    obtain ⟨u,rfl⟩ := C.range z hz
    exact (a.relates_code _ _).mpr (((a.relates_code _ _).mp hxy).trans
      ((a.relates_code _ _).mp hyz))

theorem earlier_mem (d : ModelsZF D) (hb : b < T.endPt) : a.earlier b ∈ D := by
  let v := ![b.toZFSet,a.H]
  have hv : InModel D v := by
    intro i
    fin_cases i
    · exact d.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
    · exact a.fixed
  have e : Expressible (fun _ (r : Option (Fin 2) → Z) =>
      pair (r (some 0)) (r none) ∈ r (some 1)) := by firstOrder
  exact e.sep d C.known v hv

theorem earlier_iff (hb : b < T.endPt) (s : P) :
    C.code s ∈ a.earlier b ↔ T.proj b s = s := by
  rw [earlier,mem_sep,a.self _ hb,and_iff_right (a.contains _)]

theorem earlier_range (hb : b < T.endPt) : ∀ z ∈ a.earlier b,
    ∃ s : P, C.code (T.proj b s) = z := by
  intro z hz
  obtain ⟨s,rfl⟩ := C.range _ (mem_sep.mp hz).1
  exact ⟨s,congrArg C.code ((a.earlier_iff hb s).mp hz)⟩

theorem earlier_sub (A : T.Presentation)
    (emptyTail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (hbc : b ≤ c) (hc : c < T.endPt) : a.earlier b ⊆ a.earlier c := by
  intro z hz
  obtain ⟨s,rfl⟩ := a.earlier_range (hbc.trans_lt hc) _ hz
  exact (a.earlier_iff hc _).mpr (proj_earlier A emptyTail hbc hc.le s)

/-- The graph supplied by tag induction is precisely the table used in
the master. It need not be part of a graph on a taller universe. -/
def masterTable (A : T.Presentation) (d : ModelsZF D) (hb : b < T.endPt)
    (hgraph : graphOn (a.earlier b) j ∈ D)
    (link : ∀ s, C.code (φ s) = j (C.code (T.proj b s)))
    (small : (a.earlier b).rank < c) : MasterTable C b c φ where
  base := a.earlier b
  base_mem := a.earlier_mem d hb
  table := graphOn (a.earlier b) j
  mem := hgraph
  graph := by
    constructor
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp hz
      apply pair_mem_prod.mpr
      refine ⟨hx,?_⟩
      obtain ⟨s,rfl⟩ := a.earlier_range hb _ hx
      rw [← link s]
      exact a.contains _
    · intro x hx
      exact ⟨_,pair_graphOn.mpr ⟨hx,rfl⟩,fun _ h => (pair_graphOn.mp h).2⟩
  covers := fun s => pair_graphOn.mpr
    ⟨(a.earlier_iff hb _).mpr (proj_proj A le_rfl hb.le s),link s⟩
  small := small

theorem trivial_compatible (A : T.Presentation) (hc : c < T.endPt)
    (top : ∀ i < T.endPt, T.read q i = ∅)
    (emptyPrefix : T.proj c m = T.proj c q) :
    ∀ x ∈ C.poset, PrefixCompatible a.relation (a.earlier c) (C.code m) x := by
  intro x hx
  obtain ⟨p,rfl⟩ := C.range _ hx
  have htop : p ≤ T.proj c q := by
    apply (concrete_order A hc.le _ _).mpr
    intro i hi g _ _ e h
    obtain ⟨_,_,_,he,_⟩ := h
    rw [top i (hi.trans hc)] at he
    exact False.elim he
  refine ⟨_,(a.earlier_iff hc _).mpr (proj_proj A le_rfl hc.le p),?_⟩
  intro z hz h
  obtain ⟨s,rfl⟩ := a.earlier_range hc _ hz
  apply (a.relates_code _ _).mpr
  apply A.mono le_rfl hc.le
  rcases h with h|h
  · rw [← emptyPrefix] at htop
    exact htop.trans (A.mono le_rfl hc.le ((a.relates_code _ _).mp h))
  · exact (a.relates_code _ _).mp h

end Alphabet

/-- A coded exterior generic and its concrete presentation by P. -/
def GenericOver (a : Alphabet C) (E G : Z) : Prop :=
  MeetsGround E (fun p => p ∈ C.poset) (relates a.relation) G

theorem automorphic_master (A : T.Presentation) (d : ModelsZF D)
    (a : Alphabet C) (worlds : Tower C) (hδ : δ ≤ b) (hbc : b < c) (hc : c < T.endPt)
    (top : ∀ i < T.endPt, T.read q i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (mon : ∀ s t, T.proj b s ≤ T.proj b t → φ s ≤ φ t)
    (jump : ∀ s, T.proj c (φ s) = T.proj δ s)
    (hgraph : graphOn (a.earlier b) j ∈ D)
    (link : ∀ s, C.code (φ s) = j (C.code (T.proj b s)))
    (small : (a.earlier b).rank < c)
    (col : ∀ g, ∀ hg : g ∈ T.worlds,
      Column (worlds.atCut c hc g hg).row.W (worlds.atCut c hc g hg).row.κ (a.earlier b))
    (exterior : ModelsZF E) (sub : D ⊆ E)
    (hom : RelativeHomogeneous D C.poset a.relation (a.earlier c))
    (real : ∀ H, GenericOver a E H → Alphabet.fromWorld (C := C) H ∈ T.worlds)
    (g : GenericOver a E G) :
    ∃ R ∈ D, Permutes C.poset a.relation (a.earlier c) R ∧
      GenericOver a E (pull C.poset R G) ∧
      (∀ x ∈ a.earlier c, x ∈ pull C.poset R G ↔ x ∈ G) ∧
      (∀ x ∈ G ∩ a.earlier b, j x ∈ pull C.poset R G) := by
  have hb := hbc.trans hc
  obtain ⟨r,eq,master⟩ := master_condition C A d a worlds hδ hbc hc top tail mon jump
    (a.masterTable A d hb hgraph link small) (a.earlier_range hb) col
  obtain ⟨R,hR,perm,gen,hr,fix⟩ := move_generic d exterior sub (a.groundOrder d)
    (a.earlier_mem d hc) hom (a.contains r) (a.trivial_compatible A hc top eq) g
  refine ⟨R,hR,perm,gen,fix,?_⟩
  intro x hx
  obtain ⟨hxg,hx'⟩ := mem_inter.mp hx
  obtain ⟨s,rfl⟩ := a.earlier_range hb x hx'
  rw [← link s]
  exact master _ (real _ gen) hr s ((fix _ (a.earlier_sub A tail hbc.le hc hx')).mpr hxg)

end
end UniversalDet.Iteration.Frame
