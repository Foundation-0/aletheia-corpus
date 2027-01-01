import Continuum.ShiftConcrete
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationStaged and IterationTower. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Forcing UniversalDet.Search.Code
local notation "Ord" => UniversalDet.Ord

variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j : Ord} {g : Set P}

structure Staged (a : Alphabet C) (S : Stages.Series) (H : Z) : Prop where
  pres : T.Presentation
  ctx : Stages.Background M S T.endPt
  table : Stages.Table M S T.endPt H
  earlier : ∀ i < T.endPt, a.earlier i = (S i).P
  order : ∀ i < T.endPt, prefixOrd a i = (S i).R
  worlds : T.worlds = {g | ∃ G, Generic M C.poset a.relation G ∧
    g = Alphabet.fromWorld (C := C) G}
  projection : ∀ i < T.endPt, Projection C.poset a.relation (S i).P (S i).R
  token : ∀ i < T.endPt, ∀ x y, (x,y) ∈ T.tokens i ↔
    x ∈ UniversalDet.Row.slot (S i).γ (S i).δ ∧ y ∈ (S i).U
  bound : ∀ i < T.endPt, ∀ x y, (x,y) ∈ T.tokens i → pair x y ∈ a.U
  values : ∀ i < T.endPt, ∀ G, Generic M C.poset a.relation G →
    ∀ y ∈ (S i).U, T.value i (Alphabet.fromWorld (C := C) G) y = val (G ∩ (S i).P) y
  allowed : ∀ i < T.endPt, ∀ G, Generic M C.poset a.relation G →
    T.allowed i (Alphabet.fromWorld (C := C) G) =
      Label.allowed (extension M (G ∩ (S i).P)) (S i).γ (S i).δ
  small : ∀ i < T.endPt, ∀ G, Generic M C.poset a.relation G → ∀ X,
    X ∈ T.small i (Alphabet.fromWorld (C := C) G) ↔
      SmallDomain (extension M (G ∩ (S i).P)) (S i).γ X
  tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅
  top : ∀ i < T.endPt, IsTop (S i).P (S i).R ∅
  reservoir : ∀ i < T.endPt, UniversalDet.Row.Reservoir M (S i).P (S i).R ∅
    (S i).δ.toZFSet (S i).U

structure Levels (C : Coding M T) (S : Stages.Series) : Prop where
  level : ∀ i < T.endPt, ∀ F, Generic M (S i).P (S i).R F → Rows.Level (extension M F) (S i).γ
  restart : ∀ i j, i ≤ j → j < T.endPt → Boundary j → (S i).γ ≤ (S j).γ
  increasing : ∀ i j, Boundary i → i ≤ j → j < T.endPt → (S i).γ ≤ (S j).γ
  rank : ∀ h ∈ C.cuts, ∀ i < h, (S i).P.rank < h
  smaller : ∀ h ∈ C.cuts, ∀ i < h, (S i).γ < h

namespace Staged
variable (d : Staged a S H) (e : Levels C S)

include d

theorem base : Base M C.poset a.relation :=
  ⟨d.ctx.model,a.groundOrder d.ctx.model⟩

theorem real (gen : GenericOver a M G) : Alphabet.fromWorld (C := C) G ∈ T.worlds := by
  rw [d.worlds]
  exact ⟨G,gen,rfl⟩

theorem all (hg : g ∈ T.worlds) :
    ∃ G, GenericOver a M G ∧ Alphabet.fromWorld (C := C) G = g := by
  rw [d.worlds] at hg
  obtain ⟨G,h,rfl⟩ := hg
  exact ⟨G,h,rfl⟩

def outer (hg : g ∈ T.worlds) := (d.all hg).choose
theorem outer_gen (hg : g ∈ T.worlds) : GenericOver a M (d.outer hg) :=
  (d.all hg).choose_spec.1
theorem outer_eq (hg : g ∈ T.worlds) : Alphabet.fromWorld (C := C) (d.outer hg) = g :=
  (d.all hg).choose_spec.2

theorem outer_unique (gen : GenericOver a M G) : d.outer (d.real gen) = G := by
  have agree := d.outer_eq (d.real gen)
  ext x
  by_cases h : x ∈ C.poset
  · obtain ⟨p,rfl⟩ := C.range _ h
    exact Set.ext_iff.mp agree p
  · exact iff_of_false (fun k => h ((d.outer_gen (d.real gen)).cond _ k))
      (fun k => h (gen.cond _ k))

theorem project (hi : i < T.endPt) (gen : GenericOver a M G) :
    Generic M (S i).P (S i).R (G ∩ (S i).P) :=
  (d.projection _ hi).restrict_generic d.base gen

theorem through (hi : i < T.endPt) (gen : Generic M (S i).P (S i).R F) :
    ∃ G, GenericOver a M G ∧ G ∩ (S i).P = F := by
  obtain ⟨p,hp⟩ := gen.nonempty
  have k := gen.cond _ hp
  have l := d.projection _ hi
  obtain ⟨G,h,_,e⟩ := l.through d.base (d.ctx.ctx _ hi).base d.ctx.count gen (l.sub k) hp
    (by
      rw [← d.earlier _ hi] at k
      rw [← d.earlier _ hi,← d.order _ hi]
      exact fun _ h => (prefixOrd_iff k h).mpr)
  exact ⟨G,h,e⟩

theorem low (hi : i < T.endPt) (gen : GenericOver a M G) :
    Generic M (a.earlier i) a.relation (G ∩ (S i).P) := by
  apply generic_rel_congr (B := prefixOrd a i) (fun _ h _ k => prefixOrd_iff h k)
  rw [d.earlier _ hi,d.order _ hi]
  exact d.project hi gen

theorem nested (ij : i ≤ j) (hj : j < T.endPt) (gen : GenericOver a M G) :
    extension M (G ∩ (S i).P) ⊆ extension M (G ∩ (S j).P) := by
  have sub := a.earlier_sub d.pres d.tail ij hj
  rw [d.earlier _ (ij.trans_lt hj),d.earlier _ hj] at sub
  have eq : G ∩ (S i).P = (G ∩ (S j).P) ∩ (S i).P := by
    ext x
    rw [mem_inter,mem_inter,mem_inter]
    exact ⟨fun h => ⟨⟨h.1,sub h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have b := (d.ctx.ctx _ hj).base
  have filter := d.project hj gen
  have w := b.zf filter
  apply evaluations_subset (eval_extension _ _) w (b.ground filter)
  rw [eq]
  exact w.intersection (b.generic_mem filter)
    (b.ground filter (d.ctx.ctx _ (ij.trans_lt hj)).base.order.conditions)

def filter (hi : i < T.endPt) (hg : g ∈ T.worlds) :
    FilterCode C (extension M (d.outer hg ∩ (S i).P)) i g where
  G := d.outer hg ∩ (S i).P
  internal := (d.ctx.ctx _ hi).base.generic_mem (d.project hi (d.outer_gen hg))
  sub := fun _ h => (d.outer_gen hg).cond _ (mem_inter.mp h).1
  gate := by
    intro p
    rw [mem_inter,← d.earlier _ hi,a.earlier_iff hi]
    have h : C.code p ∈ d.outer hg ↔ p ∈ g := Set.ext_iff.mp (d.outer_eq hg) p
    exact (and_congr_left' h).trans and_comm

def atPrefix (e : Levels C S) (hi : i < T.endPt) (hg : g ∈ T.worlds) :
    PrefixWorld C i g := by
  have c := d.ctx.ctx i hi
  have gen := d.project hi (d.outer_gen hg)
  have m := c.base.zf gen
  have r := e.level _ hi _ gen
  exact ⟨⟨_,m,_,c.positive,r.cardinal.1,short_choice m r.cardinal.1 r.dc,r.regular,
    packs m r.cardinal r.infinite.le,fun X => by
      have h := d.small i hi _ (d.outer_gen hg) X
      rwa [d.outer_eq hg] at h⟩,c.base.ground gen,d.filter hi hg⟩

def tower (e : Levels C S) : Bundle C where
  atCut _ hi _ hg := d.atPrefix e hi hg
  nested _ _ ij hj _ _ hg := d.nested ij hj (d.outer_gen hg)
  increasing _ _ edge ij hj _ _ _ := e.increasing _ _ edge ij hj

theorem realized (e : Levels C S) : Realized M a (d.tower e) where
  exterior := d.ctx.model
  contains := fun _ h => h
  generic _ hi _ hg := d.low hi (d.outer_gen hg)
  through := by
    intro i hi F gen
    have pre := generic_rel_congr (R := prefixOrd a i)
      (fun _ h _ k => (prefixOrd_iff h k).symm)
      (show Generic M (a.earlier i) a.relation F from gen)
    rw [d.earlier _ hi,d.order _ hi] at pre
    obtain ⟨G,h,eq⟩ := d.through hi pre
    refine ⟨_,d.real h,?_⟩
    change d.outer (d.real h) ∩ (S i).P = F
    rwa [d.outer_unique h]
  evaluated _ _ _ _ := eval_extension _ _
  kind := by
    intro i hi g hg k hk eq
    change extension M (d.outer hg ∩ (S i).P) = extension M (d.outer hk ∩ (S i).P) at eq
    have ag := d.allowed _ hi _ (d.outer_gen hg)
    have ak := d.allowed _ hi _ (d.outer_gen hk)
    rw [d.outer_eq hg,eq] at ag
    rw [d.outer_eq hk] at ak
    refine ⟨ag.trans ak.symm,Set.ext fun X => ?_⟩
    have sg := d.small _ hi _ (d.outer_gen hg) X
    have sk := d.small _ hi _ (d.outer_gen hk) X
    rw [d.outer_eq hg,eq] at sg
    rw [d.outer_eq hk] at sk
    exact sg.trans sk.symm

theorem early (e : Levels C S) (gen : GenericOver a M G) :
    Earlier a (d.tower e) (fun i => (S i).γ) G where
  inside _ hi := (d.ctx.ctx _ hi).row
  fixed _ _ _ _ := rfl
  rank := by
    intro h hh i hi
    rw [d.earlier _ (hi.trans_le (C.cutLe h hh))]
    exact e.rank h hh _ hi
  smaller := e.smaller
  restart := e.restart
  level := by
    intro i hi
    rw [d.earlier _ hi]
    exact e.level _ hi _ (d.project hi gen)

end Staged

end
end CanonicalContinuum.Flat.Shift
