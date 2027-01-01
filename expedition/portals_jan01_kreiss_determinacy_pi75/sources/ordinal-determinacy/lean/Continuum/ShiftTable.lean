import Continuum.ShiftCoordinate
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationRowRelation. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet UniversalDet.Forcing UniversalDet.Search.Code
local notation "Ord" => UniversalDet.Ord

variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E Y K : Z}
    {C : Coding D T} {b δ : Ord} {a : Alphabet C} {worlds : Bundle C}
    {g : Set P} {v : PrefixWorld C b g} {p : P}

structure ColumnAt (v : PrefixWorld C b g) (δ : Ord) : Prop where
  height : δ.toZFSet ∈ v.row.W
  rule : T.allowed b g = Label.allowed v.row.W v.row.κ δ

def alphabetAt (v : PrefixWorld C b g) (δ : Ord) := Flat.order v.row.W v.row.κ δ

omit [Preorder P] in
theorem ColumnAt.ground (h : ColumnAt v δ) : Columns.Ground v.row.W v.row.κ δ :=
  ⟨v.row.model,v.row.inside,h.height⟩

omit [Preorder P] in
theorem ColumnAt.space (h : ColumnAt v δ) : Columns.space v.row.W v.row.κ δ ∈ v.row.W :=
  v.row.model.product (v.row.model.product v.row.inside h.height) (v.row.model.rank_mem h.height)

omit [Preorder P] in
theorem ColumnAt.toRow (h : ColumnAt v δ) (hy : Y ∈ alphabetAt v δ) :
    T.ok b g (graphOf Y) := by
  obtain ⟨_,unique,small,values⟩ := (Flat.Ground.mem h.ground).mp hy
  refine ⟨fun _ _ _ hx hz => unique hx hz,?_,(v.row.criterion _).mpr small⟩
  rw [h.rule]
  rintro ⟨x,y⟩ e
  obtain ⟨i,hi,j,hj,z,hz,eq,l⟩ := values (pair x y) e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact ⟨i,hi,j,hj,rfl,hz,l⟩

omit [Preorder P] in
theorem ColumnAt.ofRow (h : ColumnAt v δ) (hy : Y ∈ v.row.W)
    (sub : Y ⊆ Columns.space v.row.W v.row.κ δ) (good : T.ok b g (graphOf Y)) :
    Y ∈ alphabetAt v δ := by
  apply (Flat.Ground.mem h.ground).mpr
  refine ⟨hy,fun {_ _ _} hx hz => good.1 _ _ _ hx hz,(v.row.criterion _).mp good.2.2,?_⟩
  intro z hz
  obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (sub hz)
  have k := good.2.1 (show (x,y) ∈ graphOf Y from hz)
  rw [h.rule] at k
  obtain ⟨i,hi,j,hj,e,hy,l⟩ := k
  change x = pair i j at e
  exact ⟨i,hi,j,hj,y,hy,congrArg (fun t => pair t y) e,l⟩

omit [Preorder P] in
theorem ColumnAt.subset {Z : UniversalDet.Z} (h : ColumnAt v δ) (hy : Y ∈ alphabetAt v δ)
    (incl : graphOf Y ⊆ graphOf Z) : Y ⊆ Z := by
  intro z hz
  obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (((Flat.Ground.mem h.ground).mp hy).sub hz)
  exact incl (show (x,y) ∈ graphOf Y from hz)

def projectionTable (a : Alphabet C) (v : PrefixWorld C b g) (δ : Ord) :=
  coordTable v.row.W (residual a b v.generic.G) (alphabetAt v δ) a.E v.generic.G b.toZFSet
    (coordinatesVal a v.row.W v.generic.G)

theorem projectionTable_mem (d : ModelsZF D) (a : Alphabet C) (hb : b < T.endPt)
    (h : ColumnAt v δ) : projectionTable a v δ ∈ v.row.W :=
  coordTable_mem v.row.model (residual_mem d a hb v) (Flat.Ground.internal h.ground)
    (v.extendsGround a.entries) v.generic.internal
    (v.extendsGround (d.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)))
    (coordinatesVal_mem a v)

structure RepresentsRow (a : Alphabet C) (v : PrefixWorld C b g) (δ : Ord) (K : Z) : Prop where
  internal : K ∈ v.row.W
  read : ∀ p ∈ T.quotient b g, ∀ y ∈ alphabetAt v δ,
    pair (C.code p) y ∈ K ↔ graphOf y = T.entries p b g
  total : ∀ p ∈ T.quotient b g, ∃ y ∈ alphabetAt v δ, graphOf y = T.entries p b g

theorem row_table (A : T.Presentation) (d : ModelsZF D) (tokens : Tokens a worlds)
    (hb : b < T.endPt) (hg : g ∈ T.worlds) (h : ColumnAt (worlds.atCut b hb g hg) δ) :
    let w := worlds.atCut b hb g hg
    RepresentsRow a w δ (projectionTable a w δ) := by
  let w := worlds.atCut b hb g hg
  have m := w.row.model
  let S := Columns.space w.row.W w.row.κ δ
  have test := coordinate_iff A tokens hb hg
  dsimp only at test
  have bounded (p : P) (hp : p ∈ T.quotient b g) (x y : Z) (he : (x,y) ∈ T.entries p b g) :
      pair x y ∈ S := by
    have k := (A.readLegal p _ hb g hg hp).2.1 he
    rw [h.rule] at k
    exact Label.bounded k
  refine ⟨projectionTable_mem d a hb h,?_,?_⟩
  · intro p hp y hy
    rw [projectionTable,coordTable,pair_filterPairs,
      and_iff_right (pair_mem_prod.mpr ⟨(residual_iff A a hb hg w _).mpr hp,hy⟩)]
    constructor
    · intro rel
      apply Set.Subset.antisymm
      · rintro ⟨x,z⟩ k
        have hm := m.trans _ ((Flat.Ground.mem h.ground).mp hy).1 (show pair x z ∈ y from k)
        exact (test p x z).mp ((rel _ (fst_in m.trans hm) _ (snd_in m.trans hm)).mp k)
      · rintro ⟨x,z⟩ k
        have hm := m.trans _ h.space (bounded _ hp x z k)
        exact (rel _ (fst_in m.trans hm) _ (snd_in m.trans hm)).mpr ((test p x z).mpr k)
    · intro e x _ z _
      rw [test]
      exact Set.ext_iff.mp e (x,z)
  · intro p hp
    let L := filterPairs S (coordinate w.row.W a.E w.generic.G b.toZFSet
      (coordinatesVal a w.row.W w.generic.G) (C.code p))
    have internal : L ∈ w.row.W := coordinate_mem m h.space (w.extendsGround a.entries)
      w.generic.internal (w.extendsGround (d.trans _ a.height
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb))) (coordinatesVal_mem a w)
      (w.extendsGround (d.trans _ C.known (a.contains p)))
    have e : graphOf L = T.entries p b g := by
      ext ⟨x,y⟩
      change pair x y ∈ L ↔ _
      unfold L
      rw [pair_filterPairs,test]
      exact and_iff_right_of_imp (bounded _ hp x y)
    have sub : L ⊆ S := by unfold L filterPairs; exact sep_subset
    exact ⟨L,h.ofRow internal sub (by rw [e]; exact A.readLegal p _ hb _ hg hp),e⟩

end
end CanonicalContinuum.Flat.Shift
