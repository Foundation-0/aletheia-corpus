import Expanded.Successor
import Expanded.Strict.Matrix
import MLMain

/-! The same row, prefix and residual generic after a branch change. -/
namespace UniversalDet.Expanded
noncomputable section
open ZFSet Forcing Search.Code Search.Code.Collapse Iteration Order Limit.Packing Stages
open MitchellChoice MitchellChoice.Tri TA
variable {D W G M g H F L : Z} {i j κ : Ord}

def Reads (a : Actual D W G) (hi : (i+1).toZFSet ∈ D) (F L : Z) :=
  let d := a.run.layer hi
  ∀ Y, Y ∈ L ↔ Y ∈ Cut.Q (pre D G i) (row D i) (row D (i+1)) ∧
    ∃ p : d.Point, p.code ∈ F ∧ Frame.graphOf Y ⊆
      d.frame.entries p i (d.visible (G ∩ (series D (i+1)).P))

theorem reread (a : Actual D W G) (hi : (i+1).toZFSet ∈ D) :
    let B := pre D G i
    let Q := Cut.Q B (row D i) (row D (i+1))
    let R := Reads a hi
    (∃ L, Generic B Q (reverse Q) L ∧ R (G ∩ (series D (i+1)).P) L ∧
      pre D G (i+1) = extension B L) ∧
    ∀ L, Generic B Q (reverse Q) L →
      ∃ H, Generic D (series D (i+1)).P (series D (i+1)).R H ∧
        H ∩ (series D i).P = G ∩ (series D i).P ∧ R H L ∧
        extension D H = extension B L := by
  have r := a.run
  have d := r.layer hi
  have old := fun j h => (r.older hi j h).success
  obtain ⟨C,A,w,p,t,cuts,code⟩ := r.real d old
  have cut : ∀ h ∈ C.cuts, Stages.Cut D (series D) h := fun h hh => ((cuts h).mp hh).2
  have y : Frame.GenericOver A D (G ∩ (series D (i+1)).P) := by
    change Generic D C.poset A.relation _
    rw [p,t]
    exact a.stage hi
  have e := Frame.Levels.of_success cut old
  have low : i < d.frame.endPt := lt_succ _
  have k := w.allowed i low _ y
  rw [← w.earlier _ low,(r.built hi).success.adj i rfl] at k
  have h := Return.terminal w.pres r.basis.model (w.realized e) (w.tokens e)
    (b := i) rfl w.tail y (w.real y) ((w.early e y).fixed _ low _ (w.real y))
    (r.built hi).success.ctx.row k
  have vis : Frame.Alphabet.fromWorld (C := C) (G ∩ (series D (i+1)).P) =
      d.visible (G ∩ (series D (i+1)).P) := by
    ext q
    change C.code q ∈ (G ∩ (series D (i+1)).P) ↔ q.code ∈ (G ∩ (series D (i+1)).P)
    rw [code]
  rw [w.earlier _ low,a.restrictStage (j := i + 1) (lt_succ _) hi,p,t,vis] at h
  simp only [Return.Projects,code] at h
  exact h

def Raised (a : Actual D W G) (hj : (i+1).toZFSet ∈ D) (H g' : Z) :=
  let B := pre D G i
  let Q := Cut.Q B (row D i) (row D (i+1))
  ∀ j > i+1, j.toZFSet ∈ D → ∃ J, Generic D (series D j).P (series D j).R J ∧
    extension D J = pre D G j ∧ J ∩ (series D i).P = G ∩ (series D i).P ∧
    ∃ L, Reads a hj (J ∩ (series D (i+1)).P) L ∧ Generic B Q (reverse Q) L ∧
      L ∩ Cut.R B (row D i) (row D (i+1)) = H ∧ Cut.branch B L (row D i) (row D (i+1)) = g'

def AtRow (a : Actual D W G) (i κ : Ord) (M g : Z) :=
  let B := pre D G i
  let Q := Cut.Q B κ (row D (i+1))
  let R := Cut.R B κ (row D (i+1))
  BinaryStage D W G i κ M g ∧ ModelsZF B ∧ D ⊆ B ∧ B ⊆ M ∧ M ⊆ extension M g ∧
  nodes M κ.toZFSet = nodes B κ.toZFSet ∧ powers W κ.toZFSet = powers (extension M g) κ.toZFSet ∧
  ∃ hj : (i+1).toZFSet ∈ D, ∃ L H, Generic B Q (reverse Q) L ∧
    Reads a hj (G ∩ (series D (i+1)).P) L ∧ H = L ∩ R ∧ Generic B R (reverse R) H ∧
    M = extension B H ∧ g = Cut.branch B L κ (row D (i+1)) ∧
    ∀ g', TreeGen M κ.toZFSet g' → extension M g' = extension M g → Raised a hj H g'

theorem raise_at (a : Actual D W G) (hj : (i+1).toZFSet ∈ D)
    (r : Columns.Ready (pre D G i) (row D i) (row D (i+1)))
    (h : Generic (pre D G i) (Cut.R (pre D G i) (row D i) (row D (i+1)))
      (reverse (Cut.R (pre D G i) (row D i) (row D (i+1)))) H)
    (e : nodes (extension (pre D G i) H) (row D i).toZFSet =
      nodes (pre D G i) (row D i).toZFSet)
    (t : TreeGen (extension (pre D G i) H) (row D i).toZFSet g)
    (eq : extension (extension (pre D G i) H) g = pre D G (i+1)) : Raised a hj H g := by
  obtain ⟨L,l,u,v,ext⟩ := Matrix.reassemble r h e t
  obtain ⟨F,f,pre,read,res⟩ := (reread a hj).2 L l
  intro j jgt hj'
  obtain ⟨J,gen,c,x⟩ := Relabel.all_lifts a (i+1) j jgt hj' F f (res.trans (ext.trans eq))
  refine ⟨J,gen,x,?_,L,by rw [c]; exact read,l,u,v⟩
  rw [← pre,← c]
  have sub := (a.run.legal.nested (i := i) (lt_succ _) hj).proj.sub
  ext z
  simp only [mem_inter]
  exact ⟨fun y => ⟨⟨y.1,sub y.2⟩,y.2⟩,fun y => ⟨y.1.1,y.2⟩⟩

theorem at_row (a : Actual D W G) (hi : i.toZFSet ∈ D) (c : CardinalIn W κ) (eq : row D i = κ) :
    ∃ M g, AtRow a i κ M g := by
  subst κ
  have z := a.run.basis.model
  have hj : (i+1).toZFSet ∈ D := by
    rw [Ordinal.toZFSet_add_one]
    exact z.adjoin hi hi
  have v := (a.run.built hi).success
  have b := v.ctx.base
  have k := a.stage hi
  have r : Columns.Ready (pre D G i) (row D i) (row D (i+1)) :=
    (v.level _ k).ready (b.zf k) (b.ground k (a.run.built hj).success.ctx.row)
      (a.inc (Order.lt_succ _) hj)
  obtain ⟨L,l,read,u⟩ := (reread a hj).1
  have short : ∀ I ∈ (row D i).toZFSet, ∀ X ∈ extension (pre D G i) L, X ⊆ I →
      X ∈ pre D G i := by
    intro I h X hx sub
    obtain ⟨β,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    rcases (show (0 : Ord) ≤ β from bot_le).eq_or_lt with e|t
    · subst β
      have ex : X = ∅ := by
        ext x
        simp only [notMem_empty,iff_false]
        intro f
        have d := sub f
        simp at d
      exact ex.symm ▸ r.model.empty
    exact a.shortSubset hi (z.trans _ v.ctx.row h) lt t (a.preSub hj (u.symm ▸ hx)) sub
  obtain ⟨inc,m,t,e⟩ := Cut.split r l rfl short
  have low := fun {x : Z} (h : x ∈ D) => inc (b.ground k h)
  have extent := e.symm.trans u.symm
  have w := a.preSub hj
  have inW : extension _ _ ⊆ W := extent.symm ▸ w
  have model := Base.mk m (ground m (inc r.row) (isOrdinal_toZFSet _))
  have smaller := model.ground t
  have hr := (Cut.factor r (Cut.cells_mem r.model r.row) l).1
  have tree := Cut.old_nodes inc (κ := row D i) (by
    intro I hi X hX
    exact short I hi X (e.symm ▸ smaller hX))
  refine ⟨_,_,⟨hi,rfl,⟨L,l,u,rfl,rfl⟩,fun _ x => low x,m,⟨inc r.row,?_⟩,t,extent,inW,?_⟩,r.model,b.ground k,inc,smaller,tree,?_,hj,L,_,l,read,rfl,hr,rfl,rfl,?_⟩
  · rintro β lt ⟨f,hf,a,d⟩
    exact c.2 β lt ⟨f,inW (smaller hf),a,d⟩
  · intro X h
    rw [extent]
    exact a.capture hi (mem_powers.mp h).1 (mem_powers.mp h).2
  · ext X
    rw [mem_powers,mem_powers]
    exact ⟨fun h => ⟨extent.symm ▸ a.capture hi h.1 h.2,h.2⟩,fun h => ⟨inW h.1,h.2⟩⟩
  intro g' gen eq
  exact raise_at a hj r hr tree gen (eq.trans extent)

theorem strandstage (a : Actual D W G) (c : CardinalIn W κ) (reg : RegularBound W κ) (big : Ordinal.omega0 < κ) :
    ∃ i ≤ κ, ∃ M g, AtRow a i κ M g := by
  obtain ⟨i,h,e⟩ := a.hit c reg big
  have hi : i.toZFSet ∈ D := by
    rcases h.eq_or_lt with rfl|t
    · exact a.ords _ c.1
    exact a.run.basis.model.trans _ (a.ords _ c.1) (Ordinal.toZFSet_mem_toZFSet_iff.mpr t)
  exact ⟨i,h,at_row a hi c e⟩


/-- The direct image of the actual tree generic lifts through every later set cut.
Length preservation can be dropped. -/
theorem liftbranch {a : Actual D W G} (s : AtRow a i κ M g) :
    ∃ hj : (i+1).toZFSet ∈ D, ∃ L H,
      Reads a hj (G ∩ (series D (i+1)).P) L ∧
      H = L ∩ Cut.R (pre D G i) κ (row D (i+1)) ∧ M = extension (pre D G i) H ∧
      g = Cut.branch (pre D G i) L κ (row D (i+1)) ∧
      ∀ ρ ∈ M, Permutes (nodes M κ.toZFSet) (Tri.order M κ.toZFSet) ∅ ρ →
        Raised a hj H (Iteration.push (nodes M κ.toZFSet) ρ g) := by
  obtain ⟨t,_,_,_,_,_,_,hj,L,H,_,rd,u,_,v,w,all⟩ := s
  refine ⟨hj,L,H,rd,u,v,w,?_⟩
  intro ρ hr h
  have sub : g ⊆ nodes M κ.toZFSet := fun _ z => t.gen.cond _ z
  have n := nodes_mem t.model t.card.1
  have y := Iteration.transpose_mem t.model n hr
  rw [← h.pull_transpose sub]
  exact all _ (h.transposed.generic t.model n y t.gen) (invariant t.model n y h.transposed sub)

end
end UniversalDet.Expanded
