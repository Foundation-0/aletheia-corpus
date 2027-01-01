import Expanded.Lift

/-! An actual successor-prefix condition survives all branch changes
through one stem. The new prefix has the same projection to the previous
stage, and the very same residual generic is used throughout. -/
namespace UniversalDet.Expanded.Stem
noncomputable section
open ZFSet Forcing Search.Code Search.Code.Collapse Iteration Order
open MitchellChoice MitchellChoice.Tri TA

section
open Iteration.Frame
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G H Y K L U : Z}
    {C : Coding D T} {b δ : Ord} {a : Alphabet C} {worlds : Tower C} {p : P}

/-- Compatibility is tested at the original representative world.
A common earlier prefix gives membership in the same quotient. -/
theorem through (A : T.Presentation) (d : ModelsZF D) (tokens : Tokens a worlds)
    (endPt : b + 1 = T.endPt) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    (gen : GenericOver a D H) (pre : H ∩ a.earlier b = G ∩ a.earlier b)
    (hp : C.code p ∈ G)
    (hit : ∃ q, C.code q ∈ H ∧ T.entries p b (Alphabet.fromWorld (C := C) G) ⊆
      T.entries q b (Alphabet.fromWorld (C := C) G)) :
    C.code p ∈ H := by
  have hb := (lt_succ b).trans_eq endPt
  obtain ⟨q,hq,incl⟩ := hit
  have full : Base D C.poset a.relation := ⟨d,a.groundOrder d⟩
  have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      relates (v (some 0)) (v none) (v (some 1))) := by unfold relates; firstOrder
  have hm := code.sep d C.known ![a.relation,C.code p] (by
    intro j; fin_cases j; exact full.order.order; exact full.point (a.contains _))
  obtain ⟨x,hx,l⟩ := full.meet gen hm (by
    intro z hz
    obtain ⟨r,hr,rz,rq⟩ := gen.directed _ hz _ hq
    obtain ⟨s,rfl⟩ := C.range _ (gen.cond _ hr)
    have hs : C.code (T.proj b s) ∈ H ∩ a.earlier b := mem_inter.mpr
      ⟨gen.upward _ hr _ (a.contains _) ((a.relates_code _ _).mpr (A.proj_le hb.le _)),
       (a.earlier_iff hb _).mpr (proj_proj A le_rfl hb.le s)⟩
    have pq : s ∈ T.quotient b (Alphabet.fromWorld (C := C) G) :=
      (mem_inter.mp (pre ▸ hs : C.code (T.proj b s) ∈ G ∩ a.earlier b)).1
    have sub := (Return.mono_row A hb hg pq ((a.relates_code _ _).mp rq)).2
    obtain ⟨u,_,us,up,_⟩ := Return.join_row A d tokens hb endPt hg pq
      (residual_member A hb hg (p := p) hp) (incl.trans sub)
    exact ⟨_,mem_sep.mpr ⟨a.contains u,(a.relates_code _ _).mpr up⟩,
      full.chain ((a.relates_code _ _).mpr us) rz⟩)
  exact gen.upward _ hx _ (a.contains _) (mem_sep.mp l).2

/-- One evaluated last-row matrix per old condition suffices.
The new generic is arbitrary among those satisfying the two projections. -/
theorem row_test (A : T.Presentation) (d : ModelsZF D)
    (w : Realized E a worlds) (tokens : Tokens a worlds)
    (endPt : b + 1 = T.endPt)
    (gen : GenericOver a D G) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    {κ : Ord} (level : (worlds.atCut b ((lt_succ b).trans_eq endPt) _ hg).row.κ = κ)
    (high : δ.toZFSet ∈ D)
    (rule : T.allowed b (Alphabet.fromWorld (C := C) G) =
      ValuesAt (extension D (G ∩ a.earlier b)) κ δ) :
    let Q := Columns.order (extension D (G ∩ a.earlier b)) κ δ
    let pro := fun H => Return.Projects C b (Alphabet.fromWorld (C := C) G) H Q
    ∀ L, pro G L → ∀ x ∈ G, ∃ Y ∈ L, ∀ H L', Generic D C.poset a.relation H →
      H ∩ a.earlier b = G ∩ a.earlier b → pro H L' → Y ∈ L' → x ∈ H := by
  have hb := (lt_succ b).trans_eq endPt
  let v := worlds.atCut b hb _ hg
  dsimp only
  rw [← prefix_model w hb hg,← level] at rule ⊢
  have h : ColumnAt v δ := ⟨v.extendsGround high,rule⟩
  have k := row_table A d tokens hb hg h
  intro L pr x hx
  obtain ⟨p,rfl⟩ := C.range _ (gen.cond _ hx)
  have hp : p ∈ Alphabet.fromWorld (C := C) G := hx
  obtain ⟨Y,hy,eq⟩ := k.total p (residual_member A hb hg hp)
  refine ⟨Y,(pr Y).mpr ⟨hy,p,hx,eq.subset⟩,?_⟩
  intro H L' j old pr' y
  obtain ⟨_,q,hq,u⟩ := (pr' Y).mp y
  exact through A d tokens endPt hg j old hx ⟨q,hq,eq ▸ u⟩
end

open Stages Limit.Packing
variable {D W G H B M L g g' Y p : Z} {i κ δ : Ord}

/-- A condition in the actual prefix ending at i+1 is protected by
one condition of its actual matrix projection, for every replacement
prefix projecting to that matrix condition. -/
theorem evaluated (a : Actual D W G) (hi : (i+1).toZFSet ∈ D)
    (read : Reads a hi (G ∩ (series D (i+1)).P) L)
    (hp : p ∈ G ∩ (series D (i+1)).P) :
    ∃ Y ∈ L, ∀ J L', Generic D (series D (i+1)).P (series D (i+1)).R J →
      J ∩ (series D i).P = G ∩ (series D i).P → Reads a hi J L' → Y ∈ L' → p ∈ J := by
  have r := a.run
  have d := r.layer hi
  have old := fun j h => (r.older hi j h).success
  obtain ⟨C,A,w,x,t,cuts,code⟩ := r.real d old
  have cut : ∀ h ∈ C.cuts, Stages.Cut D (series D) h := fun h hh => ((cuts h).mp hh).2
  have y : Frame.GenericOver A D (G ∩ (series D (i+1)).P) := by
    change Generic D C.poset A.relation _
    rw [x,t]
    exact a.stage hi
  have e := Frame.Levels.of_success cut old
  have low : i < d.frame.endPt := lt_succ _
  have k := w.allowed i low _ y
  rw [← w.earlier _ low,(r.built hi).success.adj i rfl] at k
  have h := row_test w.pres r.basis.model (w.realized e) (w.tokens e)
    (b := i) rfl y (w.real y) ((w.early e y).fixed _ low _ (w.real y))
    (r.built hi).success.ctx.row k
  have vis : Frame.Alphabet.fromWorld (C := C) (G ∩ (series D (i+1)).P) =
      d.visible (G ∩ (series D (i+1)).P) := by
    ext q
    change C.code q ∈ (G ∩ (series D (i+1)).P) ↔ q.code ∈ (G ∩ (series D (i+1)).P)
    rw [code]
  rw [w.earlier _ low,a.restrictStage (j := i + 1) (lt_succ _) hi,x,t,vis] at h
  simp only [Return.Projects,code] at h
  exact h _ read p hp

/-- An old matrix condition is already certified by a single stem.
The retained residual condition and binary block cover the matrix.
Changing the rest of the branch leaves that same certificate valid. -/
theorem matrix (r : Columns.Ready B κ δ)
    (l : Generic B (Cut.Q B κ δ) (reverse (Cut.Q B κ δ)) L)
    (e : H = L ∩ Cut.R B κ δ) (q : g = Cut.branch B L κ δ)
    (t : TreeGen (extension B H) κ.toZFSet g) (hy : Y ∈ L) :
    ∃ s ∈ g, ∀ g', TreeGen (extension B H) κ.toZFSet g' → s ∈ g' →
      ∀ L', Generic B (Cut.Q B κ δ) (reverse (Cut.Q B κ δ)) L' →
        L' ∩ Cut.R B κ δ = H → Cut.branch B L' κ δ = g' → Y ∈ L' := by
  subst g
  obtain ⟨a,u,hu,s,hs,v,hv,f,k⟩ := mem_sep.mp (show
    Y ∈ Cut.recover (Cut.Q B κ δ) H (Cut.graph B κ δ) (Cut.branch B L κ δ)
    from Cut.recover_eq r l e t ▸ hy)
  refine ⟨s,hs,?_⟩
  intro g' t' hs' L' l' e' q'
  subst g'
  rw [Cut.recover_eq r l' e'.symm t']
  exact mem_sep.mpr ⟨a,u,hu,s,hs',v,hv,f,k⟩

/-- Rebuilding keeps the previous prefix, realizes the specified
matrix, fixes the residual factor, and changes the tree branch to g'. -/
def Rebuilt (a : Actual D W G) (hi : (i+1).toZFSet ∈ D) (H g' F L' : Z) :=
  let B := pre D G i
  let Q := Cut.Q B (row D i) (row D (i+1))
  Generic D (series D (i+1)).P (series D (i+1)).R F ∧
    F ∩ (series D i).P = G ∩ (series D i).P ∧ Reads a hi F L' ∧
    Generic B Q (reverse Q) L' ∧ L' ∩ Cut.R B (row D i) (row D (i+1)) = H ∧
    Cut.branch B L' (row D i) (row D (i+1)) = g'

/-- The same stem works for all rebuilt successor filters, without
an assumption on equality of their extensions. -/
theorem keep (a : Actual D W G) (hi : (i+1).toZFSet ∈ D)
    (r : Columns.Ready (pre D G i) (row D i) (row D (i+1)))
    (l : Generic (pre D G i) (Cut.Q (pre D G i) (row D i) (row D (i+1)))
      (reverse (Cut.Q (pre D G i) (row D i) (row D (i+1)))) L)
    (read : Reads a hi (G ∩ (series D (i+1)).P) L)
    (e : H = L ∩ Cut.R (pre D G i) (row D i) (row D (i+1)))
    (q : g = Cut.branch (pre D G i) L (row D i) (row D (i+1)))
    (t : TreeGen (extension (pre D G i) H) (row D i).toZFSet g)
    (hp : p ∈ G ∩ (series D (i+1)).P) :
    ∃ s ∈ g, ∀ g', TreeGen (extension (pre D G i) H) (row D i).toZFSet g' →
      s ∈ g' → ∀ F L', Rebuilt a hi H g' F L' → p ∈ F := by
  obtain ⟨Y,hy,test⟩ := evaluated a hi read hp
  obtain ⟨s,hs,protect⟩ := matrix r l e q t hy
  refine ⟨s,hs,?_⟩
  rintro g' t' k F L' ⟨f,low,rd,gen,res,tree⟩
  exact test F L' f low rd (protect g' t' k L' gen res tree)

/-- A single successor generic works for all later cuts separately.
The later generic contains p as well as projecting to that exact
successor generic. -/
def Continued (a : Actual D W G) (hi : (i+1).toZFSet ∈ D) (H g' p : Z) :=
  ∃ F L', Rebuilt a hi H g' F L' ∧ p ∈ F ∧ extension D F = pre D G (i+1) ∧
    ∀ j > i+1, j.toZFSet ∈ D → ∃ J, Generic D (series D j).P (series D j).R J ∧
      J ∩ (series D (i+1)).P = F ∧ J ∩ (series D i).P = G ∩ (series D i).P ∧
      p ∈ J ∧ extension D J = pre D G j

theorem rebuild (a : Actual D W G) (hi : (i+1).toZFSet ∈ D)
    (r : Columns.Ready (pre D G i) (row D i) (row D (i+1)))
    (h : Generic (pre D G i) (Cut.R (pre D G i) (row D i) (row D (i+1)))
      (reverse (Cut.R (pre D G i) (row D i) (row D (i+1)))) H)
    (e : nodes (extension (pre D G i) H) (row D i).toZFSet =
      nodes (pre D G i) (row D i).toZFSet)
    (t : TreeGen (extension (pre D G i) H) (row D i).toZFSet g')
    (eq : extension (extension (pre D G i) H) g' = pre D G (i+1))
    (test : ∀ F L', Rebuilt a hi H g' F L' → p ∈ F) :
    Continued a hi H g' p := by
  obtain ⟨L',l,u,v,x⟩ := Matrix.reassemble r h e t
  obtain ⟨F,f,low,rd,y⟩ := (reread a hi).2 L' l
  have recF : Rebuilt a hi H g' F L' := ⟨f,low,rd,l,u,v⟩
  have pp := test _ _ recF
  have ext := y.trans (x.trans eq)
  refine ⟨F,L',recF,pp,ext,?_⟩
  intro j lt hj
  obtain ⟨J,gen,c,k⟩ := Relabel.all_lifts a (i+1) j lt hj F f ext
  refine ⟨J,gen,c,?_,(mem_inter.mp (c.symm ▸ pp : p ∈ J ∩ (series D (i+1)).P)).1,k⟩
  rw [← low,← c]
  have sub := (a.run.legal.nested (i := i) (lt_succ _) hi).proj.sub
  ext z
  simp only [mem_inter]
  exact ⟨fun y => ⟨⟨y.1,sub y.2⟩,y.2⟩,fun y => ⟨y.1.1,y.2⟩⟩

/-- An arbitrary actual successor condition is preserved through one
stem for all replacement branches giving the same extension. This
uses the original matrix and residual witnesses at the chosen row. -/
theorem at_row {a : Actual D W G} (stage : AtRow a i κ M g) :
    let B := pre D G i
    let Q := Cut.Q B κ (row D (i+1))
    let R := Cut.R B κ (row D (i+1))
    ∃ hi : (i+1).toZFSet ∈ D, ∃ L H,
      Generic B Q (reverse Q) L ∧ Reads a hi (G ∩ (series D (i+1)).P) L ∧
      H = L ∩ R ∧ Generic B R (reverse R) H ∧ M = extension B H ∧
      g = Cut.branch B L κ (row D (i+1)) ∧
      ∀ p ∈ G ∩ (series D (i+1)).P, ∃ s ∈ g,
        ∀ g', TreeGen M κ.toZFSet g' → s ∈ g' →
          (∀ F L', Rebuilt a hi H g' F L' → p ∈ F) ∧
          (extension M g' = extension M g → Continued a hi H g' p) := by
  obtain ⟨t,_,_,_,_,e,_,hi,L,H,l,read,u,h,v,q,_⟩ := stage
  have size := t.size
  subst κ
  subst M
  have b := (a.run.built t.index).success
  have k := a.stage t.index
  have r : Columns.Ready (pre D G i) (row D i) (row D (i+1)) :=
    (b.level _ k).ready (b.ctx.base.zf k)
      (b.ctx.base.ground k (a.run.built hi).success.ctx.row) (a.inc (Order.lt_succ _) hi)
  refine ⟨hi,L,H,l,read,u,h,rfl,q,?_⟩
  intro p hp
  obtain ⟨s,hs,test⟩ := keep a hi r l read u q t.gen hp
  refine ⟨s,hs,?_⟩
  intro g' gen ok
  exact ⟨test g' gen ok,fun eq => rebuild a hi r h e gen (eq.trans t.result) (test g' gen ok)⟩

/- Independent signatures for the matrix step, the universal retention
claim, and the existence of a single successor prefix before choosing
any later cut. -/
example (r : Columns.Ready B κ δ)
    (l : Generic B (Cut.Q B κ δ) (reverse (Cut.Q B κ δ)) L)
    (e : H = L ∩ Cut.R B κ δ) (q : g = Cut.branch B L κ δ)
    (t : TreeGen (extension B H) κ.toZFSet g) (hy : Y ∈ L) :
    ∃ s ∈ g, ∀ u, TreeGen (extension B H) κ.toZFSet u → s ∈ u →
      ∀ F, Generic B (Cut.Q B κ δ) (reverse (Cut.Q B κ δ)) F →
        F ∩ Cut.R B κ δ = H → Cut.branch B F κ δ = u → Y ∈ F :=
  matrix r l e q t hy

example (a : Actual D W G) (hi : (i+1).toZFSet ∈ D)
    (r : Columns.Ready (pre D G i) (row D i) (row D (i+1)))
    (l : Generic (pre D G i) (Cut.Q (pre D G i) (row D i) (row D (i+1)))
      (reverse (Cut.Q (pre D G i) (row D i) (row D (i+1)))) L)
    (read : Reads a hi (G ∩ (series D (i+1)).P) L)
    (e : H = L ∩ Cut.R (pre D G i) (row D i) (row D (i+1)))
    (q : g = Cut.branch (pre D G i) L (row D i) (row D (i+1)))
    (t : TreeGen (extension (pre D G i) H) (row D i).toZFSet g)
    (hp : p ∈ G ∩ (series D (i+1)).P) :
    let B := pre D G i
    let Q := Cut.Q B (row D i) (row D (i+1))
    ∃ s ∈ g, ∀ u, TreeGen (extension B H) (row D i).toZFSet u → s ∈ u →
      ∀ F L', (Generic D (series D (i+1)).P (series D (i+1)).R F ∧
        F ∩ (series D i).P = G ∩ (series D i).P ∧ Reads a hi F L' ∧
        Generic B Q (reverse Q) L' ∧ L' ∩ Cut.R B (row D i) (row D (i+1)) = H ∧
        Cut.branch B L' (row D i) (row D (i+1)) = u) → p ∈ F :=
  keep a hi r l read e q t hp

example {a : Actual D W G} (stage : AtRow a i κ M g) :
    let B := pre D G i
    let Q := Cut.Q B κ (row D (i+1))
    let R := Cut.R B κ (row D (i+1))
    ∃ hi : (i+1).toZFSet ∈ D, ∃ L H,
      Generic B Q (reverse Q) L ∧ Reads a hi (G ∩ (series D (i+1)).P) L ∧
      H = L ∩ R ∧ Generic B R (reverse R) H ∧ M = extension B H ∧
      g = Cut.branch B L κ (row D (i+1)) ∧
      ∀ p ∈ G ∩ (series D (i+1)).P, ∃ s ∈ g,
        ∀ g', TreeGen M κ.toZFSet g' → s ∈ g' →
          (∀ F L', Rebuilt a hi H g' F L' → p ∈ F) ∧
          (extension M g' = extension M g →
            ∃ F L', Rebuilt a hi H g' F L' ∧ p ∈ F ∧ extension D F = pre D G (i+1) ∧
              ∀ j > i+1, j.toZFSet ∈ D → ∃ J,
                Generic D (series D j).P (series D j).R J ∧
                J ∩ (series D (i+1)).P = F ∧ J ∩ (series D i).P = G ∩ (series D i).P ∧
                p ∈ J ∧ extension D J = pre D G j) :=
  at_row stage

end
end UniversalDet.Expanded.Stem
