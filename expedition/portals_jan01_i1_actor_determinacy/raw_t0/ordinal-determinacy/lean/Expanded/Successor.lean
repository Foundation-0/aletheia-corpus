import Expanded.Return

/-! Reconstruction at a successor stage, keeping the original prefix. -/
namespace UniversalDet.Expanded.Return
noncomputable section
open ZFSet Forcing Search.Code Search.Code.Collapse Iteration Iteration.Frame Order
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G K Y L U : Z}
    {C : Coding D T} {b δ : Ord} {a : Alphabet C} {worlds : Tower C}
    {g : Set P} {v : PrefixWorld C b g} {p q : P}

def Projects (C : Coding D T) (b : Ord) (g : Set P) (H Q L : Z) :=
  ∀ Y, Y ∈ L ↔ Y ∈ Q ∧ ∃ p, C.code p ∈ H ∧ graphOf Y ⊆ T.entries p b g

theorem projects_back (A : T.Presentation) (hb : b < T.endPt)
    (hg : g ∈ T.worlds) (h : ColumnAt v δ) (k : RepresentsRow a v δ K)
    (l : Generic v.row.W (alphabetAt v δ) (reverse (alphabetAt v δ)) L)
    (e : projectFilter (back a v K L) (alphabetAt v δ) K = L) :
    Projects C b g (back a v K L) (alphabetAt v δ) L := by
  intro Y
  constructor
  · intro hy
    obtain ⟨u,x,hx,z,f,p,i⟩ := mem_sep.mp (show Y ∈ projectFilter (back a v K L)
      (alphabetAt v δ) K from e.symm ▸ hy)
    have hx' : x ∈ C.poset := by
      unfold back readBack at hx
      exact (mem_inter.mp (mem_sep.mp hx).1).1
    obtain ⟨q,rfl⟩ := C.range _ hx'
    have hq := ((read_iff A hb hg k l).mp hx).1
    refine ⟨u,q,hx,?_⟩
    rw [← (k.read q hq z f).mp p]
    exact fun _ j => i _ j
  rintro ⟨u,p,t,inc⟩
  obtain ⟨_,z,s,q⟩ := (read_iff A hb hg k l).mp t
  rw [← q] at inc
  exact l.upward _ s _ u (reverse_mem.mpr ⟨l.cond _ s,u,h.subset u inc⟩)

theorem back_extension (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hb : b < T.endPt) (endPt : b + 1 = T.endPt)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (hg : g ∈ T.worlds)
    (h : ColumnAt (worlds.atCut b hb g hg) δ)
    (k : RepresentsRow a (worlds.atCut b hb g hg) δ K)
    (l : Generic (worlds.atCut b hb g hg).row.W (alphabetAt (worlds.atCut b hb g hg) δ)
      (reverse (alphabetAt (worlds.atCut b hb g hg) δ)) L) :
    let v := worlds.atCut b hb g hg
    ∃ H, GenericOver a D H ∧ H ∩ a.earlier b = v.generic.G ∧
      Projects C b g H (alphabetAt v δ) L ∧ extension D H = extension v.row.W L := by
  intro v
  let H := back a v K L
  obtain ⟨gen,pre,eq⟩ := back_laws A d w tokens hb endPt tail hg h k l
  have full : Base D C.poset a.relation := ⟨d,a.groundOrder d⟩
  have m := full.zf gen
  have sub := full.ground gen
  have gm : H ∈ extension D H := full.generic_mem gen
  have low : v.row.W ⊆ extension D H := evaluations_subset (w.evaluated _ hb _ hg)
    m sub (by rw [← pre]; exact m.intersection gm (sub (a.earlier_mem d hb)))
  have hl : L ∈ extension D H := by
    rw [← eq]
    exact projectFilter_mem m gm (low h.ground.internal) (low k.internal)
  have n := h.ground.base.zf l
  have z := h.ground.base.ground l
  have hh : H ∈ extension v.row.W L := readBack_mem n (z (v.extendsGround C.known))
    (z (residual_mem d a hb v)) (h.ground.base.generic_mem l) (z k.internal)
  exact ⟨H,gen,pre,projects_back A hb hg h k l eq,ZFSet.ext fun _ =>
    ⟨fun t => evaluations_subset (eval_extension _ _) n (fun _ x => z (v.extendsGround x)) hh t,
      fun t => evaluations_subset (eval_extension _ _) m low hl t⟩⟩

theorem terminal (A : T.Presentation) (d : ModelsZF D)
    (w : Realized E a worlds) (tokens : Tokens a worlds)
    (endPt : b + 1 = T.endPt)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (gen : GenericOver a D G) (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds)
    {κ : Ord} (level : (worlds.atCut b ((lt_succ b).trans_eq endPt) _ hg).row.κ = κ)
    (high : δ.toZFSet ∈ D)
    (rule : T.allowed b (Alphabet.fromWorld (C := C) G) =
      ValuesAt (extension D (G ∩ a.earlier b)) κ δ) :
    let B := extension D (G ∩ a.earlier b)
    let Q := Columns.order B κ δ
    let pro := fun H => Projects C b (Alphabet.fromWorld (C := C) G) H Q
    (∃ L, Generic B Q (reverse Q) L ∧ pro G L ∧ extension D G = extension B L) ∧
    ∀ L, Generic B Q (reverse Q) L → ∃ H, Generic D C.poset a.relation H ∧
      H ∩ a.earlier b = G ∩ a.earlier b ∧ pro H L ∧ extension D H = extension B L := by
  have hb := (lt_succ b).trans_eq endPt
  let v := worlds.atCut b hb _ hg
  dsimp only
  rw [← prefix_model w hb hg,← level] at rule ⊢
  have h : ColumnAt v δ := ⟨v.extendsGround high,rule⟩
  have k := row_table A d tokens hb hg h
  have sub : G ∩ C.poset = G := by
    ext x
    rw [mem_inter]
    exact and_iff_left_of_imp (gen.cond x)
  have whole : Generic D C.poset a.relation (G ∩ C.poset) := by rw [sub]; exact gen
  have fix : ∀ p, C.code p ∈ C.poset ↔ T.proj (b+1) p = p := by
    intro p
    rw [endPt,A.last]
    exact iff_of_true (a.contains p) rfl
  have e := two_step_eq A d w tokens hb gen hg h k
    ⟨d,a.groundOrder d⟩ whole (fun _ t => (mem_sep.mp t).1) fix
  rw [sub] at e
  refine ⟨⟨_,column_generic A d w tokens hb gen hg h k,?_,e⟩,?_⟩
  · intro Y
    exact projectFilter_iff A hb gen hg rfl h k
  intro L hl
  obtain ⟨H,gh,p,u,z⟩ := back_extension A d w tokens hb endPt tail hg h k hl
  exact ⟨_,gh,p.trans (filter_prefix_eq a hb v.generic),u,z⟩

end
end UniversalDet.Expanded.Return
