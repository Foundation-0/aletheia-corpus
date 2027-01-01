import MLStrands

/-! Apply the simultaneous equations inside the exterior model W.
    The remaining condition on a later extension is stated explicitly
    in terms of preservation of one existential assertion through a stem. -/
namespace UniversalDet.MitchellChoice
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Measure Tri
variable {M W K F A B g h X L R U : Z} {κ : Ord}

def Gives (W K F B g R : Z) :=
  ∃ U ∈ B, Verdict K (lines W K F (word K g)) U (read K g R)

def StemTransfer (M W K F B g : Z) :=
  ∀ R ∈ M, R ⊆ prod K (nodes M K) → Gives W K F B g R →
    ∃ p ∈ g, ∀ h, TreeGen M K h → extension M h = extension M g → p ∈ h →
      Gives W K F B h R

def TailFamily (W K B : Z) :=
  ∀ U ∈ B, FiniteUltra W K U ∧ Tails K U

theorem top_node (m : ModelsZF M) (o : K.IsOrdinal) (pos : ∅ ∈ K) :
    IsTop (nodes M K) (Tri.order M K) (pair ∅ ∅) := by
  have a := (node o).mpr ⟨pos,m.empty,fun _ h => h⟩
  refine ⟨a,?_⟩
  intro p hp
  obtain ⟨_,_,rfl⟩ := parts hp
  exact (stepOrder o hp a).mpr ⟨fun _ h => (notMem_empty _ h).elim,
    fun _ h => (notMem_empty _ h).elim⟩

theorem get_table (m : ModelsZF M) (hk : κ.toZFSet ∈ M) (big : Ordinal.omega0 ≤ κ)
    (gen : TreeGen M κ.toZFSet g) (hx : X ∈ extension M g) (s : X ⊆ κ.toZFSet) :
    ∃ R ∈ M, R ⊆ prod κ.toZFSet (nodes M κ.toZFSet) ∧ read κ.toZFSet g R = X := by
  have o := isOrdinal_toZFSet κ
  have e : ∅ ∈ κ.toZFSet := by
    simpa using Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le big)
  exact table ⟨m,Tri.ground m hk o⟩ (top_node m o e) gen hk hx s

theorem verdict_exists (w : ModelsZF W) (hk : K ∈ W) (ha : A ∈ W) (hu : U ∈ W) :
    ∃ Y ∈ powers W K, Verdict K A U Y := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ E ∈ v (some 0), pair (v none) E ∈ v (some 1)) := by firstOrder
  let Y := K.sep fun i => ∃ E ∈ U, pair i E ∈ A
  have y : Y ∈ W := e.sep w hk ![U,A] (by intro i; fin_cases i; exact hu; exact ha)
  exact ⟨Y,mem_powers.mpr ⟨y,sep_subset⟩,fun _ h => mem_sep.trans (and_iff_right h)⟩

theorem limit_tree (c : CardinalIn M κ) (m : ModelsZF M) (big : Ordinal.omega0 ≤ κ) :
    cofinal κ.toZFSet := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr ((c.limit m big).succ_lt hj),
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ _)⟩

/-- W can be any further extension satisfying the two explicit obligations.
    The family is arbitrary apart from the predicate making it stable at a stem. -/
theorem all_of_transfer (m : ModelsZF M) (w : ModelsZF W) (c : CardinalIn M κ)
    (big : Ordinal.omega0 ≤ κ) (reg : RegularBound W κ) (hf : F ∈ M) (grid' : Grid κ.toZFSet F)
    (gen : TreeGen M κ.toZFSet g) (mw : extension M g ⊆ W)
    (cap : ∀ Y ∈ powers W κ.toZFSet, Y ∈ extension M g)
    (hb : B ∈ W) (ne : B.Nonempty) (fam : TailFamily W κ.toZFSet B)
    (t : StemTransfer M W κ.toZFSet F B g) :
    AllVerdicts W κ.toZFSet (lines W κ.toZFSet F (word κ.toZFSet g)) B := by
  have hk := c.1
  have o := isOrdinal_toZFSet κ
  have b : Base M (nodes M κ.toZFSet) (Tri.order M κ.toZFSet) := ⟨m,Tri.ground m hk o⟩
  have k := mw (b.ground gen hk)
  have f := mw (b.ground gen hf)
  have src := lines_mem w k f (mw (word_mem m o hk gen))
  obtain ⟨u,hu⟩ := ne
  obtain ⟨Y,y,v⟩ := verdict_exists w k src.1 (w.trans _ hb hu)
  obtain ⟨R,hr,r,eq⟩ := get_table m hk big gen (cap _ y) (mem_powers.mp y).2
  obtain ⟨p,hp,h⟩ := t R hr r ⟨u,hu,eq.symm ▸ v⟩
  obtain ⟨s,X,rfl⟩ := parts (gen.cond _ hp)
  have hs := ((node o).mp (gen.cond _ hp)).1
  intro Z₀ z
  obtain ⟨L,hl,l,e⟩ := get_table m hk big gen (cap _ z) (mem_powers.mp z).2
  obtain ⟨g',hg',same,stem,agree⟩ := Tri.synchronize m o hk (limit_tree c m big) gen hs hp
    (fstMap_mem m hk hf) (fstMap_fn grid') hl hr l r
  obtain ⟨V,hv,dec⟩ := h g' hg' same stem
  have a := word_mem m o hk hg'
  rw [same] at a
  obtain ⟨ul,tail⟩ := fam V hv
  have signed := sign_lines w k reg f grid' tail agree
  rw [e] at signed
  exact ⟨V,hv,signed_verdict ul src.2 (lines_mem w k f (mw a)).2 dec signed⟩

theorem patterns_of_transfer (m : ModelsZF M) (w : ModelsZFC W) (c : CardinalIn M κ)
    (big : Ordinal.omega0 ≤ κ) (reg : RegularBound W κ)
    (gen : TreeGen M κ.toZFSet g) (mw : extension M g ⊆ W)
    (cap : ∀ Y ∈ powers W κ.toZFSet, Y ∈ extension M g) :
    ∃ F ∈ M, Grid κ.toZFSet F ∧ ∃ A ∈ W, IsFunc κ.toZFSet (powers W κ.toZFSet) A ∧
      ∀ B ∈ W, B.Nonempty → TailFamily W κ.toZFSet B →
        StemTransfer M W κ.toZFSet F B g →
        AllVerdicts W κ.toZFSet A B ∧
        ∃ b ∈ W, IsFunc (powers W κ.toZFSet) B b ∧ Bounds.Injects (powers W κ.toZFSet) B b ∧
          ∀ z U, pair z U ∈ b → Verdict κ.toZFSet A U z := by
  obtain ⟨F,hf,q⟩ := grid m c.1 big
  have o := isOrdinal_toZFSet κ
  have b : Base M (nodes M κ.toZFSet) (Tri.order M κ.toZFSet) := ⟨m,Tri.ground m c.1 o⟩
  have k := mw (b.ground gen c.1)
  obtain ⟨ha,a⟩ := lines_mem w.1 k (mw (b.ground gen hf)) (mw (word_mem m o c.1 gen))
  refine ⟨F,hf,q,_,ha,a,?_⟩
  intro B hb ne fam t
  have all := all_of_transfer m w.1 c big reg hf q gen mw cap hb ne fam t
  exact ⟨all,section_of_verdicts w k ha hb all⟩

#print axioms patterns_of_transfer
end
end UniversalDet.MitchellChoice
