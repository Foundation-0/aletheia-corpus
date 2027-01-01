import UniversalDet.IterationEvaluate

/-!
End-to-end bounds for a presentation of the iteration.
No assumption on the outside cofinality of the direct limits or the
jump, no assumption that the generic list was in the ground, and no
choice of a name for a strategy or a coherent sequence of refinements.
-/

namespace UniversalDet.Iteration.Frame
open ZFSet
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D W : Z} {C : Coding D T}
  {b c j δ τ : Ord} {q : P} {φ : P → P} {g : Set P} {u : Set P → Set.Iio τ → P}

/-- One row of the iteration, viewed inside an outer generic. -/
structure PrefixWorld (C : Coding D T) (j : Ord) (g : Set P) where
  row : Row (T.small j g)
  extendsGround : D ⊆ row.W
  generic : FilterCode C row.W j g

/-- Nested extensions with a nondecreasing sequence of closure cardinals. -/
structure Tower (C : Coding D T) where
  atCut : ∀ j, j < T.endPt → ∀ g, g ∈ T.worlds → PrefixWorld C j g
  nested : ∀ i j, i ≤ j → ∀ hj : j < T.endPt, ∀ hi : i < T.endPt, ∀ g,
    ∀ hg : g ∈ T.worlds, (atCut i hi g hg).row.W ⊆ (atCut j hj g hg).row.W
  increasing : ∀ i j, i ≤ j → ∀ hj : j < T.endPt, ∀ hi : i < T.endPt, ∀ g,
    ∀ hg : g ∈ T.worlds, (atCut i hi g hg).row.κ ≤ (atCut j hj g hg).row.κ

/-- The prefix list is a set of its extension. This uses the raw table
of positive decisions filtered by the actual prefix generic. -/
theorem decidedListIn (A : T.Presentation) (a : Alphabet C) (hb : b < T.endPt)
    (V : ValueTable C b u) (names : T.NamedList b q u) (w : PrefixWorld C b g)
    (hg : g ∈ T.worlds) (hq : T.proj b q ∈ g) :
    ListIn C w.row.W (u g) := by
  have m := w.row.model
  let pred := fun i p : Z => ∃ s ∈ w.generic.G, ∃ r ∈ w.row.W, r = pair i s ∧ pair r p ∈ V.raw
  let F := filterPairs (prod τ.toZFSet C.poset) pred
  let v : Fin 2 → Z := ![w.generic.G,V.raw]
  have hv : InModel w.row.W v := by
    intro i
    fin_cases i
    · exact w.generic.internal
    · exact w.extendsGround V.internal
  have h : Expressible (fun U (r : Option (Option (Option (Fin 2))) → Z) =>
      ∃ s ∈ r (some (some (some 0))), ∃ z ∈ U, z = pair (r (some none)) s ∧
        pair z (r none) ∈ r (some (some (some 1)))) := by firstOrder
  obtain ⟨e,he⟩ := h
  have hprod := m.product (w.extendsGround V.length) (w.extendsGround C.known)
  have hf : F ∈ w.row.W := by
    apply m.filter hprod _ v hv e
    intro i hi p hp z hz
    apply he w.row.W m.trans _ (bindVar p (bindVar i (bindVar z v)))
    rintro (_|_|_|k)
    · exact hp
    · exact hi
    · exact m.trans _ hprod hz
    · exact hv k
  have hits : ∀ i : Set.Iio τ, pair i.val.toZFSet (C.code (u g i)) ∈ F := by
    intro i
    obtain ⟨s,hs,forces⟩ := names.decides g hg hq i
    have hproj := proj_proj A le_rfl hb.le s
    have hgate := (w.generic.gate _).mpr ⟨hproj,hs⟩
    have hvp := (V.verdict i _ _ hproj).mpr forces
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr
      ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr i.property,a.contains _⟩,
      _,hgate,_,fst_in m.trans (m.trans _ (w.extendsGround V.internal) hvp),rfl,hvp⟩
  refine ⟨_,hf,⟨sep_subset,?_⟩,hits⟩
  intro i hi
  obtain ⟨l,hl,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  let k : Set.Iio τ := ⟨l,hl⟩
  refine ⟨_,hits k,?_⟩
  intro y hy
  obtain ⟨hp,s,hs,r,_,rfl,hr⟩ := pair_filterPairs.mp hy
  obtain ⟨p,rfl⟩ := C.range _ (pair_mem_prod.mp hp).2
  obtain ⟨t,rfl⟩ := C.range _ (w.generic.sub hs)
  obtain ⟨fixT,ht⟩ := (w.generic.gate t).mp hs
  exact congrArg C.code ((V.verdict k t p fixT).mp hr g hg ht).symm

/-- Restriction to a later cut leaves any earlier condition unchanged. -/
theorem proj_earlier (A : T.Presentation)
    (emptyTail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (hbj : b ≤ j) (hj : j ≤ T.endPt) (s : P) :
    T.proj j (T.proj b s) = T.proj b s := by
  let p := T.proj b s
  have e : T.proj T.endPt (T.proj j p) = T.proj T.endPt p := by
    apply A.restrict le_rfl le_rfl
    intro i hi
    by_cases hij : i < j
    · exact (A.decode hj (A.readNative hj p)
        (fun k hk => A.readLegal p k (hk.trans_le hj)) i hij).trans (A.readNormal p i hi)
    · have hji := le_of_not_gt hij
      exact (emptyTail p j i hji hi).trans (emptyTail s b i (hbj.trans hji) hi).symm
  rwa [A.last,A.last] at e

/-- For any name for a descending list of representatives below q, one
ground condition simultaneously bounds the interpreted lists over every
generic containing q restricted to b. The order on the lists is the
separative quotient order, not the literal ground order. -/
theorem quotient_condition (C : Coding D T) (A : T.Presentation) (d : ModelsZF D)
    (a : Alphabet C) (worlds : Tower C) (truth : T.DecidesNe) (hb : b < T.endPt)
    (B : PrefixData C b) (V : ValueTable C b u) (names : T.NamedList b q u)
    (short : ∀ g, ∀ hg : g ∈ T.worlds, T.proj b q ∈ g →
      τ < (worlds.atCut b hb g hg).row.κ)
    (desc : ∀ g ∈ T.worlds, T.proj b q ∈ g → ∀ i l, i ≤ l → T.sepLE b g (u g l) (u g i)) :
    ∃ m : P, T.proj b m = T.proj b q ∧
      ∀ g ∈ T.worlds, T.proj b q ∈ g → m ∈ T.quotient b g ∧
        ∀ i, T.sepLE b g m (u g i) := by
  obtain ⟨G,hG,gate⟩ := projected_guards B V d a q
  apply list_bound C A d (fun _ hi => splice_ground d a hi) truth hb.le names desc
    (decisionTable B V A d a q) (merge_ground d a hb.le hG gate)
    (fun i hi g hg => (worlds.atCut i hi g hg).row)
  intro k hbk hk g hg hq
  let w := worlds.atCut k hk g hg
  have hτ := (short g hg hq).trans_le (worlds.increasing b k hbk hk hb g hg)
  apply list_indexed w.row.model w.row.inside
    (domainsAt a A w.row.model w.extendsGround w.generic hk) hτ
  obtain ⟨f,hf,hfun,hits⟩ := decidedListIn A a hb V names (worlds.atCut b hb g hg) hg hq
  exact ⟨f,worlds.nested b k hbk hk hb g hg hf,hfun,hits⟩

/-- Master with the trivial prefix through the jump. The only column
needed is an enumeration of the old prefix poset strictly below the
new closure cardinal, available in the model at c. -/
theorem master_condition (C : Coding D T) (A : T.Presentation) (d : ModelsZF D)
    (a : Alphabet C) (worlds : Tower C) (hδ : δ ≤ b) (hbc : b < c) (hc : c < T.endPt)
    (top : ∀ j < T.endPt, T.read q j = ∅)
    (emptyTail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (mon : ∀ s t, T.proj b s ≤ T.proj b t → φ s ≤ φ t)
    (jump : ∀ s, T.proj c (φ s) = T.proj δ s)
    (tbl : MasterTable C b c φ)
    (base : ∀ z ∈ tbl.base, ∃ s : P, C.code (T.proj b s) = z)
    (col : ∀ g, ∀ hg : g ∈ T.worlds,
      Column (worlds.atCut c hc g hg).row.W (worlds.atCut c hc g hg).row.κ tbl.base) :
    ∃ m, T.proj c m = T.proj c q ∧
      ∀ g ∈ T.worlds, m ∈ g → ∀ s, T.proj b s ∈ g → φ s ∈ g := by
  have hb := hbc.trans hc
  obtain ⟨G,hG,gate⟩ := image_code A d a hb tbl
  apply jump_master C A d hδ hbc hc.le top emptyTail mon jump tbl
    (merge_ground d a hb.le hG gate) (fun i hi g hg => (worlds.atCut i hi g hg).row)
  intro k hck hk g hg _
  let w := worlds.atCut k hk g hg
  apply image_indexed w.row.model w.row.inside
    (domainsAt a A w.row.model w.extendsGround w.generic hk) tbl
    (w.extendsGround tbl.base_mem) (w.extendsGround tbl.mem) _ w.generic.internal _ base
  · obtain ⟨α,hα,f,hf,hfun,hcov⟩ := col g hg
    exact ⟨α,hα.trans_le (worlds.increasing c k hck hk hc g hg),f,
      worlds.nested c k hck hk hc g hg hf,hfun,hcov⟩
  · intro s
    rw [w.generic.gate]
    exact and_iff_right (proj_earlier A emptyTail (hbc.le.trans hck) hk.le s)

end
end UniversalDet.Iteration.Frame
