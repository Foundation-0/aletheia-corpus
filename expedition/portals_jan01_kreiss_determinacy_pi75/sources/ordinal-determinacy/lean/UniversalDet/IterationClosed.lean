import UniversalDet.IterationListNames

/-! Closure and distributivity at a bounded prefix. The descending
sequence can be any sequence in the actual prefix model, and its
entries need only descend in the separative preorder. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G : Z}
    {C : Coding D T} {b τ : Ord} {a : Alphabet C} {worlds : Tower C}
    {g : Set P}

/-- Equality decisions need only concern the two actual value names
at a common argument. Neither arbitrary unbounded names nor a choice of
one deciding name per position is required. -/
theorem distinguishes (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) : T.DecidesNe := by
  intro i hi g hg x v u hv hu ne
  have vm : InModel D ![v,u] := by
    intro l
    fin_cases l
    · exact snd_in d.trans (d.trans _ a.terms (tokens.bound _ hi _ _ hv))
    · exact snd_in d.trans (d.trans _ a.terms (tokens.bound _ hi _ _ hu))
  rw [tokens.realizes _ hi g hg x v hv,tokens.realizes _ hi g hg x u hu] at ne
  let φ : Form (Fin 2) := .neg (.eq 0 1)
  obtain ⟨s,hs,fix,force⟩ := singleDecision d w hi hg φ vm ne
  refine ⟨s,hs,fix,?_⟩
  intro h hh sh
  rw [tokens.realizes _ hi h hh x v hv,tokens.realizes _ hi h hh x u hu]
  exact (prefixForces A d w hi fix φ vm).mp force h hh sh

theorem quotient_closed (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hb : b < T.endPt) (hg : g ∈ T.worlds) (hi : τ.toZFSet ∈ D)
    (rank : ∀ h ∈ C.cuts, b < h → (a.earlier b).rank < h)
    (small : ∀ h ∈ C.cuts, b < h → τ < h)
    (short : ∀ u, ∀ hu : u ∈ T.worlds, τ < (worlds.atCut b hb u hu).row.κ) :
    let v := worlds.atCut b hb g hg
    OrdinalClosed v.row.W (residual a b v.generic.G) (residualStar a b v.generic.G) τ := by
  intro v α le f hf func desc
  have hα : α.toZFSet ∈ D := by
    rcases le.eq_or_lt with rfl|lt
    · exact hi
    · exact d.trans _ hi (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  obtain ⟨z,hz,rfl⟩ := (w.evaluated _ hb _ hg _).mp hf
  obtain ⟨q,hq,fix,good⟩ := window A d w hb hg hα hz func desc
  obtain ⟨u,read⟩ := list_reading A a hb fix good
  have names := list_named A d w hb fix hα hz read good
  have down := list_descending A a hb fix read good
  let V := listTable A d w hb hα hz read (fun h h₁ h₂ => le.trans_lt (small h h₁ h₂))
  obtain ⟨m,_,bound⟩ := quotient_condition C A d a worlds (distinguishes A d w tokens) hb
    (prefixData A d a hb rank) V names (fun r hr _ => le.trans_lt (short r hr)) down
  have hq' : T.proj b q ∈ g := by rwa [fix]
  obtain ⟨hm,below⟩ := bound g hg hq'
  refine ⟨_,(residual_iff A a hb hg v m).mpr hm,?_⟩
  intro i hil y _ h
  obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hil
  let l : Set.Iio α := ⟨j,hj⟩
  rw [isFunc_unique func h (read.entry hg fix hq l)]
  exact (residualStar_iff A a hb hg v hm (names.mem _ hg hq' l)).mpr (below l)

theorem prefix_model (w : Realized E a worlds) (hb : b < T.endPt)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds) :
    (worlds.atCut b hb _ hg).row.W = extension D (G ∩ a.earlier b) := by
  rw [← filter_prefix_eq a hb (worlds.atCut b hb _ hg).generic]
  exact ZFSet.ext fun z => (w.evaluated _ hb _ hg z).trans (eval_extension _ _ z).symm

theorem residual_forcing (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hb : b < T.endPt) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds) (hi : τ.toZFSet ∈ D)
    (rank : ∀ h ∈ C.cuts, b < h → (a.earlier b).rank < h)
    (small : ∀ h ∈ C.cuts, b < h → τ < h)
    (short : ∀ u, ∀ hu : u ∈ T.worlds, τ < (worlds.atCut b hb u hu).row.κ) :
    let H := G ∩ a.earlier b
    let W := extension D H
    let Q := residual a b H
    let R := residualStar a b H
    D ⊆ W ∧ Base W Q R ∧ Generic W Q R G ∧ OrdinalClosed W Q R τ := by
  let v := worlds.atCut b hb _ hg
  dsimp only
  rw [← prefix_model w hb hg,← filter_prefix_eq a hb v.generic]
  exact ⟨v.extendsGround,sepOrder_base (residual_base d a hb v),
    sepOrder_generic (residual_base d a hb v) (factor A d w hb gen hg),
    quotient_closed A d w tokens hb hg hi rank small short⟩

theorem extension_monotone {M G : Z} (h : D ⊆ M) :
    extension D G ⊆ extension M G := by
  intro x hx
  obtain ⟨z,hz,e⟩ := (eval_extension _ _ _).mp hx
  exact (eval_extension _ _ _).mpr ⟨z,h hz,e⟩

theorem quotient_distributive (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hb : b < T.endPt) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds) (hi : τ.toZFSet ∈ D)
    (rank : ∀ h ∈ C.cuts, b < h → (a.earlier b).rank < h)
    (small : ∀ h ∈ C.cuts, b < h → τ < h)
    (short : ∀ u, ∀ hu : u ∈ T.worlds, τ < (worlds.atCut b hb u hu).row.κ)
    (dc : HistoryDC (extension D (G ∩ a.earlier b)) τ) :
    let W := extension D (G ∩ a.earlier b)
    (∀ f ∈ extension D G, IsFunc τ.toZFSet W f → f ∈ W) ∧
    (∀ B ∈ W, ∀ f ∈ W, Approx.Surjects τ.toZFSet B f →
      ∀ X ∈ extension D G, X ⊆ B → X ∈ W) := by
  obtain ⟨sub,base,filter,closed⟩ := residual_forcing A d w tokens hb gen hg hi rank small short
  constructor
  · exact fun _ hf func => no_lists base (sub hi) dc closed filter (extension_monotone sub hf) func
  · exact fun _ hb _ hf onto _ hx h => no_subsets base (sub hi) hb dc closed filter hf onto
      (extension_monotone sub hx) h

end
end UniversalDet.Iteration.Frame
