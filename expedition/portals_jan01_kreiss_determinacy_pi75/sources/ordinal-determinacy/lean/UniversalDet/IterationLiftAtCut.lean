import UniversalDet.IterationHomogeneity

/-! Two uses of the computed permutation. The first is ordinary weak
homogeneity, the second leaves the entire jump prefix unchanged. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G W V : Z} {C : Coding D T}
    {b c δ η : Ord} {q : P} {j : Z → Z} {φ : P → P} {F : UniformForcing}
    {a : Alphabet C} {worlds : Tower C}

theorem groundTop (pres : T.Presentation) (a : Alphabet C)
    (top : ∀ i < T.endPt, T.read q i = ∅) : IsTop C.poset a.relation (C.code q) := by
  refine ⟨a.contains q,?_⟩
  intro x hx
  obtain ⟨p,rfl⟩ := C.range _ hx
  apply (a.relates_code _ _).mpr
  rw [← pres.last q]
  apply (concrete_order pres le_rfl _ _).mpr
  rintro i hi _ _ _ _ ⟨_,_,_,he,_⟩
  rw [top i hi] at he
  exact False.elim he

theorem zero_fix (pres : T.Presentation)
    (top : ∀ i < T.endPt, T.read q i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (s : P) : T.proj 0 s = q := by
  have eq : T.proj T.endPt (T.proj 0 s) = T.proj T.endPt q := by
    apply pres.restrict le_rfl le_rfl
    intro i hi
    rw [tail s 0 i bot_le hi,top i hi]
  rwa [pres.last,pres.last] at eq

theorem weak_homogeneous (pres : T.Presentation) (d : ModelsZF D)
    (prefixes : Realized E a worlds) (tokens : Tokens a worlds) (size : AtLeastThree worlds)
    (h0 : 0 < T.endPt) (top : ∀ i < T.endPt, T.read q i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅) :
    RelativeHomogeneous D C.poset a.relation {C.code q} := by
  have eq : a.earlier 0 = {C.code q} := by
    ext x
    constructor
    · intro h
      obtain ⟨s,rfl⟩ := a.earlier_range h0 _ h
      rw [zero_fix pres top tail]
      exact mem_singleton.mpr rfl
    · intro h
      rw [mem_singleton.mp h]
      exact (a.earlier_iff h0 _).mpr (zero_fix pres top tail _)
  rw [← eq]
  exact relative_homogeneous pres d prefixes tokens size h0 tail

/-- The master and the actual ground automorphism are constructed here.
Input data describe the prefix interpretation, the two good cuts and
the restriction of the tagged map to the old bounded order. -/
theorem lift_at_cut (A : T.Presentation) (d : ModelsZF D)
    (a : Alphabet C) (worlds : Tower C) (hδ : δ < b) (hbc : b < c) (hc : c < T.endPt)
    (top : ∀ i < T.endPt, T.read q i = ∅)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (mon : ∀ s t, T.proj b s ≤ T.proj b t → φ s ≤ φ t)
    (jump : ∀ s, T.proj c (φ s) = T.proj δ s)
    (link : ∀ s, C.code (φ s) = j (C.code (T.proj b s)))
    (low : a.earlier b ⊆ rankIn D b)
    (col : ∀ g, ∀ hg : g ∈ T.worlds,
      Column (worlds.atCut c hc g hg).row.W (worlds.atCut c hc g hg).row.κ (a.earlier b))
    (prefixes : Realized E a worlds) (tokens : Tokens a worlds)
    (size : AtLeastThree worlds)
    (real : ∀ H, GenericOver a E H → Alphabet.fromWorld (C := C) H ∈ T.worlds)
    (g : GenericOver a E G)
    (w : ModelsZF W) (wd : D ⊆ W) (wg : G ∈ W)
    (src : ModelsZF (rankIn D b)) (liftSrc : ModelsZF (rankIn W b))
    (emb : Elementary (fun _ => False) (rankIn D b) (rankIn D T.endPt) j)
    (graph : graphOn (rankIn D b) j ∈ D) (moves : MovesPast j δ η)
    (hei : η.toZFSet ∈ rankIn W b)
    (smaller : CutSemantics F D (G ∩ a.earlier b) W b)
    (larger : ∀ H, GenericOver a E H → ∃ U, PrefixExtension D H U ∧ CutSemantics F D H U T.endPt)
    (actual : PrefixExtension D G V) (stable : rankIn V T.endPt = rankIn W T.endPt) :
    ∃ (ζ : Ord) (l : Z → Z), ζ.toZFSet ∈ W ∧ graphOn (rankIn W η) l ∈ W ∧
      Elementary (fun _ => False) (rankIn W η) (rankIn W ζ) l ∧ MovesPast l δ η := by
  exact transport_witness A d a worlds hδ hbc hc top tail mon jump link low col
    prefixes.exterior prefixes.contains (relative_homogeneous A d prefixes tokens size hc tail)
    real g w wd wg src liftSrc emb graph moves hei smaller larger actual stable

end
end UniversalDet.Iteration.Frame
