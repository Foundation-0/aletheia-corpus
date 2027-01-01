import UniversalDet.IterationTwoStep
import UniversalDet.IterationLocalSubsets

/-! Actual enumeration columns and the bounded-subset theorem from
the successor and limit induction hypotheses. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E G W U L : Z}
    {C : Coding D T} {b κ δ : Ord} {a : Alphabet C} {worlds : Tower C}
    {γ : Ord → Ord}

theorem TwoStep.covers (h : TwoStep W U κ δ) (m : ModelsZF W) (sub : D ⊆ W)
    (high : δ.toZFSet ∈ D) (level : Rows.Level W κ) (hl : L ∈ rankIn D δ)
    (ne : L.Nonempty) : ∃ f ∈ U, Approx.Surjects κ.toZFSet L f := by
  obtain ⟨H,gen,rfl⟩ := h
  have ground : Columns.Ground W κ δ := ⟨m,level.cardinal.1,sub high⟩
  obtain ⟨hm,lt⟩ := rankIn_iff.mp hl
  exact ground.covers (level.cardinal.limit m level.infinite.le)
    (Ordinal.omega0_pos.trans level.infinite) level.cardinal gen (rankIn_iff.mpr ⟨sub hm,lt⟩) ne

def ColumnRules (a : Alphabet C) (γ : Ord → Ord) (G : Z) : Prop :=
  ∀ i, i + 1 < T.endPt → T.allowed i (Alphabet.fromWorld (C := C) G) =
    ValuesAt (extension D (G ∩ a.earlier i)) (γ i) (γ (i+1))

theorem successor_columns (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds) (early : Earlier a worlds γ G)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (adv : ∀ i, i + 1 < T.endPt → γ i < γ (i + 1)) (rules : ColumnRules a γ G) :
    SuccessorColumns a γ G := by
  refine ⟨adv,?_⟩
  intro i hi L hL ne
  have lt : i < T.endPt := (Order.lt_succ _).trans hi
  have high := early.inside _ hi
  have step := successor_factor A d w tokens hi gen hg tail
    (early.fixed _ lt _ hg) high (rules i hi)
  have pre := prefixBase d a lt
  have pg := initial_generic w lt hg
  exact step.covers (pre.zf pg) (pre.ground pg) high (early.level i lt) hL ne

theorem direct_inputs (A : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (gen : GenericOver a D G)
    (hg : Alphabet.fromWorld (C := C) G ∈ T.worlds) (early : Earlier a worlds γ G)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (adv : ∀ i, i + 1 < T.endPt → γ i < γ (i + 1)) (rules : ColumnRules a γ G)
    (direct : T.endPt ∈ C.cuts) :
    Limit.Columns D G T.endPt ∧ Limit.LocalSubsets D G T.endPt := by
  have steps := successor_columns A d w tokens gen hg early tail adv rules
  exact ⟨limit_columns d gen hg early steps (C.direct _ direct).limit,
    limit_local_subsets A d w tokens gen hg early steps direct⟩

end
end UniversalDet.Iteration.Frame
