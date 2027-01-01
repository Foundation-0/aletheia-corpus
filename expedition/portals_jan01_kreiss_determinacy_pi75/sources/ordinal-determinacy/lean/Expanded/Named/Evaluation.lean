import Expanded.Named.Result

/-! The evaluation function for one family and an actual right inverse.
Only the test sequence, its domain and the family need to be internal. -/
namespace UniversalDet.Expanded.Named
noncomputable section
open ZFSet Forcing Iteration TA Search.Code MitchellChoice Boundary
variable {D M W I A B U z : Z}

def answers (I A U : Z) := I.sep fun i => ∃ X ∈ U, pair i X ∈ A

def evaluation (I A B : Z) := graphOn B (answers I A)

def Sectioned (W I A B : Z) :=
  evaluation I A B ∈ W ∧ Onto B (powers W I) (evaluation I A B) ∧
    (∀ U ∈ B, ∀ z ∈ powers W I, pair U z ∈ evaluation I A B ↔ Verdict I A U z) ∧
    (∀ U ∈ B, ∀ i ∈ I, ∀ X, pair i X ∈ A → (i ∈ answers I A U ↔ X ∈ U)) ∧
    ∃ b ∈ W, IsFunc (powers W I) B b ∧ Bounds.Injects (powers W I) B b ∧
      ∀ z U, pair z U ∈ b → pair U z ∈ evaluation I A B

theorem evaluation_iff (hu : U ∈ B) (hz : z ∈ powers W I) :
    pair U z ∈ evaluation I A B ↔ Verdict I A U z := by
  rw [evaluation,pair_graphOn,and_iff_right hu]
  constructor
  · rintro rfl i h
    exact mem_sep.trans (and_iff_right h)
  intro v
  ext i
  rw [answers,mem_sep]
  exact ⟨fun h => ⟨(mem_powers.mp hz).2 h,(v i ((mem_powers.mp hz).2 h)).mp h⟩,
    fun h => (v i h.1).mpr h.2⟩

theorem sectioned (m : ModelsZF W) (hi : I ∈ W) (ha : A ∈ W)
    (a : IsFunc I (powers W I) A) (hb : B ∈ W) (p : Patterns W I A B) :
    Sectioned W I A B := by
  have h : Fn W (answers I A) := by unfold answers; model
  refine ⟨graph_mem m hb h,⟨graph_fn (fun _ x =>
    mem_powers.mpr ⟨h.val (m.trans _ hb x),sep_subset⟩),?_⟩,
    fun _ hu _ hz => evaluation_iff hu hz,?_,?_⟩
  · intro z hz
    obtain ⟨U,hu,k⟩ := p.1 _ hz
    exact ⟨_,hu,(evaluation_iff hu hz).mpr k⟩
  · intro U _ i x X t
    exact mem_sep.trans ((and_iff_right x).trans (atIndex a x t))
  obtain ⟨b,k,f,t,v⟩ := p.2
  refine ⟨_,k,f,t,?_⟩
  intro z U r
  obtain ⟨hz,hu⟩ := pair_mem_prod.mp (f.1 r)
  exact (evaluation_iff hu hz).mpr (v z U r)

theorem sectioned_iff (m : ModelsZF W) (hi : I ∈ W) (ha : A ∈ W)
    (a : IsFunc I (powers W I) A) (hb : B ∈ W) :
    Sectioned W I A B ↔ Patterns W I A B := by
  refine ⟨?_,sectioned m hi ha a hb⟩
  rintro ⟨_,onto,_,_,b,k,f,t,v⟩
  refine ⟨?_,b,k,f,t,?_⟩
  · intro z hz
    obtain ⟨U,hu,r⟩ := onto.2 z hz
    exact ⟨_,hu,(evaluation_iff hu hz).mp r⟩
  intro z U r
  obtain ⟨hz,hu⟩ := pair_mem_prod.mp (f.1 r)
  exact (evaluation_iff hu hz).mp (v z U r)

theorem applies_iff (m : ModelsZF W) (hi : I ∈ W) (ha : A ∈ W)
    (a : IsFunc I (powers W I) A) :
    Applies M W I A ↔ ∀ B, B.Nonempty → Defines M W B →
      (∀ U ∈ B, Uniform W I U) → Sectioned W I A B :=
  ⟨fun p B n d t => sectioned m hi ha a d.1 (p B n d t),
    fun p B n d t => (sectioned_iff m hi ha a d.1).mp (p B n d t)⟩

end
end UniversalDet.Expanded.Named
