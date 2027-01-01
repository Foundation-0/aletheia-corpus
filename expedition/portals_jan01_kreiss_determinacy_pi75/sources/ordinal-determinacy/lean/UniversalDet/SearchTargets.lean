import UniversalDet.SearchSurjection

/-!
# Section 2 interface with diagonal transfer

A conditional theorem. The external canonical-model and forcing data
are listed separately from theorems about the constructed pair.
-/
namespace UniversalDet.Search.Code
noncomputable section
variable {M J Y B : Z} {extensions : Z → Prop}

theorem hasPairs_of_alphabets (m : ModelsZFC M) (j : ModelsZF J)
    (inc : J ⊆ M) (closed : ∀ x : Play Z, seqZ x ∈ M → (∀ n, x n ∈ J) → seqZ x ∈ J)
    (ext : ∀ E, extensions E → ModelsZF E ∧ M ⊆ E)
    (alphabet : Z → Prop)
    (surj : ∀ X ∈ J, ZFSet.Nonempty X → ∃ Y ∈ J, alphabet Y ∧ ∃ F ∈ J, Onto Y X F)
    (input : ∀ Y ∈ J, alphabet Y → ZFSet.Nonempty Y →
      ∀ B, IsPayoff J Y B → AbsolutePair M Y B extensions) :
    HasPairs J M extensions := by
  intro X hx ne A ha
  obtain ⟨Y,hy,a,F,hf,h⟩ := surj _ hx ne
  obtain ⟨f,fg,s⟩ := section_exists m.1 m.2 (inc hx) (inc hy) (inc hf) h
  obtain ⟨z,hz⟩ := ne
  have ny : Y.Nonempty := ⟨_,(f ⟨z,hz⟩).property⟩
  have red := preimage_reduces m.1 inc (old_plays j closed) hx hy ha h f fg s
  exact (input _ hy a ny _ (preimage_payoff j hx hy hf ha.1)).reduce m.1 (inc hx) (inc hy) ext red

/-- Raw table, comparison, and name hypotheses for a single payoff.
No club correctness, schedules, ranks, trees, or projections occur. -/
structure Data (M Y B : Z) (extensions : Z → Prop) where
  c : Parameters
  alphabet : c 1 = Y
  payoff : c 14 = B
  w : Ground M c
  full : FullDomains M c
  law : Laws (tbl w)
  Index : Type 1
  images : Index → Image M
  δ : Ord
  language : Language
  test : LevyTruth δ
  params : Params M c images
  tower : TowerData w images params language δ
  inside : δ.toZFSet ∈ M
  absorb : SmallAbsorption M δ
  names : NameData w δ
  truth : DecisionTruth params names language test
  ground : ∀ x, old M x → Realized names x
  new : ∀ E, extensions E → ∀ x, old E x → Realized names x

theorem Data.absolute (a : Data M Y B extensions) (ac : ChoiceIn M)
    (ext : ∀ E, extensions E → ModelsZFC E ∧ M ⊆ E) :
    AbsolutePair M Y B extensions := by
  obtain ⟨_,f,hf⟩ := decoder a.w.model ac (a.w.inside 0)
  obtain ⟨code⟩ := ordinal_code a.w.model ac (a.w.inside 0)
  have p := absolute_of_data a.w ac a.full ext f hf code a.law a.params a.names
    a.language a.test a.truth a.tower a.inside a.absorb a.ground a.new
  rwa [a.alphabet,a.payoff] at p

theorem hasPairs_of_data (m : ModelsZFC M) (j : ModelsZF J)
    (inc : J ⊆ M) (closed : ∀ x : Play Z, seqZ x ∈ M → (∀ n, x n ∈ J) → seqZ x ∈ J)
    (ext : ∀ E, extensions E → ModelsZFC E ∧ M ⊆ E)
    (alphabet : Z → Prop)
    (surj : ∀ X ∈ J, ZFSet.Nonempty X → ∃ Y ∈ J, alphabet Y ∧ ∃ F ∈ J, Onto Y X F)
    (data : ∀ Y ∈ J, alphabet Y → ZFSet.Nonempty Y →
      ∀ B, IsPayoff J Y B → Nonempty (Data M Y B extensions)) :
    HasPairs J M extensions := by
  refine hasPairs_of_alphabets m j inc closed
    (fun E h => ⟨(ext E h).1.1,(ext E h).2⟩) alphabet surj ?_
  intro Y hy a ny B hb
  obtain ⟨d⟩ := data _ hy a ny _ hb
  exact d.absolute m.2 ext

end
end UniversalDet.Search.Code
