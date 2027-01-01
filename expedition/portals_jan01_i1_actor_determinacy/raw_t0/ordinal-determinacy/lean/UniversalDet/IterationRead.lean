import UniversalDet.IterationDecide

/-! Interpretation of the four fiber names by the two matched filters.
The input and output filters may be different. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E Y : Z}
    {C : Coding D T} {p q s : P} {i b : Ord} {a : Alphabet C} {worlds : Tower C}
    {x z : Z} {g h : Set P} {L : Action P} {back : Bool}

omit [Preorder P] in
theorem destWorld (back : Bool) (hg : g ∈ T.worlds) (hh : h ∈ T.worlds) :
    after back g h ∈ T.worlds := by
  unfold after
  split <;> assumption

omit [Preorder P] in
theorem origWorld (back : Bool) (hg : g ∈ T.worlds) (hh : h ∈ T.worlds) :
    before back g h ∈ T.worlds := by
  unfold before
  split <;> assumption

theorem read_query (pres : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hi : i < T.endPt) (hy : Y ∈ D)
    (enc : ∀ s t, pair (C.code s) (C.code t) ∈ Y ↔ L i s t)
    (ch : T.Change L i) (rule : ∀ s t, L i s t ↔ T.MatchesAt L b p q i s t)
    (hg : g ∈ T.worlds) (hh : h ∈ T.worlds) (paired : T.Paired L i g h)
    (back : Bool) (s : P) (tok : (x,z) ∈ T.tokens i) :
    let dest := worlds.atCut i hi (after back g h) (destWorld back hg hh)
    Holds dest.row.W (query i.toZFSet b.toZFSet)
      (val dest.generic.G ∘ queryInputs a back Y i p q s x z) ↔
      (x,T.value i (after back g h) z) ∈ T.rowImage b p q back i s g h := by
  let dest := worlds.atCut i hi (after back g h) (destWorld back hg hh)
  let orig := worlds.atCut i hi (before back g h) (origWorld back hg hh)
  let fg := (worlds.atCut i hi g hg).generic
  let fh := (worlds.atCut i hi h hh).generic
  have perm := change_perm pres a hi ch rule enc
  have rel := (coded_pair pres a hi rule enc ch fg fh).mp paired
  have sub : fh.G ⊆ a.earlier i := fun _ h => (w.generic i hi _ hh).cond _ h
  have hxz := d.trans _ a.terms (tokens.bound i hi _ _ tok)
  have hn := queryInputs_mem d a hy hi (fst_in d.trans hxz) (snd_in d.trans hxz) back p q s
  have hv : InModel dest.row.W (val dest.generic.G ∘ queryInputs a back Y i p q s x z) :=
    fun j => (w.evaluated i hi _ (destWorld back hg hh) _).mpr ⟨_,hn j,rfl⟩
  have ed : dest.generic.G = if back then fg.G else fh.G := by cases back <;> rfl
  have eo : orig.generic.G = if back then fh.G else fg.G := by cases back <;> rfl
  have e : val dest.generic.G ∘ queryInputs a back Y i p q s x z =
      ![val fg.G (fiber a p i x),val fh.G (fiber a q i x),val orig.generic.G (fiber a s i x),
        T.value i (after back g h) z] := by
    rw [tokens.realizes i hi _ (destWorld back hg hh) x z tok]
    change _ = ![_,_,_,val dest.generic.G z]
    rw [ed,eo]
    exact query_values back perm sub rel
  have h₁ := fiber_value d pres tokens hi hg p x
  have h₂ := fiber_value d pres tokens hi hh q x
  have h₃ := fiber_value d pres tokens hi (origWorld back hg hh) s x
  have f := fun j hj r hr => (worlds.atCut j hj r hr).row
  have hs := swap_fibers (z := T.value i (after back g h) z) h₁ h₂ h₃
    (global_valid pres f p hi hg).1 (global_valid pres f q hi hh).1
  dsimp only
  rw [query_iff dest.row.model _ hv,e,rowImage,rotate]
  by_cases hib : i < b
  · rw [ite_eq_left hib,ite_eq_left hib]
    exact h₃ _
  · rw [ite_eq_right hib,ite_eq_right hib]
    exact hs

def LocalPositive (a : Alphabet C) (b : Ord) (p q : P) (back : Bool)
    (Y : Z) (i : Ord) (s u : P) (x z : Z) :=
  forces D (a.earlier i) (prefixOrd a i) (C.code u) (query i.toZFSet b.toZFSet)
    (queryInputs a back Y i p q s x z)

def SignedTable (tokens : Tokens a worlds) (b : Ord) (p q : P) (back : Bool) (F : Z) :=
  ∀ i < T.endPt, ∀ Y ∈ C.candidates, ∀ s u x z,
    (u,x,z) ∈ signed C F Y i s ↔ T.proj i u = u ∧ pair i.toZFSet (pair x z) ∈ tokens.table ∧
      LocalPositive a b p q back Y i s u x z

theorem decoded_of_table (pres : T.Presentation) (d : ModelsZF D) (w : Realized E a worlds)
    (tokens : Tokens a worlds) (hi : i < T.endPt) (hy : Y ∈ C.candidates)
    (enc : ∀ s t, pair (C.code s) (C.code t) ∈ Y ↔ L i s t)
    (ch : T.Change L i) (rule : ∀ s t, L i s t ↔ T.MatchesAt L b p q i s t)
    (full : T.Complete L i) (kind : T.Preserved L i)
    {F : Z} (tbl : SignedTable tokens b p q back F) :
    Decoded C F Y L b p q back i := by
  have hyD := (mem_inter.mp hy).2
  constructor
  · intro s u x z
    rw [tbl i hi Y hy,tokens.term i hi]
    apply and_congr_right
    intro hu
    apply and_congr_right
    intro hx
    have hxz := d.trans _ a.terms (tokens.bound i hi _ _ hx)
    have hn := queryInputs_mem d a hyD hi (fst_in d.trans hxz) (snd_in d.trans hxz) back p q s
    rw [LocalPositive,prefixForces pres d w hi hu _ hn]
    constructor
    · intro h g hg t ht pair mem
      exact (read_query pres d w tokens hi hyD enc ch rule hg ht pair back s hx).mp
        (h _ (destWorld back hg ht) mem)
    · intro h t ht mem
      obtain ⟨g,hg,r,hr,pair,rfl⟩ := full.through back ht
      exact (read_query pres d w tokens hi hyD enc ch rule hg hr pair back s hx).mpr
        (h _ hg _ hr pair mem)
  · intro s g hg h hh pair x y he
    have tower := fun j hj r hr => (worlds.atCut j hj r hr).row
    have hp := (global_valid pres tower p hi hg).2.1
    have hq := (global_valid pres tower q hi hh).2.1
    have hs := (global_valid pres tower s hi (origWorld back hg hh)).2.1
    have eq := (kind g hg h hh pair).1
    have ev : T.allowed i (after back g h) = T.allowed i g := by
      cases back
      · exact eq.symm
      · rfl
    have es : T.allowed i (before back g h) = T.allowed i g := by
      cases back
      · rfl
      · exact eq.symm
    rw [es] at hs
    rw [← eq] at hq
    have hz : (x,y) ∈ T.allowed i (after back g h) := by
      rw [ev]
      rw [rowImage,rotate] at he
      split at he
      · exact hs he
      · exact switch_allowed hp hq hs he
    obtain ⟨z,tok,rfl⟩ := tokens.covers _ hi _ (destWorld back hg hh) _ _ hz
    have ht := (read_query pres d w tokens hi hyD enc ch rule hg hh pair back s tok).mpr he
    have hxz := d.trans _ a.terms (tokens.bound i hi _ _ tok)
    have hn := queryInputs_mem d a hyD hi (fst_in d.trans hxz) (snd_in d.trans hxz) back p q s
    obtain ⟨u,hu,fix,forces⟩ := singleDecision d w hi (destWorld back hg hh) _ hn ht
    exact ⟨u,hu,z,(tbl i hi Y hy s u x z).mpr
      ⟨fix,(tokens.term i hi x z).mpr tok,forces⟩,rfl⟩

end
end UniversalDet.Iteration.Frame
