import UniversalDet.SuccessorSeed

/-!
# Reindexing and bounding a representing function

The manuscript defines small support by cardinality. Its ordinal
enumeration need not be the support itself. Pull the function back
along an enumeration in the model. Values outside the chosen ordinal
bound are replaced by a fixed member. At every generic ultrapower
whose seed value is below the image of the bound, the new value is
unchanged.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {M X I Y e f V W a b r y : Z} {δ : Ord}

def RangeTest (X e a b : Z) :=
  ∀ x ∈ X, x ∈ b ↔ ∃ i ∈ a, pair i x ∈ e

def Candidate (X W e f a r : Z) :=
  ∃ b ∈ W, RangeTest X e a b ∧ pair b r ∈ f

def reindex (V X W Y e f y : Z) :=
  (prod V Y).sep fun z => ∃ a ∈ V, ∃ r ∈ Y, z = pair a r ∧
    (Candidate X W e f a r ∨ (r = y ∧ ¬ ∃ u ∈ Y, Candidate X W e f a u))

theorem reindex_in (m : ModelsZF M) (hv : V ∈ M) (hx : X ∈ M) (hw : W ∈ M)
    (hY : Y ∈ M) (he : e ∈ M) (hf : f ∈ M) (hy : y ∈ Y) :
    reindex V X W Y e f y ∈ M := by
  have code : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      ∃ a ∈ v (some 0), ∃ r ∈ v (some 3), v none = pair a r ∧
        (Candidate (v (some 1)) (v (some 2)) (v (some 4)) (v (some 5)) a r ∨
          (r = v (some 6) ∧ ¬ ∃ u ∈ v (some 3),
            Candidate (v (some 1)) (v (some 2)) (v (some 4)) (v (some 5)) a u))) := by
    unfold Candidate RangeTest
    firstOrder
  exact code.sep m (m.product hv hY) ![V,X,W,Y,e,f,y] (by
    intro i; fin_cases i
    · exact hv
    · exact hx
    · exact hw
    · exact hY
    · exact he
    · exact hf
    · exact m.trans _ hY hy)

theorem reindex_iff :
    pair a r ∈ reindex V X W Y e f y ↔ a ∈ V ∧ r ∈ Y ∧
      (Candidate X W e f a r ∨ (r = y ∧ ¬ ∃ u ∈ Y, Candidate X W e f a u)) := by
  constructor
  · intro h
    obtain ⟨_,ha,_,hr,eq,k⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact ⟨ha,hr,k⟩
  rintro ⟨ha,hr,k⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha,hr⟩,_,ha,_,hr,rfl,k⟩

theorem reindex_fn {Z' : Z} (V e : Z) (fn : IsFunc (CountableIn M X) Z' f) (hy : y ∈ Y) :
    IsFunc V Y (reindex V X (CountableIn M X) Y e f y) := by
  refine ⟨sep_subset,?_⟩
  intro a ha
  by_cases h : ∃ u ∈ Y, Candidate X (CountableIn M X) e f a u
  · obtain ⟨u,hu,c⟩ := h
    refine ⟨u,reindex_iff.mpr ⟨ha,hu,.inl c⟩,?_⟩
    intro r l
    have cand := (reindex_iff.mp l).2.2.resolve_right (fun j => j.2 ⟨u,hu,c⟩)
    obtain ⟨d,hd,v,k⟩ := cand
    obtain ⟨b,hb,w,g⟩ := c
    have eq : b = d := by
      ext x
      exact ⟨fun hx => (v _ ((countable_parts hb).2 hx)).mpr
        ((w _ ((countable_parts hb).2 hx)).mp hx),fun hx => (w _ ((countable_parts hd).2 hx)).mpr
          ((v _ ((countable_parts hd).2 hx)).mp hx)⟩
    subst d
    exact (fn.2 b hb).unique k g
  refine ⟨y,reindex_iff.mpr ⟨ha,hy,.inr ⟨rfl,h⟩⟩,fun z hz => ?_⟩
  obtain ⟨_,k,c⟩ := reindex_iff.mp hz
  exact (c.resolve_left (fun u => h ⟨z,k,u⟩)).1

theorem range_image (m : ModelsZF M) (j : Image M) (hi : I ∈ M) (hx : X ∈ M)
    (he : e ∈ M) (onto : Onto I X e) :
    RangeTest (j.map X) (j.map e) (imageSupport j.map I) (imageSupport j.map X) := by
  have code : Expressible (fun _ (v : Fin 3 → Z) => IsFunc (v 0) (v 1) (v 2)) := by firstOrder
  have hv : InModel M ![I,X,e] := by intro i; fin_cases i; exact hi; exact hx; exact he
  have f' : IsFunc (j.map I) (j.map X) (j.map e) :=
    (code.transfer j.elem m.trans j.trans _ hv).mp onto.1
  intro x _
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := mem_range.mp h
    obtain ⟨i,k,l⟩ := onto.2 _ y.property
    exact ⟨_,mem_range.mpr ⟨⟨i,k⟩,rfl⟩,j.elem.entry m.trans j.trans he l⟩
  rintro ⟨i,k,l⟩
  obtain ⟨u,rfl⟩ := mem_range.mp k
  obtain ⟨y,v,_⟩ := onto.1.2 _ u.property
  have hi' := (j.elem.mem (m.trans _ hi u.property) hi).mp u.property
  exact mem_range.mpr ⟨⟨y,(pair_mem_prod.mp (onto.1.1 v)).2⟩,
    (f'.2 _ hi').unique (j.elem.entry m.trans j.trans he v) l⟩

def Represents (s : OrdinaryTower M δ) (I f r : Z) :=
  ∀ k, pair (imageSupport (s.images k).map I) r ∈ (s.images k).map f

theorem reindex_rep (s : OrdinaryTower M δ) (hi : I ∈ M) (hδ : I.rank < δ)
    (hx : X ∈ M) (he : e ∈ M) (onto : Onto I X e) {Z' : Z}
    (hf : f ∈ M) (fn : IsFunc (CountableIn M X) Z' f) (hz : Z' ∈ M)
    (hY : Y ∈ M) (hy : y ∈ Y)
    (rep : Represents s X f r) (lt : ∀ k, r ∈ (s.images k).map Y) :
    Represents s I (reindex (CountableIn M I) X (CountableIn M X) Y e f y) r := by
  let v := CountableIn M I
  let w := CountableIn M X
  let g := reindex v X w Y e f y
  have m := s.base.model
  have hv := countable_in m hi
  have hw := countable_in m hx
  have hg := reindex_in m hv hx hw hY he hf hy
  have code : Expressible (fun _ (z : Fin 7 → Z) =>
      ∀ a ∈ z 0, ∀ u ∈ z 3,
        Candidate (z 1) (z 2) (z 4) (z 5) a u → pair a u ∈ z 6) := by
    unfold Candidate RangeTest
    firstOrder
  have env : InModel M ![v,X,w,Y,e,f,g] := by
    intro i; fin_cases i
    · exact hv
    · exact hx
    · exact hw
    · exact hY
    · exact he
    · exact hf
    · exact hg
  have h : ∀ a ∈ v, ∀ u ∈ Y, Candidate X w e f a u → pair a u ∈ g :=
    fun _ u _ t c => reindex_iff.mpr ⟨u,t,.inl c⟩
  intro k
  let j := s.images k
  have fn_code : Expressible (fun _ (z : Fin 3 → Z) => IsFunc (z 0) (z 1) (z 2)) := by firstOrder
  have env' : InModel M ![w,Z',f] := by intro i; fin_cases i; exact hw; exact hz; exact hf
  have fn' : IsFunc (j.map w) (j.map Z') (j.map f) :=
    (fn_code.transfer j.elem m.trans j.trans _ env').mp fn
  have seed := (pair_mem_prod.mp (fn'.1 (rep k))).1
  exact (code.transfer j.elem m.trans j.trans _ env).mp h _ (s.domain I hi hδ k) _ (lt k)
    ⟨_,seed,range_image m j hi hx he onto,rep k⟩

end
end UniversalDet.Successor
