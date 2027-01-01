import MLTrace

/-! Exact verdicts on the original columns, followed by internal choice in W.
    The change-of-branch input allows a different exceptional set for every bit. -/
namespace UniversalDet.MitchellChoice
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D W I A B U V Y Z₀ F S C T r R : Z}

def Verdict (I A U Y : Z) := ∀ i ∈ I, i ∈ Y ↔ ∃ E ∈ U, pair i E ∈ A

def AllVerdicts (W I A F : Z) :=
  ∀ z ∈ powers W I, ∃ U ∈ F, Verdict I A U z

/-- The sign appropriate to the source and target verdicts holds
    on a set in the image-side ultrafilter, separately at each index. -/
def Signed (I A B U Y Z₀ : Z) :=
  ∀ i ∈ I, ∃ S ∈ U, ∀ j ∈ S, ∀ X, pair i X ∈ A → ∀ E, pair i E ∈ B →
    (j ∈ X ↔ (j ∈ E ↔ (i ∈ Y ↔ i ∈ Z₀)))

theorem atIndex {i X : Z} (a : IsFunc I (powers W I) A)
    (h : i ∈ I) (p : pair i X ∈ A) :
    (∃ E ∈ U, pair i E ∈ A) ↔ X ∈ U := by
  constructor
  · rintro ⟨E,k,q⟩
    exact (a.2 _ h).unique q p ▸ k
  · exact fun k => ⟨X,k,p⟩

structure FiniteUltra (W I U : Z) : Prop where
  onAlgebra : U ⊆ powers W I
  unit : I ∈ U
  proper : ∅ ∉ U
  upward : ∀ A ∈ U, ∀ B ∈ powers W I, A ⊆ B → B ∈ U
  inter : ∀ A ∈ U, ∀ B ∈ U, A ∩ B ∈ U
  decides : ∀ A ∈ powers W I, A ∈ U ∨ I \ A ∈ U

theorem ordinary (u : Ultra W I (powers W I) U) : FiniteUltra W I U :=
  ⟨u.onAlgebra,u.unit,u.proper,u.upward,u.inter,u.decides⟩

/-- Requires only the finite filter laws, with no implicit completeness assumption. -/
theorem signed_verdict (u : FiniteUltra W I U)
    (a : IsFunc I (powers W I) A) (b : IsFunc I (powers W I) B)
    (v : Verdict I B U Y) (h : Signed I A B U Y Z₀) : Verdict I A U Z₀ := by
  intro i hi
  obtain ⟨S,hs,c⟩ := h i hi
  obtain ⟨X,hx,p⟩ := (isFunc_iff.mp a).2.2 _ hi
  obtain ⟨E,he,q⟩ := (isFunc_iff.mp b).2.2 _ hi
  have e := (v _ hi).trans (atIndex b hi q)
  rw [atIndex a hi p]
  have hit {L : Z} (l : L ∈ U) : L.Nonempty := by
    by_contra k
    have eq : L = ∅ := by
      ext j
      exact ⟨fun e => (k ⟨_,e⟩).elim,fun e => (notMem_empty _ e).elim⟩
    exact u.proper (eq ▸ l)
  have neg (k : i ∉ Y) : I \ E ∈ U := (u.decides _ he).resolve_left (mt e.mpr k)
  constructor
  · intro z
    by_cases y : i ∈ Y
    · apply u.upward _ (u.inter _ hs _ (e.mp y)) _ hx
      intro j hj
      obtain ⟨s,t⟩ := mem_inter.mp hj
      exact (c j s X p E q).mpr ⟨fun _ => ⟨fun _ => z,fun _ => y⟩,fun _ => t⟩
    · apply u.upward _ (u.inter _ hs _ (neg y)) _ hx
      intro j hj
      obtain ⟨s,t⟩ := mem_inter.mp hj
      exact (c j s X p E q).mpr
        (iff_of_false (mem_sdiff.mp t).2 (fun w => y (w.mpr z)))
  · intro x
    by_cases y : i ∈ Y
    · have non := u.inter _ (u.inter _ hs _ x) _ (e.mp y)
      obtain ⟨j,hj⟩ := hit non
      obtain ⟨k,t⟩ := mem_inter.mp hj
      obtain ⟨s,l⟩ := mem_inter.mp k
      exact (((c j s X p E q).mp l).mp t).mp y
    · have non := u.inter _ (u.inter _ hs _ x) _ (neg y)
      obtain ⟨j,hj⟩ := hit non
      obtain ⟨k,t⟩ := mem_inter.mp hj
      obtain ⟨s,l⟩ := mem_inter.mp k
      by_contra z
      exact (mem_sdiff.mp t).2 (((c j s X p E q).mp l).mpr (iff_of_false y z))

/-- The section is a single internal graph. The two cardinalities are
    computed inside the model, even when the model is countable externally. -/
theorem section_of_verdicts (w : ModelsZFC W) (hi : I ∈ W) (ha : A ∈ W) (hf : F ∈ W)
    (all : AllVerdicts W I A F) :
    ∃ f ∈ W, IsFunc (powers W I) F f ∧ Bounds.Injects (powers W I) F f ∧
      ∀ z U, pair z U ∈ f → Verdict I A U z := by
  have hw : powers W I ∈ W := w.1.power _ hi
  have p : Forcing.Definable (α := Fin 2) (fun _ v z U => Verdict (v 0) (v 1) U z) := by
    intro β g i j
    unfold Verdict
    firstOrder
  let L := filterPairs (prod (powers W I) F) (fun z U => Verdict I A U z)
  have hl : L ∈ W := internal_pairs w.1 (w.1.product hw hf) (@p)
    (v := ![I,A]) (by intro i; fin_cases i; exact hi; exact ha)
  have hit : ∀ z ∈ powers W I, ∃ U ∈ F, pair z U ∈ L := by
    intro z hz
    obtain ⟨U,hu,k⟩ := all z hz
    exact ⟨U,hu,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hz,hu⟩,k⟩⟩
  obtain ⟨f,hf',fn,sub⟩ := Omega.select w hw hf hl hit
  have good : ∀ z U, pair z U ∈ f → Verdict I A U z :=
    fun _ _ h => (pair_filterPairs.mp (sub h)).2
  refine ⟨f,hf',fn,⟨(isFunc_iff.mp fn).2.2,?_⟩,good⟩
  intro z hz y hy U _ h k
  ext i
  by_cases a : i ∈ I
  · exact ((good _ _ h) i a).trans ((good _ _ k) i a).symm
  · exact iff_of_false (fun t => a ((mem_powers.mp hz).2 t))
      (fun t => a ((mem_powers.mp hy).2 t))

def StrictLabels (W I R : Z) :=
  ∀ U V r s, OrdNormal W I U → OrdNormal W I V →
    pair U r ∈ R → pair V s ∈ R → Mitchell W I U V → r ∈ s

def Fiber (W I C T R r F : Z) :=
  ∀ U, U ∈ F ↔ OrdNormal W I U ∧ U ∩ C = T ∧ pair U r ∈ R

theorem antichain (labels : StrictLabels W I R) (f : Fiber W I C T R r F)
    (u : U ∈ F) (v : V ∈ F) : ¬ Mitchell W I U V := by
  obtain ⟨a,_,b⟩ := (f U).mp u
  obtain ⟨c,_,d⟩ := (f V).mp v
  exact fun e => mem_irrefl r (labels _ _ _ _ a c b d e)

/-- A reduction only. The image-side witnesses and sign tests are supplied
    separately, as are the internal labels. Choice is taken inside W. -/
theorem from_images (w : ModelsZFC W) (hi : I ∈ W) (ha : A ∈ W)
    (a : IsFunc I (powers W I) A) (hf : F ∈ W)
    (labels : StrictLabels W I R) (f : Fiber W I C T R r F)
    (images : ∀ z ∈ powers W I, ∃ U ∈ F, ∃ B ∈ W, ∃ y ∈ powers W I,
      IsFunc I (powers W I) B ∧ Verdict I B U y ∧ Signed I A B U y z) :
    (∀ U ∈ F, ∀ V ∈ F, ¬ Mitchell W I U V) ∧
    ∃ g ∈ W, IsFunc (powers W I) F g ∧ Bounds.Injects (powers W I) F g ∧
      ∀ z U, pair z U ∈ g → Verdict I A U z := by
  refine ⟨fun _ u _ v => antichain labels f u v,section_of_verdicts w hi ha hf ?_⟩
  intro z hz
  obtain ⟨U,hu,_,_,_,_,b,v,h⟩ := images z hz
  exact ⟨U,hu,signed_verdict (ordinary ((f _).mp hu).1.toIsMeasure.toUltra) a b v h⟩

#print axioms from_images
#print axioms signed_verdict
#print axioms section_of_verdicts
#print axioms antichain
end
end UniversalDet.MitchellChoice
