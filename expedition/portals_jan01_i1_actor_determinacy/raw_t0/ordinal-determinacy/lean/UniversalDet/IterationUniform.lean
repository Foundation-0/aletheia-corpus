import UniversalDet.IterationDense

/-! A generic partial graph on τ with values in a fixed ground set
is old, provided its positive decisions are a downward closed table in
the ground and each index has at most one positive output. -/
namespace UniversalDet.Iteration
open ZFSet Forcing Search.Code
noncomputable section
variable {M P R B T G I r : Z} {τ : Ord}

def Presents (T i y p : Z) := pair (pair i y) p ∈ T

def Offers (M B T i p : Z) :=
  ∃ y ∈ B, ∃ e ∈ M, e = pair i y ∧ pair e p ∈ T

def decide (M I P R B T : Z) :=
  filterPairs (prod I P) fun i p =>
    Offers M B T i p ∨ ¬ ∃ q ∈ P, relates R q p ∧ Offers M B T i q

theorem offers_iff {i p : Z} (m : ModelsZF M) (ht : T ∈ M) :
    Offers M B T i p ↔ ∃ y ∈ B, Presents T i y p := by
  constructor
  · rintro ⟨y,hy,_,_,rfl,h⟩
    exact ⟨y,hy,h⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy,_,fst_in m.trans (m.trans _ ht h),rfl,h⟩

theorem decide_mem (b : Base M P R) (hi : I ∈ M) (hb : B ∈ M) (ht : T ∈ M) :
    decide M I P R B T ∈ M := by
  let v := ![P,R,B,T]
  have hv : InModel M v := by
    intro j
    fin_cases j
    · exact b.order.conditions
    · exact b.order.order
    · exact hb
    · exact ht
  let k := fun i : Fin 4 => some (some (some i))
  have e : Expressible (fun W (u : Option (Option (Option (Fin 4))) → Z) =>
      Offers W (u (k 2)) (u (k 3)) (u (some none)) (u none) ∨
        ¬ ∃ q ∈ u (k 0), relates (u (k 1)) q (u none) ∧
          Offers W (u (k 2)) (u (k 3)) (u (some none)) q) := by
    unfold Offers relates
    firstOrder
  obtain ⟨φ,hφ⟩ := e
  have bound := b.model.product hi b.order.conditions
  apply b.model.filter bound _ v hv φ
  intro i h y hy z hz
  apply hφ M b.model.trans _ (bindVar y (bindVar i (bindVar z v)))
  rintro (_|_|_|j)
  · exact hy
  · exact h
  · exact b.model.trans _ bound hz
  · exact hv j

theorem decide_dense (b : Base M P R) :
    DenseAt I P R (decide M I P R B T) := by
  intro i hi p hp
  by_cases h : ∃ q ∈ P, relates R q p ∧ Offers M B T i q
  · obtain ⟨q,hq,k,w⟩ := h
    exact ⟨q,hq,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,hq⟩,.inl w⟩⟩
  · exact ⟨p,hp,b.reflexive hp,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,hp⟩,.inr h⟩⟩

def extract (I B T r : Z) := (prod I B).sep fun e => pair e r ∈ T

theorem extract_mem (m : ModelsZF M) (hi : I ∈ M) (hb : B ∈ M)
    (ht : T ∈ M) (hr : r ∈ M) : extract I B T r ∈ M := by
  let v := ![r,T]
  have hv : InModel M v := by intro i; fin_cases i; exact hr; exact ht
  exact (Expressible.link none (some 0) (some 1)).sep m (m.product hi hb) v hv

theorem uniform (b : Base M P R) (hi : τ.toZFSet ∈ M) (hb : B ∈ M)
    (dc : HistoryDC M τ) (closed : OrdinalClosed M P R τ) (gen : Generic M P R G)
    (ht : T ∈ M) (mono : ∀ i ∈ τ.toZFSet, ∀ y ∈ B, ∀ p q, relates R q p →
      Presents T i y p → Presents T i y q)
    (unique : ∀ i ∈ τ.toZFSet, ∀ y ∈ B, ∀ z ∈ B,
      (∃ p ∈ G, Presents T i y p) → (∃ q ∈ G, Presents T i z q) → y = z) :
    ∃ f ∈ M, f ⊆ prod τ.toZFSet B ∧ ∀ i ∈ τ.toZFSet, ∀ y ∈ B,
      pair i y ∈ f ↔ ∃ p ∈ G, Presents T i y p := by
  obtain ⟨r,hr,hm⟩ := meet_ordinal b hi dc closed gen (decide_mem b hi hb ht) (decide_dense b)
  refine ⟨_,extract_mem b.model hi hb ht (b.point (gen.cond _ hr)),sep_subset,?_⟩
  intro i hI y hy
  rw [extract,mem_sep,and_iff_right (pair_mem_prod.mpr ⟨hI,hy⟩)]
  constructor
  · exact fun h => ⟨r,hr,h⟩
  · rintro ⟨p,hp,h⟩
    obtain ⟨q,hq,l,k⟩ := hm _ hI
    have qg := gen.upward _ hr _ hq l
    rcases (pair_filterPairs.mp k).2 with yes|no
    · obtain ⟨z,hz,he⟩ := (offers_iff b.model ht).mp yes
      have eq := unique _ hI _ hy _ hz ⟨p,hp,h⟩ ⟨q,qg,he⟩
      exact mono _ hI _ hy _ _ l (eq.symm ▸ he)
    · obtain ⟨s,hs,hsp,hsq⟩ := gen.directed _ hp _ qg
      exact (no ⟨_,gen.cond _ hs,hsq,(offers_iff b.model ht).mpr
        ⟨y,hy,mono _ hI _ hy _ _ hsp h⟩⟩).elim

end
end UniversalDet.Iteration
