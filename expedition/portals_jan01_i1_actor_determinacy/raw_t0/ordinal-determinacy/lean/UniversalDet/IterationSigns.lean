import UniversalDet.IterationLocal

/-! A single table in the ground determines all the raw labels.
There is no choice of a sequence of representatives at the limits. -/
namespace UniversalDet.Iteration.Frame
open ZFSet
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E F Y O : Z}
  {C : Coding D T} {p q s t : P} {i k b : Ord} {a : Alphabet C} {worlds : Tower C}
  {L : Action P} {back : Bool} {signs : Bool → Z}

def lookupSeq (M F H s z t : Z) : Prop :=
  ∃ i ∈ M, ∃ a ∈ M, z = pair i a ∧ ∃ I ∈ H, ∃ R ∈ M, I = pair i R ∧ lookup M F I s a t

def selectLabels (C : Coding D T) (O F : Z) (s : P) (k : Ord) : Plan Ord P Z Z :=
  fun i => if i < k then signed C F (C.row O i) i s else ∅

theorem select_ground (d : ModelsZF D) (a : Alphabet C) (ho : O ∈ D) (hf : F ∈ D)
    (hk : k ≤ T.endPt)
    (tok : ∀ i < k, ∀ u x y, (u,x,y) ∈ signed C F (C.row O i) i s → pair x y ∈ a.U) :
    C.ground (selectLabels C O F s k) := by
  have hs := d.trans _ C.known (a.contains s)
  have hkD : k.toZFSet ∈ D := by
    rcases hk.eq_or_lt with rfl|lt
    · exact a.height
    · exact d.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have hp := d.product C.known C.known
  have hseq : C.sequence O ∈ D :=
    ledger_mem d (d.adjoin a.height a.height) hp (d.power _ hp) ho
  let v := ![F,C.sequence O,C.code s]
  have hv : InModel D v := by
    intro j
    fin_cases j
    · exact hf
    · exact hseq
    · exact hs
  let l := fun j : Fin 3 => some (some (some j))
  have h : Expressible (fun V (r : Option (Option (Option (Fin 3))) → Z) =>
      lookupSeq V (r (l 0)) (r (l 1)) (r (l 2)) (r (some none)) (r none)) := by
    unfold lookupSeq lookup
    firstOrder
  obtain ⟨ψ,hψ⟩ := h
  have bound := d.product (d.product hkD C.known) a.terms
  have inside : filterPairs (prod (prod k.toZFSet C.poset) a.U)
      (lookupSeq D F (C.sequence O) (C.code s)) ∈ D := by
    apply d.filter bound _ v hv ψ
    intro z hz u hu t ht
    apply hψ D d.trans _ (bindVar u (bindVar z (bindVar t v)))
    rintro (_|_|_|j)
    · exact hu
    · exact hz
    · exact d.trans _ bound ht
    · exact hv j
  apply a.decode
  refine ⟨_,inside,?_⟩
  intro i hi u x y
  rw [pair_filterPairs]
  constructor
  · rintro ⟨h,j,_,r,_,he,I,hI,S,_,rfl,hlook⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    have hcut := Ordinal.toZFSet_mem_toZFSet_iff.mp (pair_mem_prod.mp (pair_mem_prod.mp h).1).1
    rw [selectLabels,ite_eq_left hcut]
    have eq := (Coding.row_iff d a.height ho hi.le).mp hI
    rw [eq] at hlook
    exact (lookup_iff d.trans hf).mp hlook
  · intro he
    by_cases h : i < k
    · rw [selectLabels,ite_eq_left h] at he
      exact ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr h,
        a.contains u⟩,tok i h u x y he⟩,
        _,d.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi),
        _,d.trans _ C.known (a.contains u),rfl,
        _,(Coding.row_iff (C := C) d a.height ho hi.le).mpr rfl,
        _,Coding.row_mem d a.height ho hi.le,rfl,(lookup_iff d.trans hf).mpr he⟩
    · rw [selectLabels,ite_eq_right h] at he
      exact False.elim he

/-- Uniform positive decision tables at all cuts for each direction. -/
structure Signs (a : Alphabet C) (b : Ord) (p q : P) (signs : Bool → Z) : Prop where
  ground : ∀ back, signs back ∈ D
  token : ∀ back i, i < T.endPt → ∀ Y ∈ C.candidates, ∀ s u x y,
    (u,x,y) ∈ signed C (signs back) Y i s → pair x y ∈ a.U
  read : ∀ back i, i < T.endPt → ∀ Y ∈ C.candidates,
    ∀ L : Action P, (∀ s t, pair (C.code s) (C.code t) ∈ Y ↔ L i s t) →
    T.Change L i → (∀ s t, L i s t ↔ T.MatchesAt L b p q i s t) →
    T.Complete L i → T.Preserved L i → Decoded C (signs back) Y L b p q back i

theorem Signs.rules (h : Signs a b p q signs) (pres : T.Presentation) (d : ModelsZF D)
    (worlds : Tower C) : LocalRules C b p q (stepTable a (signs false)) := by
  let O := stepTable a (signs false)
  have ho : O ∈ D := stepTable_mem d a (h.ground false)
  have row (i : Ord) (hi : i ≤ T.endPt) : C.row O i ∈ C.candidates :=
    Coding.seq_right ((Coding.row_iff d a.height ho hi).mpr rfl)
  have read (back : Bool) (i : Ord) (hi : i < T.endPt) :=
    h.read back i hi _ (row _ hi.le) (C.action O) (fun _ _ => Iff.rfl)
  refine ⟨ho,?_,?_⟩
  · intro i hi change rule full kind s t
    apply (stepTable_iff d a (h.ground false) hi (row _ hi.le)
      (h.token false i hi _ (row _ hi.le) s)).trans
    exact (read false i hi change rule full kind).test pres worlds hi full s t
  · intro k hk change rule full kind back s
    have atI (i : Ord) (hi : i < k) := read back i (hi.trans_le hk) (change i hi)
      (rule i hi) (full i hi) (kind i hi)
    refine ⟨selectLabels C O (signs back) s k,
      select_ground d a ho (h.ground back) hk
        (fun i hi => h.token back i (hi.trans_le hk) _ (row _ (hi.le.trans hk)) s),?_,?_,?_⟩
    · rintro i _ u ⟨x,y⟩ he
      rw [selectLabels] at he
      split at he
      next hi =>
        have hm := ((atI i hi).meaning s u x y).mp he
        exact ⟨hm.1,hm.2.1⟩
      · exact False.elim he
    · intro i hi _
      exact ite_eq_right (not_lt_of_ge hi)
    · intro i hi g hg r hr pair
      rw [selectLabels,ite_eq_left hi]
      exact (atI i hi).value s hg hr pair

theorem homogeneous_of_signs (pres : T.Presentation) (d : ModelsZF D)
    (real : Realized E a worlds) (size : AtLeastThree worlds) (hb : b < T.endPt)
    (tail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (data : ∀ p q, ∃ signs, Signs a b p q signs) :
    RelativeHomogeneous D C.poset a.relation (a.earlier b) := by
  apply homogeneous pres d real size hb tail
  intro p q
  obtain ⟨sig,h⟩ := data p q
  exact ⟨_,h.rules pres d worlds⟩

end
end UniversalDet.Iteration.Frame
