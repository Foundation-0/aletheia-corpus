import UniversalDet.IterationHomogeneous

/-! Building an action from the positive decisions about individual
graph entries. These decisions concern one evaluation at one cut. -/
namespace UniversalDet.Iteration.Frame
open ZFSet
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E F Y O : Z}
  {C : Coding D T} {p q s t : P} {i k b : Ord} {a : Alphabet C} {worlds : Tower C}
  {L : Action P} {back : Bool}

/-- At an argument x, under a prefix condition u, include the value
named by y. The inputs are a cut i, candidate relation Y and condition s. -/
def signed (C : Coding D T) (F Y : Z) (i : Ord) (s : P) : Label P Z Z :=
  {e | pair (pair (pair i.toZFSet Y) (C.code s))
    (pair (C.code e.1) (pair e.2.1 e.2.2)) ∈ F}

def rowImage (T : Frame Ord P Z Z) (b : Ord) (p q : P) (back : Bool)
    (i : Ord) (s : P) (g h : Set P) :=
  T.rotate b p q i g h (T.entries s i (before back g h))

/-- Local input to the recursion. The first rule is the meaning of
a universally forced positive entry, the second is the truth lemma
for a single such entry. No full name is a parameter here. -/
structure Decoded (C : Coding D T) (F Y : Z) (L : Action P) (b : Ord)
    (p q : P) (back : Bool) (i : Ord) : Prop where
  meaning : ∀ s u x y, (u,x,y) ∈ signed C F Y i s ↔
    T.proj i u = u ∧ (x,y) ∈ T.tokens i ∧
    ∀ g ∈ T.worlds, ∀ h ∈ T.worlds, T.Paired L i g h → u ∈ after back g h →
      (x,T.value i (after back g h) y) ∈ T.rowImage b p q back i s g h
  decision : ∀ s g, g ∈ T.worlds → ∀ h ∈ T.worlds, T.Paired L i g h →
    ∀ x y, (x,y) ∈ T.rowImage b p q back i s g h →
      ∃ u ∈ after back g h, ∃ z, (u,x,z) ∈ signed C F Y i s ∧
        T.value i (after back g h) z = y

omit [Preorder P] in
theorem Decoded.value (e : Decoded C F Y L b p q back i)
    (s : P) {g h : Set P} (hg : g ∈ T.worlds) (hh : h ∈ T.worlds) (pair : T.Paired L i g h) :
    eval (signed C F Y i s) (after back g h) (T.value i (after back g h)) =
      T.rowImage b p q back i s g h := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨u,hu,z,hz,he⟩
    change T.value i (after back g h) z = y at he
    rw [← he]
    exact ((e.meaning s u x z).mp hz).2.2 g hg h hh pair hu
  · exact e.decision s g hg h hh pair x y

theorem Decoded.test (e : Decoded C F Y L b p q false i)
    (pres : T.Presentation) (w : Tower C) (hi : i < T.endPt)
    (full : T.Complete L i) (s t : P) :
    signed C F Y i s = T.read t i ↔ T.Carries L b p q i s t := by
  constructor
  · intro eq g hg h hh pair
    have val := e.value s hg hh pair
    rw [eq] at val
    exact val
  · intro law
    ext ⟨u,x,y⟩
    rw [e.meaning,← pres.readNormal t i hi]
    constructor
    · rintro ⟨fix,tok,hit⟩
      refine ⟨fix,tok,?_⟩
      intro h hh hu
      have vk := global_valid pres (fun j hj z hz => (w.atCut j hj z hz).row) t hi hh
      refine ⟨vk,?_⟩
      obtain ⟨g,hg,pair⟩ := full.right h hh
      change (x,T.value i h y) ∈ T.entries t i h
      rw [law g hg h hh pair]
      exact hit g hg h hh pair hu
    · intro h
      refine ⟨h.1,h.2.1,?_⟩
      intro g hg r hr pair hu
      have hit : (x,T.value i r y) ∈ T.entries t i r := (h.2.2 r hr hu).2
      rw [law g hg r hr pair] at hit
      exact hit

/-- A finite first-order predicate for lookup in an array of tuples. -/
def lookup (M F I s a t : Z) : Prop :=
  ∃ u ∈ M, u = pair I s ∧ ∃ v ∈ M, v = pair a t ∧ pair u v ∈ F

theorem lookup_iff {M I r u t : Z} (m : M.IsTransitive) (hf : F ∈ M) :
    lookup M F I r u t ↔ pair (pair I r) (pair u t) ∈ F := by
  constructor
  · rintro ⟨_,_,rfl,_,_,rfl,h⟩
    exact h
  · intro h
    exact ⟨_,fst_in m (m _ hf h),rfl,_,snd_in m (m _ hf h),rfl,h⟩

def localTest (M P E U F I st : Z) : Prop :=
  ∃ i ∈ M, ∃ Y ∈ M, I = pair i Y ∧ ∃ s ∈ M, ∃ t ∈ M, st = pair s t ∧
    ∀ a ∈ P, ∀ z ∈ U, (∃ x ∈ M, ∃ y ∈ M, z = pair x y) →
      (lookup M F I s a z ↔ lookup M E t i a z)

def stepTable (a : Alphabet C) (F : Z) : Z :=
  filterPairs (prod (prod T.endPt.toZFSet C.candidates) C.pairs)
    (localTest D C.poset a.E a.U F)

theorem stepTable_mem (d : ModelsZF D) (a : Alphabet C) (hf : F ∈ D) : stepTable a F ∈ D := by
  let v := ![C.poset,a.E,a.U,F]
  have hv : InModel D v := by
    intro n
    fin_cases n
    · exact C.known
    · exact a.entries
    · exact a.terms
    · exact hf
  let l := fun j : Fin 4 => some (some (some j))
  have e : Expressible (fun V (r : Option (Option (Option (Fin 4))) → Z) =>
      localTest V (r (l 0)) (r (l 1)) (r (l 2)) (r (l 3)) (r (some none)) (r none)) := by
    unfold localTest lookup
    firstOrder
  obtain ⟨ψ,hψ⟩ := e
  have pairs := d.product C.known C.known
  have bound := d.product (d.product a.height (d.power _ pairs)) pairs
  apply d.filter bound _ v hv ψ
  intro i hi st hst z hz
  apply hψ D d.trans _ (bindVar st (bindVar i (bindVar z v)))
  rintro (_|_|_|j)
  · exact hst
  · exact hi
  · exact d.trans _ bound hz
  · exact hv j

theorem stepTable_iff (d : ModelsZF D) (a : Alphabet C) (hf : F ∈ D)
    (hi : i < T.endPt) (hy : Y ∈ C.candidates)
    (tok : ∀ u x y, (u,x,y) ∈ signed C F Y i s → pair x y ∈ a.U) :
    pair (pair i.toZFSet Y) (pair (C.code s) (C.code t)) ∈ stepTable a F ↔
      signed C F Y i s = T.read t i := by
  rw [stepTable,pair_filterPairs]
  constructor
  · rintro ⟨_,k,_,r,_,hk,x,_,y,_,hxy,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp hk
    obtain ⟨rfl,rfl⟩ := pair_inj.mp hxy
    ext ⟨u,x,y⟩
    have eq : pair x y ∈ a.U → ((u,x,y) ∈ signed C F Y i s ↔ (u,x,y) ∈ T.read t i) := by
      intro he
      have hxy := d.trans _ a.terms he
      have e := h _ (a.contains u) _ he
        ⟨_,fst_in d.trans hxy,_,snd_in d.trans hxy,rfl⟩
      rw [lookup_iff d.trans hf,lookup_iff d.trans a.entries,a.matrix t _ hi] at e
      exact e
    exact ⟨fun hu => (eq (tok u x y hu)).mp hu,
      fun hu => (eq (a.token _ i hi _ _ _ hu)).mpr hu⟩
  · intro eq
    have hs := a.contains s
    have ht := a.contains t
    have hp := Ordinal.toZFSet_mem_toZFSet_iff.mpr hi
    refine ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hp,hy⟩,pair_mem_prod.mpr ⟨hs,ht⟩⟩,
      _,d.trans _ a.height hp,_,(mem_inter.mp hy).2,rfl,
      _,d.trans _ C.known hs,_,d.trans _ C.known ht,rfl,?_⟩
    rintro u hu _ _ ⟨x,_,y,_,rfl⟩
    obtain ⟨v,rfl⟩ := C.range u hu
    rw [lookup_iff d.trans hf,lookup_iff d.trans a.entries,a.matrix t _ hi,← eq]
    exact Iff.rfl

end
end UniversalDet.Iteration.Frame
