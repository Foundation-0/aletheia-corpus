import UniversalDet.IterationSigns
import UniversalDet.TopSyntax

/-! A fiber name at a fixed argument x evaluates to the set of active
values at x. Thus one coordinate calculation uses only four names, even
when the active values are not ground sets. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Forcing
noncomputable section

variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D E W : Z}
    {C : Coding D T} {p q s : P} {i b : Ord} {a : Alphabet C} {worlds : Tower C}
    {x y : Z} {g : Set P}

/-- Connection between a concrete presentation and its prefix names.
The last field is the ordinary rank bound on the set of value names. -/
structure Tokens (a : Alphabet C) (worlds : Tower C) where
  table : Z
  ground : table ∈ D
  term : ∀ i, i < T.endPt → ∀ x y, pair i.toZFSet (pair x y) ∈ table ↔ (x,y) ∈ T.tokens i
  bound : ∀ i, i < T.endPt → ∀ x y, (x,y) ∈ T.tokens i → pair x y ∈ a.U
  realizes : ∀ i, ∀ hi : i < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds,
    ∀ x y, (x,y) ∈ T.tokens i → T.value i g y =
      val (worlds.atCut i hi g hg).generic.G y
  covers : ∀ i, i < T.endPt → ∀ g ∈ T.worlds, ∀ x y, (x,y) ∈ T.allowed i g →
    ∃ z, (x,z) ∈ T.tokens i ∧ T.value i g z = y

def termEntry (M E s i x y u : Z) : Prop :=
  ∃ t ∈ M, t = pair x y ∧ lookup M E s i u t

def fiber (a : Alphabet C) (s : P) (i : Ord) (x : Z) :=
  filterPairs (prod (coords a.U) C.poset) fun y u =>
    termEntry D a.E (C.code s) i.toZFSet x y u

def IsFiber (M P E s i x F : Z) : Prop :=
  (∀ z ∈ F, ∃ y ∈ M, ∃ u ∈ P, z = pair y u ∧ termEntry M E s i x y u) ∧
    (∀ y ∈ M, ∀ u ∈ P, termEntry M E s i x y u → pair y u ∈ F)

theorem term_entry (d : ModelsZF D) (a : Alphabet C) (hi : i < T.endPt)
    (s u : P) (x y : Z) :
    termEntry D a.E (C.code s) i.toZFSet x y (C.code u) ↔ (u,x,y) ∈ T.read s i := by
  constructor
  · rintro ⟨_,_,rfl,h⟩
    exact (a.matrix _ _ hi _ _ _).mp ((lookup_iff d.trans a.entries).mp h)
  · intro h
    exact ⟨_,d.trans _ a.terms (a.token _ _ hi _ _ _ h),rfl,
      (lookup_iff d.trans a.entries).mpr ((a.matrix _ _ hi _ _ _).mpr h)⟩

theorem fiber_mem (d : ModelsZF D) (a : Alphabet C) (hi : i < T.endPt)
    (s : P) (hx : x ∈ D) : fiber a s i x ∈ D := by
  let v := ![a.E,C.code s,i.toZFSet,x]
  have hv : InModel D v := by
    intro k
    fin_cases k
    · exact a.entries
    · exact d.trans _ C.known (a.contains s)
    · exact d.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi)
    · exact hx
  let l := fun k : Fin 4 => some (some (some k))
  have e : Expressible (fun M (r : Option (Option (Option (Fin 4))) → Z) =>
      termEntry M (r (l 0)) (r (l 1)) (r (l 2)) (r (l 3)) (r (some none)) (r none)) := by
    unfold termEntry lookup
    firstOrder
  obtain ⟨φ,hφ⟩ := e
  have bound := d.product (coords_mem d a.terms) C.known
  apply d.filter bound _ v hv φ
  intro t ht u hu z hz
  apply hφ D d.trans _ (bindVar u (bindVar t (bindVar z v)))
  rintro (_|_|_|k)
  · exact hu
  · exact ht
  · exact d.trans _ bound hz
  · exact hv k

theorem fiber_iff (d : ModelsZF D) (a : Alphabet C) (hi : i < T.endPt)
    (s : P) {F : Z} :
    IsFiber D C.poset a.E (C.code s) i.toZFSet x F ↔ F = fiber a s i x := by
  have bound (y u : Z) (hu : u ∈ C.poset)
      (he : termEntry D a.E (C.code s) i.toZFSet x y u) : y ∈ coords a.U := by
    obtain ⟨r,rfl⟩ := C.range _ hu
    exact (components (a.token _ _ hi _ _ _ ((term_entry d a hi s r x y).mp he))).2
  constructor
  · intro h
    ext z
    constructor
    · intro hz
      obtain ⟨y,_,u,hu,rfl,he⟩ := h.1 _ hz
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨bound _ _ hu he,hu⟩,he⟩
    · intro hz
      unfold fiber filterPairs at hz
      obtain ⟨hp,y,u,rfl,he⟩ := mem_sep.mp hz
      obtain ⟨hy,hu⟩ := pair_mem_prod.mp hp
      exact h.2 _ (d.trans _ (coords_mem d a.terms) hy) _ hu he
  · rintro rfl
    constructor
    · intro z hz
      unfold fiber filterPairs at hz
      obtain ⟨hp,y,u,rfl,he⟩ := mem_sep.mp hz
      obtain ⟨hy,hu⟩ := pair_mem_prod.mp hp
      exact ⟨y,d.trans _ (coords_mem d a.terms) hy,u,hu,rfl,he⟩
    · intro y _ u hu he
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨bound _ _ hu he,hu⟩,he⟩

theorem fiber_value (d : ModelsZF D) (pres : T.Presentation) (tokens : Tokens a worlds)
    (hi : i < T.endPt) (hg : g ∈ T.worlds) (s : P) (x y : Z) :
    y ∈ val (worlds.atCut i hi g hg).generic.G (fiber a s i x) ↔ (x,y) ∈ T.entries s i g := by
  let w := worlds.atCut i hi g hg
  have f := (fiber_iff (x := x) d a hi s).mpr rfl
  rw [mem_val]
  constructor
  · rintro ⟨t,u,hu,h,rfl⟩
    obtain ⟨_,_,_,hu',e,he⟩ := f.1 _ h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨r,rfl⟩ := C.range _ hu'
    have hread := (term_entry d a hi s r x t).mp he
    have tok := (pres.typed le_rfl (pres.readNative le_rfl s) i hi _ _ hread).2
    exact ⟨r,((w.generic.gate _).mp hu).2,t,hread,tokens.realizes _ hi g hg _ _ tok⟩
  · rintro ⟨r,hr,t,hread,e⟩
    have tok := (pres.typed le_rfl (pres.readNative le_rfl s) i hi _ _ hread).2
    have hm := snd_in d.trans (d.trans _ a.terms (tokens.bound _ hi _ _ tok))
    exact ⟨t,_,(w.generic.gate _).mpr ⟨pres.readBound _ _ hi _ _ hread,hr⟩,
      f.2 t hm _ (a.contains r) ((term_entry d a hi s r x t).mpr hread),
      (tokens.realizes _ hi g hg _ _ tok).symm.trans e⟩

end
end UniversalDet.Iteration.Frame
