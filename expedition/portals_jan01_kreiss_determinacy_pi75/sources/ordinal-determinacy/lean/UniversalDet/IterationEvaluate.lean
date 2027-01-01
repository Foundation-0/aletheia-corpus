import UniversalDet.IterationIndex

/-! The graph of domains evaluated by a prefix filter is a set in the
prefix extension. A domain uses only label membership. There is no
assumption that the column values are ground sets. -/

namespace UniversalDet.Iteration.Frame
open ZFSet
noncomputable section

variable {P : Type*} {T : Frame Ord P Z Z}
  {W D E G j p X A : Z} {C : Coding D T}

def Occurs (W E G j p x : Z) : Prop :=
  ∃ a ∈ G, ∃ y ∈ W, ∃ t ∈ W, t = pair p j ∧
    ∃ v ∈ W, v = pair x y ∧ ∃ r ∈ W, r = pair a v ∧ pair t r ∈ E

theorem occurs_subset (m : ModelsZF W) (hE : E ∈ W) (hG : G ∈ W)
    (hj : j ∈ W) (hp : p ∈ W) (hx : X ∈ W) : X.sep (Occurs W E G j p) ∈ W := by
  let v : Fin 4 → Z := ![E,G,j,p]
  have hv : InModel W v := by
    intro i
    fin_cases i
    · exact hE
    · exact hG
    · exact hj
    · exact hp
  have h : Expressible (fun V (u : Option (Fin 4) → Z) =>
      Occurs V (u (some 0)) (u (some 1)) (u (some 2)) (u (some 3)) (u none)) := by
    unfold Occurs
    firstOrder
  exact h.sep m hx v hv

def matrixDomains (W E G j A X : Z) :=
  filterPairs (prod A (X.powerset ∩ W)) fun p L =>
    ∀ x ∈ W, x ∈ L ↔ x ∈ X ∧ Occurs W E G j p x

theorem matrixDomains_mem (m : ModelsZF W) (hE : E ∈ W) (hG : G ∈ W)
    (hj : j ∈ W) (ha : A ∈ W) (hx : X ∈ W) : matrixDomains W E G j A X ∈ W := by
  let v : Fin 4 → Z := ![E,G,j,X]
  have hv : InModel W v := by
    intro i
    fin_cases i
    · exact hE
    · exact hG
    · exact hj
    · exact hx
  let k := fun i : Fin 4 => some (some (some i))
  have h : Expressible (fun V (u : Option (Option (Option (Fin 4))) → Z) =>
      ∀ x ∈ V, x ∈ u none ↔ x ∈ u (k 3) ∧
        Occurs V (u (k 0)) (u (k 1)) (u (k 2)) (u (some none)) x) := by
    unfold Occurs
    firstOrder
  obtain ⟨e,he⟩ := h
  have hprod := m.product ha (m.power _ hx)
  apply m.filter hprod _ v hv e
  intro p' hp L hl z hz
  apply he W m.trans _ (bindVar L (bindVar p' (bindVar z v)))
  rintro (_|_|_|i)
  · exact hl
  · exact hp
  · exact m.trans _ hprod hz
  · exact hv i

theorem matrixDomains_value (m : ModelsZF W) (hx : X ∈ W)
    {L : Z} (hp : pair p L ∈ matrixDomains W E G j A X) :
    L = X.sep (Occurs W E G j p) := by
  obtain ⟨h,hv⟩ := pair_filterPairs.mp hp
  have hl := (mem_inter.mp (pair_mem_prod.mp h).2).2
  ext x
  rw [mem_sep]
  exact ⟨fun he => (hv x (m.trans _ hl he)).mp he,
    fun he => (hv x (m.trans _ hx he.1)).mpr he⟩

theorem matrixDomains_function (m : ModelsZF W) (hE : E ∈ W) (hG : G ∈ W)
    (hj : j ∈ W) (ha : A ∈ W) (hx : X ∈ W) :
    IsFunc A (X.powerset ∩ W) (matrixDomains W E G j A X) := by
  constructor
  · unfold matrixDomains filterPairs
    exact sep_subset
  intro i hi
  have his := occurs_subset m hE hG hj (m.trans _ ha hi) hx
  refine ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr
    ⟨hi,mem_inter.mpr ⟨mem_powerset.mpr (show X.sep (Occurs W E G j i) ⊆ X from sep_subset),his⟩⟩,
      fun _ _ => mem_sep⟩,fun _ he => matrixDomains_value m hx he⟩

/-- The earlier generic, presented by its set of condition codes. -/
structure FilterCode (C : Coding D T) (W : Z) (k : Ord) (g : Set P) where
  G : Z
  internal : G ∈ W
  sub : G ⊆ C.poset
  gate : ∀ a : P, C.code a ∈ G ↔ T.proj k a = a ∧ a ∈ g

variable [Preorder P] {k : Ord} {g : Set P}

theorem Alphabet.occurs_iff (a : Alphabet C) (A : T.Presentation) (m : ModelsZF W)
    (sub : D ⊆ W) (hg : FilterCode C W k g) (hk : k < T.endPt) (s : P) (x : Z) :
    (x ∈ ⋃₀ (⋃₀ a.U) ∧ Occurs W a.E hg.G k.toZFSet (C.code s) x) ↔
      x ∈ domain (T.entries s k g) := by
  constructor
  · rintro ⟨_,l,hl,y,_,t,_,rfl,v,_,rfl,r,_,rfl,he⟩
    obtain ⟨l',rfl⟩ := C.range _ (hg.sub hl)
    exact ⟨_,l',(hg.gate _).mp hl |>.2,y,(a.matrix s k hk l' x y).mp he,rfl⟩
  · rintro ⟨_,l,hl,y,he,_⟩
    have ht := a.token s k hk l x y he
    have he' := (a.matrix s k hk l x y).mpr he
    have good := m.trans _ (sub a.entries) he'
    have hv := snd_in m.trans good
    have hxy := snd_in m.trans hv
    exact ⟨mem_sUnion_of_mem (show x ∈ ({x} : Z) by simp)
      (mem_sUnion_of_mem (show ({x} : Z) ∈ pair x y by simp [pair]) ht),
      _,(hg.gate l).mpr ⟨A.readBound s k hk l (x,y) he,hl⟩,y,snd_in m.trans hxy,
      _,fst_in m.trans good,rfl,_,hxy,rfl,_,hv,rfl,he'⟩

def domainsAt (a : Alphabet C) (A : T.Presentation) (m : ModelsZF W)
    (sub : D ⊆ W) (hg : FilterCode C W k g) (hk : k < T.endPt) :
    Domains C k g W := by
  have hj : k.toZFSet ∈ W :=
    m.trans _ (sub a.height) (Ordinal.toZFSet_mem_toZFSet_iff.mpr hk)
  have hx := m.union _ (m.union _ (sub a.terms))
  have he := sub a.entries
  have ha := sub C.known
  refine ⟨_,_,ha,m.power _ hx,matrixDomains_mem m he hg.internal hj ha hx,
    matrixDomains_function m he hg.internal hj ha hx,?_⟩
  intro r z hz
  rw [matrixDomains_value m hx hz]
  ext x
  exact mem_sep.trans (a.occurs_iff A m sub hg hk r x)

end
end UniversalDet.Iteration.Frame
