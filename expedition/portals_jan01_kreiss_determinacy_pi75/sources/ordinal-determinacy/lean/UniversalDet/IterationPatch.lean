import UniversalDet.IterationFactor

/-! Insert one raw row into a plan. The row can combine existing
entries and a new name, even if the union is valid only on one cone. -/
namespace UniversalDet.Iteration.Frame
open ZFSet Order
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D : Z}
    {C : Coding D T} {b : Ord} {a : Alphabet C} {worlds : Tower C}
    {n m : Label P Z Z} {g : Set P}

structure SupportedLabel (C : Coding D T) (b : Ord) (n : Label P Z Z) where
  graph : Z
  inside : graph ∈ D
  exactGraph : ∀ s x y, pair (C.code s) (pair x y) ∈ graph ↔ (s,x,y) ∈ n
  typed : ∀ s x y, (s,x,y) ∈ n → T.proj b s = s ∧ (x,y) ∈ T.tokens b

def SupportedLabel.join (d : ModelsZF D) (l : SupportedLabel C b n) (r : SupportedLabel C b m) :
    SupportedLabel C b (n ∪ m) where
  graph := l.graph ∪ r.graph
  inside := d.un l.inside r.inside
  exactGraph := by
    intro s x y
    rw [mem_union,l.exactGraph,r.exactGraph]
    rfl
  typed := fun s x y h => h.elim (l.typed s x y) (r.typed s x y)

theorem read_label_mem (d : ModelsZF D) (a : Alphabet C) (hb : b < T.endPt) (s : P) :
    filterPairs (prod C.poset a.U)
      (fun r u => lookup D a.E (C.code s) b.toZFSet r u) ∈ D := by
  let v := ![a.E,C.code s,b.toZFSet]
  have hv : InModel D v := by
    intro j
    fin_cases j
    · exact a.entries
    · exact d.trans _ C.known (a.contains s)
    · exact d.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
  let k := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun W (u : Option (Option (Option (Fin 3))) → Z) =>
      lookup W (u (k 0)) (u (k 1)) (u (k 2)) (u (some none)) (u none)) := by
    unfold lookup
    firstOrder
  obtain ⟨φ,hφ⟩ := e
  have bound := d.product C.known a.terms
  apply d.filter bound _ v hv φ
  intro l hl r hr z hz
  apply hφ D d.trans _ (bindVar r (bindVar l (bindVar z v)))
  rintro (_|_|_|j)
  · exact hr
  · exact hl
  · exact d.trans _ bound hz
  · exact hv j

def readLabel (A : T.Presentation) (d : ModelsZF D) (a : Alphabet C) (hb : b < T.endPt) (p : P) :
    SupportedLabel C b (T.read p b) where
  graph := filterPairs (prod C.poset a.U) (fun r u => lookup D a.E (C.code p) b.toZFSet r u)
  inside := read_label_mem d a hb p
  exactGraph := by
    intro s x y
    rw [pair_filterPairs,lookup_iff d.trans a.entries,a.matrix p _ hb]
    exact and_iff_right_of_imp (fun h => pair_mem_prod.mpr ⟨a.contains s,a.token p _ hb s x y h⟩)
  typed := fun s x y h => A.typed le_rfl (A.readNative le_rfl p) b hb s (x,y) h

def patch (T : Frame Ord P Z Z) (b : Ord) (s : P) (n : Label P Z Z) : Plan Ord P Z Z :=
  fun i => if i < b then T.read s i else if i = b then n else ∅

theorem patch_ground (d : ModelsZF D) (tokens : Tokens a worlds) (hb : b < T.endPt)
    (s : P) (l : SupportedLabel C b n) : C.ground (T.patch b s n) := by
  let v := ![a.E,C.code s,b.toZFSet,l.graph]
  have hv : InModel D v := by
    intro j
    fin_cases j
    · exact a.entries
    · exact d.trans _ C.known (a.contains s)
    · exact d.trans _ a.height (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)
    · exact l.inside
  let k := fun i : Fin 4 => some (some (some i))
  let pred := fun z u : Z => ∃ j ∈ D, ∃ r ∈ D, z = pair j r ∧
    ((j ∈ b.toZFSet ∧ lookup D a.E (C.code s) j r u) ∨ (j = b.toZFSet ∧ pair r u ∈ l.graph))
  have e : Expressible (fun W (u : Option (Option (Option (Fin 4))) → Z) =>
      ∃ j ∈ W, ∃ r ∈ W, u (some none) = pair j r ∧
        ((j ∈ u (k 2) ∧ lookup W (u (k 0)) (u (k 1)) j r (u none)) ∨
          (j = u (k 2) ∧ pair r (u none) ∈ u (k 3)))) := by
    unfold lookup
    firstOrder
  obtain ⟨φ,hφ⟩ := e
  have bound := d.product (d.product a.height C.known) a.terms
  have h : filterPairs (prod (prod T.endPt.toZFSet C.poset) a.U) pred ∈ D := by
    apply d.filter bound _ v hv φ
    intro x hx y hy z hz
    apply hφ D d.trans _ (bindVar y (bindVar x (bindVar z v)))
    rintro (_|_|_|j)
    · exact hy
    · exact hx
    · exact d.trans _ bound hz
    · exact hv j
  refine a.decode _ ⟨_,h,?_⟩
  intro j hj r x y
  have jm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hj
  rw [pair_filterPairs]
  constructor
  · rintro ⟨_,_,_,_,_,eq,f⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rcases f with ⟨lt,k⟩|⟨eq,k⟩
    · rw [patch,ite_eq_left (Ordinal.toZFSet_mem_toZFSet_iff.mp lt)]
      exact (a.matrix s _ hj r x y).mp ((lookup_iff d.trans a.entries).mp k)
    · obtain rfl := Ordinal.toZFSet_injective eq
      rw [patch,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
      exact (l.exactGraph _ _ _).mp k
  · intro h
    rw [patch] at h
    have known := d.trans _ C.known (a.contains r)
    have z := pair_mem_prod.mpr ⟨jm,a.contains r⟩
    split at h
    · rename_i lt
      exact ⟨pair_mem_prod.mpr ⟨z,a.token s _ hj _ _ _ h⟩,_,d.trans _ a.height jm,_,known,rfl,
        .inl ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr lt,
          (lookup_iff d.trans a.entries).mpr ((a.matrix s _ hj _ _ _).mpr h)⟩⟩
    · split at h
      · rename_i eq
        subst j
        exact ⟨pair_mem_prod.mpr ⟨z,tokens.bound _ hb _ _ (l.typed _ _ _ h).2⟩,
          _,d.trans _ a.height jm,_,known,rfl,.inr ⟨rfl,(l.exactGraph _ _ _).mpr h⟩⟩
      · exact False.elim h

theorem patch_native (A : T.Presentation) (d : ModelsZF D) (tokens : Tokens a worlds)
    (hb : b < T.endPt) (s : P) (l : SupportedLabel C b n) :
    T.native (b + 1) (T.patch b s n) := by
  apply C.formation _ (patch_ground d tokens hb s l) _ _ _ (succ_le_iff.mpr hb)
  · rintro j hj u ⟨x,y⟩ h
    unfold patch at h
    split at h
    · exact A.typed le_rfl (A.readNative le_rfl s) _ hj u _ h
    · split at h
      · rename_i eq
        subst j
        exact l.typed _ _ _ h
      · exact False.elim h
  · intro h hh
    obtain ⟨i,hi,u⟩ := C.bounded h hh s
    by_cases small : b < h
    · refine ⟨max i (b+1),max_lt hi ((C.direct h hh).limit.succ_lt small),?_⟩
      intro k hk z
      by_cases lt : k < b
      · exact (lt.trans (lt_succ _)).trans_le (le_max_right _ _)
      rw [patch,ite_eq_right lt] at z
      split at z
      · rename_i e
        subst k
        exact (lt_succ _).trans_le (le_max_right _ _)
      · exact (Set.not_nonempty_empty z).elim
    · refine ⟨_,hi,?_⟩
      intro k hk z
      rw [patch,ite_eq_left (hk.trans_le (le_of_not_gt small))] at z
      exact u k hk z

end
end UniversalDet.Iteration.Frame
