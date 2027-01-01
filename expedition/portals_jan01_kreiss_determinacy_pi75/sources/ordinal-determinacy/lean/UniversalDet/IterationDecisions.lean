import UniversalDet.IterationCode
import UniversalDet.Express

/-!
Obtain the ground decision table and the guard projection from the set
forcing decisions on the bounded prefix. The raw decisions need not be
functional on malformed tuples. All actual deciding tuples below the
specified condition are retained.
-/

namespace UniversalDet.Iteration.Frame
open ZFSet
noncomputable section
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D : Z}
    {b τ : Ord} {q : P} {u : Set P → Set.Iio τ → P} {C : Coding D T}

structure PrefixData (C : Coding D T) (b : Ord) where
  base : Z
  base_mem : base ∈ D
  subset : base ⊆ C.poset
  fixed : ∀ s, C.code s ∈ base ↔ T.proj b s = s
  leGraph : Z
  le_mem : leGraph ∈ D
  below : ∀ s p, C.code s ∈ base →
    (pair (C.code s) (C.code p) ∈ leGraph ↔ s ≤ T.proj b p)
  rank : ∀ h ∈ C.cuts, b < h → base.rank < h

/-- The positive decisions s ⊩ name(i) = check(p) in the prefix forcing. -/
structure ValueTable (C : Coding D T) (b : Ord) {τ : Ord} (u : Set P → Set.Iio τ → P) where
  raw : Z
  internal : raw ∈ D
  length : τ.toZFSet ∈ D
  shorter : ∀ h ∈ C.cuts, b < h → τ < h
  verdict : ∀ (i : Set.Iio τ) s p, T.proj b s = s →
    (pair (pair i.val.toZFSet (C.code s)) (C.code p) ∈ raw ↔
      ∀ g ∈ T.worlds, s ∈ g → u g i = p)

variable (B : PrefixData C b) (V : ValueTable C b u)

def restrictTable (B : PrefixData C b) (V : ValueTable C b u) (q : P) : Z :=
  filterPairs (prod (prod τ.toZFSet B.base) C.poset) fun z p =>
    ∃ i ∈ D, ∃ s ∈ D, z = pair i s ∧ pair z p ∈ V.raw ∧
      pair s (C.code q) ∈ B.leGraph ∧ pair s p ∈ B.leGraph

theorem restrictTable_mem (m : ModelsZF D) (a : Alphabet C) (q : P) :
    restrictTable B V q ∈ D := by
  let v : Fin 3 → Z := ![V.raw,C.code q,B.leGraph]
  have hv : InModel D v := by
    intro i
    fin_cases i
    · exact V.internal
    · exact m.trans _ C.known (a.contains q)
    · exact B.le_mem
  have h : Expressible (fun W (r : Option (Option (Option (Fin 3))) → Z) =>
      ∃ i ∈ W, ∃ s ∈ W, r (some none) = pair i s ∧
      pair (r (some none)) (r none) ∈ r (some (some (some 0))) ∧
      pair s (r (some (some (some 1)))) ∈ r (some (some (some 2))) ∧
      pair s (r none) ∈ r (some (some (some 2)))) := by firstOrder
  obtain ⟨p,hp⟩ := h
  apply m.filter (m.product (m.product V.length B.base_mem) C.known) _ v hv p
  intro x hx y hy z hz
  apply hp D m.trans _ (bindVar y (bindVar x (bindVar z v)))
  rintro (_|_|_|i)
  · exact hy
  · exact hx
  · exact m.trans _ (m.product (m.product V.length B.base_mem) C.known) hz
  · exact hv i

theorem restrictTable_sub (q : P) :
    restrictTable B V q ⊆ prod (prod τ.toZFSet B.base) C.poset := by
  unfold restrictTable filterPairs
  exact sep_subset

theorem restrictTable_iff (m : ModelsZF D) (a : Alphabet C) (q : P) (i : Set.Iio τ) (s p : P) :
    pair (pair i.val.toZFSet (C.code s)) (C.code p) ∈ restrictTable B V q ↔
      ((i,s),p) ∈ T.decisions b q u := by
  rw [restrictTable,pair_filterPairs]
  constructor
  · rintro ⟨h,i',_,s',_,he,hr,hq,hp⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    have hs := (pair_mem_prod.mp (pair_mem_prod.mp h).1).2
    have fix := (B.fixed _).mp hs
    exact ⟨fix,(B.below s q hs).mp hq,(B.below s p hs).mp hp,
      (V.verdict i s p fix).mp hr⟩
  · rintro ⟨hs,hq,hp,hv⟩
    have hi := Ordinal.toZFSet_mem_toZFSet_iff.mpr i.property
    have hsb := (B.fixed _).mpr hs
    exact ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hi,hsb⟩,a.contains p⟩,
      _,m.trans _ V.length hi,_,m.trans _ B.base_mem hsb,rfl,
      (V.verdict i s p hs).mpr hv,(B.below s q hsb).mpr hq,(B.below s p hsb).mpr hp⟩

theorem restrictTable_partial (A : T.Presentation) (m : ModelsZF D) (a : Alphabet C)
    (q : P) : PartialTable (prod τ.toZFSet B.base) C.poset (restrictTable B V q) := by
  refine ⟨restrictTable_sub B V q,?_⟩
  intro z p r hp hr
  obtain ⟨hz,hp'⟩ := pair_mem_prod.mp (restrictTable_sub B V q hp)
  obtain ⟨i,hi,s,hs,rfl⟩ := mem_prod.mp hz
  obtain ⟨l,hl,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  obtain ⟨t,rfl⟩ := C.range s (B.subset hs)
  obtain ⟨p',rfl⟩ := C.range p hp'
  obtain ⟨r',rfl⟩ := C.range r (pair_mem_prod.mp (restrictTable_sub B V q hr)).2
  let j : Set.Iio τ := ⟨l,hl⟩
  exact congrArg C.code (decisions_unique A
    ((restrictTable_iff B V m a q j t p').mp hp)
    ((restrictTable_iff B V m a q j t r').mp hr))

def decisionTable (A : T.Presentation) (m : ModelsZF D) (a : Alphabet C) (q : P) :
    DecisionTable C b τ (T.guards b q u) where
  base := B.base
  base_mem := B.base_mem
  table := restrictTable B V q
  mem := restrictTable_mem B V m a q
  partialMap := restrictTable_partial B V A m a q
  covers := by
    rintro s p ⟨i,hi⟩
    exact ⟨_,(restrictTable_iff B V m a q i s p).mpr hi⟩
  small := fun h hh hbh => ⟨V.shorter h hh hbh,B.rank h hh hbh⟩

include B V in
theorem projected_guards (m : ModelsZF D) (a : Alphabet C) (q : P) :
    ∃ G ∈ D, GateCode C b (T.guards b q u) G := by
  let F := restrictTable B V q
  let v : Fin 2 → Z := ![τ.toZFSet,F]
  have hv : InModel D v := by
    intro i
    fin_cases i
    · exact V.length
    · exact restrictTable_mem B V m a q
  let gate := fun s p : Z =>
    ∃ i ∈ τ.toZFSet, ∃ t ∈ D, t = pair i s ∧ pair t p ∈ F
  have form : Expressible (fun W (r : Option (Option (Option (Fin 2))) → Z) =>
      ∃ i ∈ r (some (some (some 0))), ∃ t ∈ W, t = pair i (r (some none)) ∧
        pair t (r none) ∈ r (some (some (some 1)))) := by firstOrder
  obtain ⟨p,hp⟩ := form
  have hg : filterPairs (prod C.poset C.poset) gate ∈ D := by
    apply m.filter (m.product C.known C.known) _ v hv p
    intro s hs r hr z hz
    apply hp D m.trans _ (bindVar r (bindVar s (bindVar z v)))
    rintro (_|_|_|i)
    · exact hr
    · exact hs
    · exact m.trans _ (m.product C.known C.known) hz
    · exact hv i
  refine ⟨_,hg,?_⟩
  intro s r
  rw [pair_filterPairs]
  constructor
  · rintro ⟨_,i,hi,t,_,rfl,he⟩
    obtain ⟨l,hl,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    let j : Set.Iio τ := ⟨l,hl⟩
    have hd := (restrictTable_iff B V m a q j s r).mp he
    exact ⟨s,hd.1,j,hd⟩
  · rintro ⟨t,ht,i,hi⟩
    have fix : T.proj b t = t := hi.1
    have he : t = s := fix.symm.trans ht
    rw [← he]
    have h := (restrictTable_iff B V m a q i t r).mpr hi
    exact ⟨pair_mem_prod.mpr ⟨a.contains t,a.contains r⟩,
      i.val.toZFSet,Ordinal.toZFSet_mem_toZFSet_iff.mpr i.property,
      _,fst_in m.trans (m.trans _ (restrictTable_mem B V m a q) h),rfl,h⟩

end
end UniversalDet.Iteration.Frame
