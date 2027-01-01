import MLCanonical

/-! Internal construction of a tail matching a given condition. -/
namespace UniversalDet.MitchellChoice.Relabel
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Stages
variable {D H B p q r A w : Z} {a i k : Ord} {α : Type}
abbrev S (D : Z) := series D
abbrev P (D : Z) (i : Ord) := (S D i).P
abbrev R (D : Z) (i : Ord) := (S D i).R
abbrev part (a : Ord) (p : Z) := takeBelow a.toZFSet p
abbrev rowAt (i : Ord) (p : Z) := Stages.line i.toZFSet p
abbrev Here (D : Z) (i : Ord) := Generic D (P D i) (R D i)
abbrev moveAt (D : Z) (i : Ord) (B : Z → Z) (g : Z) := Iteration.pull (P D i) (B i.toZFSet) g

def TestRow (D H B i p w : Z) :=
  Over D H i fun P R K T U => ∃ A ∈ D, pair i A ∈ B ∧
    ∃ L ∈ D, Stages.Fiber D i p L ∧ ∃ F ∈ D, Rolls D P R K T U A L F ∧ w ∈ F

theorem testRow_code (h b i p w : α) :
    Expressible (fun M v => TestRow M (v h) (v b) (v i) (v p) (v w)) := by
  unfold TestRow
  openStage
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · unfold Stages.Fiber; firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · apply rolls_code
  firstOrder

def rowImage (D : Z) (L : Z → Z) (p : Z) (i : Ord) :=
  rolled D (P D i) (R D i) (S D i).γ.toZFSet (S D i).δ.toZFSet (S D i).U
    (L i.toZFSet) (rowAt i p)

def tail (D H B p : Z) (a k : Ord) :=
  filterPairs (prod k.toZFSet (entries D H)) fun i w =>
    i ∉ a.toZFSet ∧ TestRow D H B i p w

def Agrees (D : Z) (a k : Ord) (L : Z → Z) (p q : Z) :=
  ∀ i, a ≤ i → i < k → rowAt i q = rowImage D L p i

def Matches (D : Z) (a k : Ord) (L : Z → Z) (p q : Z) :=
  ∀ i, a ≤ i → i < k → ∀ g, Here D i g →
    Row.active (rowAt i q) g = Row.active (rowAt i p) (moveAt D i L g)

def Earlier (D : Z) (a k : Ord) (L : Z → Z) :=
  ∀ i, a ≤ i → i < k → Flip D (P D i) (R D i) (L i.toZFSet)

variable {L : Z → Z} (u : Run D) (hk : k.toZFSet ∈ D)
    (tab : Table D (S D) k H) (e : Earlier D a k L)
include u hk

theorem row_data (hp : p ∈ P D k) (hi : i < k) :
    rowAt i p ∈ D ∧ (S D i).valid D (rowAt i p) := by
  have z := ((u.built hk).law.carrier _).mp hp
  exact ⟨line_mem u.basis.model ((u.prior hk).ordinal hi.le) z.mem,z.rows _ hi⟩

include e
theorem rowFacts (hp : p ∈ P D k) (ai : a ≤ i) (ik : i < k) :
    rowImage D L p i ∈ D ∧ (S D i).valid D (rowImage D L p i) ∧
    (rowAt i p = ∅ → rowImage D L p i = ∅) ∧
    (∀ g, Here D i g → Row.active (rowImage D L p i) g =
      Row.active (rowAt i p) (moveAt D i L g)) := by
  obtain ⟨x,y⟩ := row_data u hk hp ik
  have c := (u.older hk i ik).success
  have f := e i ai ik
  exact ⟨roll_mem c.ctx c.terms f.inside x,
    canonical_roll c.ctx c.terms c.top c.reservoir f x y,
    roll_empty c.ctx c.terms c.top c.reservoir f x y,
    fun _ w => active_eq c.ctx c.terms c.top c.reservoir f x y w⟩

theorem agrees_iff (hp : p ∈ P D k) (hq : q ∈ P D k) :
    Agrees D a k L p q ↔ Matches D a k L p q := by
  constructor
  · intro z i ai ik g hg
    rw [z i ai ik]
    exact (rowFacts u hk e hp ai ik).2.2.2 _ hg
  intro z i ai ik
  obtain ⟨x,y⟩ := row_data u hk hq ik
  have c := (u.older hk i ik).success
  obtain ⟨n,f,_,v⟩ := rowFacts u hk e hp ai ik
  exact canonical_ext c.ctx c.terms x n y f (fun g h => (z i ai ik g h).trans (v _ h).symm)

include tab
theorem testRow_iff (hp : p ∈ P D k) (ai : a ≤ i) (ik : i < k) :
    TestRow D H (graphOn k.toZFSet L) i.toZFSet p w ↔ w ∈ rowImage D L p i := by
  have m := u.basis.model
  have c := (u.older hk i ik).success
  obtain ⟨x,_⟩ := row_data u hk hp ik
  have z := ((u.built hk).law.carrier _).mp hp
  have v := (rowFacts u hk e hp ai ik).1
  rw [TestRow,over_iff (u.prior hk).toBackground tab ik]
  constructor
  · rintro ⟨A,_,b,N,hn,r,F,hf,k',s⟩
    have h := (pair_graphOn.mp b).2
    obtain rfl := (Stages.fiber_iff m z.mem hn).mp r
    rw [h] at k'
    rwa [(rolls_iff c.ctx c.terms hf).mp k'] at s
  exact fun h => ⟨_,(e i ai ik).inside,pair_graphOn.mpr
    ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr ik,rfl⟩,_,x,(Stages.fiber_iff m z.mem x).mpr rfl,_,v,
    (rolls_iff c.ctx c.terms v).mpr rfl,h⟩

theorem tail_exists (le : a ≤ k) (hB : graphOn k.toZFSet L ∈ D) (hp : p ∈ P D k) :
    ∃ q ∈ P D k, Agrees D a k L p q := by
  let B := graphOn k.toZFSet L
  let q := tail D H B p a k
  have m := u.basis.model
  have z := ((u.built hk).law.carrier _).mp hp
  have c := u.prior hk
  have code : Definable (α := Fin 4) (fun M v i w =>
      i ∉ v 0 ∧ TestRow M (v 1) (v 2) i (v 3) w) := by
    intro β f i w
    apply Expressible.conj
    · firstOrder
    apply testRow_code
  have hq : q ∈ D := internal_pairs m (m.product hk (entries_mem m tab)) (@code)
    (v := ![a.toZFSet,H,B,p]) (by
      intro i; fin_cases i; exact c.ordinal le; exact tab.mem; exact hB; exact z.mem)
  have tidy : Tidy k.toZFSet q := by
    intro t ht
    unfold q tail filterPairs at ht
    obtain ⟨i,hi,w,_,rfl⟩ := mem_prod.mp (mem_sep.mp ht).1
    exact ⟨i,hi,w,rfl⟩
  have miss (i : Ord) (ia : i < a) : rowAt i q = ∅ := by
    ext w
    simp only [rowAt,in_line,notMem_empty,iff_false]
    exact fun h => (pair_filterPairs.mp h).2.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr ia)
  have match' : Agrees D a k L p q := by
    intro i ai ik
    ext w
    rw [rowAt,in_line,show q = filterPairs _ _ from rfl,pair_filterPairs,pair_mem_prod,
      testRow_iff u hk tab e hp ai ik]
    constructor
    · exact fun h => h.2.2
    intro h
    exact ⟨⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr ik,
      tab.contains m ik (rowFacts u hk e hp ai ik).2.1.1 h⟩,
      mt Ordinal.toZFSet_mem_toZFSet_iff.mp ai.not_gt,h⟩
  refine ⟨q,((u.built hk).law.carrier _).mpr ⟨hq,tidy,?_,?_⟩,match'⟩
  · intro i ik
    change (S D i).valid D (rowAt i q)
    rcases lt_or_ge i a with ia|ai
    · rw [miss i ia]
      exact Row.canonical_empty (c.ctx _ ik) (c.terms _ ik)
    rw [match' i ai ik]
    exact (rowFacts u hk e hp ai ik).2.1
  intro l lk cut
  obtain ⟨b,hb,t⟩ := z.fits l lk cut
  refine ⟨b,hb,?_⟩
  rintro i il ⟨w,y⟩
  have ik := il.trans_le lk
  have wq : w ∈ rowAt i q := in_line.mpr y
  rcases lt_or_ge i a with ia|ai
  · rw [miss i ia] at wq
    exact (notMem_empty _ wq).elim
  apply t _ il
  by_contra no
  have empty : rowAt i p = ∅ := by
    ext x
    simp only [rowAt,in_line,notMem_empty,iff_false]
    exact fun h => no ⟨x,h⟩
  rw [match' i ai ik,(rowFacts u hk e hp ai ik).2.2.1 empty] at wq
  exact notMem_empty _ wq

#print axioms tail_exists
end
end UniversalDet.MitchellChoice.Relabel
