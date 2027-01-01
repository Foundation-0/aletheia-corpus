import Foundations.Seeds

/-! Derivations of finite truth tables over a set with a unary
predicate. A derivation records the arity of every table. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet OrdinalDefinition Search.Code
variable {M X F H G i n A B C : Z} {ι : Type}

def Prev (H i n A : Z) := ∃ j ∈ i, pair j (pair n A) ∈ H

def tag (M n X j F A : Z) :=
  Table M n X A (fun p => ∃ x ∈ X, pair j x ∈ p ∧ x ∈ F)

def Atom (M X F n A : Z) :=
  (∃ j ∈ n, ∃ k ∈ n, eqOp M n X j k A ∨ memOp M n X j k A) ∨
  ∃ j ∈ n, tag M n X j F A

def Row (M X F H i n A : Z) :=
  Atom M X F n A ∨
  (∃ B ∈ M, Prev H i n B ∧ negOp M n X B B A) ∨
  (∃ B ∈ M, ∃ C ∈ M, Prev H i n B ∧ Prev H i n C ∧ bothOp M n X B C A) ∨
  ∃ k ∈ M, Succ n k ∧ ∃ B ∈ M, Prev H i k B ∧ someOp M n X B B A

def Good (M X F H : Z) :=
  ∀ i ∈ M, ∀ n ∈ M, ∀ A ∈ M, pair i (pair n A) ∈ H → Row M X F H i n A

def Derived (M X F n A : Z) :=
  ∃ H ∈ M, Good M X F H ∧ ∃ i ∈ M, pair i (pair n A) ∈ H

theorem triple_code (i n a h : ι) :
    Expressible (fun _ v => pair (v i) (pair (v n) (v a)) ∈ v h) := by
  have c : Expressible (fun M v => ∃ z ∈ M, z = pair (v n) (v a) ∧ pair (v i) z ∈ v h) := by
    firstOrder
  obtain ⟨p,t⟩ := c
  refine ⟨p,fun M tr S v hv => (t M tr S v hv).trans ?_⟩
  constructor
  · rintro ⟨_,_,rfl,k⟩
    exact k
  intro k
  exact ⟨_,snd_in tr (tr _ (hv h) k),rfl,k⟩

theorem prev_code (h i n a : ι) :
    Expressible (fun _ v => Prev (v h) (v i) (v n) (v a)) := by
  unfold Prev
  apply Expressible.bounded
  apply triple_code

set_option maxHeartbeats 1000000 in
theorem row_code (x f h i n a : ι) :
    Expressible (fun M v => Row M (v x) (v f) (v h) (v i) (v n) (v a)) := by
  unfold Row
  apply Expressible.disj
  · unfold Atom tag eqOp memOp Table Match
    firstOrder
  apply Expressible.disj
  · apply Expressible.bound
    apply Expressible.conj (prev_code _ _ _ _)
    apply code_neg
  apply Expressible.disj
  · apply Expressible.bound
    apply Expressible.bound
    apply Expressible.conj (prev_code _ _ _ _)
    apply Expressible.conj (prev_code _ _ _ _)
    apply code_both
  apply Expressible.bound
  apply Expressible.conj
  · unfold Succ
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (prev_code _ _ _ _)
  apply code_some

theorem derived_code (x f n a : ι) :
    Expressible (fun M v => Derived M (v x) (v f) (v n) (v a)) := by
  unfold Derived Good
  apply Expressible.bound
  apply Expressible.conj
  · iterate 3 apply Expressible.univ
    apply Expressible.impl
    · apply triple_code
    apply row_code
  apply Expressible.bound
  apply triple_code

theorem Row.mono (r : Row M X F H i n A) (s : H ⊆ G) : Row M X F G i n A := by
  have u : ∀ {k T}, Prev H i k T → Prev G i k T :=
    fun ⟨j,h,v⟩ => ⟨_,h,s v⟩
  rcases r with a|⟨_,hb,b,t⟩|⟨_,hb,_,hc,b,c,t⟩|⟨_,hk,d,_,hb,b,t⟩
  · exact .inl a
  · exact .inr (.inl ⟨_,hb,u b,t⟩)
  · exact .inr (.inr (.inl ⟨_,hb,_,hc,u b,u c,t⟩))
  exact .inr (.inr (.inr ⟨_,hk,d,_,hb,u b,t⟩))

theorem Good.add (g : Good M X F H) (m : ModelsZF M) (hh : H ∈ M)
    (hi : i ∈ M) (hn : n ∈ M) (ha : A ∈ M) (r : Row M X F H i n A) :
    Derived M X F n A := by
  refine ⟨_,m.adjoin (m.ordered hi (m.ordered hn ha)) hh,?_,_,hi,mem_insert _ _⟩
  intro j hj k hk T ht e
  suffices Row M X F H j k T from this.mono (fun _ h => mem_insert_of_mem _ h)
  rcases mem_insert_iff.mp e with e|e
  · obtain ⟨rfl,t⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp t
    exact r
  exact g j hj k hk T ht e

theorem atomic (m : ModelsZF M) (hn : n ∈ M) (ha : A ∈ M)
    (a : Atom M X F n A) : Derived M X F n A :=
  Good.add (by intro _ _ _ _ _ _ h; exact (notMem_empty _ h).elim)
    m m.empty m.empty hn ha (.inl a)

theorem join {k : Z} (m : ModelsZF M) (hn : n ∈ M) (ha : A ∈ M)
    (l : Derived M X F k B) (r : Derived M X F k C)
    (step : ∀ H i, Prev H i k B → Prev H i k C → Row M X F H i n A) :
    Derived M X F n A := by
  obtain ⟨H,hh,u,i,hi,t⟩ := l
  obtain ⟨G,hg,v,j,hj,s⟩ := r
  have g : Good M X F (H ∪ G) := by
    intro z hz d hd b hb e
    rcases mem_union.mp e with a|a
    · exact (u _ hz _ hd _ hb a).mono (fun _ k => mem_union.mpr (.inl k))
    exact (v _ hz _ hd _ hb a).mono (fun _ k => mem_union.mpr (.inr k))
  exact g.add m (m.un hh hg) (m.pair _ hi _ hj) hn ha (step _ _
    ⟨i,mem_pair.mpr (.inl rfl),mem_union.mpr (.inl t)⟩
    ⟨j,mem_pair.mpr (.inr rfl),mem_union.mpr (.inr s)⟩)

end
end UniversalDet.Foundations.Construct
