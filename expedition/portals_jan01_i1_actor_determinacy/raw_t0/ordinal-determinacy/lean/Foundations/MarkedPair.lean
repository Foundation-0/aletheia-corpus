import Foundations.SquareCode

/-! A first-order pairing relation on sets of ordinals. The largest
member specifies the grid. This makes the two inputs recoverable
without auxiliary ordinal parameters. -/
namespace UniversalDet.Foundations.Join
noncomputable section
open ZFSet Search.Code Search.Code.Listing
variable {M K F A B T x : Z} {ι : Type}

def Numeral : ℕ → Z → Prop
  | 0, x => ∀ y ∈ x, ¬y = y
  | n+1, x => ∃ y ∈ x, Numeral n y ∧ Succ y x

theorem numeral_iff {n : ℕ} : Numeral n x ↔ natZ n = x := by
  induction n generalizing x with
  | zero =>
    rw [Numeral,show natZ 0 = ∅ by simp [natZ]]
    constructor
    · intro k
      ext z
      exact ⟨fun l => (notMem_empty _ l).elim,fun l => (k z l rfl).elim⟩
    rintro rfl z h
    exact (notMem_empty _ h).elim
  | succ n ih =>
    rw [Numeral]
    constructor
    · rintro ⟨y,_,k,h⟩
      obtain rfl := (ih (x := y)).mp k
      exact (succ_iff _ _).mp h
    rintro rfl
    exact ⟨_,natZ_lt.mpr (Nat.lt_succ_self n),ih.mpr rfl,(succ_iff _ _).mpr rfl⟩

theorem numeral_code (n : ℕ) (x : ι) : Expressible (fun _ v => Numeral n (v x)) := by
  induction n generalizing ι with
  | zero =>
    change Expressible (fun _ v => ∀ y ∈ v x, ¬ y = y)
    apply Expressible.boundedAll
    exact (Expressible.eq none none).neg
  | succ n ih =>
    simp only [Numeral]
    apply Expressible.bounded
    apply Expressible.conj (ih _)
    unfold Succ
    firstOrder

def Mark (T K : Z) :=
  OrdinalTest K ∧ K ∈ T ∧ ∀ i ∈ T, i = K ∨ i ∈ K

theorem mark_unique {L : Z} (t : Mark T K) (u : Mark T L) : K = L := by
  rcases t.2.2 _ u.2.1 with e|h
  · exact e.symm
  rcases u.2.2 _ t.2.1 with e|k
  · exact e
  exact (mem_irrefl _ ((ordinal_iff.mp t.1).isTransitive _ h k)).elim

def Column (K F T n A : Z) :=
  (∀ x ∈ A, x ∈ K) ∧ ∀ x ∈ K, x ∈ A ↔ Read F T n x

def Split (M T A B : Z) :=
  ∃ K ∈ T, Mark T K ∧ ∃ F ∈ M, Grid M K F ∧
    ∃ z ∈ K, Numeral 0 z ∧ ∃ o ∈ K, Numeral 1 o ∧ Column K F T z A ∧ Column K F T o B

theorem column_code (k f t n a : ι) :
    Expressible (fun _ v => Column (v k) (v f) (v t) (v n) (v a)) := by
  unfold Column
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.iff
  · firstOrder
  apply read_code

theorem split_code (t a b : ι) :
    Expressible (fun W v => Split W (v t) (v a) (v b)) := by
  unfold Split
  apply Expressible.bounded
  apply Expressible.conj
  · unfold Mark OrdinalTest
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (grid_code _ _)
  apply Expressible.bounded
  apply Expressible.conj (numeral_code _ _)
  apply Expressible.bounded
  apply Expressible.conj (numeral_code _ _)
  apply Expressible.conj <;> apply column_code

theorem Column.unique {n : Z} (h : Column K F T n A) (k : Column K F T n B) : A = B := by
  ext x
  exact ⟨fun u => (k.2 x (h.1 x u)).mpr ((h.2 x (h.1 x u)).mp u),
    fun u => (h.2 x (k.1 x u)).mpr ((k.2 x (k.1 x u)).mp u)⟩

theorem Split.unique {A' B' : Z} (m : ModelsZF M) (ht : T ∈ M)
    (s : Split M T A B) (r : Split M T A' B') : A = A' ∧ B = B' := by
  obtain ⟨K,hk,l,F,_,g,z,_,u,o,_,v,a,b⟩ := s
  obtain ⟨L,_,k,G,_,f,y,_,i,x,_,j,c,d⟩ := r
  obtain rfl := mark_unique l k
  have h := m.trans _ ht hk
  obtain rfl := canonical (ordinal_iff.mp l.1) ((grid_iff m h).mp g) ((grid_iff m h).mp f)
  obtain rfl := (numeral_iff.mp u).symm.trans (numeral_iff.mp i)
  obtain rfl := (numeral_iff.mp v).symm.trans (numeral_iff.mp j)
  exact ⟨a.unique c,b.unique d⟩

theorem Split.lower (s : Split M T A B) : A.rank < T.rank ∧ B.rank < T.rank := by
  obtain ⟨K,hk,_,_,_,_,_,_,_,_,_,_,a,b⟩ := s
  exact ⟨(rank_mono (show A ⊆ K from fun {_} => a.1 _)).trans_lt (rank_lt_of_mem hk),
    (rank_mono (show B ⊆ K from fun {_} => b.1 _)).trans_lt (rank_lt_of_mem hk)⟩

end
end UniversalDet.Foundations.Join
