import Coding.Selection

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000

/-- An arbitrary partial real family indexed by an internal ordinal suffices. -/
def Covers (D : Z) :=
  ∀ X ∈ D, ∃ I ∈ D, I.IsOrdinal ∧ ∃ F ∈ D,
    ∀ x ∈ X, ∃ i ∈ I, ∃ y ∈ Cantor D, ev (ev F i) y = x

def candidate (D F i A : Z) :=
  ∀ x ∈ A, ∃ y ∈ Cantor D, ∃ z ∈ Cantor D, ev (ev (ev F i) y) z = x

def index (D I F A : Z) := firstIn (I.sep fun i => candidate D F i A)

theorem index_fn (m : ModelsZF D) (h : I ∈ D) (q : F ∈ D) :
    Fn D (index D I F) := by
  have b := cantor_mem m
  unfold index firstIn candidate
  model

/-- Take the least index whose two-real evaluations cover the target.
The individual witness reals need not be chosen simultaneously. -/
theorem simultaneous (m : ModelsZF D) (t : Theta D K) (c : Covers D) :
    ∃ I ∈ D, ∃ F ∈ D, ∀ A ∈ K, A.Nonempty → candidate D F (index D I F A) A := by
  obtain ⟨I,h,o,F,q,l⟩ := c _ (m.power _ (m.product (cantor_mem m) t.1))
  refine ⟨I,h,F,q,?_⟩
  intro A a n
  obtain ⟨U,b,u,s⟩ := t.2.2.2.2 _ a n
  have k : U ∈ powers D (prod (Cantor D) K) := by
    refine mem_powers.mpr ⟨b,?_⟩
    intro p e
    obtain ⟨v,d,w,f,rfl⟩ := mem_prod.mp (u.1 e)
    exact pair_mem_prod.mpr ⟨d,t.2.1.mem_trans f a⟩
  obtain ⟨i,j,y,g,rfl⟩ := l U k
  have d : candidate D F i A := by
    intro x z
    obtain ⟨w,e,v⟩ := s x z
    exact ⟨_,g,_,e,v⟩
  exact (mem_sep.mp (minimum (A := I.sep fun i => candidate D F i A)
    o sep_subset ⟨_,mem_sep.mpr ⟨j,d⟩⟩)).2

def candidateRead (D I F G H p : Z) :=
  ev (ev (ev F (index D I F (ev G (ev H (col D (natZ 0) p)))))
    (col D (natZ 1) p)) (col D (natZ 2) p)

theorem read_fn (m : ModelsZF D) (h : I ∈ D) (q : F ∈ D) (a : G ∈ D) (b : H ∈ D) :
    Fn D (candidateRead D I F G H) := by
  have u := index_fn m h q
  have v := col_fn m (natZ_mem m 0)
  have l := col_fn m (natZ_mem m 1)
  have r := col_fn m (natZ_mem m 2)
  unfold candidateRead
  generalize index D I F = f at u ⊢
  generalize col D (natZ 0) = g at v ⊢
  generalize col D (natZ 1) = k at l ⊢
  generalize col D (natZ 2) = j at r ⊢
  model

end
end VerificationMaster.Coding
