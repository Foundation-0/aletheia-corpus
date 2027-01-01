import Literature.CutResult
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Heights
variable {h l n p q r u v c d e T : Z}


theorem minimum (o : K.IsOrdinal) (s : A ⊆ K) (h : A.Nonempty) :
    firstIn A ∈ A ∧ ∀ a ∈ A, firstIn A ⊆ a := by
  obtain ⟨x,hx,k⟩ := ZFSet.mem_wf.has_min {z | z ∈ A} h
  have e : firstIn A = x := by
    apply singleton_union hx
    intro y hy
    rcases (o.mem (s hy)).mem_trichotomous (o.mem (s hx)) with b|b|b
    · exact (k y hy b).elim
    · subst y
      exact iff_of_true (fun z b c => k z c b) rfl
    · exact ⟨fun t => (t x b hx).elim,fun q => (mem_irrefl _ (q ▸ b)).elim⟩
  rw [e]
  exact ⟨hx,fun a t => ((o.mem (s t)).notMem_iff_subset (o.mem (s hx))).mp (k a t)⟩

def Node (D x i : Z) := num D i i ∈ x
def Child (D x i u : Z) := Node D x u ∧ u ≠ i ∧ num D u i ∈ x

def Ranks (D x a : Z) (f : Z → Z) := ∀ i ∈ omegaZ, Node D x i →
  f i ∈ a ∧ ∀ u ∈ omegaZ, Child D x i u → f u ∈ f i

def boundedBy (D x a : Z) := ∃ F ∈ D, Ranks D x a (ev F)

def allowed (D K x : Z) := ({K} : Z) ∪ (K.sep fun a => boundedBy D x a)
def height (D K x : Z) := firstIn (allowed D K x)

theorem height_fn (m : ModelsZF D) (k : K ∈ D) : Fn D (height D K) := by
  have z := m.empty
  have w := m.omega_mem
  have n := table_mem m
  unfold height firstIn allowed boundedBy Ranks Child Node num
  model

theorem allowed_sub : allowed D K x ⊆ insert K K := by
  intro i e
  exact mem_insert_iff.mpr ((mem_union.mp e).imp mem_singleton.mp fun h => (mem_sep.mp h).1)

theorem best (o : K.IsOrdinal) :
    height D K x ∈ allowed D K x ∧ ∀ a ∈ allowed D K x, height D K x ⊆ a :=
  minimum (isOrdinal_succ o) allowed_sub ⟨K,mem_union.mpr (.inl (mem_singleton.mpr rfl))⟩

theorem height_le (o : K.IsOrdinal) : height D K x ⊆ K :=
  (best o).2 _ (mem_union.mpr (.inl (mem_singleton.mpr rfl)))

theorem height_ord (o : K.IsOrdinal) : (height D K x).IsOrdinal :=
  (isOrdinal_succ o).mem (allowed_sub (best o).1)

theorem bound (o : K.IsOrdinal) (h : height D K x ∈ K) :
    boundedBy D x (height D K x) := by
  have e := mem_union.mp (best (D := D) (x := x) o).1
  exact (mem_sep.mp (e.resolve_left fun q => mem_irrefl K ((congrArg (· ∈ K) (mem_singleton.mp q)).mp h))).2

theorem below (m : ModelsZF D) (o : K.IsOrdinal) (h : a ∈ K)
    {f : Z → Z} (t : Fn D f) (r : Ranks D x a f) : height D K x ⊆ a := by
  refine (best o).2 _ (mem_union.mpr (.inr (mem_sep.mpr ⟨h,_,graph_mem m m.omega_mem t,?_⟩)))
  intro i p q
  rw [ev_graph p]
  exact ⟨(r i p q).1, fun u d e => by rw [ev_graph d]; exact (r i p q).2 u d e⟩

end Heights
end
end UniversalDet.Literature
