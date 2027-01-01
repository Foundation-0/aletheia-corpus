import UniversalDet.IterationDC

/-!
# Sets of legal partial histories

A partial history need not come with a chosen length. Each answer
must have a complete legal preceding history inside the graph. This
presentation is stable under unions of chains, including chains with
no specified bound on the lengths reached.
-/
namespace UniversalDet.Limit.Runs
noncomputable section
open ZFSet Iteration

variable {M K X R F I H U Y z i : Z}

def Legal (M K X R F : Z) : Prop :=
  UniqueValues F ∧ ∀ i ∈ K, ∀ y ∈ X, pair i y ∈ F →
    ∃ f ∈ M, IsFunc i X f ∧ (∀ e ∈ f, e ∈ F) ∧ pair f y ∈ R

def pool (M K X R : Z) := (histories M K X).sep (Legal M K X R)

theorem pool_mem (m : ModelsZF M) (hk : K ∈ M) (hx : X ∈ M) (hr : R ∈ M) :
    pool M K X R ∈ M := by
  have code : Expressible (fun W (v : Option (Fin 3) → Z) =>
      Legal W (v (some 0)) (v (some 1)) (v (some 2)) (v none)) := by
    unfold Legal
    apply Expressible.conj
    · exact ⟨Form.uniqueValues none,fun _ t S v hv => Form.sat_unique t S v none (hv none)⟩
    firstOrder
  exact code.sep m (histories_mem m hk hx) ![K,X,R] (by
    intro j; fin_cases j; exact hk; exact hx; exact hr)

theorem mem_pool : F ∈ pool M K X R ↔ F ⊆ prod K X ∧ F ∈ M ∧ Legal M K X R F := by
  rw [pool,mem_sep,histories,mem_inter,mem_powerset,and_assoc]

theorem empty_pool (m : ModelsZF M) : (∅ : Z) ∈ pool M K X R := by
  refine mem_pool.mpr ⟨fun _ h => False.elim (notMem_empty _ h),m.empty,?_,?_⟩
  · exact fun {_ _ _} h => False.elim (notMem_empty _ h)
  · exact fun _ _ _ _ h => False.elim (notMem_empty _ h)

theorem take_eq (u : UniqueValues F) (h : IsFunc I X U) (sub : U ⊆ F) :
    takeBelow I F = U := by
  ext e
  constructor
  · intro he
    unfold takeBelow filterPairs at he
    obtain ⟨he,i,y,rfl,hi⟩ := mem_sep.mp he
    obtain ⟨z,hz,_⟩ := h.2 i hi
    rw [u he (sub hz)]
    exact hz
  · intro he
    obtain ⟨_,hi,_,_,rfl⟩ := mem_prod.mp (h.1 he)
    exact take_pair.mpr ⟨sub he,hi⟩

theorem complete (h : F ∈ pool M K X R)
    (all : ∀ i ∈ K, ∃ y ∈ X, pair i y ∈ F) :
    F ∈ M ∧ IsFunc K X F ∧
      ∀ i ∈ K, ∀ y, pair i y ∈ F → pair (takeBelow i F) y ∈ R := by
  obtain ⟨sub,mem,u,w⟩ := mem_pool.mp h
  refine ⟨mem,⟨sub,?_⟩,?_⟩
  · intro i hi
    obtain ⟨y,_,hy⟩ := all i hi
    exact ⟨y,hy,fun _ hz => u hz hy⟩
  · intro i hi y hy
    obtain ⟨f,_,ff,k,a⟩ := w i hi y (pair_mem_prod.mp (sub hy)).2 hy
    rwa [take_eq u ff k]

def join (I Y H : Z) :=
  (⋃₀ Y).sep fun p => ∃ i ∈ I, ∃ F ∈ Y, pair i F ∈ H ∧ p ∈ F

theorem join_mem (m : ModelsZF M) (hi : I ∈ M) (hy : Y ∈ M) (hh : H ∈ M) :
    join I Y H ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), ∃ F ∈ v (some 1), pair i F ∈ v (some 2) ∧ v none ∈ F) := by
    firstOrder
  exact c.sep m (m.union _ hy) ![I,Y,H] (by
    intro j; fin_cases j; exact hi; exact hy; exact hh)

theorem in_join : z ∈ join I Y H ↔ ∃ i ∈ I, ∃ F ∈ Y, pair i F ∈ H ∧ z ∈ F :=
  ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨by
    obtain ⟨_,_,_,ha,_,hz⟩ := h
    exact mem_sUnion_of_mem hz ha,h⟩⟩

theorem in_sub (hi : i ∈ I) (hf : F ∈ Y) (he : pair i F ∈ H) :
    F ⊆ join I Y H := fun _ h => in_join.mpr ⟨_,hi,_,hf,he,h⟩

def Chain (I Y H : Z) :=
  ∀ j ∈ I, ∀ U ∈ Y, pair j U ∈ H → ∀ i ∈ j, ∀ F ∈ Y, pair i F ∈ H → F ⊆ U

theorem join_pool (m : ModelsZF M) (hi : I ∈ M) (ord : I.IsOrdinal)
    (hy : pool M K X R ∈ M) (hh : H ∈ M) (fn : IsFunc I (pool M K X R) H)
    (coh : Chain I (pool M K X R) H) :
    join I (pool M K X R) H ∈ pool M K X R := by
  refine mem_pool.mpr ⟨?_,join_mem m hi hy hh,?_,?_⟩
  · intro p hp
    obtain ⟨_,_,F,hF,_,a⟩ := in_join.mp hp
    exact (mem_pool.mp hF).1 a
  · intro k x y hx hy'
    obtain ⟨i,ii,F,hF,u,a⟩ := in_join.mp hx
    obtain ⟨j,ij,G,hG,v,b⟩ := in_join.mp hy'
    rcases (ord.mem ii).mem_trichotomous (ord.mem ij) with t|t|t
    · exact (mem_pool.mp hG).2.2.1 (coh j ij G hG v i t F hF u a) b
    · subst j
      obtain rfl := isFunc_unique fn u v
      exact (mem_pool.mp hF).2.2.1 a b
    · exact (mem_pool.mp hF).2.2.1 a (coh i ii F hF u j t G hG v b)
  · intro k hk x hx hp
    obtain ⟨i,ii,F,hF,u,a⟩ := in_join.mp hp
    obtain ⟨f,hf,g,s,r⟩ := (mem_pool.mp hF).2.2.2 k hk x hx a
    exact ⟨f,hf,g,fun _ h => in_sub ii hF u (s _ h),r⟩

end
end UniversalDet.Limit.Runs
