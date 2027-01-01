import UniversalDet.LimitRuns

/-!
# Advancing a partial history through a specified index

An earlier choice of answers can be replayed unconditionally up to the
length already reached. At every uncovered index the next answer is
chosen by the original rule. One extra application of totality gives
the answer at the target index.
-/
namespace UniversalDet.Limit.Runs
noncomputable section
open ZFSet Iteration

variable {M K X R F I U : Z} {κ α : Ord}

def Total (M K X R : Z) : Prop :=
  ∀ i ∈ K, ∀ f ∈ M, IsFunc i X f → ∃ y ∈ X, pair f y ∈ R

def replay (M I X R F : Z) :=
  filterPairs (prod (histories M I X) X) fun f y =>
    ∃ i ∈ I, IsFunc i X f ∧
      (pair i y ∈ F ∨ ((¬ ∃ z ∈ X, pair i z ∈ F) ∧ pair f y ∈ R))

theorem replay_mem (m : ModelsZF M) (hi : I ∈ M)
    (hx : X ∈ M) (hr : R ∈ M) (hf : F ∈ M) : replay M I X R F ∈ M := by
  let v := ![I,X,R,F]
  have hv : InModel M v := by
    intro j; fin_cases j; exact hi; exact hx; exact hr; exact hf
  let k := fun j : Fin 4 => some (some (some j))
  have c : Expressible (fun _ (u : Option (Option (Option (Fin 4))) → Z) =>
      ∃ i ∈ u (k 0), IsFunc i (u (k 1)) (u (some none)) ∧
        (pair i (u none) ∈ u (k 3) ∨ ((¬ ∃ z ∈ u (k 1), pair i z ∈ u (k 3)) ∧
          pair (u (some none)) (u none) ∈ u (k 2)))) := by firstOrder
  obtain ⟨p,hp⟩ := c
  have bound := m.product (histories_mem m hi hx) hx
  apply m.filter bound _ v hv p
  intro f a y b z d
  exact hp M m.trans (fun _ => False) (bindVar y (bindVar f (bindVar z v)))
    (((hv.cons (m.trans _ bound d)).cons a).cons b)

theorem replay_total (tot : Total M K X R) (sub : I ⊆ K) (tr : I.IsTransitive) :
    Total M I X (replay M I X R F) := by
  intro i hi f hf ff
  have h := in_histories (tr _ hi) hf ff
  by_cases k : ∃ z ∈ X, pair i z ∈ F
  · obtain ⟨y,hy,hy'⟩ := k
    exact ⟨y,hy,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,hy⟩,i,hi,ff,.inl hy'⟩⟩
  · obtain ⟨y,hy,hy'⟩ := tot i (sub hi) f hf ff
    exact ⟨y,hy,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,hy⟩,i,hi,ff,.inr ⟨k,hy'⟩⟩⟩

theorem append (m : ModelsZF M) (hi : I ∈ K) (him : I ∈ M) (hx : X ∈ M)
    (hu : U ∈ M) (h : U ∈ pool M K X R) (fn : IsFunc I X U) (tot : Total M K X R) :
    ∃ G ∈ pool M K X R, U ⊆ G ∧ ∃ y ∈ X, pair I y ∈ G := by
  obtain ⟨y,hy,hy'⟩ := tot I hi U hu fn
  have sub : U ⊆ insert (pair I y) U := fun _ k => mem_insert_iff.mpr (.inr k)
  have atI := show pair I y ∈ insert (pair I y) U from mem_insert_iff.mpr (.inl rfl)
  have hm : insert (pair I y) U ∈ M := by
    rw [insert_eq]
    have ha := m.ordered him (m.trans _ hx hy)
    exact m.un (by simpa only [pair_eq_singleton] using m.pair _ ha _ ha) hu
  obtain ⟨s,_,u,w⟩ := mem_pool.mp h
  refine ⟨_,mem_pool.mpr ⟨?_,hm,?_,?_⟩,sub,y,hy,atI⟩
  · intro p hp
    rcases mem_insert_iff.mp hp with rfl|k
    · exact pair_mem_prod.mpr ⟨hi,hy⟩
    · exact s k
  · intro i x z a' b'
    rcases mem_insert_iff.mp a' with a|a <;> rcases mem_insert_iff.mp b' with b|b
    · exact (pair_inj.mp (a.trans b.symm)).2
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp a
      exact False.elim (ZFSet.mem_irrefl _ (pair_mem_prod.mp (fn.1 b)).1)
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp b
      exact False.elim (ZFSet.mem_irrefl _ (pair_mem_prod.mp (fn.1 a)).1)
    · exact u a b
  · intro j hj z hz p
    rcases mem_insert_iff.mp p with p|p
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp p
      exact ⟨U,hu,fn,fun _ k => sub k,hy'⟩
    · obtain ⟨f,a,b,c,d⟩ := w _ hj _ hz p
      exact ⟨f,a,b,fun _ k => sub (c _ k),d⟩

theorem advance (m : ModelsZF M) (hk : K ∈ M) (ord : K.IsOrdinal)
    (hx : X ∈ M) (hr : R ∈ M) (tot : Total M K X R)
    (h : F ∈ pool M K X R) (hi : α.toZFSet ∈ K) (dc : HistoryDC M α) :
    ∃ G ∈ pool M K X R, F ⊆ G ∧ ∃ y ∈ X, pair α.toZFSet y ∈ G := by
  let I := α.toZFSet
  have him := m.trans _ hk hi
  have tr := (isOrdinal_toZFSet α).isTransitive
  have sub : I ⊆ K := ord.isTransitive _ hi
  by_cases old : ∃ y ∈ X, pair I y ∈ F
  · exact ⟨F,h,fun _ a => a,old⟩
  obtain ⟨s,hF,uniq,w⟩ := mem_pool.mp h
  obtain ⟨U,hu,fn,step⟩ := dc X hx _ (replay_mem m him hx hr hF)
    (replay_total tot sub tr)
  have r (i) (h' : i ∈ I) (y) (hy : pair i y ∈ U) :
      pair i y ∈ F ∨ ((¬ ∃ z ∈ X, pair i z ∈ F) ∧ pair (takeBelow i U) y ∈ R) := by
    obtain ⟨_,j,_,g,t⟩ := pair_filterPairs.mp (step i h' y hy)
    obtain rfl := equal_length (take_function fn (tr _ h')) g
    exact t
  have inc : F ⊆ U := by
    intro p hp
    obtain ⟨i,ik,y,yx,rfl⟩ := mem_prod.mp (s hp)
    have ii : i ∈ I := by
      rcases (ord.mem ik).mem_trichotomous (ord.mem hi) with a|a|a
      · exact a
      · subst i
        exact (old ⟨y,yx,hp⟩).elim
      · obtain ⟨f,_,ff,k,_⟩ := w _ ik _ yx hp
        obtain ⟨z,hz,_⟩ := ff.2 _ a
        exact (old ⟨z,(pair_mem_prod.mp (ff.1 hz)).2,k _ hz⟩).elim
    obtain ⟨z,hz,_⟩ := fn.2 _ ii
    rcases r _ ii _ hz with e|e
    · rw [uniq hp e]
      exact hz
    · exact (e.1 ⟨y,yx,hp⟩).elim
  have hu' : U ∈ pool M K X R := by
    refine mem_pool.mpr ⟨?_,hu,isFunc_unique fn,?_⟩
    · intro p hp
      obtain ⟨i,a,y,b,rfl⟩ := mem_prod.mp (fn.1 hp)
      exact pair_mem_prod.mpr ⟨sub a,b⟩
    · intro i ik y yx p
      have ii := (pair_mem_prod.mp (fn.1 p)).1
      rcases r _ ii _ p with e|e
      · obtain ⟨f,a,b,c,d⟩ := w _ ik _ yx e
        exact ⟨f,a,b,fun _ k => inc (c _ k),d⟩
      · exact ⟨_,take_mem m (m.trans _ him ii) hu,take_function fn (tr _ ii),
          fun _ a => by unfold takeBelow filterPairs at a; exact (mem_sep.mp a).1,e.2⟩
  obtain ⟨G,hG,k,hit⟩ := append m hi him hx hu hu' fn tot
  exact ⟨G,hG,fun _ a => k (inc a),hit⟩

end
end UniversalDet.Limit.Runs
