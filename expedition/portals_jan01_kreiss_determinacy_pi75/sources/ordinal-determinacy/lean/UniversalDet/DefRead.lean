import UniversalDet.DefBinder

/-! Specialize the last free slot after fixing an arbitrary finite
tuple of ordinal parameters. -/
namespace UniversalDet.OrdinalDefinition
noncomputable section
open ZFSet
variable {W X x y p i : Z} {n : ℕ}

theorem add (m : ModelsZF W) (hi : Generated W i) (hy : Generated W y) (hp : Generated W p) :
    Generated W (insert (pair i y) p) := by
  have mem := m.adjoin (m.ordered (hi.mem m) (hy.mem m)) (hp.mem m)
  refine combine m hi hy hp hp mem (.inl (.inl (.inr ⟨?_,?_⟩)))
  · exact fun _ _ => mem_insert_iff
  intro a ha h
  ext z
  constructor
  · intro k
    exact mem_insert_iff.mpr ((h _ (m.trans _ ha k)).mp k)
  exact fun k => (h _ (m.trans _ mem k)).mpr (mem_insert_iff.mp k)

theorem params (m : ModelsZF W) (v : Fin n → Z) (hv : InModel X v)
    (h : X ⊆ W) (ho : ∀ i, (v i).IsOrdinal) :
    ∃ t, Generated W t ∧ IsFunc (natZ n) X t ∧ Fits Fin.val v t := by
  induction n with
  | zero =>
    have z : natZ 0 = ∅ := by simp [natZ]
    refine ⟨∅,z ▸ nat m 0,?_,fun i => i.elim0⟩
    rw [z]
    exact ⟨fun _ k => (notMem_empty _ k).elim,fun _ k => (notMem_empty _ k).elim⟩
  | succ n ih =>
    obtain ⟨t,ht,k,fit⟩ := ih (v ∘ Fin.castSucc) (fun i => hv _) (fun i => ho _)
    have u := hv (Fin.last n)
    refine ⟨_,add m (nat m n) (term_ord m (h u) (ho _)) ht,extend k u,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => exact mem_insert _ _
    | cast j => exact mem_insert_of_mem _ (fit j)

theorem read (m : ModelsZF W) (hx : Generated W X) (v : Fin n → Z)
    (hv : InModel X v) (ho : ∀ i, (v i).IsOrdinal) (xv : x ∈ X)
    (φ : Form (Option (Fin n))) (uniq : ∀ y ∈ X, Holds X φ (bindVar y v) ↔ y = x) :
    Generated W x := by
  have sub := m.trans _ (hx.mem m)
  obtain ⟨t,ht,k,fit⟩ := params m v hv sub ho
  let f := fun i => Option.elim i n (Fin.val : Fin n → ℕ)
  obtain ⟨A,ha,fn,h⟩ := interpret m hx φ f (n+1) (by
    rintro (_|i)
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt i.isLt)
  have hq := m.adjoin (m.ordered (natZ_mem m n) (sub xv)) (ht.mem m)
  have e : Fits f (bindVar x v) (insert (pair (natZ n) x) t) := by
    rintro (_|i)
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (fit i)
  have hit := (h _ hq (extend k xv) _ e).mpr ((uniq x xv).mpr rfl)
  refine combine m ha ht (nat m n) ht (sub xv)
    (.inr (.inr (.inr ⟨⟨_,hit,fun _ l => mem_insert_of_mem _ l,mem_insert _ _⟩,?_⟩)))
  rintro y _ ⟨p,hp,u,hy⟩
  have py := (pair_mem_prod.mp ((fn _ hp).1 hy)).2
  have ey : Fits f (bindVar y v) p := by
    rintro (_|i)
    · exact hy
    exact u _ (fit i)
  exact (uniq _ py).mp ((h _ (m.trans _ (ha.mem m) hp) (fn _ hp) _ ey).mp hp)

end
end UniversalDet.OrdinalDefinition
