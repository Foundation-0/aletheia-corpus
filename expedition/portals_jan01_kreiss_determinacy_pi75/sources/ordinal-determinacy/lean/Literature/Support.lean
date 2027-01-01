import Literature.Compress

/-! Transport the actual product test from the small ordinal supports
of two measures. The two injections and the measures may differ. -/
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Reduction


theorem image_emb (m : ModelsZF D) (ha : A ∈ D) (hb : B ∈ D) (ne : A.Nonempty)
    (h : Emb D A B) : ImageOf D B A := by
  obtain ⟨f,a,u,l⟩ := h.lists m ha hb
  obtain ⟨x,b⟩ := ne
  have c := pad_func (I := B) u b
  refine ⟨_,pad_mem m hb ha a b,c,?_⟩
  intro y hy
  obtain ⟨z,k,v⟩ := l y hy
  exact ⟨_,k,ev_eq (isFunc_iff.mp c).2.1 (pad_keeps k hy v)⟩

theorem small_order (m : ModelsZF D) (theta : Theta D K)
    (hi : I ∈ D) (ord : I.IsOrdinal) (ha : A ∈ D) (s : A ⊆ I)
    (a : ImageOf D (Cantor D) A) : ∃ b ∈ K, Emb D A b := by
  let w := pick m hi ord s
  obtain ⟨b,hb,o,F,t,l,r,g⟩ := portion m ha w
  have bk : b ∈ K := by
    by_contra no
    have e := (show Emb D b A from ⟨_,t,l,r⟩).down ((o.notMem_iff_subset theta.2.1).mp no)
    exact theta.2.2.2.1 (a.comp m (cantor_mem m) (image_emb m theta.1 ha theta.2.2.1 e))
  have ow := w.member
  have h : Fn D (position D b w.graph A) := by
    unfold position Listing.Index Listing.Portion Listing.OrdinalTest Listing.Unused
    zf
  have q (x : Z) (hx : x ∈ A) :
      position D b w.graph A x ∈ b ∧ Listing.Index D A w.graph (position D b w.graph A x) x := by
    obtain ⟨i,t,y⟩ := g _ hx
    have e : position D b w.graph A x = i :=
      singleton_union t fun _ _ => ⟨fun k => Listing.index_unique w k y,by rintro rfl; exact y⟩
    rw [e]
    exact ⟨t,y⟩
  refine ⟨_,bk,emb_of_fn m ha h (fun _ u => (q _ u).1) ?_⟩
  intro x e y d u
  have v := (q x e).2
  rw [u] at v
  exact Listing.value_unique w v (q y d).2

def Carried (D U : Z) := ∃ A ∈ U, ImageOf D (Cantor D) A

theorem carried_iff (m : ModelsZF D) (t : Theta D K) (o : I.IsOrdinal) (u : IsMeasure D I U) :
    Carried D U ↔ ∃ b ∈ K, Fits D I U b := by
  constructor
  · rintro ⟨A,h,i⟩
    obtain ⟨b,r,e⟩ := small_order m t (dom u) o (u.parts h).1 (u.parts h).2 i
    exact ⟨_,r,_,h,(u.parts h).2,e⟩
  rintro ⟨b,r,A,h,_,e⟩
  have y := u.nonempty h
  have z : b.Nonempty := by
    obtain ⟨x,w⟩ := y
    obtain ⟨_,_,f,_⟩ := e
    exact ⟨_,f _ w⟩
  exact ⟨_,h,(t.2.2.2.2 b r z).comp m (cantor_mem m)
    (image_emb m (u.parts h).1 (m.trans _ t.1 r) y e)⟩

theorem wider (h : Fits D I U A) (l : A ⊆ B) : Fits D I U B := by
  obtain ⟨X,a,s,F,b,c,d⟩ := h
  exact ⟨_,a,s,_,b,fun _ e => l (c _ e),d⟩

theorem from_below (m : ModelsZF D) (t : Theta D K) (o : I.IsOrdinal) (p : J.IsOrdinal)
    (u : IsMeasure D I U) (v : IsMeasure D J V) (c : Carried D U) (d : Carried D V)
    (below : ∀ b ∈ K, TA.Square.UAAt D b) :
    ProductTest D I J U V := by
  obtain ⟨a,x,s⟩ := (carried_iff m t o u).mp c
  obtain ⟨b,y,l⟩ := (carried_iff m t p v).mp d
  have z : a ∪ b ∈ K := by
    rcases Game.either_union (t.2.1.mem x) (t.2.1.mem y) with e|e <;> rwa [e]
  have h := m.trans _ t.1 z
  obtain ⟨f,g,q⟩ := compress m u (wider s (B := a ∪ b) fun _ e => mem_union.mpr (.inl e))
  obtain ⟨r,w,e⟩ := compress m v (wider l (B := a ∪ b) fun _ e => mem_union.mpr (.inr e))
  have u' := push_measure m u h q.code (.of_all u q.small)
  have v' := push_measure m v h e.code (.of_all v e.small)
  exact lift m u v h q e ((square_iff m u' v').mp ((ua_at_iff m h).mp (below _ z) _ _ u' v'))

/-- The final step in 4.19, exposing both separate mathematical obligations. -/
theorem global (m : ModelsZF D) (t : Theta D K)
    (below : ∀ b ∈ K, TA.Square.UAAt D b)
    (size : ∀ I ∈ D, I.IsOrdinal → ∀ U, IsMeasure D I U → Carried D U) :
    ∀ I ∈ D, I.IsOrdinal → ∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V :=
  fun I a o U V u v => from_below m t o o u v (size I a o U u) (size I a o V v) below

end Reduction

end
end UniversalDet.Literature
