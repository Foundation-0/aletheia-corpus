import MLCohen

/-! Tests inside an extension for a generic over a ground using
    just a set of dense sets, and for the value of an arbitrary raw name. -/
namespace UniversalDet.MitchellChoice.Reread
noncomputable section
open ZFSet Forcing Iteration TA Search.Code
variable {M W D P R p G H g t X Y : Z}

def Value (W G t X : Z) :=
  ∃ A ∈ W, ∃ J ∈ W, (∀ x ∈ A, ∀ y ∈ x, y ∈ A) ∧
    t ∈ A ∧ X ∈ A ∧ pair t X ∈ J ∧ PartialVal A A G J

theorem value_code {α : Type} (g t x : α) :
    Expressible (fun W v => Value W (v g) (v t) (v x)) := by
  unfold Value PartialVal
  firstOrder

theorem value_iff (w : ModelsZF W) (hg : G ∈ W) (ht : t ∈ W) :
    Value W G t X ↔ val G t = X := by
  constructor
  · rintro ⟨A,_,J,_,a,h,k,b,c⟩
    have u : A.IsTransitive := fun _ s => a _ s
    exact (c.correct u u h k b).symm
  rintro rfl
  let A := rankIn W (t.rank+1)
  have z := w.rankOrdinal ht
  have a : A ∈ W := w.rank_mem (by rw [Ordinal.toZFSet_add_one]; exact w.adjoin z z)
  have u : A.IsTransitive := rankIn_trans w.trans _
  have f : ∀ s ∈ A, val G s ∈ A := by
    intro s h
    obtain ⟨x,y⟩ := rankIn_iff.mp h
    exact rankIn_iff.mpr ⟨val_mem w hg x,(val_rank G s).trans_lt y⟩
  have k : t ∈ A := rankIn_iff.mpr ⟨ht,Order.lt_succ _⟩
  refine ⟨_,a,_,valuation_graph w u u a a hg f,fun _ h _ e => u _ h e,k,f _ k,
    pair_graphOn.mpr ⟨k,rfl⟩,?_⟩
  intro s hs x _ he
  obtain rfl := (pair_graphOn.mp he).2
  constructor
  · intro y hy q hq r
    exact ⟨_,mem_val.mpr ⟨y,q,hq,r,rfl⟩,pair_graphOn.mpr ⟨hy,rfl⟩⟩
  intro y hy
  obtain ⟨l,hl,q,hq,r,rfl⟩ := (mem_val_ground u hs).mp hy
  exact ⟨_,hl,q,hq,r,pair_graphOn.mpr ⟨hl,rfl⟩⟩

def Meets (P R Y G : Z) :=
  (∃ p ∈ P, p ∈ G) ∧ (∀ p ∈ G, p ∈ P) ∧
  (∀ p ∈ G, ∀ q ∈ P, pair p q ∈ R → q ∈ G) ∧
  (∀ p ∈ G, ∀ q ∈ G, ∃ t ∈ G, pair t p ∈ R ∧ pair t q ∈ R) ∧
  (∀ A ∈ Y, (∀ q ∈ A, q ∈ P) → (∀ q ∈ P, ∃ p ∈ A, pair p q ∈ R) →
    (∀ q ∈ A, ∀ p ∈ P, pair p q ∈ R → p ∈ A) → ∃ p ∈ G, p ∈ A)

theorem meets_code {α : Type} (p r y g : α) :
    Expressible (fun _ v => Meets (v p) (v r) (v y) (v g)) := by
  unfold Meets
  firstOrder

theorem meets_iff : Meets P R (powers D P) G ↔ Generic D P R G := by
  constructor
  · rintro ⟨⟨p,_,b⟩,c,u,k,a⟩
    exact ⟨⟨p,b⟩,c,u,k,fun B h d => a B (mem_powers.mpr ⟨h,fun _ e => d.1 _ e⟩)
      d.1 d.2.1 d.2.2⟩
  intro e
  obtain ⟨p,hp⟩ := e.nonempty
  exact ⟨⟨p,e.cond _ hp,hp⟩,e.cond,e.upward,e.directed,fun A h j k l =>
    e.meet _ (mem_powers.mp h).1 ⟨j,k,l⟩⟩

theorem finite_test {α β : Type} [Fintype α] {Q : α → Z → (β → Z) → Prop}
    (c : ∀ i, Expressible (Q i)) : Expressible (fun W v => ∀ i, Q i W v) := by
  classical
  have aux (s : Finset α) : Expressible (fun W v => ∀ i ∈ s, Q i W v) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, false_implies, implies_true]
      exact ⟨.all (.eq none none),by intro W _ _ _ _; simp [Form.sat_all]; exact fun _ _ => rfl⟩
    | @insert i s _ ih =>
      simp only [Finset.forall_mem_insert]
      exact (c i).conj ih
  simpa only [Finset.mem_univ,true_implies] using aux Finset.univ

/-- One set of names suffices to sweep out the entire power set of P
    in every generic extension, even in the absence of choice. -/
theorem all_names (b : Base M R Y) (top : IsTop R Y p) (k : P ∈ M) :
    ∃ A ∈ M, ∀ g, Generic M R Y g → ∀ X ∈ extension M g, X ⊆ P →
      ∃ t ∈ A, val g t = X := by
  have m := b.model
  have z := coords_mem m (check_mem m (b.point top.1) k)
  refine ⟨_,m.power _ (m.product z b.order.conditions),?_⟩
  intro g gen X h sub
  have bound : ∀ y ∈ X, ∃ a ∈ coords (check p P), val g a = y := by
    intro y hy
    exact ⟨_,(components (mem_check.mpr ⟨y,sub hy,rfl⟩ :
      pair (check p y) p ∈ check p P)).1,val_check (top.member gen) y⟩
  obtain ⟨a,ha,s,eq⟩ := b.collect gen z (Expressible.member none (some 0))
    (fun _ : Fin 1 => X) (fun _ => h) bound (fun _ _ => Iff.rfl)
  exact ⟨a,mem_powers.mpr ⟨ha,s⟩,eq⟩

#print axioms value_iff
#print axioms meets_iff
#print axioms all_names
end
end UniversalDet.MitchellChoice.Reread
