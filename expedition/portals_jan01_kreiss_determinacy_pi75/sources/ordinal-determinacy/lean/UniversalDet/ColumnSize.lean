import UniversalDet.ColumnCover

/-! Smallness of a partial function's domain is equivalent to smallness
of its graph. This permits a literal union on short internal lists. -/
namespace UniversalDet.Columns
open ZFSet Iteration
noncomputable section
variable {M p f I P R x y : Z} {γ δ τ : Ord}

def follow (M I p f : Z) := (prod I p).sep fun t =>
  ∃ i ∈ I, ∃ e ∈ p, t = pair i e ∧
    ∃ u ∈ M, pair i u ∈ f ∧ ∃ z ∈ M, e = pair u z

theorem follow_mem (m : ModelsZF M) (hi : I ∈ M) (hp : p ∈ M) (hf : f ∈ M) :
    follow M I p f ∈ M := by
  have h : Expressible (fun W (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), ∃ e ∈ v (some 1), v none = pair i e ∧
        ∃ u ∈ W, pair i u ∈ v (some 2) ∧ ∃ z ∈ W, e = pair u z) := by
    firstOrder
  exact h.sep m (m.product hi hp) ![I,p,f] (by
    intro j; fin_cases j; exact hi; exact hp; exact hf)

theorem follow_read (h : pair x y ∈ follow M I p f) :
    y ∈ p ∧ ∃ u ∈ M, pair x u ∈ f ∧ ∃ z ∈ M, y = pair u z := by
  obtain ⟨i,_,e,he,h,k⟩ := (mem_sep.mp h).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp h
  exact ⟨he,k⟩

theorem Good.small (r : Ground M γ δ) (h : Good M γ δ p) :
    SmallDomain M γ (p : Set Z) := by
  obtain ⟨α,lt,F,hF,u,c⟩ := h.2.2.1
  have hi := r.model.trans _ r.row (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  refine ⟨α,lt,_,follow_mem r.model hi h.1 hF,?_,?_⟩
  · intro i x y hx hy
    obtain ⟨hx,a,_,e,z,_,rfl⟩ := follow_read hx
    obtain ⟨hy,b,_,k,w,_,rfl⟩ := follow_read hy
    obtain rfl := u e k
    rw [h.2.1 hx hy]
  · intro x hx
    obtain ⟨a,_,b,_,z,hz,rfl,_⟩ := h.2.2.2 _ hx
    obtain ⟨i,hi,e⟩ := c _ ⟨z,hx⟩
    exact ⟨i,hi,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,hx⟩,i,hi,_,hx,rfl,_,
      fst_in r.model.trans (r.model.trans _ h.1 hx),e,z,hz,rfl⟩⟩

theorem domain_small (m : ModelsZF M) (hk : γ.toZFSet ∈ M)
    (hp : p ∈ M) (h : SmallDomain M γ (p : Set Z)) : SmallDomain M γ (args p) := by
  obtain ⟨α,lt,F,hF,u,c⟩ := h
  have hi := m.trans _ hk (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have hA := m.union _ (m.union _ hp)
  refine ⟨α,lt,_,Approx.projection_internal m hi hA hF,projection_uv u,?_⟩
  rintro x ⟨y,hy⟩
  obtain ⟨i,hi,e⟩ := c _ hy
  have hx : x ∈ ⋃₀ (⋃₀ p) := mem_sUnion_of_mem (show x ∈ ({x,y} : Z) from mem_pair.mpr (.inl rfl))
    (mem_sUnion_of_mem (show ({x,y} : Z) ∈ pair x y by simp [pair]) hy)
  have hm := m.trans _ hp hy
  exact ⟨i,hi,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,hx⟩,_,hm,e,y,snd_in m.trans hm,rfl⟩⟩

/-- Parameters available at the input of a successor step. -/
structure Ready (M : Z) (γ δ : Ord) : Prop extends Ground M γ δ where
  infinite : Ordinal.omega0 < γ
  below : γ < δ
  limit : Order.IsSuccLimit γ
  cardinal : CardinalIn M γ
  regular : RegularBound M γ
  rectangles : Packs M γ
  dc : ∀ α < γ, HistoryDC M α

theorem Ready.combine (r : Ready M γ δ) (ht : τ < γ)
    (hF : f ∈ M) (funF : IsFunc τ.toZFSet (order M γ δ) f)
    (hp : p ∈ M) (uv : UniqueValues p)
    (c : ∀ x ∈ p, ∃ i q, pair i q ∈ f ∧ x ∈ q) : Good M γ δ p := by
  have small : SmallDomain M γ (p : Set Z) := by
    apply small_union r.model r.row (short_choice r.model r.row r.dc)
      r.regular r.rectangles ht r.internal hF funF _ c
    intro i q he
    exact (r.mem.mp (pair_mem_prod.mp (funF.1 he)).2).small r.toGround
  refine ⟨hp,uv,domain_small r.model r.row hp small,?_⟩
  intro x hx
  obtain ⟨i,q,he,hxq⟩ := c x hx
  exact (r.mem.mp (pair_mem_prod.mp (funF.1 he)).2).2.2.2 x hxq

end
end UniversalDet.Columns
