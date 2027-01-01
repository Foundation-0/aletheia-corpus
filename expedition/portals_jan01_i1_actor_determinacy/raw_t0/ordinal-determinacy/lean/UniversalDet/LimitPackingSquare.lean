import UniversalDet.LimitPackingOrder

/-!
# The canonical list cannot pass an infinite initial ordinal

All earlier entries of the list at any index lie in a smaller square
determined by the entry at that index. If the index were γ, inverting
the list there and composing with the smaller enumeration would
contradict initiality in M.
-/
namespace UniversalDet.Limit.Packing
noncomputable section
open ZFSet Iteration Search.Code Search.Code.Listing

variable {M K D F X I B : Z} {γ : Ord}

theorem listing (m : ModelsZF M) (hx : X ∈ M) (s : Selection M X) :
    ∃ D ∈ M, ∃ f ∈ M, Portion M X s.graph D f ∧
      (∀ i x, pair i x ∈ f ↔ Index M X s.graph i x) ∧ Covers D X f := by
  obtain ⟨D,hd,f,hf,p,eq⟩ := max_portion m hx s
  refine ⟨D,hd,f,hf,p,eq,?_⟩
  intro x h
  by_contra! no
  obtain ⟨A,ha,u⟩ := unused_internal m hx hd hf
  have ne : A.Nonempty := ⟨x,(u.2 _ h).mpr no⟩
  obtain ⟨y,hy,hg,_⟩ := s.picks A ha (fun {_} => u.1 _) ne
  have hi : Index M X s.graph D y :=
    ⟨_,m.adjoin hd hd,_,m.adjoin (m.ordered hd (m.trans _ ha hy)) hf,
      extend p ha u hy hg,mem_insert _ _,mem_insert _ _⟩
  exact ZFSet.mem_irrefl D (pair_mem_prod.mp (p.2.1.1 ((eq _ _).mpr hi))).1

theorem reverse_list (m : ModelsZF M) (hi : I ∈ M) (hb : B ∈ M) (hf : F ∈ M)
    (unique : ∀ i j x, pair i x ∈ F → pair j x ∈ F → i = j)
    (total : ∀ i ∈ I, ∃ x ∈ B, pair i x ∈ F) : Lists M B I := by
  let f := filterPairs (prod B I) fun x i => pair i x ∈ F
  have h : f ∈ M := by
    have v : InModel M ![F] := by intro n; fin_cases n; exact hf
    apply m.filter (m.product hb hi) _ _ v (.link none (some none) (some (some (some 0))))
    intro x _ i _ y _
    exact Form.sat_link m.trans _ _ _ _ _ hf
  refine ⟨f,h,fun {_ _ _} a b => unique _ _ _ (pair_filterPairs.mp a).2
    (pair_filterPairs.mp b).2,?_⟩
  intro i a
  obtain ⟨x,b,e⟩ := total _ a
  exact ⟨x,b,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨b,a⟩,e⟩⟩

theorem bounded (hk : K.IsOrdinal) (p : Portion M (prod K K) (picks M K) D F)
    (h : K ∈ D) (unique : ∀ i j x, pair i x ∈ F → pair j x ∈ F → i = j) :
    ∃ t ∈ K, ∀ i ∈ K, ∃ x ∈ prod (insert t t) (insert t t), pair i x ∈ F := by
  obtain ⟨z,hz,_⟩ := p.2.1.2 K h
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (p.2.1.1 hz)).2
  obtain ⟨t,ht,a',b'⟩ := has_bound hk ha hb
  refine ⟨t,ht,?_⟩
  intro i hi
  have d := (ordinal_iff.mp p.1).mem_trans hi h
  obtain ⟨x,hx,_⟩ := p.2.1.2 i d
  obtain ⟨A,_,u,_,q⟩ := p.have d hx
  have mem : pair a b ∈ A := by
    apply (u.2 _ (pair_mem_prod.mpr ⟨ha,hb⟩)).mpr
    intro j hj e
    have eq := unique _ _ _ e hz
    subst j
    exact ZFSet.mem_asymm hi hj
  exact ⟨x,within hk (pair_filterPairs.mp q).2 (fun {_} => u.1 _) ht a' b' mem,hx⟩

theorem at_cardinal (m : ModelsZF M) (card : CardinalIn M γ)
    (big : Ordinal.omega0 ≤ γ) (pack : Packs M γ) :
    Lists M γ.toZFSet (prod γ.toZFSet γ.toZFSet) := by
  let K := γ.toZFSet
  have ord := isOrdinal_toZFSet γ
  let s := selector m card.1 ord
  obtain ⟨D,hd,F,hf,p,eq,c⟩ := listing m (m.product card.1 card.1) s
  have unique (i j x : Z) (u : pair i x ∈ F) (v : pair j x ∈ F) : i = j :=
    index_unique s ((eq _ _).mp u) ((eq _ _).mp v)
  have sub : D ⊆ K := by
    have d := ordinal_iff.mp p.1
    rcases d.mem_trichotomous ord with lt|e|gt
    · exact ord.isTransitive _ lt
    · exact e ▸ (fun _ k => k)
    obtain ⟨t,ht,r⟩ := bounded ord p gt unique
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ht
    rw [← Ordinal.toZFSet_add_one] at r
    have h := (limit m card big).succ_lt hi
    have b := low m card.1 h
    have back := reverse_list m card.1 (m.product b b) hf unique r
    obtain ⟨a,ha,f,a',u,k⟩ := pack _ h _ h
    have w : Lists M a.toZFSet (prod (i+1).toZFSet (i+1).toZFSet) := ⟨f,a',u,k⟩
    exact ((w.chain back m (low m card.1 ha) (m.product b b) card.1).contra m card ha).elim
  exact Lists.adjust (M := M) ⟨F,hf,isFunc_unique p.2.1,c⟩ sub (fun _ h => h)

end
end UniversalDet.Limit.Packing
