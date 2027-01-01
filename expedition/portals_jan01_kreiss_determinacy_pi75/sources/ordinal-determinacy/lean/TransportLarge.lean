import SieveInventory
import TransportRanks

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

theorem inj_onto (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W) (ne : X.Nonempty)
    (h : Sieve.embeds (Sieve.inside W) X Y) :
    ∃ g ∈ W, IsFunc Y X g ∧ ∀ x ∈ X, ∃ y ∈ Y, pair y x ∈ g := by
  obtain ⟨f,hf,inj⟩ := h
  obtain ⟨hw,fn⟩ := maps_iff.mp hf
  obtain ⟨a,ha⟩ := ne
  let P := fun y x => pair x y ∈ f ∨ (x = a ∧ ∀ z ∈ X, pair z y ∉ f)
  let g := filterPairs (prod Y X) P
  have hg : g ∈ W := by
    let k := fun j : Fin 3 => some (some (some j))
    have code : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
      pair (v none) (v (some none)) ∈ v (k 0) ∨ (v none = v (k 1) ∧
        ∀ z ∈ v (k 2), pair z (v (some none)) ∉ v (k 0))) := by firstOrder
    obtain ⟨p,hp⟩ := code
    have hv : InModel W ![f,a,X] := by intro i; fin_cases i; exact hw; exact m.trans _ hx ha; exact hx
    apply m.filter (m.product hy hx) P _ hv p
    exact fun _ h _ k _ l => hp _ m.trans _ _ (((hv.cons (m.trans _ (m.product hy hx) l)).cons h).cons k)
  refine ⟨g,hg,UniversalDet.isFunc_iff.mpr ⟨sep_subset,?_,?_⟩,?_⟩
  · intro y i j a b
    obtain ⟨u,p⟩ := pair_filterPairs.mp a
    obtain ⟨v,q⟩ := pair_filterPairs.mp b
    rcases p with p|⟨e,r⟩ <;> rcases q with q|⟨e',s⟩
    · exact inj i j y (at_iff.mpr p) (at_iff.mpr q)
    · exact (s i (pair_mem_prod.mp u).2 p).elim
    · exact (r j (pair_mem_prod.mp v).2 q).elim
    · exact e.trans e'.symm
  · intro y h
    by_cases l : ∃ i ∈ X, pair i y ∈ f
    · obtain ⟨i,hi,k⟩ := l
      exact ⟨i,hi,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,hi⟩,Or.inl k⟩⟩
    · exact ⟨a,ha,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,ha⟩,
        Or.inr ⟨rfl,fun z hz q => l ⟨z,hz,q⟩⟩⟩⟩
  · intro i hi
    obtain ⟨y,p,_⟩ := fn.2 i hi
    have hy := (pair_mem_prod.mp (fn.1 p)).2
    exact ⟨y,hy,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hy,hi⟩,Or.inl p⟩⟩

theorem card {κ : Ord} (h : CardinalIn W κ) :
    Sieve.cardinal (Sieve.inside W) κ.toZFSet := by
  refine ⟨ord_iff.mpr ⟨h.1,isOrdinal_toZFSet _⟩,?_⟩
  rintro i hi ⟨f,u,_,v⟩
  obtain ⟨β,hβ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  obtain ⟨hw,fn⟩ := maps_iff.mp u
  refine h.2 β hβ ⟨f,hw,fn,fun y hy => ?_⟩
  obtain ⟨z,hz⟩ := v y hy
  exact ⟨z,(pair_mem_prod.mp (fn.1 (at_iff.mp hz))).1,at_iff.mp hz⟩

theorem unct (m : ModelsZF W) {κ : Ord} (h : CardinalIn W κ) (gt : Ordinal.omega0 < κ) :
    Sieve.uncountable (Sieve.inside W) κ.toZFSet := by
  refine ⟨card h,?_⟩
  rintro ⟨_,x,w,e⟩
  obtain ⟨_,rfl⟩ := omega_iff.mp w
  exact h.2 _ gt (inj_onto m h.1 m.omega_mem ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr gt⟩ e)

theorem extendible (m : ModelsZF W) {κ : Ord} (h : ExtendibleIn W κ) :
    Sieve.extendible (Sieve.inside W) κ.toZFSet := by
  obtain ⟨gt,hk,r⟩ := h
  refine ⟨unct m hk gt,?_⟩
  intro a o k
  obtain ⟨ha,u⟩ := ord_iff.mp o
  obtain ⟨η,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp u
  have l := Ordinal.toZFSet_mem_toZFSet_iff.mp k
  obtain ⟨ζ,q,hζ,hq,e,v⟩ := r η l ha
  refine ⟨_,_,_,_,_,ranks m ha,ranks m hζ,graph_elementary e hq,?_,?_,v.2⟩
  · intro x hx
    obtain ⟨α,g,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact at_iff.mpr (pair_graphOn.mpr ⟨rankIn_iff.mpr
      ⟨m.trans _ hk.1 hx,by rw [Ordinal.rank_toZFSet]; exact g.trans l⟩,(v.1 _ g).symm⟩)
  · exact at_iff.mpr (pair_graphOn.mpr ⟨rankIn_iff.mpr
      ⟨hk.1,by rw [Ordinal.rank_toZFSet]; exact l⟩,rfl⟩)

theorem unbounded (m : ModelsZF W) (h : UnboundedExtendibles W) :
    Sieve.extenders (Sieve.inside W) := by
  intro a o
  obtain ⟨ha,u⟩ := ord_iff.mp o
  obtain ⟨η,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp u
  obtain ⟨κ,lt,hκ⟩ := h η ha
  have k := extendible m hκ
  exact ⟨_,k.1.1.1,Ordinal.toZFSet_mem_toZFSet_iff.mpr lt,k⟩

theorem headlineA {Ω : Cardinal.{0}} (v : Vopenka Ω) :
    ∃ w, Sieve.ctm ambient w ∧ Sieve.extenders (Sieve.inside w) ∧
      Sieve.ordinalGames (Sieve.inside w) (Sieve.OD (Sieve.inside w)) := by
  obtain ⟨D,K,W,j,_⟩ := Expanded.paper v
  exact ⟨W,model j,unbounded j.zfc.1 j.exteriorLarge,(odGames j).2⟩

theorem gamesAndClosure {Ω : Cardinal.{0}} (v : Vopenka Ω) :
    ∃ D w, D = (Foundations.Berkeley.N w).carrier ∧ Sieve.ctm ambient w ∧
      Sieve.companion (Sieve.inside w) (Sieve.inside D) ∧
      Sieve.TA (Sieve.inside D) ∧ Sieve.extenders (Sieve.inside D) ∧
      Sieve.ordinalGames (Sieve.inside w) (Sieve.ODseq (Sieve.inside w)) ∧
      Sieve.payoffClosure (Sieve.inside w) (Sieve.inside D) (Sieve.ODseq (Sieve.inside w)) ∧
      Sieve.allWinners (Sieve.inside w) (Sieve.inside D) := by
  obtain ⟨D,K,W,j,_,_,_,_,_,big,_⟩ := Expanded.paper v
  exact ⟨D,W,j.identity,model j,⟨unbounded j.zfc.1 j.exteriorLarge,(odGames j).2,
    inner j,zf_iff.mpr j.zf,(dc_iff j.zf).mpr j.dc,(odGames j).1,lists j,commonWin j⟩,
    (ta_iff j.zf).mpr j.ta,unbounded j.zf big,(sequenceGames j).2,(sequenceGames j).1,winners j⟩

end
end SieveTransport
