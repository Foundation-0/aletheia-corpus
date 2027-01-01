import Foundations.TowerRequests

/-! Inside any generic, refine to force two checked entries and to
witness the edge pointwise. This gives density below the starting
condition, and incompatible conditions cover the remainder. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Limit.OrderTest Persist
variable {P n o t : Z}

abbrev Record (M : Z) (κ : Ord) (n S T : Z) :=
  TruthTable M (space M κ) (order M κ) unitCondition n (prod omegaZ S) T

theorem Run.record (u : Run M κ g) (cnt : (M : Set Z).Countable) (hn : n ∈ M)
    (hs : S ∈ M) (k : Record M κ n S T) (hi : i ∈ omegaZ) (hx : x ∈ S)
    (e : pair i x ∈ val g n) :
    ∃ r ∈ g, ∀ q ∈ space M κ, relates (order M κ) q r → pair q (pair i x) ∈ T := by
  have b := u.forcing
  have m := u.model.1
  have tp := top m u.card
  have d := m.product m.omega_mem hs
  have l := pair_mem_prod.mpr ⟨hi,hx⟩
  have v : InModel M ![check unitCondition (pair i x),n] := by
    intro j; fin_cases j
    · exact check_mem m (b.point tp.1) (m.trans _ d l)
    exact hn
  obtain ⟨r,hr,z⟩ := (b.truth u.gen (.mem (0 : Fin 2) 1) _ v).mp (by
    change val g (check unitCondition (pair i x)) ∈ val g n
    rwa [val_check (tp.member u.gen)])
  refine ⟨_,hr,?_⟩
  intro q hq w
  apply TruthTable.complete b cnt tp hn d k hq l
  intro G gen h
  have y := b.sound gen (gen.upward _ h _ (u.gen.cond _ hr) w) _ _ v z
  change val G (check unitCondition (pair i x)) ∈ val G n at y
  rwa [val_check (tp.member gen)] at y

theorem Run.witness (u : Run M κ g) (hx : x ∈ roster M κ B) (hy : y ∈ roster M κ B)
    (e : Arrow (extension M g) (Samples M κ) g x y) :
    ∃ r ∈ g, ∀ q ∈ space M κ, relates (order M κ) q r →
      ∀ a ∈ Samples M κ, Captures M a q → DropAt M a x y := by
  have m := u.model.1
  obtain ⟨f,rfl,_⟩ := roster_rep m hx
  obtain ⟨h,rfl,_⟩ := roster_rep m hy
  obtain ⟨X,A,k,t⟩ := (u.arrow (u.forcing.ground u.gen) f h).mp e
  refine ⟨_,k,?_⟩
  intro q hq v a ha r
  obtain ⟨Y,_,C,rfl,_⟩ := unpack m hq
  obtain ⟨l,w⟩ := (below m hq (u.gen.cond _ k)).mp v
  have d := w _ ((captures_iff m hq).mp r).2
  rw [trace_trace l] at d
  exact ⟨_,f.get_mem m ha,_,h.get_mem m ha,(f.reads m ha).mpr rfl,
    (h.reads m ha).mpr rfl,t _ ha d⟩

abbrev demand (M : Z) (κ : Ord) (S T p i : Z) :=
  request M (space M κ) (order M κ) omegaZ (Samples M κ) S T p i

theorem Run.requested (u : Run M κ g) (cnt : (M : Set Z).Countable) (hn : n ∈ M)
    (hb : B ∈ M) (k : Record M κ n (roster M κ B) T)
    (f : FallName M κ (roster M κ B) n p) (h : p ∈ g)
    (i : ℕ) (t : r ∈ g) (w : relates (order M κ) r p) :
    ∃ q ∈ demand M κ (roster M κ B) T p (natZ i), relates (order M κ) q r := by
  have m := u.model.1
  have b := u.forcing
  have hs := roster_mem m u.card hb
  have e := f _ u.gen h
  have l := natZ_in_omega i
  have j := natZ_in_omega (i+1)
  obtain ⟨x,hx,_⟩ := e.1.2 _ l
  obtain ⟨y,hy,_⟩ := e.1.2 _ j
  have a := (pair_mem_prod.mp (e.1.1 hx)).2
  have c := (pair_mem_prod.mp (e.1.1 hy)).2
  have z := (succ_iff i _).mpr rfl
  obtain ⟨s,hs',v⟩ := u.witness a c (e.2 _ l _ j z _ a _ c hx hy)
  obtain ⟨s₁,h₁,l₁⟩ := u.record cnt hn hs k l a hx
  obtain ⟨s₂,h₂,l₂⟩ := u.record cnt hn hs k j c hy
  obtain ⟨s₃,h₃,l₃,l₄⟩ := u.gen.directed _ h₁ _ h₂
  obtain ⟨s₄,h₄,l₅,l₆⟩ := u.gen.directed _ t _ hs'
  obtain ⟨q,hq,d₁,d₂⟩ := u.gen.directed _ h₃ _ h₄
  have yq := u.gen.cond _ hq
  have d := b.chain d₂ l₅
  exact ⟨_,mem_sep.mpr ⟨yq,Or.inr ⟨b.chain d w,_,j,z,_,a,_,c,
    ⟨_,m.ordered (m.trans _ m.omega_mem l) (m.trans _ hs a),rfl,l₁ _ yq (b.chain d₁ l₃)⟩,
    ⟨_,m.ordered (m.trans _ m.omega_mem j) (m.trans _ hs c),rfl,l₂ _ yq (b.chain d₁ l₄)⟩,
    v _ yq (b.chain d₂ l₆)⟩⟩,d⟩


theorem demand_dense (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (sk : SupercompactIn M κ) (hn : n ∈ M) (hb : B ∈ M)
    (k : Record M κ n (roster M κ B) T) (hp : p ∈ space M κ)
    (f : FallName M κ (roster M κ B) n p) (hi : i ∈ omegaZ) :
    DenseSet M κ (demand M κ (roster M κ B) T p i) := by
  have b := base m.1 sk.2.1.1
  obtain ⟨i,rfl⟩ := omegaZ_cases hi
  intro r hr
  by_cases z : Common (space M κ) (order M κ) p r
  · obtain ⟨s,hs,e,t⟩ := z
    obtain ⟨g,gen,h⟩ := b.through cnt hs
    have u : Run M κ g := ⟨m,sk,gen⟩
    obtain ⟨q,k,l⟩ := u.requested cnt hn hb k f (gen.upward _ h _ hp e) i h e
    exact ⟨_,k,b.chain l t⟩
  exact ⟨_,mem_sep.mpr ⟨hr,Or.inl z⟩,b.reflexive hr⟩

theorem decisions (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (sk : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (hn : n ∈ M) (hb : B ∈ M) (ht : T ∈ M)
    (k : Record M κ n (roster M κ B) T) (hp : p ∈ space M κ)
    (f : FallName M κ (roster M κ B) n p) :
    ∃ a ∈ Samples M κ, Coherent M κ a ∧ Captures M a p ∧
      ∀ i : ℕ, ∃ q ∈ demand M κ (roster M κ B) T p (natZ i), Captures M a q := by
  have b := base m.1 sk.2.1.1
  obtain ⟨L,l,w⟩ := requests_list m b.order.conditions b.order.order
    (countable_in m.1 (m.1.rank_mem sk.2.1.1)) (roster_mem m.1 sk hb) ht (b.point hp)
  have d (i : ℕ) : demand M κ (roster M κ B) T p (natZ i) ∈ L :=
    (w _).mpr ⟨_,natZ_in_omega i,rfl⟩
  obtain ⟨C,c,t⟩ := coherent_club m sk
  obtain ⟨a,ha,v,r⟩ := walk_capture m sk unb l ⟨_,d 0⟩ (by
    intro D hd
    obtain ⟨i,hi,rfl⟩ := (w _).mp hd
    exact ⟨sep_subset,demand_dense m cnt sk hn hb k hp f hi⟩) hp c
  exact ⟨_,c.domain ha,t _ ha,v,fun i => r _ (d i)⟩

end
end UniversalDet.Foundations.Tower
