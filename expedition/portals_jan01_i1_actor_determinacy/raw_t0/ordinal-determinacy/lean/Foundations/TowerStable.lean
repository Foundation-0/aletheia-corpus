import Foundations.TowerExpansion

/-! Clubs which can be maintained throughout the countable capture
construction. Every binary closure requirement holds on such a club. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
variable {P Q : Z → Prop}

structure Stage (M K W : Z) : Prop where
  model : ModelsZFC M
  small : ModelsZF K
  large : ModelsZF W
  member : W ∈ M
  cut : K ∈ W
  functions : book M K W ⊆ W
  subsets : Agreement.ClosedUnderSubsets W M

theorem Stage.sub (s : Stage M K W) : K ⊆ W := fun _ r => s.large.trans _ s.cut r
theorem Stage.old (s : Stage M K W) : W ⊆ M := fun _ r => s.model.1.trans _ s.member r
theorem Stage.pairs (s : Stage M K W) : prod K K ⊆ K := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp hx
  exact s.small.ordered ha hb

theorem stage_exists (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (hk : K ∈ M) (k : ModelsZF K) (hx : X ∈ M) :
    ∃ W, Stage M K W ∧ X ∈ W := by
  obtain ⟨δ,l,h⟩ := unb _ (m.1.rankOrdinal (m.1.pair _ hk _ hx))
  have d := rankIn_iff.mpr ⟨hk,(rank_lt_of_mem (mem_pair.mpr (Or.inl rfl))).trans l⟩
  have e := rankIn_iff.mpr ⟨hx,(rank_lt_of_mem (mem_pair.mpr (Or.inr rfl))).trans l⟩
  exact ⟨_,⟨m,k,Magidor.cut m.1 h,m.1.rank_mem h.2.1.1,d,book_inside m.1 h d,Agreement.closed⟩,e⟩

structure Stable (M K W C : Z) : Prop extends ClosedUnbounded M W C where
  stays : ∀ a ∈ C, ∀ c ∈ CountableIn M K, prod c c ⊆ c →
    a ⊆ hull M K W a c → hull M K W a c ∈ C

def Sustains (M K W : Z) (P : Z → Prop) :=
  ∃ C, Stable M K W C ∧ ∀ a ∈ C, P a

theorem Sustains.mono (h : Sustains M K W P) (l : ∀ a ∈ CountableIn M W, P a → Q a) :
    Sustains M K W Q := by
  obtain ⟨C,c,k⟩ := h
  exact ⟨C,c,fun _ e => l _ (c.domain e) (k _ e)⟩

theorem Sustains.and (s : Stage M K W) (h : Sustains M K W P) (l : Sustains M K W Q) :
    Sustains M K W (fun a => P a ∧ Q a) := by
  obtain ⟨C,c,k⟩ := h
  obtain ⟨D,d,r⟩ := l
  have m := s.model
  refine ⟨C ∩ D,⟨⟨m.1.intersection c.member d.member,fun _ e => c.domain (mem_inter.mp e).1,
    ?_,?_⟩,?_⟩,fun _ e => ⟨k _ (mem_inter.mp e).1,r _ (mem_inter.mp e).2⟩⟩
  · obtain ⟨B,b,u,v⟩ := club_both m s.member c.toClosedUnbounded d.toClosedUnbounded
    intro a ha
    obtain ⟨z,hz,t⟩ := b.cofinal _ ha
    exact ⟨_,mem_inter.mpr ⟨u hz,v hz⟩,t⟩
  · intro f hf p inc
    exact mem_inter.mpr ⟨c.closed f hf (fun n => (mem_inter.mp (p n)).1) inc,
      d.closed f hf (fun n => (mem_inter.mp (p n)).2) inc⟩
  intro a e z hz p q
  exact mem_inter.mpr ⟨c.stays _ (mem_inter.mp e).1 _ hz p q,d.stays _ (mem_inter.mp e).2 _ hz p q⟩

theorem Stage.contains (s : Stage M K W) (hd : D ∈ CountableIn M W) :
    Sustains M K W (fun a => D ⊆ a) := by
  let C := (CountableIn M W).sep fun a => ∀ z ∈ D, z ∈ a
  have m := s.model
  have u : C ∈ M := by
    have k : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∀ z ∈ v (some 0), z ∈ v none) := by firstOrder
    exact k.sep m.1 (countable_in m.1 s.member) (fun _ => D) (fun _ => (countable_parts hd).1)
  refine ⟨C,⟨⟨u,sep_subset,?_,?_⟩,?_⟩,fun _ h {_} => (mem_sep.mp h).2 _⟩
  · intro a ha
    exact ⟨_,mem_sep.mpr ⟨count_binary m ha hd,fun _ e => mem_union.mpr (.inr e)⟩,
      fun _ e => mem_union.mpr (.inl e)⟩
  · intro f hf k _
    exact mem_sep.mpr ⟨count_chain m s.member f hf (fun n => (mem_sep.mp (k n)).1),
      fun _ t => chain_iff.mpr ⟨0,(mem_sep.mp (k 0)).2 _ t⟩⟩
  intro a ha z hz _ sub
  exact mem_sep.mpr ⟨hull_count m (s.old s.cut) s.member s.sub (mem_sep.mp ha).1 hz,
    fun _ e => sub ((mem_sep.mp ha).2 _ e)⟩

theorem Stage.closed (s : Stage M K W) (hf : F ∈ ops M W) :
    Sustains M K W (Closed W F) := by
  obtain ⟨R,hr,k,t⟩ := iterate_exists s.model (s.old s.cut) s.member
    ⟨_,s.large.empty⟩ s.pairs s.functions hf
  refine ⟨_,⟨joint_club s.model s.member hr,?_⟩,fun _ e => (mem_sep.mp e).2 _ k⟩
  intro a ha c hc p _
  exact mem_sep.mpr ⟨hull_count s.model (s.old s.cut) s.member s.sub (mem_sep.mp ha).1 hc,
    closes_hull s.functions t (mem_sep.mp ha).2 p⟩

end
end UniversalDet.Foundations.Tower
