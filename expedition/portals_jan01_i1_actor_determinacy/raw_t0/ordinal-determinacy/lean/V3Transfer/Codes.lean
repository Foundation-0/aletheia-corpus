import V3Transfer.Five
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}

def sameThrough (I K i Y T : Z) :=
  ∀ x ∈ I, ∀ y ∈ K, (y ∈ i ∨ y = i) → (pair x y ∈ Y ↔ pair x y ∈ T)

def taggedPrefix (M I K B p : Z) := ∃ i ∈ K, ∃ T ∈ powers M (prod I K), p = pair i T ∧
  ∃ Y ∈ B, sameThrough I K i Y T

theorem tag_unique (t : T ∈ powers M (prod I K)) (j : i ∈ K) :
    taggedPrefix M I K B (pair i T) ↔ ∃ Y ∈ B, sameThrough I K i Y T := by
  refine ⟨?_,fun p => ⟨_,j,_,t,rfl,p⟩⟩
  rintro ⟨_,_,_,_,e,w⟩
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact w

theorem cut_code (d : Setting M I R κ) (x : X ∈ powers M (prod I Λ)) (j : i ∈ Λ) :
    ∃ T, pair i T ∈ tags M I Λ ∧ T ∈ powers M (prod I Λ) ∧ sameThrough I Λ i X T := by
  have m := d.zfc.1
  have z := m.trans _ d.levels j
  have e := d.base.order.conditions
  let Q := prod I (Coding.through i)
  have q : Q ∈ M := m.product e (m.adjoin z z)
  have h := inter_in m (mem_powers.mp x).1 q
  have p := (tags_iff d.ordinal).mpr (show i ∈ Λ ∧ X ∩ Q ∈ assignments M I (Coding.through i)
    from ⟨j,in_space.mpr ⟨fun _ n => (mem_inter.mp n).2,h⟩⟩)
  refine ⟨_,p,mem_powers.mpr ⟨h,fun _ n => (mem_powers.mp x).2 (mem_inter.mp n).1⟩,?_⟩
  intro a b y _ r
  exact (mem_inter.trans (and_iff_left
    (show pair a y ∈ Q from pair_mem_prod.mpr ⟨b,mem_insert_iff.mpr r.symm⟩))).symm

theorem code_sub (d : Setting M I R κ) (b : B ∈ poset M I R Λ I) (c : C ∈ poset M I R Λ I)
    (v : ∀ p ∈ tags M I Λ, taggedPrefix M I Λ B p → taggedPrefix M I Λ C p) : B ⊆ C := by
  obtain ⟨_,_,_,_,e⟩ := mem_sep.mp b
  obtain ⟨_,D,_,_,w⟩ := mem_sep.mp c
  intro X x
  have a := e.matrices x
  obtain ⟨Y,y,r⟩ := w.total _ a
  suffices z : X = Y by exact z.symm ▸ y
  apply ext_bound (in_space.mp a).1 (in_space.mp (w.matrices y)).1
  intro p j
  by_cases k : p ∈ Coding.active I Λ I D
  · exact r _ k
  obtain ⟨i,b',g,n,rfl⟩ := mem_prod.mp j
  obtain ⟨T,t,z,s⟩ := cut_code d a n
  obtain ⟨H,l,q⟩ := (tag_unique z n).mp (v _ t ((tag_unique z n).mpr ⟨_,x,s⟩))
  refine (s _ b' _ n (.inr rfl)).trans (((q _ b' _ n (.inr rfl)).symm).trans
    (w.det _ j k _ l _ y ?_))
  intro u v a'
  obtain ⟨_,y₀,y₁,_,_,g',t',_,_,rfl,h₀,_,a₀⟩ := pair_filterPairs.mp a'
  obtain ⟨rfl,rfl⟩ := pair_inj.mp h₀
  exact (q _ y₁ _ t' (.inl a₀)).trans (((s _ y₁ _ t' (.inl a₀)).symm).trans (r _ v))

theorem code_bound (d : Setting M I R κ) :
    Lists M (powers M Λ) (poset M I R Λ I) := by
  have m := d.zfc.1
  have h := d.levels
  have x := d.base.order.conditions
  have e := d.tags_mem
  have o := (d.forcing d.toBoard.all.1).order.conditions
  have p : powers M (prod I Λ) ∈ M := m.power _ (m.product x h)
  obtain ⟨F,f,q,r⟩ := d.enumerate_tags
  have t : Lists M Λ (tags M I Λ) := ⟨_,f,isFunc_unique q,r⟩
  refine (list_power m h e t).chain ?_ m (m.power _ h) (m.power _ e) o
  let φ := fun (Z₁ B : Z) => ∀ w ∈ tags M I Λ, (w ∈ Z₁ ↔ taggedPrefix M I Λ B w)
  refine list_by m (m.power _ e) o (φ := φ) (by unfold Pred₂ φ taggedPrefix sameThrough; zf) ?_ ?_
  · intro A _ B b C c i j
    ext y
    exact ⟨fun u => code_sub d b c (fun _ l z => (j _ l).mp ((i _ l).mpr z)) u,
      fun u => code_sub d c b (fun _ l z => (i _ l).mp ((j _ l).mpr z)) u⟩
  intro B b
  have w := m.trans _ o b
  let D := (tags M I Λ).sep (taggedPrefix M I Λ B)
  have z : D ∈ M := Rel.sep m e (by unfold taggedPrefix sameThrough; zf)
  exact ⟨_,mem_powers.mpr ⟨z,fun _ g => (mem_sep.mp g).1⟩,fun _ k => mem_sep.trans (and_iff_right k)⟩

theorem rule_bound (d : Setting M I R κ) (j : i ∈ Λ) :
    Short M κ (powers M (assignments M I (Coding.through i))) := by
  obtain ⟨a,n,_⟩ := d.through_level j
  exact (d.front_size a n).power d.zfc.1 d.levels d.limit (d.assignments_mem a)

theorem self_maps (m : ModelsZF M) (b : Omega.Big M κ) :
    Lists M (powers M Λ) (Cutoffs.Normalize.maps M Λ) ∧ Lists M (Cutoffs.Normalize.maps M Λ) (powers M Λ) := by
  have h := b.card.1
  have w := m.omega_mem
  have j : omegaZ ∈ Λ := Ordinal.toZFSet_mem_toZFSet_iff.mpr b.uncountable
  have i : ∅ ∈ Λ := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (b.limit m).pos
  have p := m.power _ h
  have y := Cutoffs.Normalize.maps_mem m h
  have e := m.empty
  refine ⟨(list_power m h (m.product h h) (square m h b.uncountable.le)).adjust
    (fun _ z => z) (fun _ z => (mem_sep.mp z).1),?_⟩
  let φ := fun (F A : Z) => ∀ x ∈ Λ, (x ∈ A ↔ pair x omegaZ ∈ F)
  refine list_by m y p (φ := φ) (by unfold Pred₂ φ; zf) ?_ ?_
  · intro F _ X l Y t a d
    exact ext_bound (mem_powers.mp l).2 (mem_powers.mp t).2 (fun _ x => (a _ x).trans (d _ x).symm)
  intro A a
  have z := (mem_powers.mp a).1
  let ψ := fun (x y : Z) => (x ∈ A ∧ y = omegaZ) ∨ (x ∉ A ∧ y = ∅)
  let F := filterPairs (prod Λ Λ) ψ
  have f : F ∈ M := rel_pairs m h h (by unfold Pred₂ ψ; zf)
  have q : IsFunc Λ Λ F := by
    refine ⟨fun _ k => (mem_sep.mp k).1,?_⟩
    intro x n
    by_cases g : x ∈ A
    · refine ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨n,j⟩,.inl ⟨g,rfl⟩⟩,?_⟩
      exact fun _ k => ((pair_filterPairs.mp k).2.resolve_right (fun v => v.1 g)).2
    refine ⟨_,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨n,i⟩,.inr ⟨g,rfl⟩⟩,?_⟩
    exact fun _ k => ((pair_filterPairs.mp k).2.resolve_left (fun v => g v.1)).2
  refine ⟨_,mem_sep.mpr ⟨mem_powers.mpr ⟨f,q.1⟩,q⟩,?_⟩
  intro x n
  refine ⟨fun g => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨n,j⟩,.inl ⟨g,rfl⟩⟩,?_⟩
  intro z
  rcases (pair_filterPairs.mp z).2 with p | p
  · exact p.1
  have l : (0 : UniversalDet.Ord).toZFSet ∈ omegaZ := Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  exact (notMem_empty _ (p.2 ▸ l)).elim

theorem coding_cardinality (d : Setting M I R κ) :
    ∃ δ, Size M (powers M Λ) δ ∧ Size M (Cutoffs.Normalize.maps M Λ) δ ∧
      Lists M δ.toZFSet (poset M I R Λ I) := by
  have m := d.zfc
  have h := d.levels
  have x := m.1.power _ h
  have n : (powers M Λ).Nonempty := ⟨_,empty_space m.1 _⟩
  obtain ⟨δ,t⟩ := size_exists m x n
  obtain ⟨p,q⟩ := self_maps m.1 d.big
  have y := Cutoffs.Normalize.maps_mem m.1 h
  exact ⟨_,t,same_size m m.1 (fun _ i => i) x n y t (fun x => x) p q,
    t.cover.chain (code_bound d) m.1 t.mem x (d.forcing d.toBoard.all.1).order.conditions⟩

end
end V3Transfer
