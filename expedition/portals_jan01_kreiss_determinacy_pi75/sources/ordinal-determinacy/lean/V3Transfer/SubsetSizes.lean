import V3Transfer.Sizes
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

theorem list_by (m : ModelsZF M) (a : X ∈ M) (b : Y ∈ M)
    {φ : Z → Z → Prop} (h : Pred₂ M φ)
    (u : ∀ i ∈ X, ∀ y ∈ Y, ∀ z ∈ Y, φ i y → φ i z → y = z)
    (e : ∀ y ∈ Y, ∃ i ∈ X, φ i y) : Lists M X Y := by
  refine ⟨_, rel_pairs m a b h,?_,?_⟩
  · intro i y z t r
    obtain ⟨v,p⟩ := pair_filterPairs.mp t
    obtain ⟨w,q⟩ := pair_filterPairs.mp r
    exact u _ (pair_mem_prod.mp v).1 _ (pair_mem_prod.mp v).2 _ (pair_mem_prod.mp w).2 p q
  intro y t
  obtain ⟨i,j,p⟩ := e _ t
  exact ⟨_,j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,t⟩,p⟩⟩

theorem list_sub (m : ModelsZF M) (a : X ∈ M) (b : Y ∈ M) (s : Y ⊆ X) : Lists M X Y :=
  list_by m a b (φ := Eq) (by unfold Pred₂; zf)
    (fun _ _ _ _ _ _ p q => p.symm.trans q) (fun _ h => ⟨_,s h,rfl⟩)

theorem ext_bound (a : A ⊆ I) (b : B ⊆ I) (q : ∀ i ∈ I, i ∈ A ↔ i ∈ B) : A = B := by
  ext i
  exact ⟨fun x => (q _ (a x)).mp x,fun x => (q _ (b x)).mpr x⟩

theorem list_power (m : ModelsZF M) (x : X ∈ M) (y : Y ∈ M) (l : Lists M X Y) :
    Lists M (powers M X) (powers M Y) := by
  obtain ⟨F,f,q,r⟩ := l
  let φ := fun (A B : Z) => ∀ u ∈ Y, (u ∈ B ↔ ∃ i ∈ A, pair i u ∈ F)
  refine list_by m (m.power _ x) (m.power _ y) (φ := φ) (by unfold Pred₂ φ; zf) ?_ ?_
  · intro A _ B p C k g h
    exact ext_bound (mem_powers.mp p).2 (mem_powers.mp k).2 (fun _ t => (g _ t).trans (h _ t).symm)
  intro B p
  have b := (mem_powers.mp p).1
  let A := X.sep (fun i => ∃ u ∈ B, pair i u ∈ F)
  have a : A ∈ M := Rel.sep m x (by zf)
  refine ⟨_,mem_powers.mpr ⟨a,fun _ t => (mem_sep.mp t).1⟩,?_⟩
  intro u d
  refine ⟨fun n => by
    obtain ⟨i,k,h⟩ := r _ d
    exact ⟨_,mem_sep.mpr ⟨k,_,n,h⟩,h⟩,?_⟩
  rintro ⟨i,k,h⟩
  obtain ⟨_,_,n,c⟩ := mem_sep.mp k
  exact q c h ▸ n

theorem list_nice (o : Base M P R) (g : Generic M P R G) (x : X ∈ M) :
    Lists (extension M G) (powers M (prod X P)) (powers (extension M G) X) := by
  have v := o.zf g
  have s := o.ground g
  have i := o.generic_mem g
  have e := s x
  let φ := fun (T B : Z) => ∀ u ∈ X, (u ∈ B ↔ ∃ p ∈ G, pair u p ∈ T)
  refine list_by v (s (o.model.power _ (o.model.product x o.order.conditions))) (v.power _ e)
    (φ := φ) (by unfold Pred₂ φ; zf) ?_ ?_
  · intro A _ B p C k r h
    exact ext_bound (mem_powers.mp p).2 (mem_powers.mp k).2 (fun _ t => (r _ t).trans (h _ t).symm)
  intro B p
  obtain ⟨b,d⟩ := mem_powers.mp p
  obtain ⟨T,t,_,rfl⟩ := (nice_iff o g x d).mp b
  exact ⟨_,t,fun _ r => mem_sep.trans (and_iff_right r)⟩

theorem power_up (o : Base M P R) (g : Generic M P R G) (l : Short M κ P)
    (b : Omega.Big M κ) (r : PowerBound M κ) : PowerBound (extension M G) κ := by
  have m := o.model
  have v := o.zf g
  have s := o.ground g
  intro α i
  have h := b.low m i
  have u := m.product h o.order.conditions
  have a := Low.short_product m b r h o.order.conditions (small_ordinal m b.card.1 i) l
  have y := a.power m b.card.1 r u
  exact of_short v (s (m.power _ u)) (v.power _ (s h)) (Gap.small_up s y) (list_nice o g h)

theorem list_product (m : ModelsZF M) (h : I ∈ M) (x : X ∈ M)
    (y : Y ∈ M) (l : Lists M X Y) : Lists M (prod I X) (prod I Y) := by
  obtain ⟨F,f,q,r⟩ := l
  let φ := fun (a b : Z) => ∃ i ∈ I, ∃ u ∈ X, ∃ v ∈ Y, a = pair i u ∧ b = pair i v ∧ pair u v ∈ F
  refine list_by m (m.product h x) (m.product h y) (φ := φ) (by unfold Pred₂ φ; zf) ?_ ?_
  · rintro _ _ _ _ _ _ ⟨i,_,u,_,v,_,rfl,rfl,k⟩ ⟨j,_,t,_,w,_,e,rfl,g⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    rw [q k g]
  intro z p
  obtain ⟨i,j,v,t,rfl⟩ := mem_prod.mp p
  obtain ⟨u,a,d⟩ := r _ t
  exact ⟨_,pair_mem_prod.mpr ⟨j,a⟩,_,j,_,a,_,t,rfl,rfl,d⟩

theorem code_power (o : Base M P R) (g : Generic M P R G) (l : Short M κ P)
    (b : Omega.Big M κ) : Lists (extension M G) (powers M Λ) (powers (extension M G) Λ) := by
  have m := o.model
  have v := o.zf g
  have s := o.ground g
  have h := b.card.1
  have x := o.order.conditions
  obtain ⟨α,i,F,f,q,r⟩ := l
  have d : Lists M α.toZFSet P := ⟨F,f,isFunc_unique q,r⟩
  have e := list_product m h h x (d.adjust (sub i.le) (fun _ z => z))
  have u := m.product h x
  have l := (square m h b.uncountable.le).chain e m h (m.product h h) u
  exact (over s (list_power m h u l)).chain (list_nice o g h) v
    (s (m.power _ h)) (s (m.power _ u)) (v.power _ (s h))

theorem power_large (m : ModelsZF M) (k : CardinalIn M κ) (t : Size M (powers M Λ) δ) :
    κ ≤ δ := by
  have h := k.1
  have x := m.power _ h
  have r : Lists M (powers M Λ) Λ := by
    let φ := fun (A i : Z) => i ∈ A ∧ ∀ j ∈ A, i = j
    refine list_by m x h (φ := φ) (by unfold Pred₂ φ; zf) (fun _ _ _ _ _ _ p q => p.2 _ q.1) ?_
    intro i d
    have a := m.trans _ h d
    have u : ({i} : Z) ∈ M := by simpa using m.pair _ a _ a
    refine ⟨_,mem_powers.mpr ⟨u,?_⟩,by simp,?_⟩
    · intro j w
      exact (mem_singleton.mp w).symm ▸ d
    exact fun _ w => (mem_singleton.mp w).symm
  by_contra! l
  exact no_short k (of_short m t.mem h (small_ordinal m h l)
    (t.cover.chain r m t.mem x h))

theorem size_power (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G) (l : Short M κ P)
    (b : Omega.Big M κ) (t : Size M (powers M Λ) δ) :
    Size (extension M G) (powers (extension M G) Λ) δ := by
  have s := o.ground g
  have v := o.zf g
  have h := b.card.1
  have x := m.1.power _ h
  have y := v.power _ (s h)
  have d := power_large m.1 b.card t
  exact same_size m v s x ⟨_,empty_space m.1 _⟩ y t
    (short_back o g (longer l d) t.mem (b.uncountable.trans_le d) x) (code_power o g l b)
    (list_sub v y (s x) (fun _ z => upwards s z))

end
end V3Transfer
