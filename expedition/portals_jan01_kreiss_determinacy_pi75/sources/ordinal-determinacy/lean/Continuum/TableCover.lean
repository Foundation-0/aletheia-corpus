import Continuum.UniformCover
namespace CanonicalContinuum.Gap
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing

def allReplies (I J P B T F : Z) := filterPairs (prod (prod I J) B) fun t y =>
  ∃ i ∈ I, ∃ j ∈ J, ∃ p ∈ P, t = pair i j ∧ pair j p ∈ F ∧ Decides B T i p y

theorem all_mem (m : ModelsZF M) (a' : I ∈ M) (b' : J ∈ M) (k' : P ∈ M)
    (h : B ∈ M) (l : T ∈ M) (v : F ∈ M) : allReplies I J P B T F ∈ M := by
  let w := fun i : Fin 6 => some (some (some i))
  have e : Expressible (fun _ (r : Option (Option (Option (Fin 6))) → Z) =>
    ∃ i ∈ r (w 0), ∃ j ∈ r (w 1), ∃ p ∈ r (w 2), r (some none) = pair i j ∧
      pair j p ∈ r (w 5) ∧ Decides (r (w 3)) (r (w 4)) i p (r none)) := by
    unfold Decides; firstOrder <;> apply Limit.pair_link
  have z := m.product (m.product a' b') h
  have u : InModel M ![I,J,P,B,T,F] := by
    intro i; fin_cases i; exact a'; exact b'; exact k'; exact h; exact l; exact v
  obtain ⟨φ,t'⟩ := e
  apply m.filter z _ _ u φ
  exact fun _ x _ y _ r => t' _ m.trans (fun _ => False) _ (((u.cons (m.trans _ z r)).cons x).cons y)

theorem all_unique (w : IsFunc J P F) :
    UniqueValues (allReplies I J P B T F) := by
  intro t x y r' s'
  obtain ⟨a',i,_,j,_,p,_,u,b',v⟩ := pair_filterPairs.mp r'
  obtain ⟨_,i',_,j',_,q,_,k',l,z'⟩ := pair_filterPairs.mp s'
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (u.symm.trans k')
  obtain rfl := isFunc_unique w b' l
  exact z'.2 _ (pair_mem_prod.mp a').2 v.1

def Cover (M V : Z) (κ : UniversalDet.Ord) := ∀ B ∈ M, ∀ X ∈ V,
  X ⊆ B → Short V κ X → ∃ Y ∈ M, X ⊆ Y ∧ Y ⊆ B ∧ Short M κ Y

theorem cover (o : Base M P R) (g : Generic M P R G)
    (k' : κ.toZFSet ∈ M) (b' : Ordinal.omega0 < κ) (l : Short M κ P) :
    Cover M V₁ κ := by
  intro B h X _ s' w
  obtain ⟨α,a',H,v,f'⟩ := w
  obtain ⟨β,c',F,u,j'⟩ := l
  have m := o.model
  have ai := low m k' a'
  have bj := low m k' c'
  have dom : H ⊆ prod α.toZFSet B := by
    intro z x'
    obtain ⟨i,p,y,q,rfl⟩ := mem_prod.mp (f'.1.1 x')
    exact pair_mem_prod.mpr ⟨p,s' q⟩
  obtain ⟨T,r',_,eq⟩ := (nice_iff o g (m.product ai h) dom).mp v
  have sub' := includes g dom (isFunc_unique f'.1) eq
  have t' := (mem_inter.mp r').2
  let Y := B.sep fun y => ∃ i ∈ α.toZFSet, pair i y ∈ replies P α.toZFSet B T
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
  have y' : Y ∈ M := e.sep m h ![α.toZFSet,replies P α.toZFSet B T] (by
    intro i; fin_cases i; exact ai; exact replies_mem m ai h o.order.conditions t')
  refine ⟨Y,y',?_,sep_subset,?_⟩
  · intro x x'
    obtain ⟨i,p,q⟩ := f'.2 _ x'
    exact mem_sep.mpr ⟨s' x',i,p,sub' q⟩
  let γ := max (max α β) Ordinal.omega0
  have r : γ < κ := max_lt (max_lt a' c') b'
  have c := low m k' r
  have d : Lists M γ.toZFSet (prod α.toZFSet β.toZFSet) := by
    apply Lists.adjust (square m c (le_max_right _ _)) (fun _ i => i)
    intro z i
    obtain ⟨x,n,y,p,rfl⟩ := mem_prod.mp i
    exact pair_mem_prod.mpr ⟨sub ((le_max_left α β).trans (le_max_left _ _)) n,
      sub ((le_max_right α β).trans (le_max_left _ _)) p⟩
  have d' : Lists M (prod α.toZFSet β.toZFSet) Y := by
    refine ⟨_,all_mem m ai bj o.order.conditions h t' u,all_unique j'.1,?_⟩
    intro y i'
    obtain ⟨by',i,hi,q⟩ := mem_sep.mp i'
    obtain ⟨_,_,p,a,z⟩ := reply_iff.mp q
    obtain ⟨j,hj,n⟩ := j'.2 _ a
    have ij := pair_mem_prod.mpr ⟨hi,hj⟩
    exact ⟨_,ij,pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨ij,by'⟩,i,hi,j,hj,p,a,rfl,n,z⟩⟩
  obtain ⟨E,hE,fE,rE⟩ := d.chain d' m c (m.product ai bj) y'
  exact short_of_partial m (small_ordinal m k' r) c y' hE (fun _ _ _ _ _ _ i j => fE i j) rE
end
end CanonicalContinuum.Gap
