import Continuum.CountableGraph
namespace CanonicalContinuum.Collapse
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open CanonicalContinuum.Definition CanonicalContinuum.Matrix
noncomputable section
variable {B M V P R G D I X Y H L F W A S T K p q r x y z i j a b : Z}
variable {ι δ α κ : UniversalDet.Ord}
local notation "L₁" => ι.toZFSet
local notation "D₁" => δ.toZFSet

local notation "P₀" => conditions B L₁ D₁
local notation "R₀" => reverse P₀


def Fresh (I H x : Z) := ∀ j ∈ I, pair j x ∉ H
def Request (I X F H x : Z) :=
  ∃ i ∈ I, IsFunc i X H ∧ ((∃ y ∈ X, Fresh I H y) →
    Fresh I H x ∧ ∀ y ∈ X, pair i y ∈ F → Fresh I H y → x = y)

theorem requests_mem (m : ModelsZF B) (a : I ∈ B) (b : X ∈ B) (f : F ∈ B) :
    filterPairs (prod (histories B I X) X) (Request I X F) ∈ B := by
  let l := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
    Request (v (l 0)) (v (l 1)) (v (l 2)) (v (some none)) (v none)) := by
    unfold Request Fresh
    firstOrder
  obtain ⟨φ,t⟩ := e
  have k := m.product (histories_mem m a b) b
  have p : InModel B ![I,X,F] := by intro i; fin_cases i; exact a; exact b; exact f
  apply m.filter k _ _ p φ
  exact fun _ u _ v _ w => t _ m.trans (fun _ => False) _ (((p.cons (m.trans _ k w)).cons u).cons v)

def One (J G : Z) := ∀ i ∈ J, ∀ j ∈ J, ∀ y, pair i y ∈ G → pair j y ∈ G → i = j

theorem build_list (m : ModelsZFC B) (a : I ∈ B) (b : X ∈ B) (n : X.Nonempty)
    (o : I.IsOrdinal) (f : F ∈ B) (s : UniqueValues F)
    (small : ∀ i ∈ I, ¬ Lists B i X) :
    ∃ G ∈ B, IsFunc I X G ∧ One I G ∧ (Iteration.Covers I X F → Iteration.Covers I X G) := by
  let R := filterPairs (prod (histories B I X) X) (Request I X F)
  have h (i) (hi : i ∈ I) (H) (u : H ∈ B) (v : IsFunc i X H) :
      ∃ y ∈ X, pair H y ∈ R := by
    have p := in_histories (o.isTransitive _ hi) u v
    by_cases l : ∃ x ∈ X, pair i x ∈ F ∧ Fresh I H x
    · obtain ⟨x,k,t,r⟩ := l
      exact ⟨x,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,k⟩,_,hi,v,
        fun _ => ⟨r,fun _ _ e _ => s t e⟩⟩⟩
    by_cases w : ∃ x ∈ X, Fresh I H x
    · obtain ⟨x,k,r⟩ := w
      exact ⟨x,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,k⟩,_,hi,v,
        fun _ => ⟨r,fun _ j e q => (l ⟨_,j,e,q⟩).elim⟩⟩⟩
    obtain ⟨x,k⟩ := n
    exact ⟨x,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,k⟩,_,hi,v,fun t => (w t).elim⟩⟩
  have dc : HistoryDC B I.rank := Coding.history m (o.toZFSet_rank_eq.symm ▸ a)
  unfold HistoryDC at dc
  rw [o.toZFSet_rank_eq] at dc
  obtain ⟨G,c,g,l⟩ := dc _ b _ (requests_mem m.1 a b f) h
  have rule (i) (hi : i ∈ I) (x) (t : pair i x ∈ G) :
      Fresh I (takeBelow i G) x ∧ ∀ y ∈ X, pair i y ∈ F → Fresh I (takeBelow i G) y → x = y := by
    obtain ⟨j,_,q,r⟩ := (pair_filterPairs.mp (l _ hi _ t)).2
    obtain rfl := equal_length q (take_function g (o.isTransitive _ hi))
    apply r
    by_contra w
    apply small _ hi
    refine ⟨G,c,isFunc_unique g,?_⟩
    intro y hy
    by_contra u
    exact w ⟨_,hy,fun _ _ k => u ⟨_,(take_pair.mp k).2,(take_pair.mp k).1⟩⟩
  refine ⟨_,c,g,?_,?_⟩
  · intro i hi j hj y p q
    rcases (o.mem hi).mem_trichotomous (o.mem hj) with k|k|k
    · exact ((rule _ hj _ q).1 _ hi (take_pair.mpr ⟨p,k⟩)).elim
    · exact k
    exact ((rule _ hi _ p).1 _ hj (take_pair.mpr ⟨q,k⟩)).elim
  intro v y hy
  obtain ⟨i,hi,p⟩ := v _ hy
  obtain ⟨x,t,_⟩ := g.2 _ hi
  by_contra u
  have k := (rule _ hi _ t).2 _ hy p (fun _ j w => u ⟨_,j,(take_pair.mp w).1⟩)
  exact u ⟨_,hi,k ▸ t⟩

end
end CanonicalContinuum.Collapse
