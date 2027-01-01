import Continuum.DecodeOrder
namespace CanonicalContinuum.Tag
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Rebuild
noncomputable section
variable {M N V I R X S K J H G F T W B D Y E U A C p q r i j k x y z a b : Z}

variable {κ β δ : UniversalDet.Ord}
local notation "I₀" => nodes D Y
local notation "R₀" => labels D Y
local notation "P₀" => poset M I₀ R₀ κ.toZFSet I₀
local notation "V₀" => extension M G

theorem nonempty (n : Limit.NoLast D) : (nodes D Y).Nonempty := by
  obtain ⟨i,h,_⟩ := n.1
  exact ⟨_,mark_in h⟩

theorem lift_space (s : D ⊆ X) : space M D ⊆ space M X :=
  fun _ h => in_space.mpr ⟨fun _ i => s ((in_space.mp h).1 i),(in_space.mp h).2⟩

theorem inside (m : ModelsZF M) (d : D ∈ M) (o : D.IsOrdinal)
    (y : Y ⊆ space M D) :
    nodes D Y ⊆ space M (space M (space M (space M (space M D)))) := by
  have a : D ⊆ space M D := fun i h => in_space.mpr ⟨o.isTransitive _ h,m.trans _ d h⟩
  have b := lift_space (M := M) a
  have v := lift_space (M := M) b
  have t : mTag ∈ space M D := in_space.mpr ⟨fun _ h => (notMem_empty _ h).elim,m.empty⟩
  have u : aTag ∈ space M (space M D) :=
    in_space.mpr ⟨fun _ h => (mem_singleton.mp h).symm ▸ t,m.sing m.empty⟩
  have w : eTag ∈ space M (space M (space M D)) :=
    in_space.mpr ⟨fun _ h => (mem_singleton.mp h).symm ▸ u,m.sing (m.sing m.empty)⟩
  have p := m.power _ d
  have q := m.power _ (m.power _ p)
  intro z h
  rcases node_cases h with ⟨i,r,rfl⟩|⟨x,r,rfl⟩|⟨x,r,i,s,_,rfl⟩
  · exact pair_code m q (v (b t)) (v (b (a r)))
  · exact pair_code m q (v u) (v (b (y r)))
  exact pair_code m q w (pair_code m p (y r) (a s))

theorem setting (m : ModelsZFC M) (k : Omega.Big M κ) (l : PowerBound M κ)
    (o : D.IsOrdinal) (n : Limit.NoLast D) (d : D ∈ M) (s : Short M κ D)
    (v : Y ∈ M) (y : Y ⊆ space M D) : Setting M I₀ R₀ κ := by
  have a := ordered m.1 d v o
  have b := nonempty (Y := Y) n
  refine ⟨⟨⟨a.base,b,a.anti,k.card.1,isOrdinal_toZFSet κ⟩,m,k⟩,l,?_⟩
  have power (X : Z) (h : Short M κ X ∧ X ∈ M) : Short M κ (space M X) ∧ space M X ∈ M :=
    ⟨h.1.power m.1 k.card.1 l h.2,m.1.power _ h.2⟩
  have z := power _ (power _ (power _ (power _ (power _ ⟨s,d⟩))))
  exact z.1.sub m.1 z.2 (nodes_mem m.1 d v) b (inside m.1 d o y)

end
end CanonicalContinuum.Tag
