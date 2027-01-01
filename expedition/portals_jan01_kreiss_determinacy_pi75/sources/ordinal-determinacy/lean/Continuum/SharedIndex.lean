import Continuum.JointCover
namespace CanonicalContinuum.Gap
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}

def precedes (X : Z) := filterPairs (prod X X) fun x y => y ∈ x

theorem precedes_mem (m : ModelsZF M) (v : X ∈ M) : precedes X ∈ M :=
  m.filter (m.product v v) _ (fun _ : Fin 1 => X) (fun _ => v)
    (.mem none (some none)) (fun _ _ _ _ _ _ => Iff.rfl)

theorem predecessors (m : ModelsZFC M) (v : X ∈ M) :
    ∃ D f, Lift.Collapse M X (precedes X) D f := by
  apply Lift.collapse m v (precedes_mem m.1 v)
  intro f _ h
  have n (x : Z) (i : ℕ) (e : (f i).val = x) : False := by
    induction x using ZFSet.inductionOn generalizing i with
    | _ x ih =>
      subst x
      exact ih _ (pair_filterPairs.mp (h i)).2 (i+1) rfl
  exact n _ 0 rfl

theorem same (a' : Lift.Collapse M X (precedes X) D f₁)
    (b' : Lift.Collapse N X (precedes X) E f₂) (v : x ∈ X) : f₁ x = f₂ x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    ext y
    rw [a'.members _ v,b'.members _ v]
    constructor
    · rintro ⟨z,i',j',rfl⟩
      exact ⟨z,i',j',(ih z (pair_filterPairs.mp j').2 i').symm⟩
    rintro ⟨z,i',j',rfl⟩
    exact ⟨z,i',j',ih z (pair_filterPairs.mp j').2 i'⟩

theorem order_type (a' : Lift.Collapse M X (precedes X) D f₁)
    (s' : X ⊆ α.toZFSet) : D.IsOrdinal := by
  constructor
  · intro x h y w
    obtain ⟨i,i',rfl⟩ := (a'.range _).mp h
    obtain ⟨j,j',_,rfl⟩ := (a'.members _ i' _).mp w
    exact (a'.range _).mpr ⟨j,j',rfl⟩
  intro x y z h w u
  obtain ⟨i,i',rfl⟩ := (a'.range _).mp u
  obtain ⟨j,j',p,rfl⟩ := (a'.members _ i' _).mp w
  obtain ⟨k,k',q,rfl⟩ := (a'.members _ j' _).mp h
  have r' := ((isOrdinal_toZFSet α).mem (s' i')).isTransitive _
    (pair_filterPairs.mp p).2 (pair_filterPairs.mp q).2
  exact (a'.members _ i' _).mpr ⟨k,k',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i',k'⟩,r'⟩,rfl⟩

theorem injective (a' : Lift.Collapse M X (precedes X) D f₁)
    (s' : X ⊆ α.toZFSet) (i' : x ∈ X) (j' : y ∈ X) (eq : f₁ x = f₁ y) : x = y := by
  have o := isOrdinal_toZFSet α
  rcases (o.mem (s' i')).mem_trichotomous (o.mem (s' j')) with p|p|p
  · exact (mem_irrefl _ ((a'.members _ j' _).mpr
      ⟨x,i',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j',i'⟩,p⟩,eq⟩)).elim
  · exact p
  exact (mem_irrefl _ ((a'.members _ i' _).mpr
    ⟨y,j',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i',j'⟩,p⟩,eq.symm⟩)).elim

structure Index (M N X D : Z) (f : Z → Z) : Prop where
  source : graphOn X f ∈ M
  target : graphOn X f ∈ N
  into : ∀ i ∈ X, f i ∈ D
  inj : ∀ i ∈ X, ∀ j ∈ X, f i = f j → i = j

theorem shared_index (v : ModelsZF V) (l : Λ ∈ V) (r : Next V κ δ)
    (m : ModelsZFC M) (n : ModelsZFC N) (u : M ⊆ V)
    (a' : X ∈ M) (b' : X ∈ N) (s' : X ⊆ α.toZFSet) (w : Lists V Λ X) :
    ∃ f, Index M N X δ.toZFSet f := by
  obtain ⟨D,f,h⟩ := predecessors m a'
  obtain ⟨E,g,j⟩ := predecessors n b'
  have eq : graphOn X f = graphOn X g := by
    ext z
    constructor
    · intro z'
      obtain ⟨i,i',rfl⟩ := mem_graphOn.mp z'
      exact pair_graphOn.mpr ⟨i',same h j i'⟩
    intro z'
    obtain ⟨i,i',rfl⟩ := mem_graphOn.mp z'
    exact pair_graphOn.mpr ⟨i',(same h j i').symm⟩
  have size : Lists V X D := by
    refine ⟨_,u h.graph,?_,?_⟩
    · exact fun {_ _ _} p q => (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm
    intro z z'
    obtain ⟨i,i',rfl⟩ := (h.range _).mp z'
    exact ⟨_,i',pair_graphOn.mpr ⟨i',rfl⟩⟩
  have size' := w.chain size v l (u a') (u h.target)
  have t' : D ⊆ δ.toZFSet := by
    rcases (order_type h s').mem_trichotomous (isOrdinal_toZFSet δ) with p|p|p
    · exact (isOrdinal_toZFSet δ).isTransitive _ p
    · exact fun _ i => p ▸ i
    exact (r.large (size'.adjust (fun _ i => i) ((order_type h s').isTransitive _ p))).elim
  exact ⟨f,h.graph,eq.symm ▸ j.graph,fun _ i => t' ((h.range _).mpr ⟨_,i,rfl⟩),
    fun _ i _ q => injective h s' i q⟩
end
end CanonicalContinuum.Gap
