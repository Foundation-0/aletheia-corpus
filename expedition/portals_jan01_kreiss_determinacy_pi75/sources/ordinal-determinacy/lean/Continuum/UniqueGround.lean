import Continuum.Coordinates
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

def SameHeight (M N : Z) :=
  ∀ α : UniversalDet.Ord, α.toZFSet ∈ M ↔ α.toZFSet ∈ N

theorem rectangle_test (v : ModelsZFC V) (l : Omega.Big V κ) (r : Next V κ δ)
    (m : Context M V κ) (n : Context N V κ) (d : δ.toZFSet ∈ M) (d' : δ.toZFSet ∈ N)
    (p' : space M (prod δ.toZFSet δ.toZFSet) ⊆ space N (prod δ.toZFSet δ.toZFSet))
    (a' : α.toZFSet ∈ M) (b' : α.toZFSet ∈ N)
    (h : R ∈ M) (s' : R ⊆ prod α.toZFSet α.toZFSet) : R ∈ N := by
  have k' := n.base.1.product b' b'
  apply n.approx _ (m.sub h) (fun _ i' => n.base.1.trans _ k' (s' i'))
  intro A i' w
  have y' := n.base.1.intersection i' k'
  have y := small_up n.sub (narrow n.base.1 i' k' w)
  obtain ⟨X,j',Y,t',a,b,e,u,z'⟩ := coordinates v.1 (m.sub a') (n.sub y')
    (fun _ i => (mem_inter.mp i).2) (smaller_list y) l.card.1
  obtain ⟨I,i₁,i₂,r₁,s₁,w₁⟩ := joint v l m n a' b' j' a u
  obtain ⟨J,j₁,j₂,r₂,s₂,w₂⟩ := joint v l m n a' b' t' b z'
  obtain ⟨f,f'⟩ := shared_index v.1 l.card.1 r m.base n.base m.sub i₁ i₂ s₁ w₁
  obtain ⟨g,g'⟩ := shared_index v.1 l.card.1 r m.base n.base m.sub j₁ j₂ s₂ w₂
  have cut := rectangle m.base.1 n.base.1 i₁ j₁ i₂ j₂ d d' f' g' p' h
  have sub' : A ∩ prod α.toZFSet α.toZFSet ⊆ prod I J := by
    intro q t
    obtain ⟨x,k,y₀,p,rfl⟩ := mem_prod.mp (e t)
    exact pair_mem_prod.mpr ⟨r₁ k,r₂ p⟩
  rw [inter_cut s' sub']
  exact n.base.1.intersection cut i'

theorem inclusion (v : ModelsZFC V) (l : Omega.Big V κ) (r : Next V κ δ)
    (m : Context M V κ) (n : Context N V κ) (d : δ.toZFSet ∈ M) (d' : δ.toZFSet ∈ N)
    (o : ∀ α : UniversalDet.Ord, α.toZFSet ∈ M → α.toZFSet ∈ N)
    (p' : space M (prod δ.toZFSet δ.toZFSet) ⊆ space N (prod δ.toZFSet δ.toZFSet)) :
    M ⊆ N := by
  apply Intermediate.by_subsets m.base n.base o
  exact fun α a' _ => rectangle_test v l r m n d d' p' a' (o α a')

theorem unique (v : ModelsZFC V) (l : Omega.Big V κ) (r : Next V κ δ)
    (m : Context M V κ) (n : Context N V κ) (d : δ.toZFSet ∈ M) (o : SameHeight M N)
    (p' : space M (prod δ.toZFSet δ.toZFSet) = space N (prod δ.toZFSet δ.toZFSet)) :
    M = N := by
  have d' := (o _).mp d
  have a' := inclusion v l r m n d d' (fun _ => (o _).mp) (fun _ i => p' ▸ i)
  have b' := inclusion v l r n m d' d (fun _ => (o _).mpr) (fun _ i => p'.symm ▸ i)
  exact ZFSet.ext fun _ => ⟨fun i => a' i,fun i => b' i⟩

/-- Ground uniqueness from a bounded power set. The two ground orders
can be different. The width and its successor are computed in V. -/
theorem ground_unique (m : ModelsZFC M) (n : ModelsZFC N)
    (b' : Base M P R) (g : Generic M P R G) (b'' : Base N Q S) (g' : Generic N Q S H)
    (v : extension M G = extension N H) (l : Omega.Big V₁ κ) (r : Next V₁ κ δ)
    (i' : Short M κ P) (j' : Short N κ Q)
    (p' : space M (prod δ.toZFSet δ.toZFSet) = space N (prod δ.toZFSet δ.toZFSet)) :
    M = N := by
  have l' : Omega.Big (extension N H) κ := v ▸ l
  have a' := context m b' g l i'
  have c' : Context N V₁ κ := v.symm ▸ context n b'' g' l' j'
  refine unique (b'.zfc g m.2) l r a' c' (Successor.old_ordinal b' r.mem) ?_ p'
  intro α
  exact ⟨fun i => Successor.old_ordinal b'' (show α.toZFSet ∈ extension N H from v ▸ a'.sub i),
    fun i => Successor.old_ordinal b' (c'.sub i)⟩
end
end CanonicalContinuum.Gap
