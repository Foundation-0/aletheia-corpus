import Continuum.SharedRectangle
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

theorem coordinates (v : ModelsZF V) (k' : K ∈ V) (a' : A ∈ V)
    (s' : A ⊆ prod K K) (w : Lists V Λ A) (l : Λ ∈ V) :
    ∃ X ∈ V, ∃ Y ∈ V, X ⊆ K ∧ Y ⊆ K ∧ A ⊆ prod X Y ∧ Lists V Λ X ∧ Lists V Λ Y := by
  let X := K.sep fun x => ∃ y ∈ K, pair x y ∈ A
  let Y := K.sep fun y => ∃ x ∈ K, pair x y ∈ A
  have ex : Expressible (fun _ (r : Option (Fin 2) → Z) =>
    ∃ y ∈ r (some 0), pair (r none) y ∈ r (some 1)) := by firstOrder
  have ey : Expressible (fun _ (r : Option (Fin 2) → Z) =>
    ∃ x ∈ r (some 0), pair x (r none) ∈ r (some 1)) := by firstOrder
  have u : InModel V ![K,A] := by intro i; fin_cases i; exact k'; exact a'
  have x' : X ∈ V := ex.sep v k' _ u
  have y' : Y ∈ V := ey.sep v k' _ u
  refine ⟨X,x',Y,y',sep_subset,sep_subset,?_,w.chain ?_ v l a' x',w.chain ?_ v l a' y'⟩
  · intro z h
    obtain ⟨x,i,y,j,rfl⟩ := mem_prod.mp (s' h)
    exact pair_mem_prod.mpr ⟨mem_sep.mpr ⟨i,y,j,h⟩,mem_sep.mpr ⟨j,x,i,h⟩⟩
  · let E := (prod A K).sep fun z => ∃ p ∈ A, ∃ i ∈ K, ∃ x ∈ K, z = pair p x ∧ p = pair x i
    have e : Expressible (fun _ (r : Option (Fin 2) → Z) =>
      ∃ p ∈ r (some 1), ∃ i ∈ r (some 0), ∃ x ∈ r (some 0),
        r none = pair p x ∧ p = pair x i) := by firstOrder
    have h : E ∈ V := e.sep v (v.product a' k') _ u
    refine ⟨E,h,?_,?_⟩
    · intro p x y r' t'
      obtain ⟨_,_,_,_,_,_,_,j',b'⟩ := mem_sep.mp r'
      obtain ⟨_,_,_,_,_,_,_,j,c'⟩ := mem_sep.mp t'
      obtain ⟨rfl,rfl⟩ := pair_inj.mp j'
      obtain ⟨rfl,rfl⟩ := pair_inj.mp j
      exact (pair_inj.mp (b'.symm.trans c')).1
    intro x h'
    obtain ⟨xk,i,ik,hp⟩ := mem_sep.mp h'
    exact ⟨_,hp,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hp,xk⟩,_,hp,i,ik,x,xk,rfl,rfl⟩⟩
  exact seconds v k' k' a' s' (fun _ j => (mem_sep.mp j).2)

theorem narrow (m : ModelsZF M) (a' : A ∈ M) (k' : K ∈ M) (w : Short M κ A) :
    Short M κ (A ∩ K) := by
  by_cases ne : (A ∩ K).Nonempty
  · exact w.sub m a' (m.intersection a' k') ne (fun _ i => (mem_inter.mp i).1)
  have e : A ∩ K = ∅ := ZFSet.ext fun _ =>
    ⟨fun i => (ne ⟨_,i⟩).elim,fun i => (notMem_empty _ i).elim⟩
  rw [e]
  obtain ⟨α,h,_⟩ := w
  exact empty_short m ((show (0 : UniversalDet.Ord) ≤ α from bot_le).trans_lt h)

theorem inter_cut (u : R ⊆ K) (s' : A ∩ K ⊆ B) : R ∩ A = (R ∩ B) ∩ A := by
  ext z
  simp only [mem_inter]
  exact ⟨fun i => ⟨⟨i.1,s' (mem_inter.mpr ⟨i.2,u i.1⟩)⟩,i.2⟩,fun i => ⟨i.1.1,i.2⟩⟩
end
end CanonicalContinuum.Gap
