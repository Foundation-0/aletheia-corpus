import Continuum.PossibleReplies
namespace CanonicalContinuum.Gap
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G

def slot (B H i : Z) := B.sep fun y => pair i y ∈ H

def Slim (M A B H : Z) (κ : UniversalDet.Ord) :=
  H ⊆ prod A B ∧ ∀ i ∈ A, Short M κ (slot B H i)

def UniformCover (M V : Z) (κ : UniversalDet.Ord) :=
  ∀ A ∈ M, ∀ B ∈ M, ∀ F ∈ V, F ⊆ prod A B →
    (∀ ⦃i x y⦄, pair i x ∈ F → pair i y ∈ F → x = y) →
      ∃ H ∈ M, F ⊆ H ∧ Slim M A B H κ

theorem slot_mem (m : ModelsZF M) (b' : B ∈ M) (h : H ∈ M) (k' : i ∈ M) :
    slot B H i ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  exact e.sep m b' ![i,H] (by intro n; fin_cases n; exact k'; exact h)

theorem empty_short (m : ModelsZF M) (l : 0 < κ) : Short M κ ∅ := by
  refine ⟨0,l,∅,m.empty,?_⟩
  rw [Ordinal.toZFSet_zero]
  exact ⟨⟨fun _ h => (notMem_empty _ h).elim,fun _ h => (notMem_empty _ h).elim⟩,
    fun _ h => (notMem_empty _ h).elim⟩

theorem short_of_partial (m : ModelsZF M) (s' : Short M κ X)
    (a' : X ∈ M) (b' : Y ∈ M) (v : E ∈ M)
    (u : ∀ i ∈ X, ∀ x ∈ Y, ∀ y ∈ Y, pair i x ∈ E → pair i y ∈ E → x = y)
    (c : ∀ x ∈ Y, ∃ i ∈ X, pair i x ∈ E) : Short M κ Y := by
  by_cases n : Y.Nonempty
  · exact s'.partialImage m a' b' n v u c
  have e : Y = ∅ := ZFSet.ext fun _ =>
    ⟨fun i => (n ⟨_,i⟩).elim,fun i => (notMem_empty _ i).elim⟩
  obtain ⟨α,r,_⟩ := s'
  rw [e]
  exact empty_short m ((show (0 : UniversalDet.Ord) ≤ α from bot_le).trans_lt r)

theorem uniform_cover (o : Base M P R) (g : Generic M P R G)
    (l : Short M κ P) : UniformCover M V₁ κ := by
  intro A a' B b' F v s' u
  have m := o.model
  obtain ⟨T,t',_,eq⟩ := (nice_iff o g (m.product a' b') s').mp v
  have j' := (mem_inter.mp t').2
  have p' := o.order.conditions
  have w := replies_mem m a' b' p' j'
  refine ⟨_,w,includes g s' u eq,sep_subset,?_⟩
  intro i k'
  have i' := m.trans _ a' k'
  apply short_of_partial m l p' (slot_mem m b' w i') (decisions_mem m p' b' i' j')
    (fun _ _ _ _ _ _ => unique_reply)
  intro y h
  obtain ⟨_,c,p,r',f'⟩ := reply_iff.mp (mem_sep.mp h).2
  exact ⟨p,r',decision_iff.mpr ⟨r',c,f'⟩⟩
end
end CanonicalContinuum.Gap
