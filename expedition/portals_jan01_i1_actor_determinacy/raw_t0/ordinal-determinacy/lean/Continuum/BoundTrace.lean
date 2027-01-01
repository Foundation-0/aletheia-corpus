import Continuum.CoverChain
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
open CanonicalContinuum.Intermediate
local notation "U₁" => priorSet K Λ D F

theorem bounded (v : ModelsZFC V) (l : Omega.Big V κ) (h : A ∈ V)
    (w : Short V κ A) (e : E ∈ V) (p' : ∀ x ∈ A, ∃ j ∈ Λ, pair x j ∈ E) :
    ∃ i ∈ Λ, ∀ x ∈ A, ∃ j ∈ i, pair x j ∈ E := by
  obtain ⟨α,a',F,u,fn,c⟩ := w
  obtain ⟨H,m,r',s'⟩ := Omega.select v h l.card.1 e p'
  have y' := v.1.compose_mem (l.low v.1 a') h l.card.1 u m
  obtain ⟨β,b',t'⟩ := l.reg _ a' _ y' (compose_function fn r')
  have k' := (l.limit v.1).succ_lt b'
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr k',?_⟩
  intro x i'
  obtain ⟨i,a,b⟩ := c _ i'
  obtain ⟨j,q,p⟩ := (isFunc_iff.mp r').2.2 _ i'
  have z' := t' _ a _ (pair_mem_compose.mpr ⟨a,q,x,i',b,p⟩)
  refine ⟨j,?_,s' p⟩
  rw [Order.succ_eq_add_one,Ordinal.toZFSet_add_one,mem_insert_iff]
  rcases ((isOrdinal_toZFSet κ).mem q).mem_trichotomous (isOrdinal_toZFSet β) with z|z|z
  · exact .inr z
  · exact .inl z
  exact (mem_irrefl _ (z' z)).elim

theorem bounded_trace (v : ModelsZFC V) (l : Omega.Big V κ)
    (k' : K ∈ V) (d : D ∈ V) (r' : F ∈ V) (a' : A ∈ V) (s' : Short V κ A) :
    ∃ i ∈ Λ, ∀ x ∈ A, x ∈ U₁ → ∃ j ∈ i, ∃ Y ∈ D, pair j Y ∈ F ∧ x ∈ Y := by
  have k := l.card.1
  have n : (Λ).Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l.uncountable⟩
  let B := A ∩ U₁
  have h : B ∈ V := v.1.intersection a' (in_space.mp (prior_mem v.1 k' k d r')).2
  by_cases ne : B.Nonempty
  · let E := (prod B Λ).sep fun z =>
      ∃ x ∈ B, ∃ j ∈ Λ, z = pair x j ∧ ∃ Y ∈ D, pair j Y ∈ F ∧ x ∈ Y
    have e : Expressible (fun _ (w : Option (Fin 4) → Z) =>
      ∃ x ∈ w (some 0), ∃ j ∈ w (some 1), w none = pair x j ∧
        ∃ Y ∈ w (some 2), pair j Y ∈ w (some 3) ∧ x ∈ Y) := by firstOrder
    have u : E ∈ V := e.sep v.1 (v.1.product h k) ![B,Λ,D,F] (by
      intro i; fin_cases i; exact h; exact k; exact d; exact r')
    have c (x) (i' : x ∈ B) : ∃ j ∈ Λ, pair x j ∈ E := by
      obtain ⟨_,j,b',z'⟩ := mem_sep.mp (mem_inter.mp i').2
      exact ⟨j,b',mem_sep.mpr ⟨pair_mem_prod.mpr ⟨i',b'⟩,x,i',j,b',rfl,z'⟩⟩
    obtain ⟨i,i',t'⟩ := bounded v l h (s'.sub v.1 a' h ne (fun _ a => (mem_inter.mp a).1)) u c
    refine ⟨i,i',?_⟩
    intro x y' z'
    obtain ⟨j,j',p⟩ := t' _ (mem_inter.mpr ⟨y',z'⟩)
    obtain ⟨_,_,_,_,_,eq,b'⟩ := mem_sep.mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact ⟨_,j',b'⟩
  obtain ⟨i,i'⟩ := n
  exact ⟨i,i',fun _ a b => (ne ⟨_,mem_inter.mpr ⟨a,b⟩⟩).elim⟩
end
end CanonicalContinuum.Gap
