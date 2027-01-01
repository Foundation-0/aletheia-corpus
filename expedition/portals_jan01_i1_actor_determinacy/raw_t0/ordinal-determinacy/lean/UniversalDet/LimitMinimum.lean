import UniversalDet.LimitRegular
import UniversalDet.ForcingZF

/-!
# Uniform bounds from regularity, without choosing witnesses

For any first-order test of a small ground input and an ordinal in
the prefix extension, bound the least successful index for every
input admitting any success.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Iteration Forcing
variable {α : Type} {D V X G : Z} {κ : Ord} {T : Binary α}

structure BoundedExtension (D V G : Z) (κ : Ord) : Prop extends PrefixExtension D G V where
  base : ModelsZF D
  high : κ.toZFSet ∈ D
  limit : Order.IsSuccLimit κ
  regular : Regular D V κ

def First (T : Binary α) (V : Z) (v : Env α) (x y : Z) : Prop :=
  T V v x y ∧ ∀ z ∈ y, ¬ T V v x z

theorem first_code (h : Forcing.Definable T) : Forcing.Definable (First T) := by
  intro β f x y
  unfold First
  apply Expressible.conj
  · exact h f x y
  apply Expressible.boundedAll
  apply Expressible.neg
  exact h (some ∘ f) (some x) none

namespace BoundedExtension
variable (e : BoundedExtension D V G κ)
include e

theorem ordinal {i : Ord} (h : i < κ) : i.toZFSet ∈ D :=
  e.base.trans _ e.high (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)

theorem rank {i : Ord} (h : i < κ) : rankIn D i ∈ rankIn D κ :=
  rankIn_iff.mpr ⟨e.base.rank_mem (e.ordinal h),(rankIn_le _ _).trans_lt h⟩

theorem small {i : Ord} (h : i < κ) : i.toZFSet ∈ rankIn D κ :=
  rankIn_iff.mpr ⟨e.ordinal h,(Ordinal.rank_toZFSet _).trans_lt h⟩

theorem graph : graphOn (rankIn D κ) (val G) ∈ V := by
  apply valuation_graph e.model (rankIn_trans e.base.trans _) (rankIn_trans e.model.trans _)
    (e.ground (e.base.rank_mem e.high)) (e.model.rank_mem (e.ground e.high)) e.generic
  intro t ht
  obtain ⟨h,lt⟩ := rankIn_iff.mp ht
  exact rankIn_iff.mpr ⟨(e.evaluates _).mpr ⟨t,h,rfl⟩,(val_rank G t).trans_lt lt⟩

theorem bound {n : ℕ} {T : Binary (Fin n)} (h : Forcing.Definable T)
    {v : Fin n → Z} (hv : InModel V v) (hx : X ∈ rankIn D κ) :
    ∃ a < κ, ∀ x ∈ X, (∃ i < κ, T V v x i.toZFSet) → ∃ i < a, T V v x i.toZFSet := by
  let F := filterPairs (prod X κ.toZFSet) (First T V v)
  have hp := e.model.product (e.ground (rankIn_iff.mp hx).1) (e.ground e.high)
  have hf : F ∈ V := by
    let f : Fin n → Option (Option (Option (Fin n))) := some ∘ some ∘ some
    obtain ⟨p,hp'⟩ := first_code h f (some none) none
    apply e.model.filter hp _ v hv p
    intro x a y b z c
    exact hp' V e.model.trans (fun _ => False) (bindVar y (bindVar x (bindVar z v)))
      (((hv.cons (e.model.trans _ hp c)).cons a).cons b)
  have u : UniqueValues F := by
    intro x y z a b
    obtain ⟨ap,k⟩ := pair_filterPairs.mp a
    obtain ⟨bp,l⟩ := pair_filterPairs.mp b
    obtain ⟨i,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (pair_mem_prod.mp ap).2
    obtain ⟨j,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (pair_mem_prod.mp bp).2
    rcases lt_trichotomy i j with ij|ij|ij
    · exact False.elim (l.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ij) k.1)
    · exact congrArg _ ij
    · exact False.elim (k.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ij) l.1)
  obtain ⟨a,ha,k⟩ := e.regular X hx F hf u
  refine ⟨a,ha,?_⟩
  intro x h' hex
  obtain ⟨i,⟨lt,test⟩,low⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : Ord → Ord → Prop)).has_min
      {i | i < κ ∧ T V v x i.toZFSet} hex
  refine ⟨i,k _ h' i lt (pair_filterPairs.mpr
    ⟨pair_mem_prod.mpr ⟨h',Ordinal.toZFSet_mem_toZFSet_iff.mpr lt⟩,test,?_⟩),test⟩
  intro y hy
  obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
  exact fun r => low j ⟨hj.trans lt,r⟩ hj

end BoundedExtension
end
end UniversalDet.Limit
