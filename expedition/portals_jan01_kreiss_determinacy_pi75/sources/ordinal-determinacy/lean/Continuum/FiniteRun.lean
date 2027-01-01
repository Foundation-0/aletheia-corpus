import Continuum.CodedBoundaries
namespace CanonicalContinuum.Invariance
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open UniversalDet.Foundations
noncomputable section
variable {M N V W D B P R G H A X Y F J K T L U I p q x y z r i j f g : Z}
variable {κ δ α β γ ε : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "V₁" => extension M G

open Iteration
variable {τ : UniversalDet.Ord}

theorem run (b : Base M P R) (hi : τ.toZFSet ∈ M)
    (dc : HistoryDC M τ)
    (closed : ∀ α < τ, ∀ F ∈ M, IsFunc α.toZFSet P F → Descends α.toZFSet P R F →
      ∃ t ∈ P, BelowList α.toZFSet P R F t)
    (hd : D ∈ M) (dense : DenseAt τ.toZFSet P R D) (hp : p ∈ P) :
    ∃ F ∈ M, IsFunc τ.toZFSet P F ∧
      ∀ i ∈ τ.toZFSet, ∀ y, pair i y ∈ F → Iteration.Ready P R D p F i y := by
  have tr := (isOrdinal_toZFSet τ).isTransitive
  obtain ⟨F,hf,f,step⟩ := dc _ b.order.conditions _ (chooseBelow_mem b hi hd hp)
    (chooseBelow_total hp tr)
  have all : ∀ i ∈ τ.toZFSet, ∀ y, pair i y ∈ F → Iteration.Ready P R D p F i y := by
    intro i
    induction i using ZFSet.inductionOn with
    | _ i ih =>
      intro hI y hy
      have low : ∀ j ∈ i, ∀ x, pair j x ∈ takeBelow i F → Iteration.Ready P R D p F j x :=
        fun j hj x hx => ih j hj (tr _ hI hj) x (take_pair.mp hx).1
      have desc : Descends i P R (takeBelow i F) := by
        intro j hj k hk x _ u hu hx hu'
        exact (low j hj x hx).2.2 k hk u hu (take_pair.mp hu').1
      have hcut := take_mem b.model (b.model.trans _ hi hI) hf
      have cut := take_function f (tr _ hI)
      obtain ⟨α,hα,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hI
      obtain ⟨s,hs,hsp,lower⟩ := bound_and_seed b hp cut
        (fun j hj x hx => (low j hj x hx).1) (closed α hα _ hcut cut desc)
      obtain ⟨t,ht,hts,hit⟩ := dense _ hI s hs
      have good : ∃ t ∈ P, Iteration.Ready P R D p (takeBelow α.toZFSet F) α.toZFSet t :=
        ⟨_,ht,b.chain hts hsp,hit,fun j hj x hx h => b.chain hts (lower j hj x hx h)⟩
      obtain ⟨_,k,_,g,h⟩ := pair_filterPairs.mp (step _ hI _ hy)
      rw [equal_length g cut] at h
      obtain ⟨h₁,h₂,h₃⟩ := h.resolve_left (fun no => no good)
      exact ⟨h₁,h₂,fun j hj x hx h => h₃ _ hj _ hx (take_pair.mpr ⟨h,hj⟩)⟩
  exact ⟨_,hf,f,all⟩

theorem finite_bound (b : Base M P R) (hp : p ∈ P) (l : α < Ordinal.omega0)
    (f : IsFunc α.toZFSet P F) (e : Descends α.toZFSet P R F) :
    ∃ t ∈ P, BelowList α.toZFSet P R F t := by
  obtain ⟨n,r⟩ := omegaZ_cases (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  rw [← r] at f e ⊢
  have h : ∀ i ∈ natZ n, ∃ k < n, natZ k = i := by
    intro i u
    obtain ⟨k,rfl⟩ := omegaZ_cases ((isOrdinal_toZFSet Ordinal.omega0).mem_trans u (natZ_in_omega n))
    exact ⟨k,natZ_lt.mp u,rfl⟩
  cases n with
  | zero =>
    refine ⟨p,hp,?_⟩
    intro i a
    obtain ⟨k,j,_⟩ := h i a
    exact (Nat.not_lt_zero _ j).elim
  | succ n =>
    have u := natZ_lt.mpr (Nat.lt_succ_self n)
    obtain ⟨x,k,_⟩ := f.2 _ u
    have j := (pair_mem_prod.mp (f.1 k)).2
    refine ⟨x,j,?_⟩
    intro i a y c t
    obtain ⟨m,q,rfl⟩ := h i a
    rcases (Nat.le_of_lt_succ q).eq_or_lt with rfl|v
    · rw [isFunc_unique f t k]
      exact b.reflexive j
    exact e _ u _ (natZ_lt.mpr v) _ j _ c k t

end
end CanonicalContinuum.Invariance
