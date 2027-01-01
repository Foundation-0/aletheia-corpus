import Continuum.BoundTrace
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

theorem Chain.seed (t' : Chain K Λ C D X F) (l : Omega.Big V κ)
    (w : X ⊆ K) : X ⊆ U₁ := by
  have n : (∅ : Z) ∈ Λ := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
      ((show (0 : UniversalDet.Ord) ≤ Ordinal.omega0 from bot_le).trans_lt l.uncountable)
  obtain ⟨Y,a',b'⟩ := (isFunc_iff.mp t'.typed).2.2 _ n
  obtain ⟨A,_,c,_,h⟩ := t'.step _ n _ b'
  have z' : ¬ ∃ i ∈ Λ, ∃ Z ∈ D, pair i Z ∈ takeBelow ∅ F := by
    rintro ⟨_,_,_,_,j⟩
    exact notMem_empty _ (take_pair.mp j).2
  exact fun _ i' => mem_sep.mpr ⟨w i',_,n,Y,a',b',c _ (h z' _ i')⟩

theorem Chain.traces (t' : Chain K Λ C D X F) (v : ModelsZFC V) (l : Omega.Big V κ)
    (k' : K ∈ V) (d : CofinalFamily V K Λ D) (r' : F ∈ V)
    (a' : A ∈ V) (s' : Short V κ A) :
    ∃ B ∈ C, ∃ Y ∈ D, U₁ ∩ A = B ∩ A ∧ U₁ ∩ A = Y ∩ A := by
  obtain ⟨i,i',w⟩ := bounded_trace v l k' d.1 r' a' s'
  obtain ⟨Y,h,u⟩ := (isFunc_iff.mp t'.typed).2.2 _ i'
  obtain ⟨B,b',c,m,_⟩ := t'.step _ i' _ u
  have sub' : Y ⊆ U₁ := fun _ j =>
    mem_sep.mpr ⟨(in_space.mp (mem_sep.mp (d.2.1 h)).1).1 j,i,i',Y,h,u,j⟩
  have z' (x) (p : x ∈ A) (q : x ∈ U₁) : x ∈ B := by
    obtain ⟨j,t,Z,y',e,f'⟩ := w x p q
    exact m j ((isOrdinal_toZFSet κ).isTransitive _ i' t) Z y' (take_pair.mpr ⟨e,t⟩) x f'
  have eq (Z) (r : Z ⊆ U₁) (s : B ⊆ Z) : U₁ ∩ A = Z ∩ A := by
    ext x
    rw [mem_inter,mem_inter]
    exact ⟨fun a => ⟨s (z' _ a.2 a.1),a.2⟩,fun a => ⟨r a.1,a.2⟩⟩
  exact ⟨B,b',Y,h,eq _ (fun _ j => sub' (c _ j)) (fun _ j => j),eq _ sub' c⟩

structure Context (M V : Z) (κ : UniversalDet.Ord) : Prop where
  base : ModelsZFC M
  sub : M ⊆ V
  mem : κ.toZFSet ∈ M
  approx : Approximated M V κ
  covers : Cover M V (Order.succ κ)

theorem context (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G)
    (l : Omega.Big V₁ κ) (h : Short M κ P) : Context M V₁ κ := by
  have k' := Successor.old_ordinal o l.card.1
  exact ⟨m,o.ground g,k',approximated m o g h,
    cover o g (up m.1 k') (l.uncountable.trans (Order.lt_succ _))
      ((lists_iff m.1 k' o.order.conditions).mp (smaller_list h))⟩

theorem small_up (s' : M ⊆ V) (h : Short M κ A) : Short V κ A := by
  obtain ⟨α,i',F,l,v⟩ := h
  exact ⟨α,i',F,s' l,v⟩

theorem joint (v : ModelsZFC V) (l : Omega.Big V κ)
    (m : Context M V κ) (n : Context N V κ) (h : K ∈ M) (k' : K ∈ N)
    (x' : X ∈ V) (w : X ⊆ K) (size : Lists V Λ X) :
    ∃ Y ∈ M, Y ∈ N ∧ X ⊆ Y ∧ Y ⊆ K ∧ Lists V Λ Y := by
  by_cases ne : X.Nonempty
  · have i' := l.card.1
    have o : (Λ).Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l.uncountable⟩
    have c := cofinal m.base.1 v.1 m.sub m.covers h m.mem o
    have d := cofinal n.base.1 v.1 n.sub n.covers k' n.mem o
    have a' := m.sub h
    have u := (listed_iff v.1 i' o).mpr ⟨⟨w,x'⟩,ne,size⟩
    obtain ⟨F,r',t'⟩ := chain_exists v a' l c d u
    have mu := in_space.mp (prior_mem v.1 a' i' d.1 r')
    refine ⟨_,m.approx _ mu.2 (fun _ j => m.base.1.trans _ h (mu.1 j)) ?_,
      n.approx _ mu.2 (fun _ j => n.base.1.trans _ k' (mu.1 j)) ?_,t'.seed l w,mu.1,
      listed_union v a' i' l.uncountable.le d.1 d.2.1 r' (isFunc_unique t'.typed) u⟩
    · intro A b' y'
      obtain ⟨B,j,_,_,p,_⟩ := t'.traces v l a' d r' (m.sub b') (small_up m.sub y')
      rw [p]
      exact m.base.1.intersection (in_space.mp (mem_sep.mp j).1).2 b'
    intro A b' y'
    obtain ⟨_,_,B,j,_,p⟩ := t'.traces v l a' d r' (n.sub b') (small_up n.sub y')
    rw [p]
    exact n.base.1.intersection (in_space.mp (mem_sep.mp j).1).2 b'
  have eq : X = ∅ := ZFSet.ext fun _ =>
    ⟨fun j => (ne ⟨_,j⟩).elim,fun j => (notMem_empty _ j).elim⟩
  exact ⟨X,eq.symm ▸ m.base.1.empty,eq.symm ▸ n.base.1.empty,fun _ j => j,w,size⟩
end
end CanonicalContinuum.Gap
