import Continuum.IndexCovers
namespace CanonicalContinuum.Width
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
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {Φ : Query}

theorem answer (v : ModelsZFC V) (l : Omega.Big V κ) (k : K ∈ V)
    (d : D ∈ V) (b : D ⊆ space V K)
    (c : ∀ F ∈ V, UniqueValues F → priorSet K Λ D F ∈ D)
    (e : Readable Φ) (j' : J ∈ V) (t' : Lists V Λ J)
    (x' : X ∈ D) : ∃ H ∈ D, X ⊆ H ∧ Queries Φ V J D Λ H := by
  let S := menu Φ V J D
  have find (p) (u : p ∈ J)
      (r : ∀ X ∈ D, ∃ Y ∈ D, Φ V p Y ∧ ∀ x ∈ X, x ∈ Y) :
      D.sep (Φ V p) ∈ S := by
    have q := v.1.trans _ j' u
    have h : D.sep (Φ V p) ∈ V := (e (some (0 : Fin 1)) none).sep v.1 d (fun _ => p) (fun _ => q)
    refine mem_sep.mpr ⟨in_space.mpr ⟨sep_subset,h⟩,?_,p,u,?_⟩
    · intro A a'
      obtain ⟨Y,i,a,z⟩ := r _ a'
      exact ⟨Y,mem_sep.mpr ⟨i,a⟩,z⟩
    exact fun _ i => mem_sep.trans (and_iff_right i)
  by_cases n : S.Nonempty
  · have a : System V Λ K D S := by
      refine ⟨d,b,menu_mem v.1 e j' d,menu_size v.1 l.card.1 e j' d t',n,?_,c⟩
      intro E i
      obtain ⟨w,r,_⟩ := mem_sep.mp i
      exact ⟨(in_space.mp w).1,fun _ a => r _ a⟩
    obtain ⟨H,h,s',w⟩ := a.approximate v l k x'
    refine ⟨H,h,s',?_⟩
    intro p u r A a' z
    obtain ⟨Y,i,q⟩ := w _ (find _ u r) _ a' z
    refine ⟨Y,(mem_sep.mp i).1,(mem_sep.mp i).2,?_⟩
    intro x t
    exact ⟨fun g => (mem_inter.mp (q ▸ mem_inter.mpr ⟨g,t⟩ : x ∈ Y ∩ A)).1,
      fun g => (mem_inter.mp (q.symm ▸ mem_inter.mpr ⟨g,t⟩ : x ∈ H ∩ A)).1⟩
  exact ⟨X,x',fun _ i => i,fun p u r => (n ⟨_,find p u r⟩).elim⟩

theorem common (v : ModelsZFC V) (l : Omega.Big V κ)
    (a' : A ∈ V) (b' : B ∈ V) (n : B.Nonempty)
    (e : Readable Φ) (j' : J ∈ V) (t' : Lists V Λ J) (x' : X ∈ Thin V Λ A B) :
    ∃ H ∈ Thin V Λ A B, X ⊆ H ∧ Queries Φ V J (Thin V Λ A B) Λ H := by
  have d := thin_mem v.1 l.card.1 a' b'
  exact answer v l (v.1.product a' b') d (fun _ i => (mem_sep.mp i).1)
    (fun _ i j => thin_union v l.card.1 a' b' l.uncountable.le n d (fun _ u => u) i j) e j' t' x'

theorem from_ground (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G)
    (l : Omega.Big V₁ κ) (q : Short M κ P) (a' : A ∈ M) (b' : B ∈ M) (n : B.Nonempty)
    (u : p ∈ J) (t' : ∀ x ∈ V₁, Φ V₁ p x ↔ x ∈ M)
    (h : H ∈ Thin V₁ Λ A B) (w : Queries Φ V₁ J (Thin V₁ Λ A B) Λ H) : H ∈ M := by
  have v := o.zfc g m.2
  have k := Successor.old_ordinal o l.card.1
  have s' := o.ground g
  have z : ∀ X ∈ Thin V₁ Λ A B, ∃ Y ∈ Thin V₁ Λ A B, Φ V₁ p Y ∧ ∀ x ∈ X, x ∈ Y := by
    intro X i
    obtain ⟨Y,j,r⟩ := expand m v s' (uniform_cover o g q) a' k b' l.uncountable.le n i
    have b := (in_space.mp (mem_sep.mp j).1).2
    exact ⟨Y,thin_up s' j,(t' _ (s' b)).mpr b,r⟩
  obtain ⟨r,y⟩ := in_space.mp (mem_sep.mp h).1
  refine approximated m o g q H y (fun _ i => m.1.trans _ (m.1.product a' b') (r i)) ?_
  intro C j c
  obtain ⟨Y,i,f',a⟩ := w _ u z _ (s' j) (small_iff.mpr (small_up s' c))
  have eq : H ∩ C = Y ∩ C := by
    ext x
    rw [mem_inter,mem_inter]
    exact ⟨fun r => ⟨(a x r.2).mp r.1,r.2⟩,fun r => ⟨(a x r.2).mpr r.1,r.2⟩⟩
  rw [eq]
  exact m.1.intersection ((t' _ (in_space.mp (mem_sep.mp i).1).2).mp f') j
end
end CanonicalContinuum.Width
