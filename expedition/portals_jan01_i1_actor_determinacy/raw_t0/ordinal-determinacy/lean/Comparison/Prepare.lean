import Comparison.Restricted

/-! Combining parameter requirements before taking hulls. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {W K R : Z} {P Q : Z → Z → Prop}

theorem small_mono (h : K ∈ CountableIn D X) (s : X ⊆ Y) : K ∈ CountableIn D Y := by
  obtain ⟨k,a,b⟩ := small_iff.mp h
  exact small_iff.mpr ⟨k,fun _ l => s (a _ l),b⟩

def Prepare (D : Z) (P : Z → Z → Prop) :=
  ∃ W ∈ D, ∃ K ∈ CountableIn D W, ∀ Y ∈ D, Y.IsTransitive → W ⊆ Y →
    ∀ H ∈ CountableIn D Y, K ⊆ H → Closed Y H → P Y H

namespace Prepare
theorem named (m : ModelsZF D) (ha : a ∈ D) : Prepare D (fun _ H => a ∈ H) :=
  ⟨_,m.sing ha,_,adjoin_countable m (m.sing ha) (empty_small m) (mem_singleton.mpr rfl),
    fun _ _ _ _ _ _ h _ => h (mem_insert _ _)⟩

theorem bound (m : ModelsZF D) (ha : a ∈ D) : Prepare D (fun Y _ => a ∈ Y) :=
  ⟨_,m.sing ha,_,empty_small m,fun _ _ _ s _ _ _ _ => s (mem_singleton.mpr rfl)⟩

theorem naturals (m : ModelsZF D) : Prepare D (fun _ H => omegaZ ⊆ H) :=
  ⟨_,m.omega_mem,_,omega_small m (fun _ h => h),fun _ _ _ _ _ _ h _ => h⟩

theorem both (m : ModelsZF D) (dc : DC D) (p : Prepare D P) (q : Prepare D Q) :
    Prepare D (fun Y H => P Y H ∧ Q Y H) := by
  obtain ⟨W,hw,K,hk,h⟩ := p
  obtain ⟨V,hv,L,hl,k⟩ := q
  have a : W ⊆ W ∪ V := fun _ t => mem_union.mpr (.inl t)
  have b : V ⊆ W ∪ V := fun _ t => mem_union.mpr (.inr t)
  have u := m.un hw hv
  refine ⟨_,u,_,combine_small m dc u (small_mono hk a) (small_mono hl b),?_⟩
  intro Y hy tr s H hh t c
  exact ⟨h Y hy tr (fun _ l => s (a l)) H hh (fun _ l => t (mem_union.mpr (.inl l))) c,
    k Y hy tr (fun _ l => s (b l)) H hh (fun _ l => t (mem_union.mpr (.inr l))) c⟩

theorem refine_of (p : Prepare D P)
    (h : ∀ Y ∈ D, Y.IsTransitive → ∀ H ∈ CountableIn D Y, Closed Y H → P Y H → Q Y H) :
    Prepare D Q := by
  obtain ⟨W,hw,K,hk,v⟩ := p
  exact ⟨_,hw,_,hk,fun Y hy tr s H hh t c => h Y hy tr H hh c (v Y hy tr s H hh t c)⟩

theorem realize (m : ModelsZF D) (hx : X ∈ D) (p : Prepare D P) :
    ∃ Y ∈ D, Y.IsTransitive ∧ X ⊆ Y ∧ ∃ K ∈ CountableIn D Y,
      ∀ H ∈ CountableIn D Y, K ⊆ H → Closed Y H → P Y H := by
  obtain ⟨W,hw,K,hk,v⟩ := p
  obtain ⟨Y,hy,tr,a,b⟩ := m.bound hx hw
  exact ⟨_,hy,tr,tr _ a,_,small_mono hk (tr _ b),v Y hy tr (tr _ b)⟩

theorem large (m : ModelsZF D) (hx : X ∈ D) (ha : A ∈ powers D (CountableIn D X))
    (p : Prepare D (fun _ H => H ∩ X ∈ A)) : A ∈ quasi D X :=
  quasi_iff.mpr ⟨ha,realize m hx p⟩
end Prepare

theorem Closed.positions (m : ModelsZF D) (hx : X ∈ D) (tr : Y.IsTransitive)
    (pos : Positions D X ∈ Y) (c : Closed Y H) (ω : omegaZ ⊆ H)
    (s : C ⊆ X) (t : C ⊆ H) (l : List (Letter C)) : posZ l ∈ H := by
  have present (l : List (Letter C)) : posZ l ∈ Y := by
    rw [← same_pos s l]
    exact tr _ pos (position m hx _)
  induction l using List.reverseRecOn with
  | nil =>
    have e : posZ ([] : List (Letter C)) = natZ 0 := by
      ext z; simp [posZ_mem_iff,natZ]
    exact e.symm ▸ ω (natZ_in_omega 0)
  | append_singleton l a ih =>
    have eq : posZ (l ++ [a]) = insert (pair (natZ l.length) a.val) (posZ l) := by
      ext z
      rw [posZ_mem_iff,mem_insert_iff,posZ_mem_iff]
      constructor
      · rintro ⟨i,h,rfl⟩
        by_cases k : i < l.length
        · exact .inr ⟨i,k,by rw [List.getElem_append_left k]⟩
        · have e : i = l.length := by simp only [List.length_append,List.length_singleton] at h; omega
          subst i
          simp
      · rintro (rfl|⟨i,h,rfl⟩)
        · exact ⟨l.length,by simp,by simp⟩
        · exact ⟨i,by simp; omega,by rw [List.getElem_append_left h]⟩
    have k := present (l ++ [a])
    rw [eq] at k ⊢
    exact c.inserted (c.pairing (ω (natZ_in_omega _)) (t a.property)
      (tr _ k (mem_insert _ _))) ih k

end
end UniversalDet.TA
