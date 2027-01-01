import SieveInventory
import TransportTree

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


open Descriptive Foundations ExteriorHigh
variable {K : Z} {χ : Ord}

theorem complete_at (m : ModelsZF W) (u : IsMeasure W I U) (hk : K ∈ W)
    (h : CompleteBelow W K U) : Sieve.completeBelow (Sieve.inside W) I U K := by
  intro J hj F f
  obtain ⟨hf,fn⟩ := maps_iff.mp f
  obtain ⟨S,t,k⟩ := h J hj F hf fn
  have hi := dom u
  have hJ := m.trans _ hk hj
  have hu := u.internal
  have e : (fun i => ∀ j A, Sieve.atGraph F j A → i ∈ A) =
      (fun i => ∀ j ∈ J, ∀ A ∈ U, pair j A ∈ F → i ∈ A) := by
    funext i
    exact propext ⟨fun g j _ A _ a => g j A (at_iff.mpr a),
      fun g j A a => g j (pair_mem_prod.mp (fn.1 (at_iff.mp a))).1
        A (pair_mem_prod.mp (fn.1 (at_iff.mp a))).2 (at_iff.mp a)⟩
  rw [large_iff,e]
  apply u.upward _ t _ (mem_powers.mpr ⟨Rel.sep m hi (by model),sep_subset⟩)
  exact fun _ a => mem_sep.mpr ⟨(u.parts t).2 a,fun j b A _ c => k j b A c a⟩

theorem length_set (m : ModelsZF W) (hk : K ∈ W) (n : ℕ) :
    Sieve.lengthSet (Sieve.inside W) K (natZ n) (tuples W K n) :=
  ⟨tuples_mem m hk n,fun _ => ⟨fun h => maps_iff.mpr (Foundations.Tower.book_iff.mp h),
    fun h => (tuple_iff m hk).mpr (maps_iff.mp h).2⟩⟩

theorem restriction_iff (m : ModelsZF W) (hk : K ∈ W) {n k : ℕ}
    (l : k ≤ n) (b : B ⊆ tuples W K k) :
    Sieve.large (tuples W K n) U (fun u => ∃ v, v ∈ B ∧
      Sieve.restricts (Sieve.inside W) u (natZ k) v) ↔ restrictPre W K n B ∈ U := by
  rw [large_iff]
  apply iff_of_eq
  congr 1
  ext u
  by_cases hu : u ∈ tuples W K n
  · obtain ⟨w,r,rfl⟩ := posZ_onto ((tuple_iff m hk).mp hu)
    subst n
    rw [mem_sep,and_iff_right hu,restriction m hk w l b]
    exact ⟨fun ⟨_,p,t⟩ => (restrict_pos m hk w l).mp t ▸ p,
      fun h => ⟨_,h,(restrict_pos m hk w l).mpr rfl⟩⟩
  · simp only [restrictPre,mem_sep,hu,false_and]

theorem label_iff {μ : List (Letter X) → Z} {l : List (Letter X)} :
    Sieve.atGraph (labels μ) (posZ l) U ↔ U = μ l := by
  rw [at_iff,labels,mem_range]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨e,rfl⟩ := pair_inj.mp h
    rw [posZ_injective e]
  · rintro rfl
    exact ⟨l,rfl⟩

theorem label_cases {μ : List (Letter X) → Z} (a : Sieve.atGraph (labels μ) i U) :
    ∃ l : List (Letter X), i = posZ l ∧ U = μ l := by
  obtain ⟨l,e⟩ := mem_range.mp (at_iff.mp a)
  exact ⟨l,(pair_inj.mp e).1.symm,(pair_inj.mp e).2.symm⟩

theorem label_graph (m : ModelsZF W) (hx : X ∈ W) (hc : χ.toZFSet ∈ W)
    {μ : List (Letter X) → Z} (s : ExteriorHigh.System W X K χ μ) :
    Sieve.labels (Sieve.inside W) X K (labels μ) χ.toZFSet := by
  have hk := s.support
  refine ⟨⟨s.internal,?_,?_⟩,?_,?_⟩
  · intro p h
    obtain ⟨l,rfl⟩ := mem_range.mp h
    exact ⟨_,_,⟨_,(fin_iff m).mpr (natZ_in_omega _),maps_iff.mpr
      ⟨posZ_internal m hx _,posZ_isFunc l⟩⟩,pair_iff.mpr rfl⟩
  · rintro a ⟨i,t,g⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases ((fin_iff m).mp t)
    obtain ⟨l,_,rfl⟩ := posZ_onto (maps_iff.mp g).2
    exact ⟨_,label_iff.mpr rfl,fun _ => label_iff.mp⟩
  · intro a U i p f
    obtain ⟨l,rfl,rfl⟩ := label_cases p
    obtain rfl := length_of (maps_iff.mp f).2
    exact ⟨_,length_set m hk _,(measure_iff m).mpr (s.measure l),
      complete_at m (s.measure l) hc (s.complete l)⟩
  · intro a b i j U V p q f l g
    obtain ⟨w,rfl,rfl⟩ := label_cases p
    obtain rfl := length_of (maps_iff.mp f).2
    obtain ⟨k,t,rfl⟩ := natZ_cases l
    obtain rfl := (restrict_pos m hx w t.le).mp g
    obtain rfl := label_iff.mp q
    refine ⟨_,_,length_set m hk _,length_set m hk _,?_⟩
    intro B hb sub
    have e : B ⊆ tuples W K k := fun _ => sub _
    exact (s.projects w k t.le B hb e).trans (restriction_iff m hk t.le e).symm


end
end SieveTransport
