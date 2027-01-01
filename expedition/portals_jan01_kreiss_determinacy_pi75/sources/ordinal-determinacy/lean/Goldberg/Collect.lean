import Goldberg.SupportAt

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {M N O : Z}

theorem uniform_height (m : ModelsZF D) (f : F ∈ D)
    (u : ∀ i ∈ omegaZ, ∃ P, RankedCover D (ev F i) P) :
    ∃ K, Bound D K ∧ ∀ i ∈ omegaZ, ∃ P ∈ D, ∃ S ∈ D, ∃ T ∈ D,
      Dual (Cantor D) (sequences D K) (ev F i) P S T := by
  obtain ⟨B,b,j⟩ := SmallRange.collect m m.omega_mem
    (P := fun i K => SupportAt D (ev F i) K) ((support_pred m f).use)
  let A := (insert omegaZ B).sep IsOrdinal
  have w := m.omega_mem
  have e : insert omegaZ B ∈ D := (show Fn D (fun x => insert omegaZ x) by
    have l := m.empty
    uniform).val b
  have a : A ∈ D := Rel.sep m e (by zf)
  have o : (⋃₀ A).IsOrdinal := union_ord fun _ t => (mem_sep.mp t).2
  have d : Bound D (⋃₀ A) :=
    ⟨m,(show Fn D (fun x => ⋃₀ x) by model).val a,o,fun _ h =>
      mem_sUnion.mpr ⟨_,mem_sep.mpr ⟨mem_insert _ _,(natural_bound m).ord⟩,h⟩⟩
  refine ⟨_,d,?_⟩
  intro i t
  obtain ⟨P,p⟩ := u _ t
  obtain ⟨L,l,q⟩ := j _ t (supported_at m p)
  exact support_enlarge m d (m.trans _ b l)
    (fun _ h => mem_sUnion.mpr ⟨_,mem_sep.mpr ⟨mem_insert_of_mem _ l,q.1⟩,h⟩) q

def deck (D A K : Z) := prod (powers D (prod (Cantor D) A))
  (prod (powers D (Space D K)) (powers D (Space D K)))

theorem deck_old (m : ModelsZF D) (a : A ∈ D) (k : K ∈ D) : deck D A K ∈ D := by
  have c := cantor_mem m
  have p := m.power _ (m.product c (m.product c (sequences_in m k)))
  exact m.product (m.power _ (m.product c a)) (m.product p p)

theorem file_entry (a : I ⊆ A) (p : P ∈ D) (s : S ∈ D) (t : T ∈ D)
    (h : Dual (Cantor D) (sequences D K) I P S T) :
    pair P (pair S T) ∈ deck D A K := by
  refine pair_mem_prod.mpr ⟨mem_powers.mpr ⟨p,?_⟩,pair_mem_prod.mpr
    ⟨mem_powers.mpr ⟨s,fun {z} j => h.2.2.1.1 z j⟩,
      mem_powers.mpr ⟨t,fun {z} j => h.2.2.2.1.1 z j⟩⟩⟩
  intro z j
  obtain ⟨x,b,y,k,rfl⟩ := mem_prod.mp (h.1.1 j)
  exact pair_mem_prod.mpr ⟨b,a k⟩

end
end VerificationMaster.Goldberg
