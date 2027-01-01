import Goldberg.Cut

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}

def Project (D : Z) (p : Z → Z → Prop) := ∃ K, Represented D K p
def Positive (D : Z) (p : Z → Prop) := Project D fun x _ => p x
def Both (D : Z) (p : Z → Prop) := Positive D p ∧ Positive D fun x => ¬ p x

theorem raise_labels (h : Represented D K p₂) (d : Bound D L) (b : K ⊆ L) :
    Represented D L p₂ := by
  obtain ⟨T,c,l⟩ := h
  refine ⟨T,c.enlarge d b,?_⟩
  intro x a y q
  rw [l _ a _ q]
  exact ⟨fun ⟨_,k,e⟩ => ⟨_,enlarge b k,e⟩,fun ⟨_,_,e⟩ => ⟨_,(c.types e).2.2,e⟩⟩

theorem natural_bound (m : ModelsZF D) : Bound D omegaZ :=
  ⟨m,m.omega_mem,isOrdinal_toZFSet _,fun _ h => h⟩

theorem Project.bound (m : ModelsZF D) (h : Project D p₂) :
    ∃ K, Bound D K ∧ Represented D K p₂ := by
  obtain ⟨K,r⟩ := h
  obtain ⟨T,c,l⟩ := r
  by_cases e : K ∈ omegaZ
  · exact ⟨_,natural_bound m,raise_labels ⟨T,c,l⟩ (natural_bound m) ((natural_bound m).ord.subset_of_mem e)⟩
  exact ⟨_,⟨m,c.labels,c.ord,(c.ord.notMem_iff_subset (natural_bound m).ord).mp e⟩,T,c,l⟩

theorem common_labels (m : ModelsZF D) (a : Project D p₂) (b : Project D q₂) :
    ∃ K, Bound D K ∧ Represented D K p₂ ∧ Represented D K q₂ := by
  obtain ⟨K,d,h⟩ := a.bound m
  obtain ⟨L,e,g⟩ := b.bound m
  by_cases l : K ∈ L
  · exact ⟨_,e,raise_labels h e (e.ord.subset_of_mem l),g⟩
  exact ⟨_,d,h,raise_labels g d ((d.ord.notMem_iff_subset e.ord).mp l)⟩

theorem Project.iff (a : Project D p₂)
    (h : ∀ x ∈ Cantor D, ∀ y ∈ Cantor D, p₂ x y ↔ q₂ x y) : Project D q₂ := by
  obtain ⟨_,g⟩ := a
  exact ⟨_,g.congr h⟩

theorem Positive.iff (a : Positive D p₀)
    (h : ∀ x ∈ Cantor D, p₀ x ↔ q₀ x) : Positive D q₀ :=
  Project.iff a (fun _ e _ _ => h _ e)

theorem Positive.or (m : ModelsZF D) (a : Positive D p₀) (b : Positive D q₀) :
    Positive D fun x => p₀ x ∨ q₀ x := by
  obtain ⟨K,d,h,g⟩ := common_labels m a b
  exact ⟨_,h.union d g⟩

theorem Project.exists_real (m : ModelsZF D) (a : Project D p₂) :
    Positive D fun x => ∃ y ∈ Cantor D, p₂ x y := by
  obtain ⟨K,d,h⟩ := a.bound m
  exact ⟨K,(h.compose d (everything d)).congr (by intro x _ y _; simp)⟩

theorem Project.all_real (m : ModelsZF D) (dc : DC D) (ad : AD D) (a : Project D p₂) :
    Positive D fun x => ∀ y ∈ Cantor D, p₂ x y := by
  obtain ⟨_,h⟩ := a
  exact universal m dc ad h

theorem top (m : ModelsZF D) : Positive D fun _ => True :=
  ⟨_,everything (natural_bound m)⟩


end
end VerificationMaster.Goldberg
