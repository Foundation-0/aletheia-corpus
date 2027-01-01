import Goldberg.HCTrial

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {α β γ : Type} {M N O : Z} {f g h : (α → Z) → Z} {P : (α → Z) → Z → Prop}
variable {A₀ : Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary} {key : TruthKey}
open Foundations Construct OrdinalDefinition
variable {n : ℕ} {P₀ : Z → Prop}

theorem hc_old (m : ModelsZF D) (a : x ∈ hereditary D) : x ∈ D :=
  m.trans _ (objects_old m m.omega_mem) a

theorem hc_func (m : ModelsZF D) (dc : DC D) (a : X ∈ hereditary D)
    (i : p ∈ D) (u : IsFunc (natZ n) X p) : p ∈ hereditary D :=
  hc_subset m dc (hc_product m dc (ht_index m n) a) i u.1

theorem hc_functions (m : ModelsZF D) (dc : DC D) (a : X ∈ hereditary D)
    (b : A ∈ D) (q : ∀ p ∈ A, IsFunc (natZ n) X p) : A ∈ hereditary D := by
  have x := hc_old m a
  have y := ((hc_iff m dc).mp a)
  have z : hereditary D ∈ D := objects_old m m.omega_mem
  have t := Prepare.both m dc (Prepare.seed z y) (Prepare.both m dc (Prepare.naturals m)
    (Prepare.bound m (Companion.positions_in m x)))
  have e : Prepare D (fun _ H => A ⊆ H) := by
    apply t.refine_of
    rintro Y _ r H _ c ⟨h,w,f⟩ p i
    obtain ⟨l,_,rfl⟩ := posZ_onto (q _ i)
    exact Closed.positions m x r f c w (fun _ y => y) h l
  obtain ⟨_,_,_,h,r⟩ := Prepare.some_hull m dc e
  exact hc_closed m dc (subset_count m h b r (fun _ i => hc_func m dc a (m.trans _ b i) (q _ i)))

theorem hc_of_table (m : ModelsZF D) (dc : DC D) (a : X ∈ hereditary D)
    (b : A ∈ D) (q : Table D (natZ n) X A P₀) : A ∈ hereditary D :=
  hc_functions m dc a b fun _ i => ((q _ (m.trans _ b i)).mp i).1

theorem table_down (m : ModelsZF D) (q : Table D i X A P₀) :
    Table (hereditary D) i X A P₀ :=
  fun _ p => q _ (hc_old m p)

theorem table_up (m : ModelsZF D) (dc : DC D) (a : X ∈ hereditary D)
    (b : A ∈ hereditary D) (q : Table (hereditary D) (natZ n) X A P₀) :
    Table D (natZ n) X A P₀ := by
  intro p i
  exact ⟨fun j => (q _ (objects_trans m m.omega_mem _ b j)).mp j,
    fun h => (q _ (hc_func m dc a i h.1)).mpr h⟩

end
end VerificationMaster.Goldberg
