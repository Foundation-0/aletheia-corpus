import Goldberg.BookGame

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {α β γ : Type} {M N O : Z} {f g h : (α → Z) → Z} {P : (α → Z) → Z → Prop}
variable {A₀ : Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary} {key : TruthKey}

theorem hc_term (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (t : Accessible D (hereditary D) F) {Q : (α → Z) → Prop}
    (p : Boundary.Rel (hereditary D) Q) (v : α → Z → Z)
    (a : Positive D A₀) (u : ∀ i, InputAt D F A₀ (v i)) :
    DecideOn D A₀ fun x => Q (fun i => v i x) := by
  obtain ⟨γ,_,c,w,ψ,e⟩ := p
  let b := Sum.elim v (fun i : γ => fun _ : Z => c i)
  have k : ∀ i, InputAt D F A₀ (b i) := by
    rintro (i|i)
    · exact u i
    obtain ⟨_,j,r⟩ := im_iff.mp (t.covers.2.2 (w i))
    exact .inr ⟨_,constant_at j,fun _ => r.symm⟩
  apply DecideOn.iff (mixed_truth m dc ad t ψ b a k)
  intro x i j
  have y : (fun h => b h x) = Sum.elim (fun k => v k x) c := by
    funext h; cases h <;> rfl
  rw [y]
  exact e _ (fun l => (u l).in_hc m t i j)

theorem hc_unions (m : ModelsZF D) (dc : DC D) (a : X ∈ hereditary D) :
    ⋃₀ X ∈ hereditary D := by
  have e := (hc_iff m dc).mp a
  apply hc_closed m dc
  apply union_small m dc (objects_old m m.omega_mem)
  exact small_mono e (fun _ i => (hc_iff m dc).mp i)

theorem hc_table (m : ModelsZF D) (dc : DC D) : numTable D ∈ hereditary D :=
  hc_subset m dc (hc_product m dc (hc_square m dc (omega_object m)) (omega_object m))
    (table_mem m) sep_subset

end
end VerificationMaster.Goldberg
