import Goldberg.Heredity

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {α β γ : Type} {M N O : Z} {f g h : (α → Z) → Z} {P : (α → Z) → Z → Prop}
variable {A₀ : Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary} {key : TruthKey}

theorem ht_ex (t : X.IsTransitive) (h : Tm X f)
    (p : Boundary.Rel X (fun v : Option α → Z => P (v ∘ some) (v none))) :
    Boundary.Rel X (fun v => ∃ x ∈ f v, P v x) := by
  apply (Rel.ex (P := fun v x => x ∈ f v ∧ P v x)
    (((Tm.var none).mem (h.lift some)).conj p)).iff_of
  intro v hv
  exact ⟨fun ⟨x,_,k⟩ => ⟨x,k⟩,fun ⟨x,hx,k⟩ => ⟨x,t _ (h.closed v hv) hx,hx,k⟩⟩

theorem ht_all (t : X.IsTransitive) (h : Tm X f)
    (p : Boundary.Rel X (fun v : Option α → Z => P (v ∘ some) (v none))) :
    Boundary.Rel X (fun v => ∀ x ∈ f v, P v x) :=
  (ht_ex (P := fun v x => ¬ P v x) t h p.neg).neg.iff_of (by simp)

theorem ht_by_mem (t : X.IsTransitive) (c : ∀ v, InModel X v → f v ∈ X)
    (p : Boundary.Rel X (fun v : Option α → Z => v none ∈ f (v ∘ some))) :
    Tm X f := by
  refine ⟨c,?_⟩
  let l : Option α → Option (Option α) := Option.map some
  apply (Rel.all (P := fun v : Option α → Z => fun x => x ∈ v none ↔ x ∈ f (v ∘ some))
    ((Rel.varMem none (some none)).iff (p.lift l))).iff_of
  intro v hv
  constructor
  · intro h
    ext x
    exact ⟨fun k => (h _ (t _ (hv none) k)).mp k,
      fun k => (h _ (t _ (c _ (fun j => hv (some j))) k)).mpr k⟩
  intro e x _
  rw [e]

theorem ht_two (m : ModelsZF D) (dc : DC D) (a : Tm (hereditary D) f) (b : Tm (hereditary D) g) :
    Tm (hereditary D) (fun v => ({f v,g v} : Z)) := by
  apply ht_by_mem (objects_trans m m.omega_mem)
    (fun v h => hc_pairSet m dc (a.closed v h) (b.closed v h))
  exact (a.graph.disj b.graph).iff_of (fun _ _ => mem_pair.symm)

theorem ht_pair (m : ModelsZF D) (dc : DC D) (a : Tm (hereditary D) f) (b : Tm (hereditary D) g) :
    Tm (hereditary D) (fun v => pair (f v) (g v)) :=
  ht_two m dc (by simpa using ht_two m dc a a) (ht_two m dc a b)

theorem ht_union (m : ModelsZF D) (dc : DC D) (a : Tm (hereditary D) f) :
    Tm (hereditary D) (fun v => ⋃₀ f v) := by
  have t := objects_trans m m.omega_mem
  apply ht_by_mem t (fun v h => hc_unions m dc (a.closed v h))
  exact (ht_ex (P := fun v : Option α → Z => fun x => v none ∈ x) t (a.lift some)
    (Rel.varMem (some none) none)).iff_of (fun _ _ => mem_sUnion.symm)

end
end VerificationMaster.Goldberg
