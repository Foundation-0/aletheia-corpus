import Goldberg.Merged

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

open Foundations Construct
variable {α β : Type} {f : Z → Z} {d' : α → Z}

variable {φ : Form (Fin 2)} {T' : Z}

variable {dd : Dictionary}

theorem CollectionOf.unique (v : CollectionOf φ z dd D A)
    (a : Assembled D J K A I R) (b : Assembled D J K A I S) : R = S := by
  have u : Joined φ z dd D A J K I R := ⟨v,a⟩
  have w : Joined φ z dd D A J K I S := ⟨v,b⟩
  have eq := (u.reading.unique w.reading).2
  have h (x) (i : x ∈ I) (y) (j : y ∈ I) : pair x y ∈ R ↔ pair x y ∈ S := by
    rw [←u.realizes.member i j,←w.realizes.member i j,eq _ i,eq _ j]
  ext t
  constructor
  · intro r
    obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp (a.2.2.2.1 r)
    exact (h _ i _ j).mp r
  intro s
  obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp (b.2.2.2.1 s)
  exact (h _ i _ j).mpr s

theorem fuse (gr : Growing D J K A) (dc : DC D) (v : CollectionOf φ z dd D A) :
    Reading φ z dd (lengthOf D (terrain J A) (dataSet J A)) (terrain J A)
      (score D (terrain J A) (dataSet J A)) ∧
    Assembled D J K A (terrain J A) (dataSet J A) := by
  have h := gr.glue dc (fun _ _ _ => v.unique)
  exact ⟨(Joined.mk v h).reading,h⟩

theorem first_witness (gr : Growing D J K A) (dc : DC D) (v : CollectionOf φ z dd D A)
    (c : ∀ y ∈ Cantor D, ∃ p ∈ A, ∃ x ∈ region p, dd.parameter x = y) :
    ∃ M ∈ D, ∃ T ∈ D, ∃ I ∈ D, ∃ H ∈ D, Origin φ M (Cantor D) z T I H ∧
      (∀ x ∈ M, ∃ u ∈ terrain J A, score D (terrain J A) (dataSet J A) u = x) ∧
      entryAt φ (Cantor D) z (strata (Cantor D) T) ∧
      ∀ t ∈ T, ¬ entryAt φ (Cantor D) z (strata (Cantor D) t) := by
  obtain ⟨d,h⟩ := fuse gr dc v
  have m := gr.model
  have k := h.interpreted m
  have u := d.first
  have a := m.trans _ k.target
  have e : score D (terrain J A) (dataSet J A) dd.base = Cantor D := by
    ext y
    constructor
    · exact fun t => mem_powers.mpr ⟨m.trans _ (a u.seed) t,d.reals _ t⟩
    intro t
    obtain ⟨_,i,_,j,rfl⟩ := c _ t
    exact d.inside _ (gr.covers i j)
  rw [e] at u
  exact ⟨_,k.target,_,a (u.display u.top),_,a u.time,_,a u.book,u,
    fun _ j => (k.range _).mp j,u.first⟩

end
end VerificationMaster.Goldberg
