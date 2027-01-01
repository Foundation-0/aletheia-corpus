import Foundations.ProgramBatch

/-! A query in a varying transitive world. The world may depend
on the current finite history, and the answers lie inside it. -/
namespace UniversalDet.Foundations.Program
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}

def Local (p : Form (ι ⊕ Fin n)) : Batch (Option ι) n := fun _ v w =>
  InModel (v none) w ∧ Holds (v none) p (Sum.elim (v ∘ some) w)

theorem local_code (p : Form (ι ⊕ Fin n)) : Block.Code (Local p) := by
  intro β f g
  unfold Local InModel
  apply Expressible.conj
  · apply finite_all
    intro i
    firstOrder
  let h := Sum.elim (f ∘ some) g
  have c : Expressible (fun _ r => Holds (r (f none)) p (r ∘ h)) :=
    ⟨Limit.relativize (f none) h p,fun _ t S r k =>
      Limit.sat_relativize_pred S (fun _ a => t _ (k _) a) p _ h r rfl⟩
  apply Block.change c
  intro W r
  rw [show r ∘ h = Sum.elim (r ∘ f ∘ some) (r ∘ g) by funext i; cases i <;> rfl]
  rfl

theorem ask [Fintype ι] (b' : Base M P) (q : Op M P) (v : ι → Op M P)
    {T : Batch ι n} (c : Block.Code T) :
    ∃ u : Fin n → Op M P, ∀ x ∈ P, (q x).IsTransitive →
      InModel (q x) (inputs v x) → (∃ w, InModel (q x) w ∧ T (q x) (inputs v x) w) →
      InModel (q x) (inputs u x) ∧ T (q x) (inputs v x) (inputs u x) := by
  obtain ⟨p,e⟩ := c (Sum.inl : ι → ι ⊕ Fin n) Sum.inr
  let a : Option ι → Op M P := fun i => Option.elim i q v
  obtain ⟨u,g⟩ := batch b' a (local_code p)
  refine ⟨u,?_⟩
  rintro x i t r ⟨w,l,y⟩
  have z (w : Fin n → Z) (l : InModel (q x) w) :
      Holds (q x) p (Sum.elim (inputs v x) w) ↔ T (q x) (inputs v x) w := by
    apply e (q x) t (fun _ => False) (Sum.elim (inputs v x) w)
    rintro (j|j)
    · exact r j
    exact l j
  obtain ⟨k,h⟩ := g _ i ⟨w,fun j => b'.inner.1.trans _ (q.maps _ i) (l j),l,(z _ l).mpr y⟩
  exact ⟨k,(z _ k).mp h⟩

end
end UniversalDet.Foundations.Program
