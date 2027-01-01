import Goldberg.FiniteBind

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}

theorem exists_code {n : ℕ} (ψ : Form (Option (Fin n))) (i j : α) :
    Expressible (fun _ v => ∃ w, InModel (v i) w ∧ definedBy (v i) (v j) ψ w) := by
  apply tuple_bind i
  intro β a b
  exact by_code ψ (a i) (a j) b

theorem Passage.subset_exists (ps : Passage M N f) (a : X ∈ M)
    {n : ℕ} (ψ : Form (Option (Fin n))) (v : Fin n → Z) (t : InModel X v)
    (h : ∃ B ∈ N, definedBy (f X) B ψ (f ∘ v)) :
    ∃ B ∈ M, definedBy X B ψ v := by
  have q : Expressible (fun W (v : Option (Fin n) → Z) =>
      ∃ B ∈ W, definedBy (v none) B ψ (v ∘ some)) := by
    apply Expressible.bound
    exact by_code ψ (some none) none (some ∘ some)
  exact (ps.transfer (d' := bindVar X v) q
    (Limit.in_bind a fun i => ps.source _ a (t i))).mpr h

theorem found_code {n : ℕ} (ψ : Form (Option (Fin n))) (i j k : α) :
    Expressible (fun W v => ∃ t ∈ v j, ∃ X ∈ W, pair t X ∈ v i ∧
      ∃ w, InModel X w ∧ definedBy X (v k) ψ w) := by
  apply Expressible.bounded
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  exact exists_code ψ none (some (some k))

theorem Over.recover_subset (v : Over M X I H N Y J G f)
    (h : Chronicle N Y J G) (a : i ∈ I) (b : B ∈ M) (k : j ∈ f i)
    (w : Construct.Definable (ev G j) ∅ (f B)) :
    ∃ t ∈ i, Construct.Definable (ev H t) ∅ B := by
  obtain ⟨n,ψ,u,t,l⟩ := defined_iff.mp w
  have s := v.ledger
  have g := h.ord.mem_trans k ((v.minute (s.display a)).mp a)
  have e := v.passage.transfer (d' := ![H,i,B]) (found_code ψ 0 1 2)
    (by intro r; fin_cases r; exact s.book; exact s.display a; exact b)
  have u' : pair j (ev G j) ∈ f H := v.book.symm ▸ h.lines _ g
  obtain ⟨x,j',Z,_,z,_,q,r⟩ := e.mpr ⟨_,k,_,h.old g,u',_,t,l⟩
  change pair x Z ∈ H at z
  exact ⟨_,j',by rw [ev_eq s.unique z]; exact defined_iff.mpr ⟨_,ψ,_,q,r⟩⟩

end
end VerificationMaster.Goldberg
