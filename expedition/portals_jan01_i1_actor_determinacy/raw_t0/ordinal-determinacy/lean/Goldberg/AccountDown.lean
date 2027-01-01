import Goldberg.ReadDown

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

def HasKeys (key : TruthKey) (I : Z) :=
  ∀ n : ℕ, ∀ u : Fin n → Z, InModel I u → ∀ ψ : Form (Fin n),
    left (key n ψ u) ∈ I ∧ right (key n ψ u) ∈ I

variable {key : TruthKey}

theorem Gloss.account (p' : Gloss D (roster N) R H M G)
    (m : ModelsZF D) (i : roster N ∈ D) (g : G ∈ D)
    (l : Reading φ z dd M J (ev G)) (k : roster N ⊆ J)
    (a : Includes dd z (roster N) H (ev G dd.base))
    (q : CheckTable key J S M (ev G)) (b : HasKeys key (roster N)) (t : agreesOn N R S) :
    Account D φ dd key z N R := by
  obtain ⟨F,_,ps,e,r⟩ := p'.bridge m i g
  have y : ∀ y, y ∈ H ↔ ∃ x ∈ lengthOf D (roster N) R, ev F x = y := by
    intro u
    refine ⟨r _,?_⟩
    rintro ⟨x,v,rfl⟩
    obtain ⟨_,j,rfl⟩ := (p'.collapse.range _).mp v
    rw [e _ j]; exact p'.points j
  have j (x) (h : x ∈ roster N) := (p'.collapse.range _).mpr ⟨x,h,rfl⟩
  refine ⟨fun _ u _ v => p'.member u v,ps.read_down l k a y j e,?_⟩
  intro n u d ψ
  obtain ⟨h,w⟩ := b _ u d ψ
  refine ⟨h,w,?_⟩
  have v := ps.truth ψ (d' := score D (roster N) R ∘ u) (fun _ => j _ (d _))
  rw [show ev F ∘ score D (roster N) R ∘ u = ev G ∘ u from funext fun i => e _ (d i)] at v
  exact v.trans ((q _ u (fun _ => k (d _)) ψ).2.2.trans (t _ h _ w).symm)

end
end VerificationMaster.Goldberg
