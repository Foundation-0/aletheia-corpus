import Goldberg.BookTest

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

open Literature.Game Literature.CodesAD
variable {v₆ : Fin 6 → Z} {p₆ : Form (Option (Fin 6))} {E₀ : Z → Prop}

variable {uₙ vₙ : Fin n → Z} {Fₙ : Fin n → Text}

theorem Origin.unpack_names (o : Origin φ M X z T I H) (m : ModelsZF D)
    (h : HasDoublets X) (c : NameClosed D X) (w : omegaZ ∈ X) (s : X ⊆ Cantor D) :
    Unpacks D M X := by
  have v : X.IsTransitive := fun _ i _ j => c.1 ((mem_powers.mp (s i)).2 j)
  exact unpacks m (o.finite_graphs v h) (o.trans _ o.seed w) s

theorem Origin.cited_reading (o : Origin φ M X z T I H) (m : ModelsZF D) (dc : DC D)
    (a : M ∈ hereditary D) (c : NameClosed D X) (w : omegaZ ∈ X) (s : X ⊆ Cantor D)
    (q : cited D M X z T I H G) : Reading φ z (alphabet D) M X (ev G) := by
  have p (x) (i : x ∈ X) : NamesOne M ((alphabet D).naming x) (frame X z T I H x) (ev G x) := by
    obtain ⟨_,_,rfl,t⟩ := q _ i
    exact (o.writes_iff m (desk_hc m dc) a i).mp t
  have f (i : Fin 6) : ev G (signet D i) = frame X z T I H (signet D i) i :=
    (p _ (signet_in c i)).identical (signet_names m (o.frame_in (signet_in c i)) i)
  have b : ev G (alphabet D).base = X := f 0
  have u : ev G (alphabet D).top = T := f 2
  have l : ev G (alphabet D).extent = I := f 3
  have y : ev G (alphabet D).list = H := f 4
  refine ⟨signet_in c 0,signet_in c 2,signet_in c 3,signet_in c 4,?_,?_,?_,?_,?_,?_⟩
  · rw [b,u,l,y]; exact o
  · rwa [b]
  · rw [b]; exact fun _ i => (mem_powers.mp (s i)).2
  · rw [b]; exact fun _ i => i
  · rw [b]; exact fun _ i => ⟨_,i,rfl⟩
  intro x i
  rw [contextOf,b,u,l,y]
  exact p _ i

theorem trace_score (m : ModelsZF D) (a : X ∈ D) (b : R ∈ D)
    (t : traces X R M G) (s : M.IsTransitive) (p : ∀ x ∈ X, ev G x ∈ M) :
    ∀ x ∈ X, score D X R x = ev G x := by
  refine fun x i => collapse_unique m a b (f := ev G) ?_ i
  intro y j u
  constructor
  · intro v
    obtain ⟨_,h,rfl⟩ := t.1 _ (s _ (p _ j) v)
    exact ⟨_,h,(t.2 _ j _ h).mpr v,rfl⟩
  rintro ⟨_,h,e,rfl⟩
  exact (t.2 _ j _ h).mp e
end
end VerificationMaster.Goldberg
