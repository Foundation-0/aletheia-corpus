import Goldberg.ScriptCarry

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

structure Desk (D U : Z) : Prop where
  transitive : U.IsTransitive
  old : U ⊆ D
  home : TableHome U
  omega : omegaZ ∈ U
  numbers : numTable D ∈ U
  down : ∀ X ∈ U, Carry D U X
  up : ∀ X ∈ U, Carry U D X
  paired : ∀ {α : Type} {f g : (α → Z) → Z}, Tm U f → Tm U g →
    Tm U (fun v => pair (f v) (g v))
  applied : ∀ {α : Type} [Fintype α] {f g : (α → Z) → Z}, Tm U f → Tm U g →
    Tm U (fun v => ev (f v) (g v))

theorem desk_zf (m : ModelsZF D) : Desk D D :=
  ⟨m.trans,fun _ i => i,home_zf m,m.omega_mem,table_mem m,
    fun _ _ _ _ b _ p => ⟨b,p⟩,fun _ _ _ _ b _ p => ⟨b,p⟩,Tm.ordered m,Tm.app m⟩

theorem desk_hc (m : ModelsZF D) (dc : DC D) : Desk D (hereditary D) :=
  ⟨objects_trans m m.omega_mem,fun _ i => hc_old m i,home_hc m dc,omega_object m,hc_table m dc,
    fun _ => carry_down m dc,fun _ => carry_up m dc,ht_pair m dc,ht_ev m dc⟩

theorem Desk.express (d : Desk D U) {Q : Z → (α → Z) → Prop} (p : Expressible Q) :
    Boundary.Rel U (Q U) := by
  obtain ⟨ψ,g⟩ := p
  refine ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,rename Sum.inl ψ,?_⟩
  intro v b
  unfold Holds
  rw [sat_rename]
  exact g _ d.transitive _ _ b

theorem Desk.codes (d : Desk D U) (c : OrdinalDefinition.Code U₀) (i j k l r : α) :
    Boundary.Rel U (fun v => U₀ U (v i) (v j) (v k) (v l) (v r)) :=
  d.express (c i j k l r)

theorem Desk.op [Fintype α] (d : Desk D U) (n : ℕ)
    {f g : (α → Z) → Z} (h : Tm U f) (k : Tm U g) :
    Tm U (fun v => opcode D n (f v) (g v)) :=
  d.applied (Tm.const d.numbers) (d.paired (Tm.const (d.home.numbers n))
    (d.applied (Tm.const d.numbers) (d.paired h k)))
end
end VerificationMaster.Goldberg
