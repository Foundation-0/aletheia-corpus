import Goldberg.CarryTables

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

theorem hc_definition (m : ModelsZF D) (dc : DC D) (a : X ∈ hereditary D)
    (b : F ∈ hereditary D) :
    Construct.Test (hereditary D) omegaZ X F B ↔ Construct.Definable X F B := by
  rw [←Construct.test_iff m (hc_old m a) (hc_old m b)]
  have t : (hereditary D).IsTransitive := objects_trans m m.omega_mem
  constructor
  · rintro ⟨s,i,j,k,l,e,A,r,d,p,y,f,u⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases j
    obtain rfl := (succ_iff n _).mp e
    obtain ⟨v,z⟩ := (carry_up m dc a).derive t (home_hc m dc) (home_zf m) r d
    exact ⟨s,_,j,_,l,e,_,v,z,_,hc_old m y,f,u⟩
  rintro ⟨s,i,j,k,l,e,A,r,d,p,y,f,u⟩
  obtain ⟨n,rfl⟩ := omegaZ_cases j
  obtain rfl := (succ_iff n _).mp e
  obtain ⟨v,z⟩ := (carry_down m dc a).derive m.trans (home_zf m) (home_hc m dc) r d
  exact ⟨s,_,j,_,l,e,_,v,z,_,hc_func m dc a y f,f,u⟩

theorem hc_express (m : ModelsZF D) {Q : Z → (α → Z) → Prop} (p : Expressible Q) :
    Boundary.Rel (hereditary D) (Q (hereditary D)) := by
  obtain ⟨ψ,g⟩ := p
  refine ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,rename Sum.inl ψ,?_⟩
  intro v b
  unfold Holds
  rw [sat_rename]
  exact g _ (objects_trans m m.omega_mem) _ _ b

theorem ht_defines (m : ModelsZF D) (dc : DC D) (i j k : α) :
    Boundary.Rel (hereditary D) (fun v => Construct.Definable (v i) (v j) (v k)) := by
  have h := hc_express m (Construct.test_code (none : Option α) (some i) (some j) (some k))
  apply (Tm.const (α := α) (omega_object m)).subst
    (P := fun v w => Construct.Test (hereditary D) w (v i) (v j) (v k)) h |>.iff_of
  intro v t
  exact hc_definition m dc (t i) (t j)

end
end VerificationMaster.Goldberg
