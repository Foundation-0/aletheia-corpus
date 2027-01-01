import Goldberg.ScriptTransfer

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


theorem Window.test (w : Window D U) (a : X ∈ U) :
    Construct.Test U omegaZ X ∅ B ↔ Construct.Definable X ∅ B := by
  have m := w.model
  rw [←Construct.test_iff m (w.old a) m.empty]
  constructor
  · rintro ⟨s,i,j,k,l,e,A,r,d,p,y,f,u⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases j
    obtain rfl := (succ_iff n _).mp e
    obtain ⟨v,z⟩ := (w.up a).derive w.trans w.home (home_zf m) r d
    exact ⟨s,_,j,_,l,e,_,v,z,_,w.old y,f,u⟩
  rintro ⟨s,i,j,k,l,e,A,r,d,p,y,f,u⟩
  obtain ⟨n,rfl⟩ := omegaZ_cases j
  obtain rfl := (succ_iff n _).mp e
  obtain ⟨v,z⟩ := w.derive a r d
  exact ⟨s,_,j,_,l,e,_,v,z,_,w.home.functions w.trans a f,f,u⟩

theorem Window.domain (w : Window D U) : TestDomain U := by
  refine ⟨w.home,w.trans,fun _ a _ _ => w.test a,?_⟩
  intro X a B b
  obtain ⟨s,n,o,_,_,_,A,r,_,p,y,_,j⟩ := (w.test a).mpr b
  obtain ⟨C,v,k,u⟩ := w.ready.2.2 _ a _ r _ y _ (w.trans _ w.omega o)
  have e : C = B := by
    ext x
    exact ⟨fun i => (j _ (k _ i)).mpr ((u _ (k _ i)).mp i),
      fun i => (u _ (s _ i)).mpr ((j _ (s _ i)).mp i)⟩
  exact e ▸ v

theorem Window.accepts_zf (d : Window D U) (m : ModelsZF D) (a : X ∈ U) (b : p ∈ omegaZ) :
    accepts D U X p (natZ n) t ↔ accepts D D X p (natZ n) t := by
  constructor
  · rintro ⟨A,h,q,i⟩
    have e := (d.up a).script d.trans d.home (home_zf m) h q b
    exact ⟨_,e.1,e.2,i⟩
  rintro ⟨A,h,q,i⟩
  have e := d.script a h q b
  exact ⟨_,e.1,e.2,i⟩

theorem Window.interpret (d : Window D U) (m : ModelsZF D) (a : X ∈ U)
    {v : Fin n → Z} (b : InModel X v) (ψ : Form (Fin n)) :
    accepts D U X (natZ (serial ψ Fin.val n)) (natZ n) (Language.tuple v) ↔ Holds X ψ v := by
  rw [d.accepts_zf m a (natZ_in_omega _)]
  have x := d.old a
  have y := m.trans _ (Companion.positions_in m x) (Language.tuple_in m x b)
  have eq : (fun z : Z => z ∈ (∅ : Z)) = (fun _ => False) :=
    funext fun _ => propext (iff_false_intro (notMem_empty _))
  have iffTruth (A) (t : Truth D X ∅ ψ Fin.val n A) :
      Language.tuple v ∈ A ↔ Holds X ψ v := by
    have r := t.2 _ y (Language.tuple_fn b) _ (Language.tuple_at v)
    rwa [eq] at r
  constructor
  · rintro ⟨_,r,k,i⟩
    exact (iffTruth _ (script_sound m x r ψ k)).mp i
  intro h
  obtain ⟨_,e,q,t⟩ := script_truth m x ψ Fin.val n (fun i => i.isLt)
  exact ⟨_,e,q,(iffTruth _ t).mpr h⟩

theorem Window.legal_iff (d : Window D U) (m : ModelsZF D) :
    legal D U p (natZ n) ↔ ∃ ψ : Form (Fin n), p = natZ (serial ψ Fin.val n) := by
  constructor
  · rintro ⟨h,_,j,t⟩
    obtain ⟨b,r⟩ := (d.up d.home.empty).script d.trans d.home (home_zf m) j t h
    obtain ⟨ψ,o,_⟩ := script_read m m.empty b r h
    exact ⟨ψ,o⟩
  rintro ⟨ψ,rfl⟩
  obtain ⟨_,b,r,_⟩ := script_truth m m.empty ψ Fin.val n (fun i => i.isLt)
  obtain ⟨i,h⟩ := d.script d.home.empty b r (natZ_in_omega _)
  exact ⟨natZ_in_omega _,_,i,h⟩

theorem Window.hit_iff (d : Window D U) (m : ModelsZF D) (a : A ∈ U) :
    hit D U (natZ (serial φ Fin.val 2)) X z A ↔ entryAt φ X z A := by
  unfold hit entryAt
  apply and_congr_right
  intro x
  apply and_congr_right
  intro y
  exact d.interpret m a (by intro i; fin_cases i; exact x; exact y) _


end
end VerificationMaster.Goldberg
