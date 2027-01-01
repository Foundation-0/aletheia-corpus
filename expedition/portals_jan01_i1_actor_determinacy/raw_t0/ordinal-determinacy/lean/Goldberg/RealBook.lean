import Goldberg.FlagTruth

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

def facts (X G : Z) :=
  (prod X X).sep (fun u => ev G (right u) ∈ ev G (left u))

theorem facts_old (m : ModelsZF D) (x : X ∈ D) (a : G ∈ D) : facts X G ∈ D := by
  apply Rel.sep m (m.product x x)
  unfold left right
  model

theorem facts_iff (i : x ∈ X) (j : y ∈ X) :
    pair x y ∈ facts X G ↔ ev G y ∈ ev G x := by
  rw [facts,mem_sep,and_iff_right (pair_mem_prod.mpr ⟨i,j⟩),left_pair,right_pair]

theorem Origin.full_book (o : Origin φ M (Cantor D) z T I H) (m : ModelsZF D) (a : M ∈ D) :
    let G := assignment D M (Cantor D) z T I H
    FullBook D φ (alphabet D) (flagKey D) z (facts (Cantor D) G) M G := by
  obtain ⟨i,j,h⟩ := o.global_reading m a
  have v := o.unpack m
  exact ⟨a,i,facts_old m (m.power _ m.omega_mem) i,Tm.var (),flag_simple D,j,
    fun _ b => o.speaks m a v b,fun _ b _ e => facts_iff b e,h,
    h.table m (fun _ i => i) (cantor_names m) v (fun _ b _ e => facts_iff b e)⟩

theorem real_book (m : ModelsZF D) (i : z ∈ Cantor D) :
    written D φ (alphabet D) (flagKey D) z ↔ Succeeds D φ (Cantor D) z := by
  constructor
  · rintro ⟨_,_,_,h⟩
    have q := h.read.first
    rw [h.seed] at q
    exact ⟨_,m.trans _ h.target (q.display q.top),q.ord.mem q.top,q.first.1⟩
  intro u
  obtain ⟨T,k,M,a,H,o⟩ := u.start m (m.power _ m.omega_mem) i
  exact ⟨_,_,_,o.full_book m a⟩
end
end VerificationMaster.Goldberg
