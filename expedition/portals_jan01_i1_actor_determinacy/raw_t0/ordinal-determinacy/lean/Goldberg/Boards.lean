import Goldberg.AskCodes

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

open SuslinSelect
variable {ψ : Form (Fin 2)} {ε : Bool}

open Companion Stronger.Cone Boundary.ChoiceGame Literature.Propagation
variable {r₀ : Seat} {σ : Strat}

variable {f g : Z → Z}
variable {E : Z}

open Search.Code.Listing
variable {τ : Form (Option (Fin n))} {mask : Fin n → Bool}

def rawBoard (U X B L F G H : Z) :=
  OrdinalTest B ∧ L ∈ B ∧
  (∀ e ∈ F, ∃ r ∈ X, ∃ i ∈ B, e = pair r i) ∧
  (∀ e ∈ G, ∃ r ∈ X, ∃ A ∈ U, e = pair r A ∧ ∀ i ∈ A, i ∈ B) ∧
  (∀ e ∈ H, ∃ r ∈ X, ∃ A ∈ U, e = pair r A ∧ ∀ y ∈ A, ∃ i ∈ B, ∃ j ∈ B, y = pair i j) ∧
  (∀ r ∈ X, ∃ i ∈ L, rawEval U F r i)

theorem rawBoard_code (x b l f g h : α) :
    Expressible (fun U v => rawBoard U (v x) (v b) (v l) (v f) (v g) (v h)) := by
  unfold rawBoard OrdinalTest rawEval rawHit
  firstOrder

theorem rawBoard_start (m : ModelsZF D) (t : T ∈ D) (o : T.IsOrdinal) (a : x ∈ Sample.tuples D T) :
    ∃ L ∈ D, ∃ F ∈ D, ∃ G ∈ D, ∃ H ∈ D, x = Sample.pack L F G H ∧
      rawBoard D (Cantor D) T L F G H := by
  obtain ⟨h,r⟩ := mem_sep.mp a
  obtain ⟨L,l,_,u,rfl⟩ := mem_prod.mp h
  obtain ⟨F,f,_,v,rfl⟩ := mem_prod.mp u
  obtain ⟨G,g,H,b,rfl⟩ := mem_prod.mp v
  obtain ⟨fa,fs⟩ := mem_powers.mp f
  obtain ⟨ga,gs⟩ := mem_powers.mp g
  obtain ⟨ha,hs⟩ := mem_powers.mp b
  simp only [Sample.pt,left_pair,right_pair] at r
  refine ⟨_,m.trans _ t l,_,fa,_,ga,_,ha,rfl,ordinal_iff.mpr o,l,fun _ e => mem_prod.mp (fs e),?_,?_,?_⟩
  · intro _ e
    obtain ⟨_,j,_,i,rfl⟩ := mem_prod.mp (gs e)
    exact ⟨_,j,_,(mem_powers.mp i).1,rfl,fun _ k => (mem_powers.mp i).2 k⟩
  · intro _ e
    obtain ⟨_,j,_,i,rfl⟩ := mem_prod.mp (hs e)
    exact ⟨_,j,_,(mem_powers.mp i).1,rfl,fun _ k => mem_prod.mp ((mem_powers.mp i).2 k)⟩
  · exact fun _ j => ⟨_,r _ j,fun _ _ => (rawHit_iff m.trans fa).symm⟩

theorem Window.board_points (d : Window D U) (l : L ∈ U) (f : F ∈ U)
    (q : rawBoard U X B L F G H) : ∀ r ∈ X, ev F r ∈ L := by
  intro r a
  obtain ⟨_,i,b⟩ := q.2.2.2.2.2 _ a
  rwa [←(rawEval_iff d.trans f (d.trans _ l i)).mp b]

theorem Early.board_end (d : Early D K U) (t : Theta D K) (v : firstSup D K ∈ K)
    (b : B ∈ U) (l : L ∈ U) (f : F ∈ U) (g : G ∈ U) (h : H ∈ U)
    (q : rawBoard U (Cantor D) B L F G H) :
    Sample.pack L F G H ∈ Sample.tuples D K ∧ L ∈ firstSup D K := by
  have c := d.bound _ b (ordinal_iff.mp q.1)
  have r := t.2.1.subset_of_mem v
  have j := (t.2.1.mem v).subset_of_mem c
  have a := d.board_points l f q
  obtain ⟨_,e,u,w,x,_⟩ := q
  refine ⟨mem_sep.mpr ⟨pair_mem_prod.mpr ⟨r (j e),pair_mem_prod.mpr
    ⟨mem_powers.mpr ⟨d.old f,?_⟩,pair_mem_prod.mpr
      ⟨mem_powers.mpr ⟨d.old g,?_⟩,mem_powers.mpr ⟨d.old h,?_⟩⟩⟩⟩,?_⟩,j e⟩
  · intro _ k
    obtain ⟨_,p,_,i,rfl⟩ := u _ k
    exact pair_mem_prod.mpr ⟨p,r (j i)⟩
  · intro _ k
    obtain ⟨_,p,_,i,rfl,o⟩ := w _ k
    exact pair_mem_prod.mpr ⟨p,mem_powers.mpr ⟨d.old i,fun _ y => r (j (o _ y))⟩⟩
  · intro _ k
    obtain ⟨_,p,_,i,rfl,o⟩ := x _ k
    refine pair_mem_prod.mpr ⟨p,mem_powers.mpr ⟨d.old i,?_⟩⟩
    intro _ y
    obtain ⟨_,s,_,z,rfl⟩ := o _ y
    exact pair_mem_prod.mpr ⟨r (j s),r (j z)⟩
  simp only [Sample.pack,Sample.pt,left_pair,right_pair]
  exact a

end
end VerificationMaster.Goldberg
