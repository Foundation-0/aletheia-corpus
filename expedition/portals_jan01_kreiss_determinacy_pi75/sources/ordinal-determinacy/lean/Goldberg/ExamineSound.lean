import Goldberg.SmallReading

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

theorem examine_sound (m : ModelsZF D) (dc : DC D) (a : N ∈ D) (b : R ∈ D)
    (s : roster N ⊆ Cantor D) (e : examine D φ z N R) :
    Account D φ (alphabet D) (flagKey D) z N R := by
  obtain ⟨c,w,M,i,T,_,I,_,H,_,G,_,f,h,t,u⟩ := e
  have o := (check_origin_iff (test_hc m dc) i).mp h
  have r := o.cited_reading m dc i c w s u
  have v (x) (j : x ∈ roster N) := (r.define _ j).2.1
  have l := trace_score m ((roster_fn m).val a) b t o.trans v
  have eq : lengthOf D (roster N) R = M := by
    ext y
    rw [lengthOf,im_iff]
    constructor
    · rintro ⟨_,k,rfl⟩
      rw [l _ k]; exact v _ k
    intro j
    obtain ⟨_,k,rfl⟩ := t.1 _ j
    exact ⟨_,k,l _ k⟩
  have y := r.congr l
  have g (x) (j : x ∈ roster N) (z) (k : z ∈ roster N) :
      pair x z ∈ R ↔ score D (roster N) R z ∈ score D (roster N) R x := by
    rw [l _ j,l _ k]; exact t.2 _ j _ k
  simp only [Account,eq]
  exact ⟨g,y,y.table m s c (o.unpack_names m f c w s) g⟩

theorem moves_sound (m : ModelsZF D) (dc : DC D) {f g : Z → Z} (u : Fn D f) (v : Fn D g)
    (e : MovesOn D L (trial D (examine D φ) f g) B) :
    MovesOn D L (trial D (Account D φ (alphabet D) (flagKey D)) f g) B := by
  refine ⟨e.1,?_⟩
  intro a h z b
  obtain ⟨y,i,q,j,r,t⟩ := e.2 _ h _ b
  have x := e.place h
  have w := e.place i
  rw [trial_iff m x.1 b w.1 j] at r
  refine ⟨_,i,_,j,(trial_iff m x.1 b w.1 j).mpr ?_,t⟩
  obtain ⟨l,d,p,h',s⟩ := r
  have k := (mem_powers.mp x.1).1
  exact ⟨l,d,p,examine_sound m dc (u.val k) (v.val k) d h',s⟩
end
end VerificationMaster.Goldberg
