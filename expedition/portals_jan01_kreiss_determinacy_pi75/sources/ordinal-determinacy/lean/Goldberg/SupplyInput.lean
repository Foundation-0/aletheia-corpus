import Goldberg.FirstReflection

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

def inputAt (φ : Form (Fin 2)) (U w o X t i : Z) :=
  ∃ z ∈ X, columnAt 1 U t z ∧ ∃ x ∈ X, columnAt 2 U t x ∧
    ∃ M ∈ U, ∃ T ∈ U, ∃ I ∈ U, ∃ H ∈ U, CheckOrigin φ U w o M X z T I H ∧
    i ∈ I ∧ pointAt U w o M X z T I H x i

theorem inputAt_code (φ : Form (Fin 2)) (w o u t i : α) :
    Expressible (fun U v => inputAt φ U (v w) (v o) (v u) (v t) (v i)) := by
  unfold inputAt
  iterate 2
    apply Expressible.bounded
    apply Expressible.conj (column_code _ _ _)
  iterate 4 apply Expressible.bound
  apply Expressible.conj (check_origin_code _ _ _ _ _ _ _ _ _)
  exact (Expressible.member _ _).conj (pointAt_code _ _ _ _ _ _ _ _ _ _)

theorem Origin.inputAt_iff (r : Origin φ M (Cantor D) z T I H)
    (d : Window D U) (a : M ∈ D) (b : x ∈ Cantor D) :
    inputAt φ U omegaZ ∅ (Cantor D) (stitch D z x) i ↔
      M ∈ U ∧ i = ev (scores D M z T I H) x := by
  obtain ⟨_,_,u,v⟩ := links d.model 0 r.input b
  unfold inputAt stitch
  simp only [d.col,u,v]
  constructor
  · rintro ⟨_,_,rfl,_,_,rfl,N,c,_,_,_,_,_,_,e,_,f⟩
    have q := (check_origin_iff d.domain c).mp e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := q.identical r
    exact ⟨c,(d.point_iff q c b).mp f⟩
  rintro ⟨c,rfl⟩
  exact ⟨_,r.input,rfl,_,b,rfl,_,c,_,d.trans _ c (r.display r.top),_,
    d.trans _ c r.time,_,d.trans _ c r.book,(check_origin_iff d.domain c).mpr r,
    value (r.cover_scores d.model a).2.1 b,(d.point_iff r c b).mpr rfl⟩

theorem input_code_below (m : ModelsZF D) (dc : DC D) (ad : AD D) (t : Theta D K)
    (a : i ∈ firstSup D K) :
    ∃ φ, ∃ x ∈ Cantor D, inputAt φ D omegaZ ∅ (Cantor D) x i ∧
      ∀ U, Window D U → ∀ j, inputAt φ U omegaZ ∅ (Cantor D) x j → j = i := by
  obtain ⟨φ,z,M,u,T,I,H,r,b⟩ := (firstSup_mem m dc ad t).mp a
  obtain ⟨x,c,e⟩ := im_iff.mp ((r.cover_scores m u).2.2 b)
  exact ⟨φ,_,(links m 0 r.input c).1,(r.inputAt_iff (window_self m) u c).mpr ⟨u,e.symm⟩,
    fun _ d _ q => ((r.inputAt_iff d u c).mp q).2.trans e⟩

end
end VerificationMaster.Goldberg
