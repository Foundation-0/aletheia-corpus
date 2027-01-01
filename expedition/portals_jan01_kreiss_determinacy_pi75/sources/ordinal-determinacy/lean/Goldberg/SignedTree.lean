import Goldberg.SignedPair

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

theorem Window.hasScores_iff (d : Window D U) (b : v ∈ Cantor D) :
    hasScores φ ε U omegaZ ∅ (Cantor D) z v ↔
      ∃ M ∈ U, ∃ T I H, Origin φ M (Cantor D) z T I H ∧
        signTest ε (ev (scores D M z T I H) (arg D v) ∈ ev (scores D M z T I H) (param D v)) := by
  constructor
  · rintro ⟨M,a,T,_,I,_,H,_,q,h⟩
    have o := (check_origin_iff d.domain a).mp q
    exact ⟨_,a,_,_,_,o,(d.scoresTest_iff o a b).mp h⟩
  rintro ⟨M,a,T,I,H,o,h⟩
  exact ⟨_,a,_,d.trans _ a (o.display o.top),_,d.trans _ a o.time,_,d.trans _ a o.book,
    (check_origin_iff d.domain a).mpr o,(d.scoresTest_iff o a b).mpr h⟩

def testPair (φ : Form (Fin 2)) (ε : Bool) (U w o X r : Z) :=
  ∃ z ∈ X, columnAt 1 U r z ∧ ∃ v ∈ X, columnAt 2 U r v ∧ hasScores φ ε U w o X z v

theorem testPair_code (φ : Form (Fin 2)) (ε : Bool) : windowCode (testPair φ ε) := by
  intro α w o x r
  unfold testPair
  iterate 2
    apply Expressible.bounded
    apply Expressible.conj (column_code _ _ _)
  exact hasScores_code _ _ _ _ _ _ _

theorem pair_tree (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (φ : Form (Fin 2)) (ε : Bool) :
    Project D (hasScores φ ε D omegaZ ∅ (Cantor D)) := by
  have m := lr.1.1
  have rise : ∀ U ∈ D, Window D U → Cantor D ∈ U → ∀ z ∈ Cantor D,
      testPair φ ε U omegaZ ∅ (Cantor D) z → testPair φ ε D omegaZ ∅ (Cantor D) z := by
    rintro U _ d _ z _ ⟨x,i,u,y,j,v,q⟩
    have h := window_self m
    obtain ⟨_,a,_,_,_,o,t⟩ := (d.hasScores_iff j).mp q
    exact ⟨_,i,(h.col _).mpr ((d.col _).mp u),_,j,(h.col _).mpr ((d.col _).mp v),
      (h.hasScores_iff j).mpr ⟨_,d.old a,_,_,_,o,t⟩⟩
  apply Project.iff (Positive.split m (window_tree w lr ad (testPair_code φ ε) rise) 0)
  intro z i v j
  obtain ⟨_,_,s,t⟩ := links m 0 i j
  unfold testPair
  simp only [(window_self m).col,s,t]
  constructor
  · rintro ⟨_,_,rfl,_,_,rfl,h⟩
    exact h
  exact fun r => ⟨_,i,rfl,_,j,rfl,r⟩

theorem Origin.signed_scores (o : Origin φ M (Cantor D) z T I H) (a : M ∈ D)
    (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (ε : Bool) :
    On D (fun _ => True) (fun v =>
      signTest ε (ev (scores D M z T I H) (arg D v) ∈ ev (scores D M z T I H) (param D v))) := by
  have m := lr.1.1
  apply On.iff (Project.restrict m (Goldberg.top m) (pair_tree w lr ad φ ε)
    (constant_real o.input) (identity_real _ _))
  intro x b _
  rw [(window_self m).hasScores_iff b]
  constructor
  · rintro ⟨N,_,A,B,C,q,h⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := o.identical q
    exact h
  exact fun h => ⟨_,a,_,_,_,o,h⟩

end
end VerificationMaster.Goldberg
