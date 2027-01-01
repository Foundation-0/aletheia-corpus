import Goldberg.SuccessTree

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

theorem reflection (lr : IsLR W D) (b : z ∈ Cantor D) (h : Holds D φ ![Cantor D,z]) :
    Succeeds D φ (Cantor D) z := by
  have m := lr.1.1
  have a : Cantor D ∈ D := m.power _ m.omega_mem
  have u := Support.internal_section lr
  have y : Cantor D ∈ sectionL D (Cantor D) ∅ := u ▸ (show Cantor D ∈ D from a)
  obtain ⟨α,i,j⟩ := (mem_section m a m.empty).mp y
  obtain ⟨δ,r,s,c⟩ := Construct.reflects m a m.empty i φ
  have e : (fun x : Z => x ∈ (∅ : Z)) = (fun _ => False) :=
    funext fun _ => propext (iff_false_intro (notMem_empty _))
  rw [e,←u] at c
  have d := Construct.mono r.le j
  have f : z ∈ Construct.stage (Cantor D) ∅ δ := mem_stage.mpr (.inl b)
  refine ⟨_,s,isOrdinal_toZFSet _,?_⟩
  rw [strata,Ordinal.rank_toZFSet]
  exact ⟨d,f,(c _ (by intro i; fin_cases i; exact d; exact f)).mpr h⟩

theorem strata_old (m : ModelsZF D) (x : X ∈ D) (a : T ∈ D) (o : T.IsOrdinal) :
    strata X T ∈ D :=
  (stage_value (α := T.rank) m x m.empty (by rwa [o.toZFSet_rank_eq])).1

def rises (D : Z) (Q : Z → Z → Z → Prop) :=
  ∀ M ∈ D, M.IsTransitive → Cantor D ∈ M → ∀ z ∈ Cantor D,
    Q M (Cantor D) z → Q D (Cantor D) z

def binaryExpress (Q : Z → Z → Z → Prop) :=
  Expressible (fun M (v : Fin 2 → Z) => Q M (v 0) (v 1))

theorem rising_success (lr : IsLR W D) {Q : Z → Z → Z → Prop}
    (e : binaryExpress Q) (r : rises D Q) :
    ∃ ψ, ∀ z ∈ Cantor D, Succeeds D ψ (Cantor D) z ↔ Q D (Cantor D) z := by
  obtain ⟨ψ,h⟩ := e
  have m := lr.1.1
  have a : Cantor D ∈ D := m.power _ m.omega_mem
  refine ⟨ψ,fun z b => ?_⟩
  have c (M) (t : IsTransitive M) (i : Cantor D ∈ M) :
      Holds M ψ ![Cantor D,z] ↔ Q M (Cantor D) z :=
    h _ t _ _ (by intro j; fin_cases j; exact i; exact t _ i b)
  constructor
  · rintro ⟨T,i,o,j,_,f⟩
    have v := Construct.trans (cantor_transitive m) (F := ∅) T.rank
    exact r _ (strata_old m a i o) v j _ b ((c _ v j).mp f)
  exact fun t => reflection lr b ((c _ m.trans a).mpr t)

theorem rising_tree (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) {Q : Z → Z → Z → Prop}
    (e : binaryExpress Q) (r : rises D Q) : Positive D (Q D (Cantor D)) := by
  obtain ⟨ψ,h⟩ := rising_success lr e r
  exact (success_tree_relative (φ := ψ) w lr ad).iff h
end
end VerificationMaster.Goldberg
