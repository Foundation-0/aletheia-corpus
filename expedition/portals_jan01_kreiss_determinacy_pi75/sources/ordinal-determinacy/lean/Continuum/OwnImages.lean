import Continuum.OwnRule
namespace CanonicalContinuum.OwnMoves
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}
variable {D₁ : Z → Z → Prop}

theorem image_bound (m : ModelsZF M) (k : K ∈ M) (a : OD M T) (small : SmallAt M K T)
    (i : t ∈ T) (h : Def M (Params {t}) x) (b : OD M X) (p : x ∈ X) :
    ∃ Y, OD M Y ∧ x ∈ Y ∧ Y ⊆ X ∧ SmallAt M K Y := by
  obtain ⟨D,d,g⟩ := single_rule m h
  have A := od_iff.mp a
  have B := od_iff.mp b
  let L := fun t y => D t y ∧ ∀ z ∈ M, D t z → z = y
  let f : Option Unit → Option (Option Unit) := fun j => j.elim (some none) (fun _ => none)
  have l : Rule M L := by
    unfold Rule at *
    have e : Expressible (fun _ (v : Option (Option Unit) → Z) =>
        v none = v (some (some ()))) := by firstOrder
    apply (d.conj ((d.relabel f).conj (Pred.of_code m e).neg).neg.all).change
    intro v _
    exact and_congr_right fun _ => forall_congr' fun z => forall_congr' fun _ =>
      ⟨fun h p => Classical.byContradiction fun j => h ⟨p,j⟩,fun h ⟨p,j⟩ => j (h p)⟩
  let Y := X.sep fun y => ∃ t ∈ T, L t y
  have c : Class M IsOrdinal Y := by
    unfold Rule at l
    apply (B.members.conj (l.groundExists A.members (m.trans _ A.1))).change
    intro v _
    unfold Y; rw [mem_sep]; rfl
  have s : Y ⊆ X := by unfold Y; exact sep_subset
  have y := c.capture m B.1 s
  have v := Parameters.pairs m A B (S := L) l
  refine ⟨_,od_iff.mpr y,mem_sep.mpr ⟨p,_,i,(g _ h.1).mpr rfl,fun _ j => (g _ j).mp⟩,s,
    SmallAt.transfer m small k A.1 y.1 v.1 ?_ ?_⟩
  · intro u q r e j
    obtain ⟨_,_,w⟩ := pair_filterPairs.mp e
    obtain ⟨a,j₁,_⟩ := pair_filterPairs.mp j
    exact (w _ (m.trans _ B.1 (pair_mem_prod.mp a).2) j₁).symm
  intro z j
  obtain ⟨o,_,w,r⟩ := mem_sep.mp j
  exact ⟨_,w,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w,o⟩,r⟩⟩

end
end CanonicalContinuum.OwnMoves
