import Continuum.LowAuto
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)


theorem graph_def (m : ModelsZF M) (i : Def M ZFSet.IsOrdinal I)
    (j : Def M ZFSet.IsOrdinal J) : Def M ZFSet.IsOrdinal (Graph I J) := by
  have y := j.product i m
  have c : Expressible (fun _ (u : Option (Fin 4) → Z) =>
      u none ∈ u (some 0) ∧ Cell (u (some 1)) (u (some 2)) (u (some 3)) (u none)) := by firstOrder
  refine Def.by_members m (graph_mem m i.1 j.1) c ![prod (prod J I) J,I,J,prod J I] ?_ ?_
  · intro k; fin_cases k; exact y.product j m; exact i; exact j; exact y
  exact fun _ _ => mem_sep.symm

include w

theorem od : OD M P₀ := by
  have m := w.model
  have i := parameter w.row (isOrdinal_toZFSet _)
  have j := parameter w.height (isOrdinal_toZFSet _)
  have h := (graph_def m i j).power m
  have e : Expressible (fun M (v : Option (Fin 2) → Z) =>
      v none ∈ v (some 0) ∧ UniqueValues (v none) ∧ ∃ a ∈ v (some 1), Lists M a (v none)) := by
    apply Expressible.conj (Expressible.member _ _)
    apply Expressible.conj (unique_expressible _)
    apply Expressible.bounded
    exact Rows.lists_code _ _
  refine od_iff.mpr (Def.by_members m (base w).order.conditions e ![Matrix.space M (Graph Γ E₀),Γ] ?_ ?_)
  · intro k; fin_cases k; exact h; exact i
  intro z _
  rw [conditions,mem_sep]
  rfl

theorem homogeneous (m : ModelsZFC M) : RelativeHomogeneous M P₀ R₀ {∅} := by
  intro p hp q hq _
  obtain ⟨α,h,u⟩ := bound w hp
  obtain ⟨β,k,v⟩ := bound w hq
  have r : Omega.Big M γ := ⟨w.cardinal,w.infinite,w.regular⟩
  obtain ⟨S,s,l⟩ := Collapse.exchange_away m r
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr (max_lt h k))
  have d := mapped w s hp
  have j : Collapse.shift (prod E₀ Γ) E₀ (liftS E₀ Γ S) p ∪ q ∈ P₀ := by
    apply combine w d hq
    intro i x y a b
    obtain ⟨_,_,_,e,z⟩ := Collapse.shift_iff.mp a
    obtain ⟨_,_,_,_,_,_,rfl,rfl,o⟩ := lift_mem.mp e
    exact (l _ (Limit.Packing.sub (le_max_left α β) (u _ _ _ z)) _ o
      (Limit.Packing.sub (le_max_right α β) (v _ _ _ b))).elim
  exact ⟨_,shift_graph w s,permutes w s,_,d,pair_graphOn.mpr ⟨hp,rfl⟩,_,j,
    reverse_mem.mpr ⟨j,hq,fun _ z => mem_union.mpr (.inr z)⟩,
    reverse_mem.mpr ⟨j,d,fun _ z => mem_union.mpr (.inl z)⟩⟩

theorem first (m : ModelsZFC M) (n : (M : Set Z).Countable) (gen : Forcing.Generic M P₀ R₀ G) :
    First M P₀ R₀ ∅ G :=
  ⟨m,n,(base w).order,top w,literal w,homogeneous w m,gen,od w,
    Collapse.reverse_def m.1 (od w),od_iff.mpr (Def.empty m.1)⟩

end
end CanonicalContinuum.Low
