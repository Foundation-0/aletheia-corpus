import V3Transfer.Bounds
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}

open CanonicalContinuum.Definition CanonicalContinuum.Long

theorem recoded (h : Class C IsOrdinal B) : Class C (Long.Params T) B := by
  obtain ⟨α,n,v,φ,y,k,q⟩ := h
  exact ⟨α,n,v,φ,y,fun i => .inl (k i),q⟩

theorem descends (z : Transfer B C) (p : T ⊆ B) :
    Descent B C (Long.Params T) (Long.Params T) := by
  refine z.trace _ (fun _ t => .inl t) ?_
  intro x y t
  rcases t with k | i
  · exact k.toZFSet_rank_eq ▸ (z.shared.ordinals _).mp (z.shared.model.1.rankOrdinal y)
  exact p i

/-- Same definable subsets on every old set, with arbitrary fixed old parameters. -/
theorem subset_iff (z : Transfer B C) (h : Class C IsOrdinal B) (p : T ⊆ B)
    (w : X ⊆ B) : Def C (Long.Params T) X ↔ Def B (Long.Params T) X :=
  ⟨fun a => bounded_capture z.model.1 z.shared (descends z p) a w,
    ascend z.shared.ground (recoded h)⟩

theorem hereditary_equal (z : Transfer B C) (h : Class C IsOrdinal B) (p : T ⊆ B) :
    Parameters.hereditary C T = Parameters.hereditary B T := by
  have m := z.model.1
  have v := z.shared.model.1
  have s := z.shared.ground
  have t := Parameters.trans (T := T) v
  have down (x) (a : x ∈ Parameters.hereditary C T) : Def B (Long.Params T) x := by
    induction x using ZFSet.inductionOn with
    | h x ih => exact (subset_iff z h p (fun _ l => (ih _ l (t _ a l)).1)).mp (Parameters.definable v a)
  ext x
  refine ⟨fun a => ?_,fun a => ?_⟩
  · obtain ⟨H,b,i,u,r⟩ := hull m (down _ a).1 t a
    exact (Parameters.hereditary_iff m).mpr ⟨_,b,u,i,fun _ k => down _ (r k)⟩
  obtain ⟨H,b,u,i,r⟩ := (Parameters.hereditary_iff m).mp a
  exact (Parameters.hereditary_iff v).mpr ⟨_,s b,u,i,fun _ k => ascend s (recoded h) (r _ k)⟩

theorem fixed_parameter (z : Transfer B C) (h : Class C IsOrdinal B) (a : x ∈ B) :
    Parameters.hereditary C {x} = Parameters.hereditary B {x} ∧
      ∀ α : UniversalDet.Ord, α.toZFSet ∈ B → ∀ Y ⊆ α.toZFSet,
        (Def C (Definition.With x) Y ↔ Def B (Definition.With x) Y) := by
  have p : ({x} : Z) ⊆ B := fun _ k => (mem_singleton.mp k).symm ▸ a
  have e : Definition.With x = Long.Params {x} := by funext y; exact propext (or_congr Iff.rfl mem_singleton.symm)
  refine ⟨hereditary_equal z h p,?_⟩
  intro α i Y k
  rw [e]
  exact subset_iff z h p (fun _ w => z.model.1.trans _ i (k w))

end
end V3Transfer
