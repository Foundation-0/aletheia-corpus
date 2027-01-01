import V3Transfer.Result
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
open UniversalDet.MitchellChoice.Descent

example (m : ModelsZFC B) (n : (B : Set Z).Countable) (l : UnboundedExtendibles B) :
    ∃ C, Chosen B C ∧ PairProperties B C ∧ SameOrders (Foundations.Berkeley.N B).carrier B C :=
  same_orders m n l

example (h : ∃ D B, CanonicalContinuum.Canonical.ContinuumTwo B ∧ Five D B) :
    ∃ D B C, CanonicalContinuum.Canonical.ContinuumTwo B ∧ CH C ∧ Five D B ∧ Five D C ∧
      Chosen B C ∧ PairProperties B C ∧ SameOrders D B C :=
  two_models h

example (c₀ : Chosen B C) (s : ℕ → Z) (p : seqZ s ∈ B) :
    Parameters.hereditary C {seqZ s} = Parameters.hereditary B {seqZ s} :=
  c₀.parameter_hod p

example (c₀ : Chosen B C) (d : D ⊆ B) (h : Cutoffs.Measurable B κ)
    (x : FullFiber D B Λ T a X) (r : Expanded.Realized D B Λ T a)
    (l : κ ≤ δ) (p : Size B X δ) :
    ∃ Y, FullFiber D C Λ T a Y ∧ Bijection C Λ X Y ∧ Size C Y δ :=
  (c₀.orders d).exactSize κ h T a X x r δ l p

example (c₀ : Chosen B C) (h : Cutoffs.Measurable B κ)
    (u : OrdNormal B Λ U) (v : OrdNormal B Λ V) :
    (Mitchell B Λ U V ↔ Mitchell C Λ (plus C Λ U) (plus C Λ V)) ∧
    (AtRank C Λ (plus C Λ U) a ↔ AtRank B Λ U a) :=
  let t₀ := (c₀.preserves κ (.inl h)).corr
  ⟨t₀.test u v,t₀.rank u⟩

example (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G)
    (k : Inacc M κ) (l : Short M κ P) :
    Inacc (extension M G) κ ∧
    (∀ α ≥ κ, CardinalIn M α ↔ CardinalIn (extension M G) α) ∧
    (∀ α, Size M (powers M Λ) α ↔ Size (extension M G) (powers (extension M G) Λ) α) ∧
    Secure M (extension M G) κ ∧ Bijection (extension M G) Λ (normals M Λ)
      (normals (extension M G) Λ) := small_step m o g k l

example (j₀ : Integration.Joint Ω D K W) :
    (∀ κ, Omega.Big W κ → OmegaStrong W κ) ∧ ¬ HODHypothesis W := hod_failure j₀

example (j₀ : Integration.Joint Ω D K W) (a₀ : MitchellChoice.Actual D W G) :
    Five D W := restored_five j₀ a₀

example (m : ModelsZFC M) (h : Cutoffs.Measurable M κ) (l : α < κ) :
    ∃ γ, α < γ ∧ γ < κ ∧ Omega.Big M γ ∧ PowerBound M γ := many_inacc m h l

end
end V3Transfer
