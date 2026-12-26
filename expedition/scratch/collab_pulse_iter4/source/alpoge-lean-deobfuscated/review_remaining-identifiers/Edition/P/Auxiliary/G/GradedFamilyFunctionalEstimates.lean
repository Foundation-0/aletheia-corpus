/- Reading edition
Collects results on contraction, attachment, node costs and ultralimits. If G >
0 and F.g (ι ∘ y) ≤ G for all finite y, constructs graded extensions for nonzero
T from label-cost bounds on powers or bounds on fiber contractions.
-/

module

public import P.Auxiliary.P.PlanarHalfPerimeterFacts
public import P.Auxiliary.G.GradedTensorFamiliesAndValuations
import P.Auxiliary.G.GradedValuationNodeCostBounds
import P.Auxiliary.G.GradedValuationsFromTensorPowerBounds

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

namespace GradedTensor

theorem exists_weightedContraction_tensorPow_eq_prod [Fintype B] [DecidableEq B] [Fintype Z] (T : GradedTensor B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.tensorPow (m * ν)).weightedContraction u' θ' x =
        ∏ s, (T.tensorPow ν).weightedContraction (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  GradedValuationTheory.exists_weightedContraction_tensorPow_eq_prod T m ν u θ hθ

end GradedTensor

def nodePositions (node : A → B) (pos : A → EuclideanPlane) (b : B) : Set EuclideanPlane := pos '' {a | node a = b}

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace GradedValuation
variable (ψ : GradedValuation P B G)

theorem nonneg2 (T : GradedTensor B Z W V X) (y : V → P) : 0 ≤ ψ.val T y :=
  GradedValuationTheory.nonneg2 ψ T y
theorem pow (T : GradedTensor B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.tensorPow n) y = n * ψ.val T y :=
  GradedValuationTheory.pow ψ T y n
theorem val_weightedContraction_le (T : GradedTensor B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (GradedTensor.trivialGrading B (T.weightedContraction u θ)) y ≤ ψ.val T y :=
  GradedValuationTheory.val_weightedContraction_le ψ T y u θ
theorem exists_extended_tensorValuation (hG : 0 < G) : ∃ F : TensorValuation P, ψ.ExtendsTensorValuation F id id :=
  GradedValuationTheory.exists_extended_tensorValuation ψ hG
set_option linter.unusedVariables false in
theorem val_attach_eq_add_sum (hG : 0 < G) {T : GradedTensor B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (choices : B → Finset M) (hM : ∀ b, (choices b).Nonempty) :
    ψ.val (T.attachLabels node choices) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (choices b).card :=
  GradedValuationTheory.val_attach_eq_add_sum ψ h0 y node pos choices hM
theorem nodeCost_comp_le {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos :=
  GradedValuationTheory.nodeCost_comp_le ψ b pos f
theorem g_le_nodeCost {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  GradedValuationTheory.g_le_nodeCost ψ hF b pos
theorem nodeCost_option_le (hG : 0 < G) {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id)
    [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) :=
  GradedValuationTheory.nodeCost_option_le ψ hG hF b pos q
set_option linter.unusedVariables false in
theorem nodeCost_le_add_sum_dist (hG : 0 < G) {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  GradedValuationTheory.nodeCost_le_add_sum_dist ψ hF b pos pos'

theorem exists_ultralimit2 {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → GradedValuation P B G) : ∃ ψ : GradedValuation P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : GradedTensor B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  GradedValuationTheory.exists_ultralimit2 hG 𝒰 Ψ
end GradedValuation

section ext
variable {Q P₀ : Type} (F : TensorValuation Q) (ι : P₀ → Q) (hGPos3 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g (ι ∘ y) ≤ G)
include hGPos3 hG

theorem exists_functional_of_pow_bound [Nonempty V] {T : GradedTensor B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, HasLabelCostBound F (T.tensorPow n) (ι ∘ y) node (ι ∘ pos) (n * s) r) :
    ∃ ψ : GradedValuation P₀ B G, ψ.ExtendsTensorValuation F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  GradedValuationTheory.exists_functional_of_pow_bound (F := F.comap2 ι) hGPos3 hG h0 y node pos s r fun n M _ choices u θ hTheta =>
    (congrArg (fun y => F.val (mkLabeled _ y)) (Sum.comp_elim ..)).trans_le (h n M choices u θ hTheta)

theorem exists_functional_of_marginal_bound {J : Type} [Fintype J] (p₀ : P₀) {T : GradedTensor B Z W V X} (h0 :
    T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → DependsOnFibers y φ → contractFibers y φ ((T.tensorPow n).weightedContraction u θ) ≠ 0 →
      F.val (mkLabeled (contractFibers y φ ((T.tensorPow n).weightedContraction u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤ n * s) :
    ∃ ψ : GradedValuation (P₀ ⊕ J) B G, ψ.ExtendsTensorValuation F ι Sum.inl ∧ ψ.val T y ≤ s :=
  GradedValuationTheory.exists_functional_of_marginal_bound (F := F.comap2 ι) hGPos3 hG p₀ h0 y s h
end ext

end AuxiliaryTheory.PlanarValuation
