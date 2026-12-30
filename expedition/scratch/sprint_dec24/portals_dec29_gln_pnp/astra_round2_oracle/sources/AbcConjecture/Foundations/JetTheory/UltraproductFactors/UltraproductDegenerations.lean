module

public import AbcConjecture.Foundations.JetTheory.BandUniqueness
public import AbcConjecture.Foundations.HarderNarasimhan.FiberTransfer
public import AbcConjecture.Foundations.HadamardValuedLattices.GradedAlongFiltration

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.UltraFactors
open HCone Hadamard

section Act
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {Γ : Type} [Group Γ]
def toF (a : Act Γ M) : FiniteLengthSystem.Act Γ M := ⟨a.toAct, a.lg⟩
def ofF (a : FiniteLengthSystem.Act Γ M) : Act Γ M := ⟨a.toAct, a.lg⟩
end Act

variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)}
variable (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p))

theorem sum_rat (f : M.F → ℝ) :
    ∑ v ∈ C.map (rat (K := Kb p) p), f (z (Function.invFun (rat p) v)) = ∑ v ∈ C, f (z v) := by
  simp only [Finset.sum_map, Function.leftInverse_invFun (rat (K := Kb p) p).injective _]

theorem bot_steps {I : Type} {𝒰 : Ultrafilter I} (D : I → M.FChain) {N : FiniteLengthSystem.{0} (Kb p)}
    (U : FiniteLengthSystem.IsUltra 𝒰 (fun i => (D i).gr) N) {V : M.F}
    (hD : ∀ i j, (D i).c j = ⊤ ∨ (D i).c j = ⊥ ∨ ∃ t, (D i).c j = V.step t)
    (h : ip V (hR p C z s) ≤ ∑ v ∈ C, ip V (z v)) :
    (U.degen fun i => (D i).degen).fil (hR p C z s) =
      hR p C (fun v => (U.degen fun i => (D i).degen).fil (z v)) s :=
  bot_ultra p _ _ _ D U hD (h.trans_eq (sum_rat C z (ip V)).symm)

theorem bot_degen {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteLengthSystem.{0} (Kb p)} {N : FiniteLengthSystem.{0} (Kb p)}
    (U : FiniteLengthSystem.IsUltra 𝒰 P N) (d : ∀ i, FiniteLengthSystem.Degen M (P i))
    (h : ∀ᶠ i in (𝒰 : Filter I), (d i).fil (hR p C z s) = hR p C (fun v => (d i).fil (z v)) s) :
    (U.degen d).fil (hR p C z s) = hR p C (fun v => (U.degen d).fil (z v)) s := by
  simp only [U.degen_fil]
  refine ((U.toRkLat Unit).lim_congr h).trans (hInf_lim p _ _ U (fun i => (d i).mass.le)
    (fun v i => (d i).fil (z (Function.invFun (rat p) v))) fun v _ => FiniteLengthSystem.IsUltra.uniformIntegrable_degeneration_fil _ _).symm

end AbcFoundations.JetTheory.UltraFactors
