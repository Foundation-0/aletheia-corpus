module

public import AbcConjecture.Foundations.JetTheory.BandUniqueness
import AbcConjecture.Foundations.JetTheory.UltraproductFactors.UltraproductDegenerations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} {Γ : Type} [Group Γ]

theorem exists_grAlong_bot (a : Act Γ M) (V : M.F) (h : ∀ g, a.fil g V = V) :
    ∃ (N : FiniteLengthSystem.{0} (Kb p)) (d : FiniteLengthSystem.Degen M N) (V' : N.F) (b : Act Γ N), FiniteLengthSystem.IsGrAlong d V V' ∧
      (∀ g, b.fil g V' = V') ∧
      (∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (d.gr ι S) = d.gr ι ((a.hom g).app ι S)) ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        ip V (hR p C z s) ≤ ∑ v ∈ C, ip V (z v) → d.fil (hR p C z s) = hR p C (fun v => d.fil (z v)) s := by
  obtain ⟨D, 𝒰, N, U, V', b, hD, -, gr, equi, fix, -⟩ := M.exists_grAlong_ultra V (UltraFactors.toF a) h
  exact ⟨N, _, V', UltraFactors.ofF b, gr, fix, fun g ι _ S => (equi g ι S).symm, fun C z s hz =>
    UltraFactors.bot_steps C z s D U hD hz⟩
theorem exists_grAlong_bot' (V : M.F) :
    ∃ (N : FiniteLengthSystem.{0} (Kb p)) (d : FiniteLengthSystem.Degen M N) (V' : N.F), FiniteLengthSystem.IsGrAlong d V V' ∧
      ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
        ip V (hR p C z s) ≤ ∑ v ∈ C, ip V (z v) → d.fil (hR p C z s) = hR p C (fun v => d.fil (z v)) s := by
  obtain ⟨N, d, V', -, gr, -, -, bot⟩ := exists_grAlong_bot (UltraFactors.ofF (FiniteLengthSystem.Act.triv Unit M)) V fun _ => rfl
  exact ⟨N, d, V', gr, bot⟩

end AbcFoundations.JetTheory
