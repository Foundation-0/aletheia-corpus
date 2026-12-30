module

public import AbcConjecture.Foundations.WittJets.LevelOperators.FunctionalCalculus
public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules
import AbcConjecture.Foundations.WittJets.LevelOperators.CoordinateModules.Basic

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

section Plane
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ)
theorem ExactModuleSystem.opp_zeta_span_zeta_hyperplane (v : AA p m) : Fil.Opp (X.ζ (.span _ {eA 0 + v.erase 0})) (X.ζ (hyp 1 0)) := by
  have c : IsCompl (.span _ {eA 0 + v.erase 0}) (hyp (1 : FinitaryGLZModPow p m) 0) := CoordinateModules.isCompl_line (by simp)
  rw [Fil.Opp, X.laws.mod _ _ (.inl (Submodule.fg_span_singleton _)) (.inr (CoordinateModules.cof_hyp_one 0)), c.sup_eq_top,
    c.inf_eq_bot, X.laws.top, X.laws.bot, box_zero]
def ExactModuleSystem.lv (v : AA p m) : Lvl Ω := ⟨_, _, X.opp_zeta_span_zeta_hyperplane v⟩
def ExactModuleSystem.plane (z : ZMod (p ^ (m + 1))) : Lvl Ω := X.lv (z • eA 1)
theorem ExactModuleSystem.plane_up (z : ZMod (p ^ (m + 1))) : (X.plane z).up = X.ζ (ln (eA 0 + z • eA 1) (m + 1)) := by
  simp [ExactModuleSystem.plane, ExactModuleSystem.lv, ln]
theorem ExactModuleSystem.plane_dn (z : ZMod (p ^ (m + 1))) : (X.plane z).dn = X.ζ (hyp 1 0) := rfl
end Plane

variable {p n : ℕ}
def wittMonomial (ξ : WittVector p K) (I : Fin n →₀ ℕ) : K := ∏ j : Fin n, (ξ.coeff j ^ p ^ (n - 1 - j)) ^ I j

structure Graded (N : Lvl M) (D : ℕ) (f : WittVector p K → End M) (co : (Fin n →₀ ℕ) → End M) : Prop where
  zero : co 0 = 1
  deg : ∀ I a, N.pr p D a * co I = co I * N.pr p D (a + I.degree)
  up : ∀ ξ a b, b < a → N.pr p D a * f ξ * N.pr p D b = 0
  poly : ∀ ξ a (k : ℕ), N.pr p D a * f ξ * N.pr p D (a + k) =
    ∑ I ∈ Finset.finsuppAntidiag Finset.univ k, wittMonomial ξ I • (co I * N.pr p D (a + k))

structure WittVectorAction [Fact p.Prime] (L : ZMod (p ^ n) → Lvl M) (D : ℕ) (c : ℝ) where
  U : WittVector p K → (End M)ˣ
  U_zero : U 0 = 1
  co : (Fin n →₀ ℕ) → End M
  co' : (Fin n →₀ ℕ) → End M
  graded : Graded (L 0) D (fun ξ => (U ξ).1) co
  graded' : Graded (L 0) D (fun ξ => (U ξ)⁻¹.1) co'
  commuteOfCommuteLevels : ∀ φ, (∀ z, (L z).CommutesWithLevel₂ φ) → (∀ ξ, Commute φ (U ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (co' I)
  stab : ∀ T, (∀ z, (L z).KeepsSub T) →
    (∀ ξ, Stab (U ξ).1 T ∧ Stab (U ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (co' I) T
  cocycleNear : ∀ ξ ε, Near (ofUnit ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)) • (L 0).up) (L 0).up (c / (p : ℝ) ^ D)
  pt : ∀ z : ℤ, Near (ofUnit (U z) • (L 0).up) (L z).up (c / (p : ℝ) ^ D)

end AbcFoundations.WittJets
