/- Reading edition
States that the bounded projector realization follows from the coefficient norm, Lie block
algebra, mixed coordinate, Mumford–Tate, faithful embedding and special linear inputs,
assembling the final result.
-/

import P.MixedShimura.E.ExponentialMonomialAndEmbeddingLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem final_statement_of_inputs (l1 : coefficientNorm2) (h1 : LieBlockAlgebraStatement) (h3 : MixedCoordinateStatement) (h5 : MumfordTateAlgebraStatement) (hp : FaithfulEmbeddingsFromColumns) (sl : SL) : BoundedProjectorRealization := by
  have key : ∀ g r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → ∃ 𝔭 T₀, T₀ ∈ siegelBlockMatrices g r ∧ modular_uniform_below_budget g 𝔲 ≤ 𝔭 ∧ ∀ T ∈ siegelBlockMatrices g r, IsAdmissibleExtension 𝔭 T := by
    intro g r 𝔲 hs
    obtain ⟨𝔭, p1, p2⟩ := (h5 g r).2.1
    obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
    refine ⟨𝔭, _, ((h3 g r).2.1 τ hτ 0 0 isSymm_zero).1, fun A hA => (p1 A).2 ?_, fun T hT => (p2 T hT).1⟩
    obtain ⟨S, hS, e⟩ := ((h1 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨x, y⟩ := ((h1 g r).2.1 ℚ A 0).2 ⟨0, 0, S, by simp [IsInfinitesimallySymplectic], hs S hS, e⟩
    exact ⟨x, _, y⟩
  intro g r M 𝔲 V _ hs
  refine ⟨fun _ _ => trivial, ?_, fun 𝔮 hQPrime 𝔟 T a _ _ _ b c d => ?_, fun n hn hu => ?_⟩
  · obtain ⟨𝔭, T, a, b, c⟩ := key g r 𝔲 hs
    exact ⟨𝔭, T, c T a, b, fun x hx => mem_orbit_hull _ ((c T a).mem_lie_domain_iff_admissible.2 (c x hx.2)), trivial⟩
  · obtain ⟨hSlLeft, hSlRight, -, s, -⟩ := sl g r hQPrime 𝔟 𝔲 T a b c d
    exact ⟨hSlLeft, hSlRight, s, trivial⟩
  · obtain ⟨𝔭, T, a, b, c⟩ := key g (r + n) hn fun S' h => by
      obtain ⟨S, hS, rfl⟩ := (hu S').1 h
      have e : Sᵀ = S := hs S hS
      simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, e, Matrix.mul_assoc]
    refine ⟨𝔭, T, c T a, b, trivial, fun x hx => ⟨1, one_mem _, fun w => c _ ?_⟩⟩
    have m := ((hp g r (r + n) (leftProjMatrix r n)).1 x hx.2).1
    obtain ⟨-, hY1, -, y2⟩ := (h3 g (r + n)).1 _ m
    rw [arithmeticAction_one_apply, copyIndex, y2]
    exact ((h3 g (r + n)).2.1 _ m.2 _ _ (hY1.add (isSymm_diagonal _))).1

end MixedShimura2
