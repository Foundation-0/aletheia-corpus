/- Reading edition
Shows that, for a rational automorphism pair moving a base point and an imaginary
unipotent shift, every complex scalar in a small ball yields a point moved into the
domain.
-/

import P.PureShimura.A.ArithmeticAutomorphismsOfDomain

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.Lattice5
open Matrix Complex Filter Topology Metric PureShimura2.L
open PureShimura2.N (isAutomorphismMatrix movesTo)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)
open PureShimura2.EntrywiseAnalyticAt.Y
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain)
variable {D : Datum2}

theorem additional_joint_input_proof (a : D.NilpotentConeData) {t : Fin a.m → ℝ} (t0 : ∀ j, 0 ≤ t j) {x : Vec2 D.n ℝ} (hx : x ∈ D.X) {g g' : SquareMatrix D.n ℝ} (hZero5 : hasFamilySizeWithAdvice D g)
    (ra' : hasFamilySizeWithAdvice D g') (e : g' * g = 1) (ht : D.IsAdjointDomainShift (a.coordVal fun j => I * t j) x (g *ᵥ D.y₀)) (j : Fin a.m) :
    ∀ ζ ∈ ball (0 : ℂ) (t j), ∃ p, movesTo D (D.e2 (ζ • permutationTags (g' *ᵥ fun i => (a.N j i : ℝ)))) D.y₀ p := fun ζ hζ => by
  have hAux := domain_automorphism_properties3
  obtain ⟨p, hp⟩ := a.pos (Pi.single j ζ + fun j => I * t j) (fun k => by
    rcases eq_or_ne k j with rfl | n
    · have := (abs_im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ)
      rw [Pi.add_apply, Pi.single_eq_same, add_im, I_mul_im, ofReal_re]
      linarith [neg_abs_le ζ.im]
    · rw [Pi.add_apply, Pi.single_eq_of_ne n, zero_add, I_mul_im, ofReal_re]
      exact t0 k) x hx
  have hp1 : movesTo D (D.e2 (a.coordVal (Pi.single j ζ)) * D.e2 (a.coordVal fun j => I * t j)) x p := by
    rw [← (hAux D).2.1]; exact hp
  have hp2 := (rational_action_mul hAux hx (isAutomorphism_e2_shift hAux a _) ht (isAutomorphism_e2_shift hAux a _)).2 hp1
  have hp3 := (rational_action_mul hAux base_point_mem_domain (map_ofReal hZero5.1) (movesTo_map_ofReal hZero5 base_point_mem_domain) (isAutomorphism_e2_shift hAux a _)).1 hp2
  have hValBound := (rational_action_mul hAux base_point_mem_domain (N.ComplexStructureProjections.mul_mem12 (isAutomorphism_e2_shift hAux a _) (map_ofReal hZero5.1)) hp3 (map_ofReal ra'.1)).1 (movesTo_map_ofReal ra' hp3.1)
  have hEmbedSingle : a.coordVal (Pi.single j ζ) = ζ • permutationTags fun i => (a.N j i : ℝ) := by
    rw [Datum2.NilpotentConeData.coordVal, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    exact congrArg _ (funext fun i => (ofReal_intCast _).symm)
  refine ⟨g' *ᵥ p, ?_⟩
  rw [complexify_mulVec2, ← mulVec_smul, ← hEmbedSingle, exp_conj_eq (map_ofReal ra'.1) (map_ofReal_mul_eq_one2 e)]
  exact hValBound

end PureShimura2.Z.Lattice5
