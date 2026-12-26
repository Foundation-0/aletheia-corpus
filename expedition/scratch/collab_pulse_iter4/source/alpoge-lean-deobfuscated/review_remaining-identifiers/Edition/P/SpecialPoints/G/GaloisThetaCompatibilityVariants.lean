/- Reading edition
Derives the Galois theta compatibility statement from algebraic integer Galois data, theta
ratio bounds and norm bounds, including monotone enlargement of the bounding function.
-/

import P.SpecialPoints.B.BoundedInvariantAndVanishingStatements
import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.PureShimura.A.AdaptedCongruenceSubgroupsAtPrimes
import P.PureShimura.C.CongruenceReductionSeparation

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M
open PureShimura2 Matrix

theorem galois_theta_compat_of_mono {F G : ℕ → ℕ} {S : Scheme2} (c2 : PureShimura2.F.hTwoLeC) (hcLe2 : ThetaRatioBounded F S) (nm : BoundedDomainPlaneNorm F S) (hG : ∀ R, F R ≤ G R) : SpecialPointGaloisTriviality G S := by
  intro D c M R s l cm k σ h
  have hThreeAdmissible : logT 3 R := ⟨by norm_num, dvd_rfl, le_trans (by norm_num) s.1⟩
  have fix : ∀ a : ℂ, flagWeightsSatisfy (F R) a → σ a = a := fun a ha => h a (boundedField_mono (hG R) (mem_boundedField ha))
  obtain ⟨u, m, hUMWitness⟩ := PureShimura2.Lattice3.GoodParams.exists_values_of_fixed_ratios l.1 l.2.1 (fix _ (nm D (S.C D) R rfl s M l).ζ) cm.1
    fun i j => fix _ (hcLe2 D M R c s l cm k i j)
  refine ⟨fix _ (nm D (S.C D) R rfl s 3 hThreeAdmissible).ζ, ⟨u, m⟩, fun u' m' => PureShimura2.LinearGroup.sameValueAt_trans ?_ hUMWitness⟩
  obtain ⟨β, a, b, e⟩ := PureShimura2.Lattice3.GoodParams.exists_congr_relating_targets m m'
  simpa [PureShimura2.scaleFactor5.ChartAssembly.linear_combination_not_torsion c2 a cm.1 b.symm] using e M l.1

theorem galois_theta_compat {F : ℕ → ℕ} {S : Scheme2} (c2 : PureShimura2.F.hTwoLeC) (hcLe2 : ThetaRatioBounded F S) (nm : BoundedDomainPlaneNorm F S) : SpecialPointGaloisTriviality F S :=
  galois_theta_compat_of_mono c2 hcLe2 nm fun _ => le_rfl

theorem galois_theta_compat_of_ground {F : ℕ → ℕ} {S : Scheme2} (g : MonotoneWithAckermannLowerBound F) (c2 : PureShimura2.F.hTwoLeC) (hcLe2 : ThetaRatioBounded F S) (nm : BoundedDomainPlaneNorm F S) : SpecialPointGaloisTriviality (hxPolar F) S :=
  galois_theta_compat_of_mono c2 hcLe2 nm fun R => g.hMax2 1

end PureShimuraBounds2.M
