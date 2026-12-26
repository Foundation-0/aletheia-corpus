/- Reading edition
Combines a defining matrix height bound, a bounded residue basis degree statement and
canonical height input to derive the inverse conditions required for theta charts,
assuming those named predicates.
-/

import P.SpecialPoints.H.HomogeneousMapsOnProportionalityCones
import P.SpecialPoints.T.ThetaProjectiveAnalyticInverse

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Closure3.Transport3
open PureShimura2 MvPolynomial Filter Topology
open Siegel2 (NonzeroScalarProportional)
theorem finiteness6 (normExponent : FunctionalTranscendence.DefiningMatrixHeightBound) (ignoreExtra : PureShimura2.Z.BoundedResidueBasisDegree) (lv : PureShimura2.F.CanonicalHeights2) : thetaChartInverseConditions := fun D M κ _ θ 𝒯 M0 hMBound b c => by
  have q := c.bij.1
  refine ⟨fun v m => (q v m).2 ▸ ThetaCoordinateBounds.PolynomialChartFunctions.hAnalytic2 normExponent c b (q v m).1, fun v m q₀ r => ?_, fun v m v' m' r => ?_⟩
  · obtain ⟨S, Ψ, e, k⟩ := ThetaCoordinateBounds.PolynomialChartFunctions.inv2 normExponent ignoreExtra c M0 hMBound b (q v m).1
    obtain ⟨a1, a2, a3, -, hLast⟩ := k q₀ r
    rw [(q v m).2] at e
    refine ⟨Ψ, a2, ?_, ((continuousAt_fst (p := (v, q₀))).eventually e).mono fun z h ⟨s, s0, u⟩ => u ▸ (h s s0).2⟩
    filter_upwards [hLast, a1.continuousAt.eventually_ne a3] with p h n ⟨y, theta_mem_projective_cone, s, _, u⟩
    exact ⟨_, n, h fun j P i o => by rw [u, eval_smul_of_homogeneous11 i, o _ (q y theta_mem_projective_cone).1, mul_zero]⟩
  obtain ⟨γ, g, e⟩ := (b.sep _ (q v m).1 _ (q v' m').1).1 r
  have a := ((lv D M).1 γ).1 g
  refine ⟨_, c.holomorphic γ a.1, by rw [← e]; exact (q v' m').2, fun w u => ?_⟩
  have n : act2 γ (c.pt w) ∈ D.X := a.1.2.subset ⟨_, (q w u).1, rfl⟩
  exact ⟨(c.bij.2 _ n).1, (b.sep _ (q w u).1 _ (q _ (c.bij.2 _ n).1).1).2 ⟨γ, g, (c.bij.2 _ n).2.1⟩⟩

end PureShimuraBounds2.Closure3.Transport3
