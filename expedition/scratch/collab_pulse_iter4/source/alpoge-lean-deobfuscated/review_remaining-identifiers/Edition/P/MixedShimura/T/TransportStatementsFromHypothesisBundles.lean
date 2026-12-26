/- Reading edition
Instantiates the theta transformation law and the Galois transport statements by feeding
hypothesis bundle fields into the previously established assembly lemmas.
-/

import P.MixedShimura.U.UnipotentApproachAndDimensionTransport
import P.MixedShimura.H.HypothesisBundlesAndAssembly
import P.Siegel.S.SubfoliationAssembly
set_option autoImplicit false

namespace MixedShimura2.G
open Siegel2
theorem theta_transformation_law_holds (G : GeometricAndArithmeticHypotheses) : ThetaTransformationLaw := extendedGroupLaw G.f.hCoefficientNorm G.f.hLTwo
theorem transport_existence_holds (G : GeometricAndArithmeticHypotheses) (F : auxiliaryForms) (h : RelativeScaledBasisBound) (b : hBOne) : GaloisTransportExistence := galois_transport_existence_of_inputs G.f.hCoefficientNorm F.hSymmetricInput h b
theorem transport_groupoid_holds (G : GeometricAndArithmeticHypotheses) (F : auxiliaryForms) (b : hBOne) : GaloisTransportGroupoid := transport_groupoid_of_inputs G.f.hCoefficientNorm G.f.hLTwo F.hOptimalInput F.hSymmetricInput F.orbitEquiv b
theorem transport_unique_holds (G : GeometricAndArithmeticHypotheses) (F : auxiliaryForms) (h : RelativeScaledBasisBound) (b : hBOne) : GaloisTransportUnique := transport_unique_of_inputs G.f.hCoefficientNorm G.f.hLTwo F.hOptimalInput F.hSymmetricInput h b
theorem transport_preserves_dim_holds (G : GeometricAndArithmeticHypotheses) (F : auxiliaryForms) (h : RelativeScaledBasisBound) (b : hBOne) : TransportPreservesDimension :=
  transport_preserves_dim_of_inputs G.f.hCoefficientNorm G.f.hLTwo G.f.hLocalUniformization G.f.hUniformEnergy G.f.hRouting2 G.normalized_theta_galois_existence
    (ThetaAndLieBounds.T.hDoubleG G.f.hCoefficientNorm G.f.hEstimates2 G.f.hLocalUniformization G.f.perturbBounds G.f.levelProperty G.f.hUniformEnergy G.f.hStabilizer) G.conj F.hML2 F.hOptimalInput F.hSymmetricInput F.hMFourth F.hMatrixInput F.subvar F.subvarSpec
    h b (transport_existence_holds G F h b) (transport_unique_holds G F h b) (transport_groupoid_holds G F b)
theorem galois_transport_exists_holds (G : GeometricAndArithmeticHypotheses) (F : auxiliaryForms) (h : RelativeScaledBasisBound) (b : hBOne) : GaloisTransportExists := galois_action_of_theta_compatibility G.f.hCoefficientNorm b (transport_existence_holds G F h b)
end MixedShimura2.G
