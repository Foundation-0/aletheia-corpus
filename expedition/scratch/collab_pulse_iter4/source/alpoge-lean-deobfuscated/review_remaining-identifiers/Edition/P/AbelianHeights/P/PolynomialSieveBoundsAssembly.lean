/- Reading edition
Use residue derivations to exchange a coordinate of a sharp frame. An integral element u with valuation
of u − tᵖ at least one for every t can replace some coordinate to give a bounded differential frame.
-/

module
public import P.AbelianHeights.F.FrameExchangeByUnitCoefficient
public import P.AbelianHeights.R.ResidueDerivationDescent
public import P.AbelianHeights.R.ResidueFrameGeneratesResidueField
public import P.AbelianHeights.D.DerivationKernelIsPthPowers

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual

public theorem differential_frame_exchange_of_scaled_points : DifferentialFrameExchangeReduction :=
  DifferentialFrameExchange.differential_frame_exchange_criterion DifferentialFrameExchange.derivation_kernel_eq_pth_powers DifferentialFrameExchange.residue_frame_generates DifferentialFrameExchange.residue_derivations_exist

end ArithmeticCore.AbelianHeights2.Dual
