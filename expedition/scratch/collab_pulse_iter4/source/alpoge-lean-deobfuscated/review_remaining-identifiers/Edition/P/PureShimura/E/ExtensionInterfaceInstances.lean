/- Reading edition
Instantiates abstract lifting, error-bound and extension interfaces from a supplied
structure, transports degree data along étale maps, and derives the reduction properties
of coordinate algebras.
-/

import P.PureShimura.E.EtaleModPChartsAndFrobeniusStructures
import P.PureShimura.E.EtaleLiftingAcrossAdicQuotients
import P.PureShimura.E.EtaleChartsOverWittLikeRings

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open LatticeModel

instance : E.EtaleLiftsAlongSurjections := ⟨EtaleLifting.exists_etale_lift_of_surjective⟩
theorem toSubmodule2 : liftingProperty := fun _ _ _ _ _ _ _ _ _ c h _ a m => E.toSubmodule2 c h a m
theorem ex : liftExists4 := fun _ _ _ _ _ => E.ex
theorem quarterMin : AdmissibleExtension := fun _ _ _ _ _ _ _ _ _ => E.quarterMin
theorem firstErrorBound : EtaleDiagonalIdempotent := fun _ _ _ _ => E.firstErrorBound
def degreeFactor2.baseChange10 {p m : ℕ} {W V : Type} [CommRing W] [CommRing V] (U : degreeFactor2 p W m) (π : U.S →+* V) (c : TorsionApproximation p V) (h : isEtaleModP p π) : degreeFactor2 p W m where
  S := V
  j := π.comp U.j
  t i := π (U.t i)
  pad := c
  intervalProjection2 := MvPolynomial.comp_eval₂Hom U.j U.t π ▸ E.IsEtaleModP.comp U.intervalProjection2 h
theorem estimate_inputs : ThetaTruncationEstimates := fun _ _ _ _ U w => ⟨E.isNoetherianRing_of_etale_chart w U.pad U.intervalProjection2, E.radius2 w U.intervalProjection2, fun _ => E.point2 w U.pad U.intervalProjection2,
  fun f d => E.down2 w U.pad U.intervalProjection2 f fun z a => d z a trivial,
  fun h => let ⟨_, _, π, a, b, c⟩ := E.exists_etaleModP_adic_localization_away U.pad.1 h; ⟨U.baseChange10 π a b, π, ⟨rfl, fun _ => rfl⟩, c⟩, E.exists_idempotents_prime_components w U.pad U.intervalProjection2⟩

end PureShimura2.FrobeniusChartsAndTransfer
