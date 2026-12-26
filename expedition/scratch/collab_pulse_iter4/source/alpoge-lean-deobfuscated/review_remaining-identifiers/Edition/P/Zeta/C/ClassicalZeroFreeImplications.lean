/- Reading edition
Derives internal ERH and a factored Artin Riemann hypothesis from a
Dedekind zero-free half-plane. Frobenius correlation bounds also
give Artin meromorphy, the Artin Riemann hypothesis and holomorphy.
-/

import P.Zeta.A.ArtinConjecturesFromInputs
import P.Zeta.G.GroupInputBundle
import P.Analytic.Z.ZetaCharacterCompatibility

namespace ZetaTheory.Classical

theorem internal_erh_of_zero_free (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf) : internalERH :=
  internal_erh_of_inputs Deduction2.Compatibility.dedekind_zeta_functional_equation hERHInput

theorem artin_riemann_factored_of_zero_free (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf) : artinRiemannFactoredStatement :=
  artin_factorization_of_inputs bundled_inputs_hold Deduction2.Compatibility.character_result Deduction2.Compatibility.dedekind_zeta_functional_equation Deduction2.Compatibility.exists_character_of_extension hERHInput

theorem artin_meromorphy_of_zero_free_and_correlation_bounds (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L)) :
    artinMeromorphyStatement :=
  artinMeromorphy_of_inputs bundled_inputs_hold Deduction2.Compatibility.character_result Deduction2.Compatibility.dedekind_zeta_functional_equation Deduction2.Compatibility.exists_character_of_extension hERHInput hQ

theorem artin_riemann_hypothesis_of_zero_free_and_correlation_bounds (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L)) :
    artinRiemannHypothesis :=
  artinRH_of_inputs bundled_inputs_hold Deduction2.Compatibility.character_result Deduction2.Compatibility.dedekind_zeta_functional_equation Deduction2.Compatibility.exists_character_of_extension hERHInput hQ

theorem artin_holomorphy_of_bound (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L)) :
    artinHolomorphyStatement :=
  artinHolomorphy_of_inputs bundled_inputs_hold Deduction2.Compatibility.character_result Deduction2.Compatibility.dedekind_zeta_functional_equation Deduction2.Compatibility.exists_character_of_extension hERHInput hQ

end ZetaTheory.Classical
