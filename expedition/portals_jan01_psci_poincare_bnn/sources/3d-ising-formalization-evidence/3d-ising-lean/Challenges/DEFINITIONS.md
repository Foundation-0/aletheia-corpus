# Which statements use each definition?

[Reading guide](README.md) · [Paper II](#paper-ii) · [Paper I](#paper-i) · [Statement and proof index](../THEOREMS.md)

Select a name to open its definition or a result to jump to its statement. The rows follow source order. The middle column shows names reached directly from the theorem type. The last column lists **additional** results that use the definition through other named definitions. A dash means that column is empty.

For example, [C106](PaperII.lean#L780) names [`heatBN`](PaperII.lean#L475) directly. Expanding `heatBN` reaches [`critY`](PaperII.lean#L421) through [`heatPN`](PaperII.lean#L441). The finite approximation uses the root computed from the first `N` rows. The exact pressure [`heatP`](PaperII.lean#L438) uses [`critCoupling`](PaperII.lean#L413). The definition of `heatBN` uses neither `heatP` nor `critCoupling`.

## Paper II

The ten statements use 76 of the 81 named definitions, abbreviations and instances. The other five supply background for folded zeros and the separate single-row formula in Theorem 8.2.

| Name in the challenge | Direct use | Through other definitions |
| --- | --- | --- |
| [`RatFn`](PaperII.lean#L42) · [`ratVar`](PaperII.lean#L45) | [C9](PaperII.lean#L503) | — |
| [`Torus`](PaperII.lean#L50) · [`torusGraph`](PaperII.lean#L55) · [Adjacency instance](PaperII.lean#L59) | [C9](PaperII.lean#L503) | [C8](PaperII.lean#L495) · [C13](PaperII.lean#L560) · [C16](PaperII.lean#L593) · [C69](PaperII.lean#L679) · [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`torusPartitionFn`](PaperII.lean#L65) | [C9](PaperII.lean#L503) | [C13](PaperII.lean#L560) · [C16](PaperII.lean#L593) · [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`finitePressure`](PaperII.lean#L71) | [C13](PaperII.lean#L560) | [C16](PaperII.lean#L593) · [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`couplingOf`](PaperII.lean#L75) | [C13](PaperII.lean#L560) · [C16](PaperII.lean#L593) · [C69](PaperII.lean#L679) | [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`pressure3D`](PaperII.lean#L81) | [C13](PaperII.lean#L560) · [C16](PaperII.lean#L593) · [C18](PaperII.lean#L704) | [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`magnetization`](PaperII.lean#L85) | [C18](PaperII.lean#L704) | [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`spontaneousMag`](PaperII.lean#L89) | [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) | [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`edgesIn`](PaperII.lean#L103) | [C9](PaperII.lean#L503) | [C8](PaperII.lean#L495) · [C13](PaperII.lean#L560) · [C16](PaperII.lean#L593) · [C69](PaperII.lean#L679) · [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`Qpoly`](PaperII.lean#L109) | — | [C8](PaperII.lean#L495) · [C9](PaperII.lean#L503) · [C13](PaperII.lean#L560) · [C16](PaperII.lean#L593) · [C69](PaperII.lean#L679) · [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`QV`](PaperII.lean#L116) | [C9](PaperII.lean#L503) | [C8](PaperII.lean#L495) · [C13](PaperII.lean#L560) · [C16](PaperII.lean#L593) · [C69](PaperII.lean#L679) · [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`logDerivCoeff`](PaperII.lean#L122) | — | [C8](PaperII.lean#L495) · [C9](PaperII.lean#L503) · [C13](PaperII.lean#L560) · [C16](PaperII.lean#L593) · [C69](PaperII.lean#L679) · [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`newtonSum`](PaperII.lean#L127) | [C9](PaperII.lean#L503) | [C8](PaperII.lean#L495) · [C13](PaperII.lean#L560) · [C16](PaperII.lean#L593) · [C69](PaperII.lean#L679) · [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`G`](PaperII.lean#L132) | [C9](PaperII.lean#L503) · [C16](PaperII.lean#L593) | [C8](PaperII.lean#L495) · [C13](PaperII.lean#L560) · [C69](PaperII.lean#L679) · [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`fSeries`](PaperII.lean#L136) | [C69](PaperII.lean#L679) | — |
| [`Cpoly`](PaperII.lean#L142) | [C8](PaperII.lean#L495) · [C9](PaperII.lean#L503) | [C13](PaperII.lean#L560) · [C16](PaperII.lean#L593) · [C69](PaperII.lean#L679) · [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`Bpoly`](PaperII.lean#L148) | [C8](PaperII.lean#L495) · [C9](PaperII.lean#L503) · [C16](PaperII.lean#L593) | [C13](PaperII.lean#L560) · [C69](PaperII.lean#L679) · [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`calF`](PaperII.lean#L151) · [`calB`](PaperII.lean#L154) | [C69](PaperII.lean#L679) | — |
| [`KummerBase`](PaperII.lean#L164) · [`kT`](PaperII.lean#L167) · [`kY`](PaperII.lean#L170) · [`evalTY`](PaperII.lean#L173) | [C9](PaperII.lean#L503) | — |
| [`KummerField`](PaperII.lean#L181) | [C9](PaperII.lean#L503) | — |
| [`zVar`](PaperII.lean#L186) | — | [C9](PaperII.lean#L503) |
| [`KummerBaseField`](PaperII.lean#L191) · [`incidenceProduct`](PaperII.lean#L198) · [`Ey`](PaperII.lean#L213) | [C9](PaperII.lean#L503) | — |
| [`yE`](PaperII.lean#L216) | Background | — |
| [`intToE`](PaperII.lean#L219) | — | [C9](PaperII.lean#L503) |
| [`QE`](PaperII.lean#L223) | [C9](PaperII.lean#L503) | — |
| [`evalRot`](PaperII.lean#L226) · [`cycFactor`](PaperII.lean#L232) | — | [C9](PaperII.lean#L503) |
| [`cycNorm`](PaperII.lean#L240) | [C9](PaperII.lean#L503) | — |
| [`AV`](PaperII.lean#L249) · [`alphaV`](PaperII.lean#L252) | Background | — |
| [`Bval`](PaperII.lean#L264) | [C13](PaperII.lean#L560) · [C16](PaperII.lean#L593) | [C18](PaperII.lean#L704) · [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`xiOf`](PaperII.lean#L267) | [C13](PaperII.lean#L560) · [C16](PaperII.lean#L593) | [C18](PaperII.lean#L704) · [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`truncatedPressure`](PaperII.lean#L271) | [C13](PaperII.lean#L560) · [C18](PaperII.lean#L704) | [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`moment`](PaperII.lean#L277) | [C18](PaperII.lean#L704) | [C65](PaperII.lean#L720) |
| [`fy`](PaperII.lean#L283) · [`taylorAtZero`](PaperII.lean#L286) | [C16](PaperII.lean#L593) · [C69](PaperII.lean#L679) | — |
| [`IsExactPressureGerm`](PaperII.lean#L292) | [C16](PaperII.lean#L593) | — |
| [`E0`](PaperII.lean#L304) · [`toE0`](PaperII.lean#L307) · [`IsDiffAlgebraic`](PaperII.lean#L313) · [`IsDiffAlgebraicOver`](PaperII.lean#L320) | [C69](PaperII.lean#L679) | — |
| [`specAt`](PaperII.lean#L326) · [`CubicSite`](PaperII.lean#L336) | [C69](PaperII.lean#L679) | — |
| [`cubicUnit`](PaperII.lean#L339) | — | [C69](PaperII.lean#L679) |
| [`cubicLattice`](PaperII.lean#L346) · [`regularTree6`](PaperII.lean#L351) | [C69](PaperII.lean#L679) | — |
| [`mayerFactor`](PaperII.lean#L357) | — | [C69](PaperII.lean#L679) |
| [`blockGraphs`](PaperII.lean#L362) · [`mayerWeight`](PaperII.lean#L367) | [C69](PaperII.lean#L679) | — |
| [`blockSum`](PaperII.lean#L374) · [`pairWeight`](PaperII.lean#L378) · [`blockSumCubic`](PaperII.lean#L381) · [`blockSumTree`](PaperII.lean#L384) | — | [C69](PaperII.lean#L679) |
| [`latticeCorrCoeff`](PaperII.lean#L387) · [`minusDensity`](PaperII.lean#L392) | [C69](PaperII.lean#L679) | — |
| [`critX`](PaperII.lean#L403) | [C65](PaperII.lean#L720) | — |
| [`critXPoly`](PaperII.lean#L406) | [C65](PaperII.lean#L720) | [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`critCoupling`](PaperII.lean#L413) | [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) | [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`critRoots`](PaperII.lean#L416) · [`critY`](PaperII.lean#L421) | [C65](PaperII.lean#L720) | [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) |
| [`critK`](PaperII.lean#L424) | [C65](PaperII.lean#L720) · [C67](PaperII.lean#L741) | — |
| [`critTBound`](PaperII.lean#L428) | [C65](PaperII.lean#L720) | — |
| [`heatP`](PaperII.lean#L438) | [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) · [C106](PaperII.lean#L780) | — |
| [`heatPN`](PaperII.lean#L441) · [`secondDiff`](PaperII.lean#L444) | [C67](PaperII.lean#L741) · [C110](PaperII.lean#L760) | [C106](PaperII.lean#L780) |
| [`critRowBracket`](PaperII.lean#L457) · [`critRowY`](PaperII.lean#L463) | Background | — |
| [`heatD`](PaperII.lean#L468) | — | [C106](PaperII.lean#L780) |
| [`heatB`](PaperII.lean#L471) · [`heatBN`](PaperII.lean#L475) · [`heatThreeDenom`](PaperII.lean#L479) · [`heatThree`](PaperII.lean#L484) | [C106](PaperII.lean#L780) | — |

## Paper I

The ten statements use 82 of the 84 named definitions, abbreviations and instances. The general transverse ratio and the characteristic-`p` Laurent algebra instance are background here. The growth statement uses a vector space over `𝔽₂`.

| Name in the challenge | Direct use | Through other definitions |
| --- | --- | --- |
| [`Site`](PaperI.lean#L43) · [`unitVec`](PaperI.lean#L46) · [`box`](PaperI.lean#L49) | — | [2.1](PaperI.lean#L725) · [2.2](PaperI.lean#L740) · [A.1](PaperI.lean#L755) · [3.1 formal](PaperI.lean#L783) · [3.1 analytic](PaperI.lean#L810) · [3.2](PaperI.lean#L850) · [4.1](PaperI.lean#L885) · [4.4](PaperI.lean#L905) · [4.5](PaperI.lean#L940) · [4.6](PaperI.lean#L952) |
| [`bonds`](PaperI.lean#L54) · [`bondDegree`](PaperI.lean#L58) · [`evenSubgraphs`](PaperI.lean#L62) · [`htPolynomial`](PaperI.lean#L67) | — | [2.1](PaperI.lean#L725) · [2.2](PaperI.lean#L740) · [A.1](PaperI.lean#L755) · [4.1](PaperI.lean#L885) · [4.4](PaperI.lean#L905) · [4.5](PaperI.lean#L940) · [4.6](PaperI.lean#L952) |
| [`htLog`](PaperI.lean#L71) | — | [2.1](PaperI.lean#L725) · [2.2](PaperI.lean#L740) · [A.1](PaperI.lean#L755) · [4.1](PaperI.lean#L885) · [4.4](PaperI.lean#L905) · [4.5](PaperI.lean#L940) · [4.6](PaperI.lean#L952) |
| [`htFreeEnergy`](PaperI.lean#L81) | [A.1](PaperI.lean#L755) | [2.1](PaperI.lean#L725) · [2.2](PaperI.lean#L740) · [4.1](PaperI.lean#L885) · [4.4](PaperI.lean#L905) · [4.5](PaperI.lean#L940) · [4.6](PaperI.lean#L952) |
| [`isotropicSeries`](PaperI.lean#L86) | — | [4.1](PaperI.lean#L885) · [4.4](PaperI.lean#L905) · [4.5](PaperI.lean#L940) · [4.6](PaperI.lean#L952) |
| [`iterDeriv`](PaperI.lean#L90) | [4.1](PaperI.lean#L885) | [2.2](PaperI.lean#L740) |
| [`spin`](PaperI.lean#L104) | — | [3.1 analytic](PaperI.lean#L810) |
| [`equalTransverse`](PaperI.lean#L121) | — | [2.2](PaperI.lean#L740) · [A.1](PaperI.lean#L755) |
| [`ratEval`](PaperI.lean#L138) · [`regAt`](PaperI.lean#L142) | [A.1](PaperI.lean#L755) | — |
| [`transverseRatio`](PaperI.lean#L181) | Background | — |
| [`expo`](PaperI.lean#L187) | — | [A.1](PaperI.lean#L755) |
| [`slice`](PaperI.lean#L190) | [A.1](PaperI.lean#L755) | — |
| [`transverseCoeff`](PaperI.lean#L194) | [2.2](PaperI.lean#L740) · [A.1](PaperI.lean#L755) | — |
| [`SatisfiesADE`](PaperI.lean#L199) | [2.2](PaperI.lean#L740) | — |
| [`mixedJet`](PaperI.lean#L204) | — | [3.1 formal](PaperI.lean#L783) |
| [`hasseObsDeriv`](PaperI.lean#L225) | — | [4.5](PaperI.lean#L940) |
| [`hasseObsLaurentAlgebra`](PaperI.lean#L235) | Background | — |
| [`modTwoJet`](PaperI.lean#L251) | — | [4.5](PaperI.lean#L940) |
| [`artIndepF`](PaperI.lean#L270) · [`artIndepH`](PaperI.lean#L273) · [`artIndepP`](PaperI.lean#L277) · [`artIndepEnergy`](PaperI.lean#L281) | [4.4](PaperI.lean#L905) | — |
| [`artIndepWeightSpan`](PaperI.lean#L285) | — | [4.5](PaperI.lean#L940) |
| [`artIndep_growthStatement`](PaperI.lean#L307) | [4.5](PaperI.lean#L940) | — |
| [`quickEvalHt_plusBonds`](PaperI.lean#L329) · [`quickEvalHt_energy`](PaperI.lean#L334) · [`quickEvalHt_sum`](PaperI.lean#L339) | — | [3.1 analytic](PaperI.lean#L810) |
| [`artMerF`](PaperI.lean#L360) | [4.6](PaperI.lean#L952) | — |
| [`artMerFQ`](PaperI.lean#L363) | — | [4.6](PaperI.lean#L952) |
| [`artMerH`](PaperI.lean#L366) | [4.6](PaperI.lean#L952) | — |
| [`artMerG`](PaperI.lean#L369) | [4.1](PaperI.lean#L885) · [4.6](PaperI.lean#L952) | — |
| [`artMerP`](PaperI.lean#L375) · [`artMerEnergy`](PaperI.lean#L379) | [4.6](PaperI.lean#L952) | — |
| [`artMerSum`](PaperI.lean#L382) · [`artMerGeom`](PaperI.lean#L397) · [`artMerPQ`](PaperI.lean#L411) | — | [4.6](PaperI.lean#L952) |
| [`lowT_bdry`](PaperI.lean#L431) · [`lowT_A`](PaperI.lean#L435) · [`lowT_B`](PaperI.lean#L438) | — | [3.1 formal](PaperI.lean#L783) · [3.1 analytic](PaperI.lean#L810) · [3.2](PaperI.lean#L850) |
| [`lowT_d`](PaperI.lean#L441) | [3.1 formal](PaperI.lean#L783) | — |
| [`lowT_cube`](PaperI.lean#L444) | — | [3.1 formal](PaperI.lean#L783) · [3.1 analytic](PaperI.lean#L810) · [3.2](PaperI.lean#L850) |
| [`lowT_Xi`](PaperI.lean#L447) | [3.1 analytic](PaperI.lean#L810) | [3.1 formal](PaperI.lean#L783) · [3.2](PaperI.lean#L850) |
| [`lowT_logXi`](PaperI.lean#L451) · [`lowT_freeEnergy`](PaperI.lean#L456) | [3.1 formal](PaperI.lean#L783) · [3.1 analytic](PaperI.lean#L810) | [3.2](PaperI.lean#L850) |
| [`lowT_mono`](PaperI.lean#L460) | [3.1 formal](PaperI.lean#L783) | — |
| [`lowT_Z`](PaperI.lean#L464) | [3.1 analytic](PaperI.lean#L810) | — |
| [`lowT_SatisfiesADEu`](PaperI.lean#L470) · [`lowT_SatisfiesADEuOrd`](PaperI.lean#L475) | [3.1 formal](PaperI.lean#L783) | — |
| [`lowTA_rho`](PaperI.lean#L489) | [3.1 analytic](PaperI.lean#L810) · [3.2](PaperI.lean#L850) | — |
| [`lowTA_polydisc`](PaperI.lean#L492) | [3.1 analytic](PaperI.lean#L810) · [3.2](PaperI.lean#L850) | [2.1](PaperI.lean#L725) |
| [`lowTA_F`](PaperI.lean#L496) | [3.1 analytic](PaperI.lean#L810) · [3.2](PaperI.lean#L850) | — |
| [`lowTA_deltaU`](PaperI.lean#L500) | [3.2](PaperI.lean#L850) | [2.1](PaperI.lean#L725) · [3.1 analytic](PaperI.lean#L810) |
| [`lowTA_derivU`](PaperI.lean#L504) | — | [3.1 analytic](PaperI.lean#L810) · [3.2](PaperI.lean#L850) |
| [`lowTA_ADEuOn`](PaperI.lean#L510) · [`lowTA_ADEuOrdOn`](PaperI.lean#L515) | [3.1 analytic](PaperI.lean#L810) | — |
| [`comb_laurentAlgebraC`](PaperI.lean#L529) | [4.1](PaperI.lean#L885) · [4.4](PaperI.lean#L905) | — |
| [`lowTX_ell`](PaperI.lean#L547) | [3.1 analytic](PaperI.lean#L810) | — |
| [`lowTX_slit`](PaperI.lean#L551) · [`lowTX_pressure`](PaperI.lean#L555) · [`lowTX_partitionZ`](PaperI.lean#L559) | [3.2](PaperI.lean#L850) | — |
| [`combR_anisoF`](PaperI.lean#L577) · [`combR_anisoP`](PaperI.lean#L582) · [`combR_anisoG`](PaperI.lean#L586) · [`combR_anisoZ`](PaperI.lean#L589) | [2.1](PaperI.lean#L725) | — |
| [`combR_derivQ`](PaperI.lean#L592) · [`combR_jet`](PaperI.lean#L595) | — | [2.1](PaperI.lean#L725) |
| [`combR_ADE2On`](PaperI.lean#L601) | [2.1](PaperI.lean#L725) | — |
| [`combR_ADEuOrdOnSet`](PaperI.lean#L623) · [`lowTX_ADEuOnSet`](PaperI.lean#L628) · [`combR_DFiniteuOnSet`](PaperI.lean#L633) · [`combR_DFiniteuOrdOnSet`](PaperI.lean#L638) | — | [3.2](PaperI.lean#L850) |
| [`NoTransverseODE`](PaperI.lean#L644) | [3.2](PaperI.lean#L850) | — |
| [`combQI_ZQ`](PaperI.lean#L665) | — | [4.6](PaperI.lean#L952) |
| [`combQI_Z`](PaperI.lean#L668) | [4.6](PaperI.lean#L952) | — |
| [`combQI_IsLaurentAt0`](PaperI.lean#L690) | — | [4.6](PaperI.lean#L952) |
| [`combQI_merSet`](PaperI.lean#L696) · [`combQI_merField`](PaperI.lean#L702) · [`combQI_merAdjoin`](PaperI.lean#L705) | [4.6](PaperI.lean#L952) | — |

## What the table measures

The table follows the local constants that Lean reports for each elaborated theorem type in `Verification.Statements`. It follows the types and bodies of local definitions recursively and passes through generated helper declarations. A direct use stops at the first named definition. Each table includes every user-written `def`, `abbrev` and `instance` from its challenge.

A background label describes the scope of these twenty statements. It says nothing about where a declaration may be needed in a proof or elsewhere in either paper. The check excludes the theorem proofs and does not measure logical necessity.
