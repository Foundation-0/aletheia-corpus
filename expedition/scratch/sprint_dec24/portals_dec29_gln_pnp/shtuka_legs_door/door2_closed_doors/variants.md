
**Closure of the Siegel input.** The [earlier audit](../../ASTRA_ROUND2_GLN_PINGPONG_REPORT.md) §8 led to two additional files, checked here against the pinned source. S [Siegel/Assembly/Main](evidence/src/ZilberPink/Siegel/Assembly/Main.lean) 170 and 815 closes the parameter with an empty structure. Only the parameter structure is empty. The result still has to supply the three properties above. S [Shimura/Reduction](evidence/src/ZilberPink/Shimura/Reduction.lean) 95–100 instead takes explicit formal finiteness, system, special, orbit, ST, estimates, point height, tight-subspace and complexity inputs.

@@src:ZilberPink/Siegel/Assembly/Main.lean:170-170@@
@@src:ZilberPink/Siegel/Assembly/Main.lean:815-815@@
@@src:ZilberPink/Shimura/Reduction.lean:95-96@@

Three more scope checks from the targeted files follow.

- **A/B** S [EllipticPowers/Statement](evidence/src/ZilberPink/EllipticPowers/Statement.lean) 18–29, 59–71 assumes `LegendreCurveHypothesis` in the implications. **C/D** finite low-defect covers and finite optimal subvarieties in powers of the input Legendre curve, with lattice existence stated separately.
- **A/B** S [UniversalFamily/Statement](evidence/src/ZilberPink/UniversalFamily/Statement.lean) 68–80, 107–19 quantifies over congruence subgroups, using explicit domain and hull definitions. **C/D** `ZilberPinkUniv` and `ZilberPinkMixed` do contain universal-family and mixed **models**, specifically symplectic ones in the given dimensions. This does not identify an arbitrary mixed Shimura datum.
- **A/B** S [ShimuraEffective/Statement](evidence/src/ZilberPink/ShimuraEffective/Statement.lean) 80–100 imposes size and level conditions, and `effective_of` takes `Relative` and `Models`. **C/D** explicit and existential bounds are separate predicates. An Ackermann expression in `EffectiveOptimalBound` by itself proves no numerical theorem.

