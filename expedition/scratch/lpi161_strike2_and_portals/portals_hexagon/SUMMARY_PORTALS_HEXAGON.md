# SUMMARY: HexagonMath Portals P3 & P4 (LPI-161-B)

**P3** `2612.03803v1` — "Real degrees in the Selberg class" — Bodi Shaibat (ORCID 0009-0007-8783-7960), 2026-12-18, HEX NOAI 1.0 license, AI-generated (Codex+ChatGPT), **not Lean-verified**.
Main theorem: constructs Selberg class members of any real degree d > 60/13 (~4.615) with real completely multiplicative coefficients, one gamma factor, sign +1. Degree 11/2 worked out. Would disprove the degree conjecture. Method: Gaussian isometry T_c on L²(μ_c), weighted-space contraction, Guth-Maynard short-interval primes.

**P4** `2612.03876v1` — "A counterexample to the generalized Riemann hypothesis for the full Selberg class" — Adam Henriksson (ORCID 0009-0008-9510-3630), 2026-12-18, CC BY 4.0, AI-assisted (GPT-6.3 Astra), **Lean 4 verified** (4.28.0/Mathlib v4.28.0).
Main theorem: degree-25 Selberg class function with nonreal zeros in 1/2 < Re s < 1. Disproves GRH for full Selberg class. F_N(s) = ζ(25s)(1−N^{9−16s}) + O(N^{-5/2}), Rouché locates zeros near 9/16 + 2πij/(16 log N). Method: Gu's radial Fourier on R²⁵, local polynomials P_t(X)=1−tX+tX²⁴−X²⁵ (roots on unit circle).
Lean/Zenodo: doi:10.5281/zenodo.25378276 (v2, SelbergZerosFull.lean 339KB). GitHub: TauCetiProject/TauCetiRoadmap@c04d95e.

**Parent** `2612.02573v3` — Gu & Iskander, "The Riemann hypothesis, the orthogonality conjectures and the degree conjecture fail in the Selberg class." Claims to disprove RH itself. Both P3/P4 adapt its methods. **Highest-value audit target.**

**SOP-19 interposition:** P3 hits 4/7 pillars (arch_silicon:2, pure_math:2, opt_quant:1, verif_swarm:1). P4 hits 4/7 (pure_math:7, arch_silicon:5, historical:2, verif_swarm:2). All matches are lexical — generic terms (Fourier, Mellin, contraction, Lean, asymptotic).

**4-Test verdict:**
1. Collision: **NONE** — Selberg class domain has zero prior RAG footprint.
2. Sharpening: **NONE** — disjoint from math0#191, continuum#87/#88, fractals#71, LPI-159/160, incentre-lattices, Bayt al-Hikma.
3. Exact operator bridge: **NO_TRANSFER** — continuous Gaussian/Mellin isometries and radial Fourier on R²⁵ have no structural counterpart in any of the 7 pillars. Lexical matches are vocabulary smuggling, not operator isomorphisms.
4. Falsifiable strikes: (a) **CRITICAL** — audit Gu parent RH disproof; (b) **HIGH** — independently rebuild P4's Lean proof from Zenodo zip; (c) **HIGH** — numerical zero-location for F_N at small N; (d) **HIGH** — curate all three into LPI-160 False-Bedrock list; (e) **MEDIUM** — Lean formalize P3's degree-11/2 construction.

**Honest kill calls:** P3→all pillars: NO_TRANSFER. P4→arch_silicon: NO_TRANSFER. P4→pure_math_formal: PARTIAL (verification target only, no reusable operator library).
