# Exact Certificate & AVX-512F Verification Engine: `aska-physical/semiconductor-lithography-rayleigh-opc-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository for practical semiconductor manufacturing and optical lithography engineering:
- GitHub repo: **`aska-physical/semiconductor-lithography-rayleigh-opc-certs`** (create publicly under `aska-physical` with `gh repo create aska-physical/semiconductor-lithography-rayleigh-opc-certs --public --description "Exact rational certificates and AVX-512F verification kernels for semiconductor lithography Rayleigh limits, depth of focus, phase-shift masks, pitch splitting, and OPC printability"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/semiconductor-lithography-rayleigh-opc-certs`

## Core Practical Semiconductor Manufacturing Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact Rayleigh Resolution, Depth-of-Focus (DOF) Tradeoff & Fundamental $k_1 = 1/4$ Cutoff:**
   - Exact Rayleigh half-pitch resolution $R = k_1 \lambda / \mathrm{NA}$ and paraxial Depth of Focus $\mathrm{DOF} = k_2 \lambda / \mathrm{NA}^2$ across DUV (`193 nm` dry `NA <= 1` vs water-immersion `n = 1.44`, `NA = 1.35`) and EUV (`13.5 nm`, `NA = 0.33` vs High-NA `0.55`), proving exact quadratic DOF collapse ($\mathrm{DOF} \propto R^2 / \lambda$) when shrinking resolution via NA!
   - Exact **Single-Exposure Coherent/Partially-Coherent Cutoff Theorem**: exact Fourier spatial-frequency pupil bandlimit $|f| \le (1 + \sigma)\mathrm{NA}/\lambda$ proving strict impossibility of single-exposure dense pitch $P < \lambda/(2\mathrm{NA})$ ($k_1 < 1/4$) — ZERO modulation transfer (`MTF = 0`, contrast $= 0$ identically!) regardless of exposure dose!
   - Exact **Immersion Snell Invariant**: $\mathrm{NA} = n \sin\theta$ stays strictly invariant across flat glass/water/resist interfaces ($n_1 \sin\theta_1 = n_2 \sin\theta_2 = n_3 \sin\theta_3$), proving why hyper-NA (`NA > 1`) requires high-index fluid AND high-index resist (total internal reflection obstruction if $n_{\mathrm{resist}} < \mathrm{NA}$!).
2. **Exact Phase-Shift Mask (PSM) Contrast Restoration, Double Patterning (LELE/SADP) & 2-Colorability Obstruction:**
   - Exact alternating Phase-Shift Mask ($0^\circ / 180^\circ$ amplitude cancellation) doubling effective spatial-frequency contrast by eliminating the DC zero-order diffraction peak vs binary mask contrast degradation!
   - Exact **LELE Double-Patterning Conflict Graph Theorem**: pitch-splitting a dense layout into 2 masks succeeds if and only if the minimum-spacing conflict graph is bipartite (2-colorable); prove exact **odd-cycle (`C_3`/`C_5`) T-junction coloring conflict obstruction** that is impossible to decompose without stitch insertion!
   - Exact discrete aerial-image convolution & Optical Proximity Correction (OPC) hammerhead/serif bias verification proving exact line-end shortening & dense-vs-isolated iso-dense bias elimination on exact rationalized discrete pupil kernels!
3. **Exact `binary32` Dose-Threshold / CD-Error Witness & Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Demonstrate exact `binary32` threshold-crossing misplacement in discrete aerial-image printability contours vs exact integer/rational aerial-image threshold certification.
   - Implement exact scaled-integer discrete pupil MTF / aerial-image printability, CD/DOF process-window check, and conflict-graph 2-coloring verification kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of mask patches & process windows, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `aska-physical/semiconductor-lithography-rayleigh-opc-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W12Y_SEMICONDUCTOR_LITHOGRAPHY_RAYLEIGH_OPC_CERTS_DEC11.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
