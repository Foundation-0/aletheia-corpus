# Study Report: `EXP-SILVER-POLYTOPE-RESCUE` + `EXP-SILVER-HYBRID-RVQ-VS-SIHLQ`

- **Execution Envelope (`Law 4`):** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` local GPU launches, `0` model weight downloads). Source PR `Foundation-0/wc-showcase#1` (`qualia-extract` @ `24316ad0c0ef5394fd0f076789d79f68d210ea17`) was inspected strictly read-only and **NOT merged** (`main` untouched).
- **Combined Verdicts:**
  - **Arm A — Rescued Pure-`Init` Lean `4.36.0` Package (`SilverPolytope`, `212` theorems / `290` declarations):** **`PROMOTE`**
  - **Arm B1 — Zero-Shared-Code Exact $\mathbb{Q}(\sqrt{2})$ Oracle & `274,625`-Cell Census:** **`PROMOTE`**
  - **Arm B2 — `d=64` Silver-Polytope Incenter RVQ vs `U_64` / `BW_16^int` / `Id` at Matched Bit-Rate:** **HONEST `FALSIFIED`** (loses `-6.15` to `-9.12 dB` net across all `3` calibrated Round 05 regimes, directly manifesting Arm A's `max_diam = 1.0` ceiling and `2.427x` mean-inradius tradeoff)

---

## 1. Arm A — Clean Rescue & Hardening of `SilverPolytope` (`212` Pure-`Init` Lean `4.36.0` Theorems)

Replaying all `file_create`, `file_write`, and `file_edit` events targeting `silver-polytope-lean/` from `Foundation-0/wc-showcase#1` (`Qualia-session-extraction/main_events_merged.json`) reconstructed all `10` package files byte-for-byte with `0` edit failures and `0` truncated previews. All `82` container-path hits and `3` `CYA-GAP-05` hits present in PR `#1`'s raw session replay logs were excluded cleanly by extracting only the Lean package.

### Hardening & Static-Lexer Cleanups Applied
| Module | Public Decls | Theorems | Hardening Edits Applied | Axioms Subset |
|---|---:|---:|---|---|
| `SilverPolytope/FieldQ.lean` | `127` | `95` | Verified clean (`0` `dsimp`/`simp`/sig-`let`) | `⊆ {propext, Quot.sound}` |
| `SilverPolytope/OrderedFieldQ2.lean` | `63` | `39` | Verified clean (`0` `dsimp`/`simp`/sig-`let`) | `⊆ {propext, Quot.sound}` |
| `SilverPolytope/CrossPolytopeElasticSOS.lean` | `40` | `33` | Replaced `16` `dsimp` & `3` `simp`; inlined `5` theorem-signature `let`s | `⊆ {propext, Quot.sound}` |
| `SilverPolytope/SilverFarkasPolytope.lean` | `39` | `27` | Inlined `2` theorem-signature `let`s | `⊆ {propext, Quot.sound}` |
| `SilverPolytope/PellSimplexHierarchy.lean` | `21` | `18` | Replaced `7` `dsimp` & `2` `simp`; inlined `5` theorem-signature `let`s | `⊆ {propext, Quot.sound}` |
| **Total (`SilverPolytope.lean` + `VerifyAxioms.lean`)** | **`290`** | **`212`** | **`23` `dsimp`, `5` `simp`, `12` sig-`let`s removed (`0` remaining)** | **`0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`** |

- **Live Lean `4.36.0` Kernel Verification:**
  - `lake-manifest.json` has `packages: []` (strict Pure-`Init`, `0` Mathlib).
  - `lake build`: `14/14` jobs, `RC=0`, `0` warnings.
  - `lake env leanchecker --fresh SilverPolytope`: **`RC=0`** (independent kernel re-check passed).
  - `lake env lean VerifyAxioms.lean`: all **`290/290`** public declarations audited (`174` `NO_AXIOMS`, `96` `[propext, Quot.sound]`, `13` `[propext]`, `7` `[Quot.sound]`; **`0` `Classical.choice`**, **`0` `sorryAx`**, **`0` `Lean.ofReduceBool`**, **`0` `Lean.trustCompiler`**).
  - `aletheia audit-check lean --safety-scan --lean-audit --allow-project-import SilverPolytope --include-host-hygiene`: **`PASS` (`0` findings)**.

---

## 2. Arm B1 — Zero-Shared-Code Exact $\mathbb{Q}(\sqrt{2})$ Oracle & `274,625`-Cell Census

Implemented in `src/exact_qsqrt2_oracle.py` (`results/oracle_results.json`) with fail-closed typed certificate verifiers (zero shared code with Lean 4):

1. **Ordered $\mathbb{Q}(\sqrt{2})$ Farkas Duality & All-$n$ Elastic SOS:** Verified the two-branch Farkas dual pair $(2-\sqrt{2}, \sqrt{2}-1)$ across `6` exact `QSqrt2` test points (unique attainment at $x^* = (\sqrt{2}-1)/2$, strict `< v^*` off-optimum), exact $\mathrm{CaB}_6$ volume polynomial $-\frac{41}{6} + 5\sqrt{2}$, FCC window identity $(-7+5\sqrt{2})(10+7\sqrt{2}) = \sqrt{2}$, and exact integer elastic SOS relaxation across $n \in \{3, 4, 8, 16, 64\}$ yielding $C_{11}/C_{12} = (n-1)^2 \in \{4, 9, 49, 225, 3969\}$, $C_{44} = 0$, Maxwell count $\text{zeroModes} - \text{selfStresses} = n$, and the $n=2$ nontrivial flex `(1, -1)`.
2. **Pell–Lucas Parity Dichotomy (`max_r = 8`):** Confirmed `9/9` odd indices $d_{2r+1} = p_{2r+1}^2$ yield ordinary CF convergents $q_{2r+1}/q_{2r+2}$ and `8/8` even indices $d_{2r} = 2 q_{2r}^2$ yield Pell–Lucas half-convergents $p_{2r}/p_{2r+1}$, matching all four witnesses `(1, 1/2)`, `(8, 3/7)`, `(49, 5/12)`, `(288, 17/41)`.
3. **All-Depth Dihedral Angle-Halving Law (`d ∈ {3, 4, 8, 16, 64}`, `L = 0..4`):** Verified `5/5` exact $\mathbb{Q}(\sqrt{2})$ rational half-angle & Silver-sandwich witnesses and direct $(d+1)$-D outer-base right-pyramid geometry against $r_{\mathrm{base}}^{(L)}(d) = \frac{1}{\sqrt{2(d-1)d}} \tan(\arccos(1/d)/2^{L+1})$ to **`max_abs_err = 5.5511e-17 <= 1e-16`** (`d = 64`: **`3.47e-18`**; `max_diam_drift <= 1e-15`).
4. **Full $S_d$ Symmetry-Reduced Census (Brute-Force Cross-Checked at `d=3, L=3`, `64` Cells to `<= 1e-15`):**

| $d$ | $L$ | Classes | Total Cells | Incenter `min_r` | Centroid `min_r` | `min_r` Gain | Inc `min/max` | Cen `min/max` | Honest `mean_r` (Cen/Inc) | `max_diam` (Both) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3` | `3` | `5` | `64` | `0.01771287` | `0.00637577` | `2.7782x` | `0.795972` | `0.164485` | `1.266557x` | `1.000000` |
| `4` | `3` | `5` | `125` | `0.01322354` | `0.00316152` | `4.1827x` | `0.784577` | `0.104759` | `1.400561x` | `1.000000` |
| `8` | `3` | `5` | `729` | `0.00657356` | `0.00051439` | `12.7794x` | `0.767958` | `0.032223` | `1.759160x` | `1.000000` |
| `16` | `3` | `5` | `4,913` | `0.00327909` | `0.00007418` | `44.2060x` | `0.759853` | `0.009039` | `2.076415x` | `1.000000` |
| `64` | `2` | `2` | `4,225` | `0.00194542` | `0.00008433` | `23.0698x` | `0.887323` | `0.029401` | `1.449489x` | `1.000000` |
| **`64`** | **`3`** | **`5`** | **`274,625`** | **`0.00081855`** | **`0.00000130`** | **`630.9049x`** | **`0.753862`** | **`0.000620`** | **`2.427465x`** | **`1.000000`** |

---

## 3. Arm B2 — Honest Matched-Bit-Rate Quantization Benchmark (`FALSIFIED`)

### Proxy Scope Disclosure (`Law 4`)
`src/silver_rvq_bench.py` (`results/rvq_bench_results.json`) performs **zero model-weight file I/O** and zero GPU execution. It benchmarks `128 x 512` synthetic projections (`T = 256` calibration tokens + `256` disjoint evaluation tokens) calibrated to three real `wc-opti` Round 05 H200 projection regimes from `round5_modal_raw.json`:

| Regime | Round 05 H200 Anchor (`round5_modal_raw.json`) | Realized CPU Proxy Sample (`128 x 512`) |
|---|---|---|
| `bulk_gaussian` | `Qwen3-14B L2_o_proj` (`scv=1.09, wcv=0.064`) / `Gemma-4-31B L57_gate_proj` (`scv=1.75, wcv=0.047`) | `sigma_cv=0.8238, w_rms_cv=0.0869, kappa=74.1, corr=+0.0088` |
| `dual_outlier` | `Gemma-4-26B L27_gate_proj` (`scv=27.21, wcv=0.170, corr=-0.895`) / `31B L30_down` (`scv=38.15`) | `sigma_cv=15.8671, w_rms_cv=0.1799, kappa=4.99e4, corr=-0.4163` |
| `l2_gate_proj_heavy_spike` | `Qwen3-14B L2_gate_proj` (`scv=24.31, wcv=0.180, kappa=8.19e6, corr=+0.917`) | `sigma_cv=16.8589, w_rms_cv=0.2034, kappa=2.51e6, corr=+0.8715` |

### Strictly Matched Bit-Rate Head-to-Head (`ref_bpw = 4.50` Primary & `1.40625` Low-Rate)
Every arm's `bpw` counts ALL payload, micro-scale, sub-simplex index, selector, and FP32 global-scale bits; `net_sqnr_db` adjusts `raw_sqnr_db` to `ref_bpw` via exact `20 * log10(2) = 6.0206 dB/bit`:

| Quantizer Arm | Total `bpw` | `bulk_gaussian` Raw / Net (dB) | `dual_outlier` Raw / Net (dB) | `l2_gate_proj` Raw / Net (dB) |
|---|---:|---:|---:|---:|
| `id_nvfp4_g16` | `4.5625` | `20.44 / 20.06` | `18.17 / 17.80` | `29.03 / 28.66` |
| `u64_nvfp4_g16` | `4.5625` | `20.30 / 19.93` | `17.24 / 16.86` | `28.36 / 27.98` |
| `d_star_id_nvfp4_g16` | `4.5625` | `20.80 / 20.42` | `24.48 / 24.10` | `33.68 / 33.31` |
| `d_star_u64_nvfp4_g16` | `4.5625` | `20.96 / 20.58` | `24.50 / 24.12` | `32.02 / 31.65` |
| `d_star_id_bw16_g16` | `4.5625` | `21.91 / 21.54` | `23.23 / 22.85` | `28.13 / 27.75` |
| **`d_star_u64_bw16_g16`** | **`4.5625`** | **`22.39 / 22.02`** | **`26.30 / 25.92`** | **`34.99 / 34.61`** |
| `d_star_id_silver_incenter_rvq_s3l4` | `4.5015` | `11.18 / 11.17` | `4.35 / 4.34` | `1.64 / 1.64` |
| **`d_star_u64_silver_incenter_rvq_s3l4`** | **`4.5015`** | **`13.25 / 13.24`** | **`16.91 / 16.90`** | **`25.50 / 25.49`** |
| `d_star_u64_silver_centroid_rvq_s3l4` | `4.5015` | `13.39 / 13.38` | `17.03 / 17.02` | `25.54 / 25.53` |
| `d_star_id_silver_vtxinc_rvq_s3l4` | `4.5498` | `11.55 / 11.25` | `11.64 / 11.34` | `22.25 / 21.95` |
| `d_star_u64_silver_incenter_d16x4_s2l2` | `4.0010` | `10.83 / 13.83` | `14.19 / 17.20` | `22.17 / 25.18` |
| `r5_d_star_u64_wrong_inv` (R5 trap) | `4.5625` | `-0.13 / -0.51` | `2.29 / 1.91` | `5.22 / 4.84` |
| *Low-rate (`ref=1.40625`)* `sign1bit_s1l0` | `1.1255` | `4.80 / 6.49` | `7.68 / 9.38` | `16.03 / 17.72` |
| *Low-rate* `silver_incenter_s1l3` | `1.4067` | `4.96 / 4.96` | `7.92 / 7.91` | `16.40 / 16.40` |
| *Low-rate* `silver_centroid_s1l3` | `1.4067` | `5.16 / 5.15` | `8.22 / 8.22` | `16.85 / 16.84` |
| *Low-rate* `ternary_g64` | `1.7105` | `7.68 / 5.85` | `10.95 / 9.12` | `16.99 / 15.16` |

### Geometric Diagnosis of the Honest `FALSIFIED` Verdict
`d=64` Silver-Polytope Incenter RVQ loses **`-8.78 / -9.02 / -9.12 dB`** net against `D^* + U_64 + BW_16^int_g16` and **`-7.34 / -7.23 / -6.15 dB`** net against `D^* + U_64 + NVFP4_g16` across all three regimes — and at its native low-rate point (`1.4067 bpw`), the `18` stellar split bits cost `-1.32` to `-1.54 dB` net relative to plain `1.1255 bpw` `Sign-1bit`. This directly manifests three exact theorems proved in Arm A:
1. **Diameter ceiling (`stellar_split_preserves_outer_base_edge`, `max_diam = 1.0`):** `L = 3..4` stellar insertions in `d = 64` leave `60+` unit-distance outer edges untouched, preventing $L_2$ cell diameter contraction.
2. **Incenter Chebyshev maximin $\ne$ mean-square distortion (`2.427x` mean-inradius tradeoff):** `Silver-Centroid-RVQ` beats `Silver-Incenter-RVQ` on `3/3` regimes at both `4.50 bpw` (`+0.04..+0.14 dB`) and `1.41 bpw` (`+0.19..+0.44 dB`).
3. **Sign-mask rate floor vs lattice shaping:** Spending `1.0 bpw` per residual sign mask delivers `~4.4 dB/bit`, far below flat `6.02 dB/bit` scalar/lattice scaling plus `BW_16^int`'s Voronoi shaping gain (`+1.44..+2.96 dB` over `NVFP4_g16`).

**Decision:** Promote rescued `SilverPolytope` Lean `4.36.0` proofs (`212` theorems) to `transverse-interp` / `incentre-lattices#103` / HALO `Proof-Carrying Loom`, and **KILL** `d=64` stellar incenter RVQ for weight quantization in favor of `D^* + U_64 + BW_16^int` / `D^* + SIH-LQ` / `{D^*+U_64, D^*+Id}`.

---

## 4. Verification Gates & Artifact SHA-256 Manifest

- **Lean `4.36.0`:** `lake build` (`14/14`, `0` warnings), `lake env leanchecker --fresh SilverPolytope` (`RC=0`), `VerifyAxioms.lean` (`290/290`, `0` `Classical.choice`/`sorryAx`/`ofReduceBool`), `0` `dsimp`/`simp`/sig-`let`s.
- **3x `-I -B` Parity:** `tests/test_silver_polytope_rescue.py` (`8/8` PASS, `0` bare `assert`s) & `results/{oracle,rvq_bench}_results.json` bit-identical across `-I -B`, `-I -O -B`, and `-I -B -W error`.
- **Mutation Testing (`aletheia mutate`):** **`88/88` (`100.0%`, `0` survivors)** — `62/62` on `src/exact_qsqrt2_oracle.py`, `26/26` on `src/silver_rvq_bench.py` (identical `100.0%` with explicit `--guards` and default auto-detection).
- **Hygiene (`aletheia audit-check --safety-scan --lean-audit --allow-project-import SilverPolytope --include-host-hygiene`):** **`0` findings** (`PYCACHE=0`, `0` host/container paths, `0` secrets, `0` CRLF, `0` symlinks).
- **Primary Artifact SHAs:**
  - `src/exact_qsqrt2_oracle.py`: `e26b08e26d7ced505512249cfac46ea2ae514393f4ce3c3758f4460554259f35`
  - `src/silver_rvq_bench.py`: `e3f66592317a9d3563811e7d3100b86136b4dbb789ecdf231a73500dd2161bf1`
  - `tests/test_silver_polytope_rescue.py`: `460d76726af27a2e73b0a4f602dfdc53e1f03020d49607122256c941a7b97d98`
  - `results/oracle_results.json`: `46600c7bbad956727170f2756962dee33ed4bbb9f9ac8790420c53a71fa82990`
  - `results/rvq_bench_results.json`: `7fee29097c5171fe80fccbd37cabdadd23aa7cc9067e044c9da183af0fa4dcf6`
