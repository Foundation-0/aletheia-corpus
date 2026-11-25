# Cross-Org SOP-9/10 Full-Branch & Open-PR Excavation (`EXP-Q22b`): Public `Moissanite-Labs` Portals -> `Project HoloSphere` & `Project SiliSense`

- **Date (UTC):** `2026-11-25`
- **Owner:** `torus-content` (Read-Only GitHub API Excavation, CPU-Only, `0` GPU Touch, `0` Pushes)
- **Strict Public-Only Isolation:** Live `gh api orgs/Moissanite-Labs/repos?type=public` verified **`private == false`** on every enumerated repository (`32` public repositories total; `13` targeted technical portals excavated in full). Zero private repositories were read, fetched, or cited.
- **Methodology:** Full **SOP-9** ancestry census (enumerating default `main`, **every** non-`main` branch with exact `+ahead/-behind` vs. `main`, and **every** open PR) paired with **Law 5** strict exact-operator extraction (zero vocabulary smuggling; explicit compatibility boundaries and formal/physical obstructions stated for every candidate) and **Law 4** honest novelty tagging (`N0` prior/upstream code vs. `N1` integration synthesis; `n2_claims = 0`).

---

## 1. Complete Live SOP-9 Branch & Open-PR Census (13 Public `Moissanite-Labs` Technical Portals)

*(Live GitHub API snapshot on `2026-11-25`, verifying `private == false` on all 13 repositories. `Moissanite-Labs/holosphere` is not yet created publicly on GitHub at census time.)*

| Repository (`private=false`) | Default `main` SHA | Last Push (UTC) | Total Branches | `Ahead > 0` Branches | Open PRs | Key Unmerged Branch / Open-PR Signal |
|---|---|---|---:|---:|---:|---|
| `siliquant` | `ce3fb14ec8e7` | `2026-11-25T14:39Z` | `84` | `33` | `9` | `PR #97/#98` (`exp/gemma-a16-port`, `exp/gemma-ball-results-ccf045d`), orphan `exp/gemma-ball-impact` (`+26/-110`), `PR #100` (`siliquant-hf-v1`), `PR #101` (`S79 2DSD/CSR/Multipole`), `PR #103` (`S73` shared-norm quad-snake), `PR #116` (`S20b`), orphans `studies/{hamming-construction-a-lattices, fisher-kintsugi-memt, atomic-mova-uno-roofline, s78-engram-lora-capacity-siliquant-mdl}` |
| `weft` | `6c7b5c6185a2` | `2026-11-25T09:46Z` | `67` | `60` | `11` | `PR #181` (Fiat-Shamir Haar refresh + fixed-radix `1e-6` TCB), `PR #182` (2-channel Farkas mitosis + non-stuttering Dinic), `PR #132` (`frame64` relative clock `<= 2^23 s`), `PR #211/#224/#225` (C2 non-finite vectors, unchanged budget on reject, `207`-grid harness), `PR #227` (WEFT-T5 verifier), orphan `lean/e12-symmetric-nullspace-2026-11-12`, `docs/{scwsp-directional-gate, horizon-ii-dual-plane-silicon, kernel-adapter-harness}` |
| `weft-loom` | `4b6b714500e3` | `2026-11-24T08:10Z` | `29` | `11` | `11` | `PR #44` (`experiment/sign-lineage-2026-11-21`, `196` files — gated-MLP $\mathbb{Z}_2^h$ sign-lineage law), `PR #46/#47` (Inkling 2 Mini exact-feedback train), `PR #42` (repair-signal Simpson/Schur), `PR #37` (DAWE), `PR #36` (cellular lexicase C11 harness), `PR #25` (episodic C2 replaces CBC) |
| `warp-drive` | `3a458acb0cbd` | `2026-11-24T21:43Z` | `36` | `17` | `12` | `PR #63` (digest-before-mount), `PR #62` (receipt schema), `PR #61` (live ledger tail check), `PR #60` (non-finite/malformed adapter hygiene), `PR #41` (alpha bridge + multi-bank taint flush), `PR #37` (dirty KV bank fail-closed), `PR #11` (`lane/7` zero-import verifier), orphan `hackathon/cerebras-siliquant-bridge` (`siliquant_bridge.py`) |
| `abios` | `21154fdc2fe9` | `2026-11-25T08:16Z` | `29` | `21` | `8` | `PR #53` (lossless `S[...]/J:...` wire lists closing 3 PR #39 bugs), `PR #38/#39` (`ABIOS/3` canonical home & refs cost), `PR #47` (bounded state-transfer RFC), `PR #41` (peer-injection pilot), orphan `feat/abios3-sealed-sessions` (`+21/-4`, `69` files) |
| `tokenpage` | `81c752406e17` | `2026-11-21T03:53Z` | `7` | `3` | `3` | `PR #13` (`expedition/proper-kl-legend-audit`, `+1/-0`, `10` files), `PR #5` (`study/02-meaning-per-token`), `PR #1` (`study/01-tokenizer-waste`) |
| `heedle` | `d5e42392b03f` | `2026-11-22T15:44Z` | `6` | `2` | `1` | `PR #9` (`fix/t1-boundary-shaft-rank-and-draft-hygiene @ 80806fea3a6a`, `+1/-0`, `7` files), orphan `docs/contextual-compute @ 7de102ecf56b` (`+1/-0`, `2` files) |
| `scry` | `d8ad5a28c238` | `2026-11-24T07:15Z` | `4` | `1` | `1` | `PR #4` (`expedition/topp-mobius-extinction @ e50eb4f59f9a`, `+1/-2`, `6` files — exact top-$p$ hysteresis band & 1D $PGL(2,\mathbb{Q})$ Möbius reduction) |
| `ml-os` | `8a0c0de872c4` | `2026-11-24T21:43Z` | `4` | `1` | `1` | `PR #6` (`geminus/2026-11-19-m1-runtime-findings @ 9b7ccd89e7c3`, `+2/-4`, `65` files — live RTX 3080 rollback & `Q8_0` batch noise-floor telemetry) |
| `nullmodem` | `53c981f771ba` | `2026-11-18T19:28Z` | `4` | `1` | `1` | `PR #3` (`notes/ram-wire-hash-udp-gossip @ 16bb3a5269b3`, `+1/-0`, `1` file — proposed 1,088 B `RAM == WIRE == HASH` cell benchmark) |
| `silikernels` | `34e07603ab67` | `2026-11-25T14:22Z` | `2` | `1` | `1` | `PR #1` (`feat/remaining-cuda-avx-rapl-kernels @ cf736728846c`, `+1/-0`, `10` files — `34` `0 B`-spill `sm_86` kernels, AVX2 $E_8$, and `3` pure-integer C11 RAPL/RDTSC probes) |
| `spliceware` | `a56acd0137bc` | `2026-11-25T11:19Z` | `4` | `0` | `0` | All `3` non-main branches are strictly behind `main` (`+0/-2..-12`); clean `main`. |
| `exorien` | `ceb6f9bc5af2` | `2026-11-07T21:52Z` | `2` | `0` | `0` | Single non-main branch strictly behind `main` (`+0/-1`); clean `main`. |
| **Total (`13` repos)** | — | — | **`278`** | **`151`** | **`59`** | **`92` orphan `ahead > 0` branches + `59` open PRs inventoried** |

### Notable Unmerged Open-PR & Orphan Branch Clusters (Detailed Ancestry Index)
- **`siliquant` (`9` open PRs, `24` orphan `ahead > 0` branches):**
  - Active experimental quantization cluster: `PR #97` (`exp/gemma-a16-port @ 3c1129ee057f`, `+20/-222`, `7` files), `PR #98` (`exp/gemma-ball-results-ccf045d @ 66fd111298c3`, `+36/-5`, `29` files), orphan `exp/gemma-ball-impact @ 3be6bfdeaf34` (`+26/-110`, `25` files), `exp/gemma-ball-results @ 4f1d31a89501` (`+6/-222`, `18` files), `devin/gemma-ball-geometry-figures @ 04a56e9a3cb8` (`+6/-222`), `exp/gemma-ball-runner @ ccf045d04ada` (`+4/-222`).
  - Active study/runtime PRs: `PR #116` (`35b54a8fe575`), `PR #103` (`3065627db68e`), `PR #101` (`3e06f18c0835`), `PR #100` (`e1dd2830df48`) + orphan `fix/pr100-verify-hf-artifacts @ c2d8218c2bbf` (`+2/-10`), `PR #111` (`23d1487eb578`), `PR #112` (`9ac0d69a2da2`), `PR #67` (`45cd17caf09c`).
  - Orphan study branches: `studies/hamming-construction-a-lattices @ cc39aef9f117`, `studies/fisher-kintsugi-memt @ ce5a35c6e5db`, `studies/atomic-mova-uno-roofline @ 5b3f3a83a42f`, `studies/s78-engram-lora-capacity-siliquant-mdl @ 8657766617e8`, `feat/round8-inkling-loom-speculative-tomography @ 8cf8d2447ab6`.
- **`weft` (`11` open PRs, `49` orphan `ahead > 0` branches):**
  - Verification/Gate PRs: `PR #227` (`65725fd2c3a3`), `PR #225` (`3988bef8718a`), `PR #224` (`2dea63032bd1`), `PR #217` (`782f1409de76`), `PR #211` (`8972a9e76d35`), `PR #182` (`df40620e3db2`), `PR #181` (`7d1ea99b2e13`), `PR #180` (`f71467b65978`), `PR #173` (`d5c968320c4e`), `PR #171` (`42e0f9126297`), `PR #132` (`a21f43aadedc`).
  - High-signal orphan branches: `lean/e12-symmetric-nullspace-2026-11-12 @ 571c78136a28` (`+4/-32`, `3` files), `docs/scwsp-directional-gate @ 6dfdbe636efe`, `docs/horizon-ii-dual-plane-silicon @ 9b2494b214ad`, `docs/kernel-adapter-harness @ 4e6e7398975a`, `docs/grounded-codesign-loop @ 4c4fbbd34181`, `exp/e14-adversarial-drift-audit @ ba95d4b5f3c7`, `experiment/e15-graded-chemostat @ f4aed80df230`, `experiment/e16-endogenous-markov-cells @ e65764d1f6f0`, `agent/weft-invariants-mitosis-floor-20261113 @ 872076b53f76`.
- **`warp-drive` (`12` open PRs, `5` orphan `ahead > 0` branches):**
  - Open PRs: `PR #63` (`1a2c0547b493`), `PR #62` (`e24cd09e7156`), `PR #61` (`d01ead3c91ab`), `PR #60` (`7369d3eeb56d`), `PR #43` (`458608a351ac`), `PR #42` (`f8cacf5a7b94`), `PR #41` (`0d3b55148bb7`), `PR #38` (`be46ba21a14e`), `PR #37` (`e39c6ba40500`), `PR #36` (`85305d76f755`), `PR #20` (`516431afa21d`), `PR #11` (`fd24d75193b3`).
  - Orphan branches: `hackathon/cerebras-siliquant-bridge @ c90b39f235ff` (`+3/-14`, `3` files), `fix/lane7-fixture-and-counts @ 52990253395b`, `fix/lane7-review-items @ fee5b7862a64`, `feat/round9-reinforce-zero-tii-governance @ e13a13f01edc`.
- **`weft-loom` (`11` open PRs, `0` extra orphan ahead branches):** `PR #48` (`026c82906c87`), `PR #47` (`fa18023ec849`), `PR #46` (`367ee3d83dc1`), `PR #44` (`e660cd3de1eb`), `PR #42` (`d5f2b0780b69`), `PR #38` (`8403ad70b30e`), `PR #37` (`2cdefaf52943`), `PR #36` (`e0b431fdb5c8`), `PR #29` (`c6aaef119e0e`), `PR #27` (`3ad9dfbf0fc9`), `PR #25` (`ba1ca3e3590a`).
- **`abios` (`8` open PRs, `13` orphan `ahead > 0` branches):** `PR #53` (`753300553abd`), `PR #51` (`6bacd826ea33`), `PR #49` (`ba4a2652eb1e`), `PR #47` (`08731a4d72e9`), `PR #41` (`3043fadfb07e`), `PR #39` (`3e251f0b92a8`), `PR #38` (`84824efb42d6`), `PR #34` (`e291bc855e27`), plus orphan `feat/abios3-sealed-sessions @ f78f316438d9` (`+21/-4`, `69` files).

---

## 2. Ranked Top 8 Concrete Exact-Operator / Kernel / Runtime Candidates (`HoloSphere` & `SiliSense`)

### Rank 1 — `A_n` Construction-A Hamming Ball Quantizers, `Z^n/D_n/E_8/A_n/A_n*` Exact Decoders, Rational $E^4$ Codebook Certificates & `0 B`-Spill `sm_86` Dequant Kernels
- **Target Project:** **`Project HoloSphere`** (`Moissanite-Labs/holosphere` + `Moissanite-Labs/silikernels`)
- **Exact Sources:**
  - `Moissanite-Labs/siliquant` (`main`): `lattice/lattices.py`, `shape/ballpack.c`, `shape/hampack.c`, `shape/certified.py`, `shape/check_certificate.py`
  - `Moissanite-Labs/siliquant` (unmerged): `PR #97` (`exp/gemma-a16-port @ 3c1129ee057f`: `hamming_dp.c`), `PR #98` (`exp/gemma-ball-results-ccf045d @ 66fd111298c3`), orphan `exp/gemma-ball-impact @ 3be6bfdeaf34` (`CROSS_MODEL_TRANSFER.md`), `PR #100` (`feat/s74-siliquant-hf-v1-publisher @ e1dd2830df48`), `PR #103` (`studies/rtx3080-s73-lowbit-and-sharednorm-quad-snake @ 3065627db68e`)
  - `Moissanite-Labs/silikernels` (`PR #1` `feat/remaining-cuda-avx-rapl-kernels @ cf736728846c`): `cuda/sm86/rtx3080_siliquant_a16_kernels.cu` (`24/24` instantiations, `0 B` spill), `cuda/sm86/rtx3080_qwen15b_kernels.cu` (`10/10` instantiations, `0 B` spill), `cpu/avx2/{e8had_simd_bench.c, e8_stage1_bench.c}`
- **Exact Mathematical / Algorithmic Mechanism:**
  1. **Bit-Exact Extended-Hamming Lattice $A_n = C + 2\mathbb{Z}^n$ ($n = 2^m, m \in \{3,4,5\}$):** `hamming_dp.c` (`-ffp-contract=off`) executes a $2n$-state syndrome-XOR Viterbi DP with check vector $h_i = i \mid n$, paired with `hampack.c` / `ballpack.c` 192-bit (`3 × uint64_t`) integer enumerative ball-shell indexing built in exact Python integer arithmetic (zero rounding in index tables).
  2. **General Lattice Toolkit (`lattice/lattices.py`):** Exact batched `closest()` decoders for $\mathbb{Z}^n$, $D_n$, $E_8$, $A_n$, and $A_n^*$ (via Helmert zero-sum hyperplane basis $B$), Voronoi shaping (`voronoi_quantize`), and alternating row/column balancing (`dual_scale(W)`).
  3. **Exact Rational Distortion Certificate (`shape/certified.py`):** Compares quantization arms at Level 2 via $E = G \cdot \operatorname{vol}^{1/4} \cdot M \cdot N^{-1/4} \cdot f$, raising to the 4th power $E^4 = r \cdot \pi^{4b}$ ($r \in \mathbb{Q}$, $b \in \{0, 1\}$, `PI_LOW < pi < PI_HIGH` 20-digit rational brackets) so codebook selection is an exact integer/rational decision checked by independent `check_certificate.py` (`0` shared code).
  4. **Out-of-Family Transfer Evidence (`exp/gemma-ball-impact`):** Across Gemma 3 `270M/1B/4B`, plain ball packing cuts mean KL to `0.365–0.502×` of `Q4_0`, and `b560` beats calibrated `Q4_K_M` at `4.5040 vs. 4.8151 bpw` (`9.06–9.36%` quantized block storage saved).
- **Explicit Compatibility & Law-5 Obstructions:**
  - *Obstruction 1 (Gemma $H_8$-Rotation Failure & Activation-Width Confound):* On Gemma 3, turning $E_8$ by $H_8$ (`HBG`) did **not** improve over unrotated balls (unlike Qwen/SmolLM2/Llama), and stock CPU `llama.cpp` `Q4_K` quantizes activations to 8 bits while prototype ball arms evaluated 16-bit unpacked weights (requiring `PR #97`'s `@16` stock-decode controls for fair comparison).
  - *Obstruction 2 (Non-Rational $L_p$ Shapes):* `certified.py` certifies only rational-norm regions (`cube`, `cross-polytope`, `ball`), NOT non-rational $p \in \{2/3, 5/4, 3/2, 3\}$.
  - *Obstruction 3 (Hyperspherical Shell Geometry):* `HoloSphere` weights are unit-norm normalized on $S^{d-1}$ (`nGPT` / Hopf-$S^3$), whereas `siliquant` balls quantize unconstrained radial shells in $\mathbb{R}^n$. Applying $A_{16}$ directly to $S^{d-1}$ rows wastes radial codebook states unless factored into **angular shell-fixed coding** or **`S73` shared-norm records** (`PR #103`).
- **Concrete Integration Blueprint:** Merge `silikernels` `PR #1`'s `0 B`-spill `sm_86` `A_16` register dequantizer into `holosphere/kernels/` to load quantized weight quads directly into `float4` (`LDG.E.128`) registers alongside `su2_holonomy_scan_sm86.cu`, and wire `siliquant:shape/certified.py`'s exact $E^4$ rational picker into `holosphere/quant/certify.py` (with an explicit unit-shell radial-waste ablation).

---

### Rank 2 — Pure-Integer `intel-rapl` / `RDTSC` Silicon Microprobes & Live RTX 3080 Runtime Noise-Floor / KV-Persistence Metrology
- **Target Project:** **`Project SiliSense`** (`Moissanite-Labs/silisense`, feeding `holosphere/telemetry.py`)
- **Exact Sources:**
  - `Moissanite-Labs/silikernels` (`PR #1` `feat/remaining-cuda-avx-rapl-kernels @ cf736728846c`): `cpu/rapl/granular_silicon_microprobe.c`, `cpu/rapl/two_way_silicon_probe.c`, `cpu/rapl/rapl_landauer_microkernels.c`
  - `Moissanite-Labs/ml-os` (`main @ 8a0c0de872c4`): `src/ml_os/{adapt.py, compiler.py, gpu_lease.py, probe.py, stamp_run.py}`, `blueprints/ux582hs-rtx3080-8gb/display/mlos-dgpu-zero-vram-guard.sh`
  - `Moissanite-Labs/ml-os` (`PR #6` `geminus/2026-11-19-m1-runtime-findings @ 9b7ccd89e7c3`): `receipts/geminus-2026-11-19/packets/geminus-to-orbit-011-runtime-and-pipeline-findings.json`
- **Exact Mathematical / Algorithmic Mechanism:**
  1. **Zero-Float C11 Physical Sensor Plane (`silikernels` `PR #1`):**
     - `granular_silicon_microprobe.c` captures pure-integer `RDTSC` latency distributions (`131,072` samples across `L1 16 KiB`, `L3 16 MiB`, `DRAM 64 MiB` pointer chases), `100 Hz` (`10 ms` tick) synchronized `5× intel-rapl` microjoules (`package-0`, `core`, `uncore`, `psys`), `coretemp` (`mC`), fan RPM, and clock `kHz` across ramp/relaxation profiles, emitting strict pure-integer JSON (`0` floats).
     - `two_way_silicon_probe.c` executes fixed-work (`2,400` deterministic integer-ALU + L1-tile blocks, verified by retired-op checksums) Endoreversible Jensen pacing vs. Race-to-Sleep and physical-vs-SMT concurrency impedance sweeps (`p ∈ {1,2,4,6,8,12,16}`).
  2. **Empirical RTX 3080 Observability Floor & Rollback State Persistence (`ml-os` `PR #6`):**
     - Live RTX 3080 probes showed `Q8_0` 8-bit activation quantization plus row-to-row variance across `8` identical batched sequences establishes an empirical noise floor below which small parameter/tuning shifts cannot be distinguished.
     - Verified empirically on `14` sequences: a last-layer FFN adapter rolls back `14/14` cleanly at `k ∈ {1, 4, 16}` without cache flush, whereas mid/upper-layer (`blk.28..30`) adapters leave residual traces in KV/recurrent state still observable `16` tokens later.
- **Explicit Compatibility & Law-5 Obstructions:**
  - *Obstruction 1 (Sampling-Bandwidth Mismatch):* `intel-rapl` (`10 ms` / `100 Hz`) and NVML power reads (`~10–25 ms`) cannot resolve a single `~20 µs` `HoloSphere` kernel launch; `SiliSense` MUST integrate energy over stationary multi-step windows (`>= 1 s` / `>= 50` steps) with `mlos stamp-run --zone B` verifying `clocks_event_reasons` zero thermal/power throttling and `mlos-dgpu-zero-vram-guard.sh` verifying zero background VRAM pollution.
  - *Obstruction 2 (Identical-Batch Noise Floor):* Any `SiliSense` autotuner comparing candidate `HoloSphereTuningProfile`s (block size, warp tile, loop depth) without measuring baseline identical-batch variance risks hill-climbing noise.
- **Concrete Integration Blueprint:** Import `silikernels` `PR #1`'s three pure-integer C11 RAPL/RDTSC probes + `ml-os`'s `probe.py`/`stamp_run.py`/`gpu_lease.py` as `silisense/sensors/`, gating every `SiliSense` closed-loop `EDP`/`mJ/tok` decision by stationary-window integration and explicit noise-floor SNR (`z >= 2.0`).

---

### Rank 3 — Commit-Bound Fiat-Shamir Haar Orthogonal Probe Refresh, Fixed-Radix `10^-6` TCB & Pure-Core Lean 4 `SymmetricNullSpace.lean`
- **Target Project:** **`Project HoloSphere`** (`WeftAuditShell` + `holosphere/lean/`)
- **Exact Sources:**
  - `Moissanite-Labs/weft` (`PR #181` `agent/e15-v1.1-haar-fixed-radix-20261113 @ 7d1ea99b2e13`): `weft/runtime/plasm/identifiability_gate.py`
  - `Moissanite-Labs/weft` (`PR #182` `feat/plasm-causal-nonstuttering-and-farkas-gate @ df40620e3db2`): `weft/runtime/plasm/causal_synaptic_gate.py`
  - `Moissanite-Labs/weft` (orphan `lean/e12-symmetric-nullspace-2026-11-12 @ 571c78136a28`): `docs/program/experiments/proof-gated-cells-e12-nullspace/SymmetricNullSpace.lean`
- **Exact Mathematical / Algorithmic Mechanism:**
  1. **Fiat-Shamir Haar Orthogonal Probe Refresh (`identifiability_gate.py`):** Computes deterministic evaluation seed `SHA-256(colony_seed, epoch, sha256(ΔW))` *after* the candidate patch $\Delta W$ is committed, then builds a Mezzadri (2007) QR Haar-orthonormal probe basis $Q_{\text{haar}}$ inside the previously unobserved orthogonal complement $\ker([X_{\text{dom}}; X_{\text{tail}}])$, driving algebraic blind-spot nullity to `0` and catching `100%` of omniscient double-nullspace poison attacks while remaining `100%` offline-replayable.
  2. **Fixed-Radix `10^-6` Rational TCB (`quantize_fixed_radix_q`):** Replaces Stern-Brocot `limit_denominator(1e6)` (whose coprime denominators exploded to `3,226` bits over `250` additions) with common-radix `10^6` micro-units, capping rational denominators at `<= 20` bits forever with exact `0`-ULP C11 `int64` parity.
  3. **Pure-Core Lean 4 Null-Space Theorems (`SymmetricNullSpace.lean`):** Zero-`sorry` proofs of `symmetric_splice_shifted_retention` ($(W_{\text{keep}} + W_\perp) x = W_{\text{keep}} x$ for all linear combinations $x \in \operatorname{span}(\text{anchors})$), `symmetric_splice_clean_transfer` ($(W_{\text{keep}} + W_\perp) s_\perp = W_\perp s_\perp$), and `symmetric_splice_frob_pythagorean` ($\|W_{\text{keep}} + W_\perp\|_F^2 = \|W_{\text{keep}}\|_F^2 + \|W_\perp\|_F^2$).
- **Explicit Compatibility & Law-5 Obstructions:**
  - *Obstruction 1 (Nonlinear Multi-Layer Leakage):* `SymmetricNullSpace.lean` proves **exact linear non-interference** on the spliced matrix itself; once a modified activation passes through nonlinear `SiLU`, `RMSNorm`, or $S^{d-1}$ normalization in subsequent `HoloSphere` layers, downstream layers no longer see strictly invariant inputs. The theorem therefore certifies **layer-local linear preservation** (not global multi-layer invariance) and MUST stay paired with empirical anchor probing.
  - *Obstruction 2 (Fixed-Radix Rounding Direction):* `quantize_fixed_radix_q` introduces up to $\pm 0.5 \times 10^{-6}$ per term; for monotone safety ceilings (`F_cum`, `C_max`), `WeftAuditShell` must round **conservatively outward** (ceiling on demand/norm, floor on budget).
  - *Obstruction 3 (Toolchain Bump):* `SymmetricNullSpace.lean` targets `leanprover/lean4:v4.35.0` and requires porting/re-checking under `v4.36.0` (`0` imports, `0` warnings).
- **Concrete Integration Blueprint:** Upgrade `HoloSphere`'s `WeftAuditShell` (`Track S111` `A_gate`) with `PR #181`'s commit-bound Fiat-Shamir Haar probe refresh so an adaptive `Weft-Smith` rewriter cannot overfit static anchors, use directed fixed-radix `10^-6` TCB arithmetic for C/Python parity, and port the 3 `SymmetricNullSpace.lean` theorems into `holosphere/lean/`.

---

### Rank 4 — Cache-Line-Aligned 64-Byte Binary Telemetry Frame (`frame64`) & Relative-Clock Binary32 ULP Cure
- **Target Project:** **`Project SiliSense`** (`silisense/wire/`) & **`Project HoloSphere`** (`holosphere/telemetry.py`)
- **Exact Sources:**
  - `Moissanite-Labs/weft` (`PR #132` `fix/frame64-relative-clock-78 @ a21f43aadedc`): `weft/runtime/telemetry/frame64.py`, `docs/interfaces/I1-frame64.md`
- **Exact Mathematical / Algorithmic Mechanism:**
  - Packs `16 × float32` (`struct.Struct("<16f")`, exactly **`64` bytes** = `1` x86-64 / NVIDIA Ampere L1 cache line) for lock-free streaming telemetry.
  - Exposes and cures the **binary32 Unix-epoch quantization obstruction**: at 2026 Unix timestamps (`~1.76 × 10^9 s`), IEEE-754 binary32 ULP spacing jumps to **`128.0 s`**, destroying temporal telemetry. Bounding slot 2 (`system_time`) to relative elapsed seconds $\in [0.0, 2^{23}]$ (`8,388,608.0 s ≈ 97.09 days`) caps worst-case ULP spacing at `<= 1.0 s` while moving Unix epoch to integer JSON metadata `captured_at_unix_s`.
- **Explicit Compatibility & Law-5 Obstructions:**
  - *Obstruction (Sub-Millisecond `SiliSense` Resolution):* Even with `PR #132`'s relative-clock cure, binary32 spacing still reaches `1.0 s` at `2^23 s` and `1 ms` after just `2^{13} = 8,192 s` (~2.27 h) — far too coarse for `20 µs` GPU kernel / `10 ms` RAPL feedback loops! Therefore `SiliSense` MUST NOT store timestamps in `float32` at all.
- **Concrete Integration Blueprint:** Adopt `PR #132`'s **`64`-byte cache-line-aligned ring-buffer contract**, replacing slot 2's `float32` clock with an exact `uint64` monotonic nanosecond timestamp (`<QQ12f>` or pure-integer `<8Q>` carrying `ts_ns`, `pkg_uj`, `gpu_mj`, `step_us`, `temp_mc`, `sm_mhz`, `vram_mib`, `flags`) for zero-allocation, zero-ULP-drift streaming between `SiliSense` and `HoloSphereStepTelemetry`.

---

### Rank 5 — `warp-drive` Digest-Before-Mount Journal, Multi-Bank Dirty-State Fail-Closed Flush, Live-Tail Ledger & Division-Free `siliquant_bridge`
- **Target Project:** **`Project HoloSphere`** (`WeftAuditShell` deployment & rollback controller)
- **Exact Sources:**
  - `Moissanite-Labs/warp-drive`: `PR #63` (`fix/digest-before-mount-2026-11-22 @ 1a2c0547b493`: `experiment.py`), `PR #61` (`fix/ledger-live-tail-2026-11-22 @ d01ead3c91ab`: `ledger.py`), `PR #37` (`fix/trust-boundary-residuals-31 @ e39c6ba40500`: `canary.py`, `verifier.py`), `PR #41` (`alpha/bridge-and-stage4-hardening @ 0d3b55148bb7`: `siliquant_bridge.py`, `verifier.py`), `PR #11` (`lane/7-independent-verifier @ fd24d75193b3`: `tools/lane7_verify/verify.py`), orphan `hackathon/cerebras-siliquant-bridge @ c90b39f235ff`
- **Exact Mathematical / Algorithmic Mechanism:**
  1. **Digest-Before-Mount (`PR #63`):** `compile_and_bind` writes `candidate_digest_recorded` (null deploy time) *before* `mount_adapter` and emits `adapter_mounted` afterward — ensuring a post-mount crash never leaves an unrecorded live adapter.
  2. **Multi-Bank Dirty-State Fail-Closed Flush (`PR #37` + `PR #41`):** Refuses `verified_clean` if KV, **SSM, or lattice** banks retain tainted tokens/flags or if `list_slots` is non-callable — directly generalizing KV invalidation to recurrent/holonomy state banks (confirming `ml-os` `PR #6`'s `blk.28..30` persistence finding!).
  3. **Live-Tail Ledger Integrity (`PR #61`):** `SignedLedger.append` re-verifies on-disk chain head against in-memory head before writing (`LedgerTamperError`), blocking concurrent truncation/fork attacks.
  4. **Exact Integer `siliquant_bridge.py` (`PR #41` / `hackathon/cerebras-siliquant-bridge`) + Zero-Import Verifier (`PR #11`):** Zero-float `2^32` fixed-radix bridge checking `siliquant_{4_5, e8, ballpack}` codebook picks against `FixedRadixCertificate` (`verify_division_free`), paired with `lane/7`'s stdlib-only verifier that imports zero runtime code.
- **Explicit Compatibility & Law-5 Obstructions:**
  - *Obstruction (Hot-Path Latency vs. Disk Persistence):* `warp-drive` operates at an out-of-process RPC boundary (`ms`-scale disk fsyncs), whereas `HoloSphere`'s Shell-3 slot swap targets `~21 µs` in-GPU-memory rollback. Calling synchronous disk ledger verification per micro-step would violate the `~21 µs` SLA by `100×`.
- **Concrete Integration Blueprint:** Split cleanly into two tiers: (a) **in-memory fast path (`~21 µs`)** enforces `PR #41`'s multi-bank dirty-state check over BOTH KV cache AND `SU(2)` cumulative holonomy prefix registers; (b) **commit/mount boundary** runs `PR #63` digest-before-mount, `PR #61` live-tail check, `siliquant_bridge.py` division-free `2^32` verification, and `PR #11`'s zero-import artifact auditor.

---

### Rank 6 — Exact Gated-MLP $\mathbb{Z}_2^h$ Sign-Lineage Chance Law & Cross-Language C2 Non-Finite Gate Vector Suite
- **Target Project:** **`Project HoloSphere`** (SwiGLU forensic/symmetry testing + `WeftAuditShell` C2 hardening)
- **Exact Sources:**
  - `Moissanite-Labs/weft-loom` (`PR #44` `experiment/sign-lineage-2026-11-21 @ e660cd3de1eb`: `derivation/STATEMENTS.txt`, `scripts/{exact_null.py, symmetry_exact.py}`, `196` files)
  - `Moissanite-Labs/weft` (`PR #211` `8972a9e76d35`, `PR #224` `2dea63032bd1`, `PR #225` `3988bef8718a`: `weft/runtime/invariants/{vectors.json, eval_harness.py, invariants.py}`)
- **Exact Mathematical / Algorithmic Mechanism:**
  1. **Gated-MLP Sign Gauge Invariance (`PR #44` `S1.1`):** For any gated block $y = D(\operatorname{act}(Gx) \odot (Ux))$ (identical to `HoloSphere`'s SwiGLU blocks), simultaneously negating row $i$ of $U$ and column $i$ of $D$ leaves $y(x)$ **identically unchanged for all $x$** while flipping hidden trace $h_i(x) \mapsto -h_i(x)$. Independent training therefore obeys an exact binomial null $N_+ \sim \operatorname{Binom}(m, 1/2)$ (plus exact cluster law when only one side has free signs), and copies can trivially evade activation-sign lineage checks via $\mathbb{Z}_2^h$ flips.
  2. **23-Vector Non-Finite C2 Gate Conformance (`weft` `PR #211/#224/#225`):** Enforces across Python/C/JS that `NaN`/`Inf` in cost, budget, radius, or baseline always reject cleanly with `non_finite_parameters`, and **every reject path leaves remaining adaptation budget identically unchanged** (tested over a committed `207`-run grid + `12`-step sequence).
- **Explicit Compatibility & Law-5 Obstructions:**
  - *Obstruction 1 (Quantization Symmetry Breaking):* Exact $\mathbb{Z}_2^h$ sign invariance holds ONLY when quantization/normalization is odd-symmetric ($q(-w) = -q(w)$); asymmetric affine quantizers or biased radial gates break `S1.1` (making `symmetry_exact.py` an exact symmetry-breaking probe!).
  - *Obstruction 2 (Non-Cryptographic Provenance):* Because $\mathbb{Z}_2^h$ flips evade activation-sign lineage with zero functional change, `HoloSphere` MUST NEVER rely on activation-sign correlation for model provenance — provenance stays bound to cryptographic `Shell3MerkleLedger` weight hashes.
- **Concrete Integration Blueprint:** Port `PR #224/#225`'s `23` non-finite vectors and zero-debit-on-reject invariant directly into `holosphere/tests/test_weft_audit_shell_r5.py`, and add `PR #44`'s $\mathbb{Z}_2^h$ SwiGLU sign-equivariance test to verify symmetric `A_16` / `E_8` quantization preserves exact SwiGLU gauge invariance.

---

### Rank 7 — `heedle` Rank-Guarded Spectral-Shaft Manual Steering & Domain-Separated Canonical Receipts
- **Target Project:** **`Project HoloSphere`** (human-in-the-loop steering hook on Shell-3 narrow plates `d <= 128`)
- **Exact Sources:**
  - `Moissanite-Labs/heedle` (`main @ d5e42392b03f`: `heedle/core.py`; `PR #9` `fix/t1-boundary-shaft-rank-and-draft-hygiene @ 80806fea3a6a`; orphan `docs/contextual-compute @ 7de102ecf56b`)
- **Exact Mathematical / Algorithmic Mechanism:**
  - Computes first-order unit-behaviour-change steering directions ("shafts") from the host Jacobian Gram eigendecomposition: $\Delta w_i(\text{travel}) = \frac{\text{travel}}{\sqrt{\lambda_i}}\, v_i$, domain-separated under `WEFT-CBC-V1:` / `HEEDLE-V1:` canonical JSON digests.
  - `PR #9` closes critical numerical boundaries: rejects `bool`/OOB shaft indices, guards `math.isfinite(lam) and lam > 0.0` (eliminating division by zero / `NaN` explosion along null shafts), tightens Theorem-1 Lipschitz boundary relaxation, and hardens Python/JS `canonicalJson` parity.
- **Explicit Compatibility & Law-5 Obstructions:**
  - *Obstruction (Theorem-1 Lipschitz Violation on `HoloSphere`):* Heedle's proved Theorem-1 bound assumes a 3-layer `tanh` ($\gamma = 1$) MLP. `HoloSphere` uses `SiLU` ($\sup |\operatorname{SiLU}'| \approx 1.0998 > 1$) AND hyperspherical normalization $h / \|h\|_2$ (whose Lipschitz constant $1/\|h\|_2$ diverges as $\|h\|_2 \to 0$). Therefore Heedle's Theorem-1 error bound **DOES NOT transfer directly** to full `HoloSphere` layers without explicitly enforcing a radial norm floor $\|h\|_2 \ge r_{\min} > 0$ and replacing $\gamma = 1$ with $\gamma_{\text{SiLU}} \cdot r_{\min}^{-1}$.
- **Concrete Integration Blueprint:** Expose `PR #9`'s rank-guarded `shaft_move` operator (`lam > 0`) strictly on `HoloSphere`'s Shell-3 narrow plates (`d_plate = 128`, where exact SVD costs `< 0.2 ms`!) routed unconditionally through `WeftAuditShell`'s Composed Triple Gate (`C_row` + `F_cum` + Haar anchor check) rather than relying on `tanh` Theorem-1 bounds.

---

### Rank 8 — `scry` Exact `PGL(2, Q)` Top-$p$ Extinction Hysteresis Band + `abios` Lossless Single-Token Wire Lists (`S[...]/J:...`) & `nullmodem`/`tokenpage` Sub-Text Controls
- **Target Project:** **`Project HoloSphere`** (`Markov-MTP8` rollout guard + agent wire) & **`Project SiliSense`** (control packet codec)
- **Exact Sources:**
  - `Moissanite-Labs/scry` (`PR #4` `expedition/topp-mobius-extinction @ e50eb4f59f9a`)
  - `Moissanite-Labs/abios` (`PR #53` `fix/wire-lists-lossless-codec @ 753300553abd`, `PR #38` `abios3/canonical-home @ 84824efb42d6`, `PR #39` `abios3/refs-encoding-cost @ 3e251f0b92a8`, `PR #47` `codex/state-transfer-rfc @ 08731a4d72e9`, orphan `feat/abios3-sealed-sessions @ f78f316438d9`)
  - `Moissanite-Labs/nullmodem` (`PR #3` `notes/ram-wire-hash-udp-gossip @ 16bb3a5269b3`), `Moissanite-Labs/tokenpage` (`PR #13` `expedition/proper-kl-legend-audit @ a694232ecd2d`)
- **Exact Mathematical / Algorithmic Mechanism:**
  1. **Nonlinear Top-$p$ Support-Truncation Extinction (`scry` `PR #4`):** Proves an exact rational hysteresis band $[K_{\min}, K_{\max}]$ and 1D $PGL(2, \mathbb{Q})$ Möbius fixed-point reduction characterizing when iterative top-$p$ sampling collapses vocabulary support to a degenerate mode.
  2. **Lossless Space-Free Wire Lists (`abios` `PR #53`):** Replaces buggy `[ ]` / `[1,2]` serialization from `PR #39` (which silently turned `[" "]` into `[]` and corrupted scalar lists) with lossless `[]`, `S[...]`, and printable-ASCII percent-escaped `J:...` tokens, complemented by `PR #47`'s bounded state-transfer evidence contract and `tokenpage` `PR #13`'s Proper-KL sub-text bounds.
  3. **`RAM == WIRE == HASH` Cell Proposal (`nullmodem` `PR #3` + `weft-loom` `PR #36`):** Proposes a 1,088-byte cell (`32 B left + 32 B right + 1,024 B body`) where memory layout, network frame, and hash preimage are bit-identical, paired with a C11 lexicase two-tiered anchor harness.
- **Explicit Compatibility & Law-5 Obstructions:**
  - *Obstruction 1 (Stationary 1D Assumption):* `scry` `PR #4`'s 1D $PGL(2,\mathbb{Q})$ Möbius map assumes stationary independent draws from a fixed ranked tail $q_1 > \dots > q_V > 0$; `HoloSphere`'s `Markov-MTP8` coupled multi-token head introduces non-stationary conditional transitions, so the hysteresis band acts as a **per-step truncation-risk diagnostic** rather than a full sequence theorem.
  - *Obstruction 2 (Unverified Proposal Status — Law 4):* Both `nullmodem` `PR #3` (`RAM == WIRE == HASH`) and `abios` `PR #47` (state-transfer RFC) are explicitly tagged *proposed / not yet executed*; they MUST be treated strictly as preregistration/benchmark candidates, NOT empirical baselines.
- **Concrete Integration Blueprint:** Add `scry` `PR #4`'s top-$p$ truncation-support monitor to `HoloSphere`'s `Markov-MTP8` self-play/adaptation loop, and use `abios` `PR #53`'s lossless `S[...]/J:...` typed wire codec for compact, corruption-free `HoloSphere` <-> `SiliSense` control envelopes.

---

## 3. Summary Priority Convergence Matrix

| Rank | Source Portal (Public `Moissanite-Labs`) | Primary Target | Integration Phase | Key Law-5 Guardrail |
|---:|---|---|---|---|
| **1** | `siliquant` (`main` + `PR #97/#98/#100/#103`) + `silikernels` `PR #1` | **`HoloSphere`** | Phase 2B (`holosphere/kernels/` & `quant/`) | Account for unit-sphere radial-shell waste vs. Gaussian balls; use `@16` controls |
| **2** | `silikernels` `PR #1` (RAPL/RDTSC) + `ml-os` (`main` + `PR #6`) | **`SiliSense`** | Phase 1 (`silisense/sensors/`) | Integrate over `>= 1 s` stationary Zone-B windows; gate by identical-batch noise floor |
| **3** | `weft` (`PR #181/#182` + `lean/e12-symmetric-nullspace`) | **`HoloSphere`** | Phase 2A (`WeftAuditShell` & `lean/`) | Directed rounding on `10^-6` TCB; layer-local linear scope only; bump Lean to `4.36.0` |
| **4** | `weft` (`PR #132` `frame64`) | **`SiliSense`** + **`HoloSphere`** | Phase 1 (`silisense/wire/` & `telemetry.py`) | Keep `64 B` cache-line alignment; replace `float32` clock with `uint64` monotonic `ns` |
| **5** | `warp-drive` (`PR #11/#37/#41/#61/#63` + `siliquant_bridge.py`) | **`HoloSphere`** | Phase 2A (`WeftAuditShell` deploy gate) | Separate `~21 µs` in-RAM dirty-bank flush (incl. `SU(2)` state) from commit-time disk journal |
| **6** | `weft-loom` (`PR #44` sign-lineage) + `weft` (`PR #211/#224/#225`) | **`HoloSphere`** | Phase 1 (`tests/` & C2 gate) | Use $\mathbb{Z}_2^h$ as quantization-symmetry probe only; never as cryptographic provenance |
| **7** | `heedle` (`main` + `PR #9`) | **`HoloSphere`** | Phase 2B (Shell-3 narrow-plate steering) | Do not smuggle `tanh` Theorem-1 bound onto `SiLU`+$S^{d-1}$; route through Triple Gate |
| **8** | `scry` (`PR #4`) + `abios` (`PR #53/#47`) + `nullmodem` (`PR #3`) + `tokenpage` (`PR #13`) | **`HoloSphere`** + **`SiliSense`** | Phase 2B (rollout guard & wire codec) | 1D Möbius is per-step diagnostic only; tag `nullmodem#3` & `abios#47` strictly unexecuted |
