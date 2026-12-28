# SAVANT 4M SWEEP DEC28 RECEIPT — LPI-348 Retroactive Convergence Sweep

Window: `2026-12-27T19:58Z -> 2026-12-28T01:41Z` (state check at `2026-12-28T01:45Z`). Read-only sweep; no source artifact modified.

## 0. Executive Summary Table

| # | Operator / Artifact | Hard result (exact) | Decisive number | Next action |
|---|---|---|---|---|
| 1 | SM 86 `LUT-4 v2` (`GPU_STRIKE3`) | Design A graph `B1/128` beats FP16; LUT wins KL/Top-1/Top-5 vs NF4, loses raw PPL | A `132.928 t/s`, `2.294 tok/J` vs FP16 `85.579`, `1.119`; KL `0.06645` vs NF4 `0.07353`; PPL `8.7214` vs `8.6431` | GPU_STRIKE4: shared-mem polar table + scale/outlier fix |
| 2 | `Dory-2.0-4B` quant blueprint | Adaptive LUT wins `64/65` matrices; only `layers.51.loop_conditioning.adapter_gate` loses on output error | mean W/Y/cos adaptive `0.07952/0.07332/0.99630` vs NF4 `0.09794/0.09015/0.99432`; exception Y `0.08754` vs NF4 `0.08549` | Route exception via kurtosis/NF4; validate 4 recurrent passes |
| 3 | `ClockGate` real LLM | Certified rule saves nothing on real Qwen; only hindsight oracle certifies; heuristic alternatives flip | oracle/calibrated `0/512`, `0%`; residual `5/512`, `0.105%`; entropy `8/512`, `3.516%`; synthetic `0/71680`, `60.496%` | Per-layer exact Lipschitz bounds; kill if `0%` certified |
| 4 | `TRIAD-GAUGE` real LLM | Procrustes needs `N=d`; spectral effective rank did not predict it; shared `W_0` needs 0 probes | PR `2.776`, r99 `894`, d `1536`; `N*=1024`; shared `W0` `640/640` at `N=0`; raw top1 `4/640` | Gauge-aligned cartridges; EIG probing vs r99 |
| 5 | `SiliForge v1` (`LOCAL48`) | Guarded early exit preserves all decisions; all 42 plans fit; 32 Lean theorems zero axioms | naive flips `4732/30720` (`15.404%`) vs guarded `0/30720`; ABCD `998/1920` vs `0`; early `1282`, retries `587`; model `2.9853x` | Metal/UMA ping-pong; hardware timing still unmeasured |
| 6 | Mod-4 unrestricted lifting (`V26`) | General `Δ >= max_i μ_i(D)` proved in Lean via `even_sum_halves_rank_le`; Δ=2 halves = `σ2 ∪ Tan` | `12/21` cells `μ=2`; `244/256 = 190+136-82`; W-state flattenings `(2,2,2)` but tensor rank `3` | Opus Wave 29: prove general Δ=2 classification |
| 7 | `4x10` qLDPC (`V25`) | Cofactor ceiling is not distance: weight-19 non-cofactor logical spans all 10 blocks | P=61 cofactor ceiling `24`, certified `d_Z<=19`; block profile `24→23→21→19`; P=127 open | P=127 Stern/Dumer or algebraic proof |
| 8 | `[[990,110,22]]` w=6 CSS (`LOCAL51`) | Pair-partition CPM code submitted; exact distance 22 both sectors; score `484/9` | `n=990, k=110, ranks 440/440, w=6, kd²/n=53.77778`; audit PASS 7/7 | PR #18511 CI monitoring |
| 9 | In-flight `V27`/`V28` at cutoff | `V27` has partial Init-only Laver Lean (`Row.lean`, failing `Table.lean`); `V28` has prompt/log only | `V27` errors at `Table.lean` `167/191/293–296/302`; no report files | Finish V27 build; run V28 Gr(2,16) cover |

---

## 1. Coverage Ledger (`T^0` Files Read + SHA-256 of Key Receipts)

All paths are relative to `[REDACTED_SECRET:unix_home_path]/Projects/expedition`. SHA-256 values were computed during this sweep. Files were opened directly; no result was inferred from a title.

### 1.1 Primary receipts, reports and machine data

| Artifact | Audit content | SHA-256 |
|---|---|---|
| `scratch/sprint_dec24/gpu_strike2_sm86_fast_lut4_and_triad/GPU_STRIKE2_RECEIPT.md` | SM 86 kernels, packed vs FP16, 12 attention matrices, TRIAD-GAUGE synthetic | `eb125ce55adefe6817f45f48ab20cdc68953e5a41a72b273c66a2dce47f95915` |
| `scratch/sprint_dec24/gpu_strike2_sm86_fast_lut4_and_triad/SOP27_WHY_PEEL_GPU_STRIKE2.md` | Why-peel for Scalar-4 vs LUT-4 vs W80, 70/150 pointwise gate, TRIAD-GAUGE phase transition | `bac4a3f56df584b0a63ce70648ca2909f36a3c1c47b5f86a6378bd52e392f7cb` |
| `scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/GPU_STRIKE3_RECEIPT.md` | LUT-4 v2 designs A/B, Qwen2.5-1.5B PPL/KL/Top1/Top5/decode, Dory-2.0-4B blueprint, ClockGate, TRIAD-GAUGE real | `5a0727e6215faf4a92beecaca6b28fed23819b2b09e3ba76a8aa806467d7a648` |
| `scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/results/dory2_4b_quant_blueprint.json` | 65 matrices, 6 families, scores for adaptive/v3/nf4/uniform | `b03b5029aa67f32a7b1488712d6b070bfacaa5963ad577dbad85f4d3ad86cef1` |
| `scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/methods.md` | measurement protocol, PR/r99 centering, Dory exception details | `c62d824a66a06c0a00f507198d277460e285772a4f64f117f580c6d267e5f457` |
| `scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/results/quality.csv` | exact PPL/KL/Top-1/Top-5 rows | `1a2b288409c2a6039f9fe1cf8e10c10f0eaca5d00593610986052f56dbd6a40e` |
| `scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/results/decode.csv` | exact t/s, mJ/t, tok/J, energy, timing rows | `8ce699faadc4d1e46add5d69d2588948e7e4146b8bd30f8c8301926d3d39bd43` |
| `scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/results/clock.json` | ClockGate oracle/calibrated/residual/entropy results | `6a7ef3866e5910fd861432f2a873e816b8bee9006d6a434c3b853649840f5375` |
| `scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/results/gauge.json` | TRIAD-GAUGE PR/r99/spectrum/N rows | `fa987b284b7159f0c57a5fa4456f131bac362ec5291d989508ac35e0822066c9` |
| `scratch/sprint_dec24/astra_blitz2_dec27/local48_ultra_siliforge_7model_braid/NANO_SHIP_LOCAL48_RECEIPT.md` | weft-loom#86 ship receipt, CodeQL fix, CI 8/8 | `a2a7934a9876bda8aad3d05f06fbe854dd29c5bb4cd242ccea639c7472702044` |
| `scratch/sprint_dec24/astra_blitz2_dec27/local48_ultra_siliforge_7model_braid/ASTRA_LOCAL48_ULTRA_RECEIPT.md` | SiliForge synthetic CPU results, footprints, Lean | `087b40ab1b891a055712c547a2b56257be3fe26fb644f2e9da4b9332ee75bb2e` |
| `scratch/sprint_dec24/astra_blitz2_dec27/local48_ultra_siliforge_7model_braid/deliverable/README.md` | planner `Ns/4^b`, kurtosis routes, proofs | `1d1fc8a1fa91030dfdf695ad809fd191a8217d92a2a441b9662b6249f42f9679` |
| `scratch/sprint_dec24/astra_blitz2_dec27/local48_ultra_siliforge_7model_braid/deliverable/BRAID_INTERFERENCE_REPORT.md` | early-exit interference, exact clock `E=510(εQ+2εKV)` | `832af954929e93cd6e1f5f7e3f5bd3a5c74ae348def67826f115e2a67abe497d` |
| `scratch/sprint_dec24/astra_blitz2_dec27/local48_ultra_siliforge_7model_braid/AUDIT_FLASH_LOCAL48_VERDICT.md` | blinded audit PASS 7/7 | `cbecb0fb24fabcc2e51772a475701588de7ffb252c3ad1216730c55978a047f3` |
| `scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/NANO_SHIP_LOCAL49_RECEIPT.md` | math0#422 receipt, 19 assert replacements in PR copy, 90 Lean thms | `d0e23310698be2183cd4d71a1eb64f7e164234f9d0251888cfff7fd707aee582` |
| `scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/ASTRA_LOCAL49_FAST_ULTRA_RECEIPT.md` | 8 FMM improvements, oblique deletion, 58 binary obstructions | `047ba4dbff083eeda79194c81562d194214110659fe8e3c80320b638aa6770dd` |
| `scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/deliverable/MATHEMATICS.md` | exact oblique projection, lifting certificates, 118-row cert | `68d3d44e477e2658260b923cb562e51bb9bc5f817d8d394ef6c24ad94bd86fb1` |
| `scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/NANO_SUBMIT_UNITARY_990_RECEIPT.md` | Unitary PR #18511 `[[990,110,22]]` w=6 submission | `7347e2ec83c986904df806f61d7a2534d2fda1283f50f0fe3bbf63f758d56676` |
| `scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/ASTRA_LOCAL51_FAST_ULTRA_RECEIPT.md` | 21 exact codes table, Lean 95 thms, manifest | `ac09fcb20626036fae91b4612a539b19ca7442456af8ea6257a746aaa6758b5b` |
| `scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/deliverable/QLDPC_RECTANGULAR_BREAKTHROUGH.md` | w=6/w=8 codes, weight-5 theorem, rank defect, exhaustive distance | `56001529b6529bb88c23016611b2d4706e2d059f4db0f57951d7697d0e5d0d91` |
| `scratch/sprint_dec24/astra_blitz2_dec27/CLOUD37_ULTRA_QLDPC_EXACT_SPECS.md` | 13 exact code specifications and reconstruction script | `1a2900d28e71bdff52578f8b67329a165c1000270f9b9fc99d7a86597a1fbff7` |
| `scratch/sprint_dec24/opus56_v23_pure_math/SOP27_WHY_PEEL_OPUS56_V23.md` | Erdos Sec. 2.4 gap, 4x10 ceiling 40, P=127 cofactor 36 | `c485b9b684032d5f53a11de18bce5c05ffd51c7ebbee15e4f393858c498d1d52` |
| `scratch/sprint_dec24/opus56_v23_pure_math/OPUS56_V23_PURE_MATH_FRONTIER_REPORT.md` | V23 report | `001950c34556448db29f77d74241ddd1c02eb97699d53697f07ca0fc2ca0dc8f` |
| `scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm/SOP27_WHY_PEEL_OPUS56_V24.md` | Ramsey witnesses, Parity-Deficit, Mod-4 rank-deficit | `b2982ef9d2d56eac3a761d97a34a86c38ef6d509f5138fbdb1583989ef26532c` |
| `scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm/OPUS56_V24_REPORT.md` | V24 report | `ad3e0f0cbecae5c2f9fae6df465705513619e612c593dd3971c7b816a0d018aa` |
| `scratch/sprint_dec24/opus56_v25_4x10_exact_distance/SOP27_WHY_PEEL_OPUS56_V25.md` | weight-19 non-cofactor logical at P=61 | `42924cafa3d1aa0a463cf2be5df9423616cded065aa0bf9d422f9c4646db488b` |
| `scratch/sprint_dec24/opus56_v25_4x10_exact_distance/OPUS56_V25_4X10_EXACT_DIST_REPORT.md` | V25 report | `6cb5d54e4ad96e7fe9b9e49c929518f631bb5601b50d4d51fdb05e3e97e1ffff` |
| `scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/OPUS56_V26_UNRESTRICTED_MOD4_LIFT_REPORT.md` | General unrestricted mod-4 theorem, 21-cell table, dual certs | `f913d785a4019b827f426cd2fa6b4534031b619a93912f5c33a9f7c81a79b6ed` |
| `scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/SOP27_WHY_PEEL_OPUS56_V26.md` | T1-T4 peel, 244/256 census, dual certificate reading | `d5693b84c407d82b8a02452a469123d298f84faaf792a6ad8d08c2d219928f2f` |
| `scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/AUDIT_FLASH_OPUS56_V26_VERDICT.md` | Gate 1-7 audit PASS | `6837b3b462700783838d2fb21e71e30da69930cc09c6f9078f583cf5a31e639c` |
| `scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/deliverable/lean/Mod4Lifting/Matrix.lean` | `even_sum_halves_rank_le` source | `051ead48d7bfb7f32f7ec9c87d8a64356b2b8e6f14c3edf8213ddc93b2f4b3af` |
| `scratch/sprint_dec24/opus56_v27_laver_inverse_limit_soa/PROMPT_OPUS56_V27_LAVER_SOA_LEAN.md` | V27 Laver inverse limit prompt | `2b35278e3772b0a1a278917677ec1ef6a3d859f0526be1f003076200776a60ed` |
| `scratch/sprint_dec24/opus56_v27_laver_inverse_limit_soa/deliverable/lean/LaverInverseLimit/Row.lean` | partial Lean, row period/width induction | `ed84595dbedcc01348882b7d57017fec1336b35b4821204eb345615cb5e412f1` |
| `scratch/sprint_dec24/opus56_v27_laver_inverse_limit_soa/deliverable/lean/LaverInverseLimit/Table.lean` | partial Lean, `dot`, `laverMul`; build failing at cutoff | `d261d34900b6b4fc891dc03799acc327e06361142f97e1becd2403285b9e933f` |
| `scratch/sprint_dec24/opus56_v28_prime_p_and_grassmann_mu3/PROMPT_OPUS56_V28_PRIME_P_AND_GRASSMANN_MU3.md` | V28 prime-p lift and Gr(2,16) prompt | `f97fbb5d9fedf2d752473b554504d2db9fdd6304332f24ecc27708afa835db79` |
| `scratch/sprint_dec24/portals_dec27_eve/PEER_SPINORFLOW_GUIDED_CAPACITY_EXPANSION_RAW.md` | SpinorFlow guided capacity expansion primary text | `510c5adffd1e392ad65f6da897b2dd831883607b23b0706f477dd098572ec735` |
| `scratch/sprint_dec24/portals_dec27_eve/FLASH_WHYPEEL_SPINORFLOW_REPORT.md` | SpinorFlow bare-operator peel and braids | `1a9d42227b197c595b2a219be85ef96049a3742dafec7b5900222dd8c96f0ef2` |
| `scratch/sprint_dec24/portals_dec27_eve/JSCHMIED_SLRN_T0.md` | slrn + Issue #135 T0 | `3e7077476d32023a39334fae8bce5bed6aee077389c85185ff04a90f8f1f293d` |
| `scratch/sprint_dec24/portals_dec27_eve/FLASH_WHYPEEL_SLRN_CLIFFORD_TRIAD.md` | slrn/Clifford/SpinorFlow triad peel | `a26bcd308be35452141980dc960e3f0eb6499d6451c18f1c61bcf8738c361381` |
| `cartography/PI_IDEAS_LEDGER.md` | active LPI-391..410 and portal ingestion | `414cb6caa865f57c7be85dc64fcde1aebc1a74a093bb2d42b34d0be6cfb5b22a` |
| `cartography/UNLOCK_FRONTIER.md` | latest 120 lines / LV cards | `8064fa59ac46ee0ce845afa0c7d09da7bfe3162bceed2068a4c3e5c3c49c2d55` |
| `cartography/crystals/coordinator_crystal.md` | first 120 lines / slot formulae | `fc34efc99180948deff5b7249239d816039a447e6389c2da079389b5b9404e41` |

### 1.2 Ancillary files read (no separate hash claimed)

- `scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm/deliverable/BENCHMARK.md` (all design A/B table rows; graph/energy numbers).
- `scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/AUDIT_FLASH_LOCAL49_VERDICT.md` (verdict **FAIL 5/7**: 19 bare asserts in deliverable `src/*.py`, target repo not named, staged reader patches not yet logged at audit time; NANO_SHIP says 19 replaced in PR copy only and `cartography/UPSTREAM_PR_QUEUE.md` lines 1057-1058 now record both staged items).
- `scratch/sprint_dec24/astra_blitz2_dec27/local51_fast_ultra_budnitz_and_qldpc_break150/AUDIT_FLASH_LOCAL51_VERDICT.md` (verdict **PASS 7/7**; caveat: PR #18511 CI not yet reported in receipt).
- `scratch/sprint_dec24/opus56_v27_laver_inverse_limit_soa/work/{explore,e2,e3,e4}.py`, `deliverable/lean/LaverInverseLimit.lean`, `OPUS56_V27_LAVER_SOA.log`.
- `scratch/sprint_dec24/opus56_v28_prime_p_and_grassmann_mu3/OPUS56_V28.log`.
- `scratch/sprint_dec24/astra_blitz2_dec27/NANO_M1_MAX_WATCH_DEC28.md`, `NANO_M1_MAX_PINGPONG_WAVE3_RECEIPT.md`, `PROMPT_NANO_M1_MAX_WATCH_DEC28.md`.

### 1.3 In-flight directory state at cutoff (`2026-12-28T01:45Z`)

- **`opus56_v27_laver_inverse_limit_soa`**: `deliverable/lean/LaverInverseLimit/{Row,Table}.lean` exist; `Row.lean` defines `row`, `Ord`, `Good`, and proves `good_all : ∀ m, Good m`, `row_widen`, `row_reduce`, etc. `Table.lean` defines `dot`, `laverMul` and proves `dot_assoc`, `dot_mod`, `laverMul_one`, `laverMul_zero_left/right`, `laverMul_leftDistrib`, `laverMul_reduce` textually, but the last build at cutoff **failed** on `Table.lean` line 167 (`rewrite` pattern `dot z (dot (v - 1) z)` not found), line 191 (`z % 2 ^ (m + 0)`), and lines 293–296 and 302 (`omega` goals). No `OPUS56_V27_LAVER_SOA_REPORT.md` exists.
- **`opus56_v28_prime_p_and_grassmann_mu3`**: only `PROMPT_OPUS56_V28_PRIME_P_AND_GRASSMANN_MU3.md` and `OPUS56_V28.log`; no Lean source, no report. Log was still in early thinking tokens.
- These directories were only read, never written or cleaned.

---

## 2. Top 7 Genuine Law-5 Operator Convergences (Stage A -> Stage B)

### C1. Affine-coset rank-deficit of integer tensor lifts <-> residual bit-plane / quantization error lattices and rank-deficit in low-bit matrix multiplication

**(a) Bare operator / invariant / obstruction.**

- Target tensor `T`; binary rank-`R` decomposition `D = Σ_{r≤R} u_r ⊗ v_r ⊗ w_r` with `D ≡ T (mod 2)`.
- Parity defect `b(D) = (D − T)/2 (mod 2)` (entrywise).
- Tangent map `J_D(du,dv,dw) = Σ_r (du_r⊗v_r⊗w_r + u_r⊗dv_r⊗w_r + u_r⊗v_r⊗dw_r)` over `F_2`.
- Mode-`i` flattening rank deficiency `μ_i(D) = min_X rk_{F2} flatten_i(b + J_D X)`.
- Halving lemma (`Matrix.lean`, Lean 4.37.1 `Init`-only, `even_sum_halves_rank_le`): if `Σ_{p∈L} A_s W_s^T = 2 N` over `Z` entrywise, then `N mod 2` is a sum of at most `|L|` rank-one matrices over `F_2`. The induction is explicit: if every entry of the left factor `A_n` is even, halve it and peel one term; otherwise choose an odd row `i0`, shear all previous left factors by `msum_shear` (`A_s <- A_s − A_s(i0) A_n`), and peel `A_n W'^T` where `W' = (W_n + Σ_{s<n} A_s(i0) W_s)/2` is integral. A one-line informal proof also exists: `rank_F2(N mod 2) ≤ rank_Q(N) ≤ |L|` because minors reduce mod 2 and `N` is a sum of `|L|` integer rank-one matrices.
- General unrestricted lift theorem (V26): if
  `L = Σ_r (u_r+2du_r)⊗(v_r+2dv_r)⊗(w_r+2dw_r) + Σ_{s≤Δ} x_s ≡ T (mod 4)`,
  where every `x_s = a_s⊗b_s⊗c_s` is an arbitrary integer rank-one tensor (no even-factor assumption), then `Σ_s x_s = 2E` over `Z`, `E = b + J_D(d) (mod 2)`, and `rk_F2(flatten_i(E)) ≤ Δ` for `i=1,2,3`; hence `Δ ≥ max_i μ_i(D)`. In Lean: `unrestricted_lift_bound`, `no_lift_of_mu_gt`, plus `no_unrestricted_lift_R_plus_1/2`.
- Dual certificate criterion: `λ ∈ ker J_D^T` with `⟨λ,b⟩ = 1` and `p^T flatten_i(λ) = 0` for every nonzero `p` proves `b ∉ im J_D + p ⊗ F_2^{d_i}`, i.e. `μ_i >= 2`.
- Exact V26 data: `12/21` `(scheme, mode)` cells resolved to `μ=2`; `9` open; no `μ_i>=3` proved. Four `4x4` cells have the weight-1 family exhausted (`f444 m3`, `path47 m2`, `atgl m3`, `c3 m1`; all `16×65535` subspaces tested). `f444` dual certificates: `3 × 65535` tensors, all verified with `J_D^T λ=0`, `⟨λ,b⟩=1`, `p^T flatten_i(λ)=0`, full coverage, tamper rejected.
- Exact `Δ=2` census in `2×2×2` (`small_cases.py`): reachable halves `E` are exactly `σ_2 ∪ Tan(σ_2)`, where `σ_2` = F2 tensor rank ≤ 2 and `Tan` = `{α⊗b⊗c + a⊗β⊗c + a⊗b⊗γ : a,b,c ≠ 0}`. Count `190 + 136 − 82 = 244/256`. The 12 missed tensors have rank 3 and are not tangent. Counterexample showing tensor rank does not survive halving: `(1,0)^3 + (3,2)⊗(1,2)⊗(1,2) ≡ 2W (mod 4)` with `W = e_1⊗e_0⊗e_0 + e_0⊗e_1⊗e_0 + e_0⊗e_0⊗e_1`, `rk_F2(W)=3`, flattening ranks `(2,2,2)`.

**(b) Exact source A <-> target B isomorphism.**

- **Source A:** integer rank-one decomposition/correction lattice modulo `2` and `4`; obstruction is membership of a defect in an affine coset `b + im J_D` plus the rank bound on halves.
- **Target B:** low-bit weight reconstruction `W = W_hat + E_q`, where `W_hat` is a structured codebook (e.g., LUT-4 64-weight group = 32 bytes of 4-bit codes + 16-bit header: low 14 bits positive half-scale, bit 14 signed Walsh rotation, bit 15 polar panel; each group chooses scalar or polar mode) and `E_q = W − W_hat` is the quantization error. If a residual bit-plane is packed as `Δ` integer rank-one terms (e.g., per-row/per-column scale vector × binary code vector, or rank-one bit-plane factors), then dividing the residual by the bit step gives exactly the V26 setting: the normalized parity defect `E = (W_int − W_hat_int)/(2·step)` must lie in the `Δ`-term rank-one sumset, and `rk_F2(flatten_i(E)) ≤ Δ`. If `μ_i` of the base code exceeds the number of residual rank-one terms, that residual is unreachable **for every choice of integer scale and levels**.
- Per-group mode selection (LUT-4 / Mixed-4) is the union of multiple affine codebook families (scalar unrotated, scalar rotated, polar unrotated, polar rotated); this is why adaptivity helps: a fixed codebook (W80) is one lattice, while LUT-4 chooses a different lattice per 64-column group. This matches the empirical ordering in `GPU_STRIKE2_RECEIPT.md`: on 12 full attention matrices, mean weight/output/cosine/top-1 are Mixed-4 `0.079077/0.060714/0.997754/1514`; LUT-4 `0.079489/0.061075/0.997746/1516`; v3 `0.090408/0.070623/0.996988/1517`; NF4 `0.094897/0.071524/0.996978/1515`; W80 `0.119825/0.095013/0.994729/1506`; RTN-INT4 `0.117902/0.090745/0.994995/1510`. On 65 Dory matrices (blueprint), adaptive wins `64/65`; mean weight/output/cosine adaptive `0.079523/0.073316/0.996296`, v3 `0.090093/0.083108/0.995335`, NF4 `0.097940/0.090147/0.994325`, uniform `0.122837/0.113658/0.990725`.
- SiliForge's mixed-precision rate proxy is the same discrete-allocation operator at a coarser level: `loss(group) = N s / 4^b`; upgrading a group from 2 to 3 bits gives 4× the loss reduction of 3 to 4 bits. The planner routes by centered kurtosis (`<=40` W80, `40..80` SphereMap v4, `>=80` residual VQ) and uses exact integer powers/fractions to compare routes (`LOCAL48 deliverable/README.md`).

**(c) Anti-smuggling audit.**

- The exact isomorphism is to the **coset / rank-one correction operator**, not to a claim that a 4-bit LUT is a rank-one tensor. Reject the sloppy claim "quantization rank = tensor rank": LUT-4's scalar/polar codewords are not rank-one in general, and the 244/256 classification is over arbitrary integer rank-one correction terms, not arbitrary codebook entries.
- What survives stripping: (i) any residual representable by `Δ` rank-one terms has F2 parity-defect flattening rank `≤ Δ` (proved); (ii) any affine codebook family has dual non-membership certificates (`λ ∈ ker J_D^T`, `⟨λ,b⟩=1`); (iii) first-order tangent-space rank is not the same as tensor rank (W-state).
- What does **not** follow: a direct numerical equality between `μ_i` and KL/PPL. The empirical quantization ordering is evidence for adaptivity of codebooks, not a proof that `μ_i` predicts the KL ranking. That must be measured by the test below.

**(d) One unchanged falsifiable test + exact kill gate.**

- **Test:** Take each 64-weight group of `Qwen2.5-1.5B` and `Dory-2.0-4B` (or a 4×4×4 reshape of a 64-weight group), reconstruct its LUT-4 packet and NF4 packet at identical 4.25 bpw, then compute `b`, `J_D`, `μ_1,μ_2,μ_3` over `F_2` for integer-scaled weights. Also compute the F2 rank of the residual parity defect for residual bit-plane counts `Δ = 1,2,3`. Predict: (P1) every group exactly reconstructible by `Δ` rank-one residual terms has parity-defect flattening rank `≤ Δ` in all modes; (P2) groups with `max_i μ_i >= 3` are unreachable by `Δ=2` residual terms, and any claimed rank-1 residual encoder on those groups fails exact reconstruction. Compare `max_i μ_i` against actual per-group output error and against whether LUT-4's adaptive mode beats NF4/W80.
- **Kill gate:** Any group where an exact residual of `Δ` integer rank-one terms exists while `max_i rk_F2(flatten_i((W-W_hat)/(2·step))) > Δ` (would kill the halving theorem/implementation), or any codebook claim that `μ_i` replaces measured PPL/KL without showing the predicted ordering on the 65-matrix + Qwen bank. If P2 fails on real groups (adaptive LUT-4 beats NF4 where `μ` predicts the opposite), record the mismatch and do not claim the rank-deficit invariant predicts quantization quality.

---

### C2. Orthogonal Procrustes identifiability rank (`N >= d`) and shared canonical frame <-> `O(d)` gauge obstruction for cartridge exchange (`TRIAD-GAUGE`, SpinorFlow `W_0`, `slrn#135`)

**(a) Bare operator / invariant / obstruction.**

- Given anchors `A ∈ R^{N×d}`, `B ∈ R^{N×d}`, minimize `||Q A − B||_F^2` over `Q ∈ O(d)`. The minimizer comes from the SVD of the anchor cross-covariance; it is unique iff `rank(A^T B) = d`. With `N` anchor pairs, `rank <= N`. If `N < d`, the solution is unique only up to the free subgroup `O(d−N)` on the anchor null space, so unseen records can be transported by an arbitrary element of that subgroup. Restricting to `SO(d)` removes one determinant degree of freedom but does **not** lower the rank requirement `d`.
- The fixed canonical frame solution sets `Q = I` a priori (both writer and reader know `W_0`): zero estimation problem, zero probes, but no adaptability to an independently rotated writer.
- Gauge statement: two independently trained executors have latent gauges `Q_A, Q_B ∈ O(d)`. A cartridge written in A's frame stores `k_A = Q_A k`; raw exchange into B gives `Q_B^T k_A = Q_B^T Q_A k ≠ k` unless `Q_B = Q_A`. Correct transport is `v_B = Q_B Q*^T v_A` with `Q* = argmax_{Q∈O(d)} tr(Q^T A^T B)` (SVD of `A^T B`), or a shared anchor frame `W_0`.

**(b) Exact source A <-> target B isomorphism.**

- **Source A (real-LLM `TRIAD-GAUGE`, `GPU_STRIKE3_RECEIPT.md` and `results/gauge.json`):** Qwen2.5-1.5B final residual, `d=1536`, `4096` positions. Uncentred spectrum gives participation ratio `PR=2.776`, 99% squared-singular-value mass rank `r99=894`; after centring `PR=20.216`, `r99=1120` (`methods.md`). Top-1/640 hits by `N`: `16→37`, `32→61`, `64→86`, `128→158`, `256→398`, `512→627`, `1024→640`, `1536→640`. Top-5/640: `130,176,226,311,580,640,640,640`. Self and shared `W_0` are both `640/640`; raw is `4/19` top1/top5 and shuffle `6/31`. First perfect tested `N*=1024`; `N=512` already has top-5 `640/640` but 13 top-1 misses. On the synthetic `GPU_STRIKE2` `TRIAD-GAUGE`, fit16 joint accuracy `0.449%` (rank `<=16<32`, free `O(16)`), fit32 `100.000%` (rank 32), shared `W_0` `100.000%`, fit8 `0.000%`; fit32 is FALSIFIED at the 32 combined-probe budget because it needs 32 write + 32 paired calibration probes.
- **Target B (SpinorFlow `W_mem` / `slrn#135` H4):** SpinorFlow's `W_mem` projects pooled features with a fixed orthonormal `W_0` onto `S^255`: `k = W_0(g ⊙ x)/||W_0(g ⊙ x)||`, with `1,442` parameters (`3D+2`) at `D=480`, `0 B` core bloat, `100.0%` live `8K–64K` needle recall and `93.8%` unseen paraphrase recall (`+25.0 pp` over `W_0`, `+75.0 pp` over raw `d_s`) (`PEER_SPINORFLOW_GUIDED_CAPACITY_EXPANSION_RAW.md` §3.5/E3.1). This is exactly the zero-probe canonical-anchor branch of the Procrustes problem. For `jschmied/slrn#135` D3 cross-executor cartridge exchange, LOCAL43 measured matched cartridge bases at relative error `< 6e-16` while random orthogonal bases of matching rank give `>= 83%` error (trace sensor caught `155/155` sign reversals); the RFC's "independently aligned" strong H4 form fails unless alignment data/compute is budgeted. SpinorFlow's fixed `W_0` is the canonical-anchor solution, not a learned alignment.
- `slrn` evidence: 12/12 D4 seeds exact through depth 8, 0 mismatches / 39,960 decisions; hard-absorption HALT without it flips 98% of answers; M8b protected memory succeeds where additive memory collapses; hard slots are cheaper for `K <= 32` (`JSCHMIED_SLRN_T0.md`).

**(c) Anti-smuggling audit.**

- "Gauge" is not a metaphor: `Q ∈ O(d)` acts linearly on latent coordinates by orthogonal left multiplication; `Q_B^T Q_A` is the exact relative gauge. "Zero probes" is not "no computation": it requires prior agreement on `W_0`, and `W_0` must be transported through any external orthogonal transform. This is explicitly acknowledged in `deliverable/BENCHMARK.md`: "The shared frame assumes both peers know corresponding axes, including transport through the transform. Its zero probe count assumes prior coordination."
- Rejected superficial analogy: low spectral participation ratio `PR=2.776` does **not** imply `N*=3` or that shared `W_0` is optional. Identifiability requires full rank `d`, not high variance in a few directions (this is Rejected Analogy R1 below).
- `W_mem`'s 37.2× separation is evidence for a fixed-frame projection separating two streams; it is not evidence that its `W_0` solves arbitrary unseen writer frames. That is C7's separate variance-collapse mechanism.

**(d) One unchanged falsifiable test + exact kill gate.**

- **Test:** On real Qwen/Dory states (`d=1536`), generate independent random `Q_A, Q_B ∈ O(d)`; build a 128-key cartridge in A; test B under (i) raw swap, (ii) Procrustes alignment fitted with `N ∈ {16,32,64,128,256,512,894,1024}`, (iii) shared `W_0` (`N=0`). Measure top-1/top-5 retrieval on held-out keys. Prediction: raw swap near chance; Procrustes top-1 stays below perfect while `N < d` and reaches `640/640` by `N=1024` (or earlier only if probes are task-selected, see Tangential T4); shared `W_0` is `640/640` at zero probes only when both sides use the same `W_0`.
- **Kill gate:** If any independently rotated writer/reader pair with `N < d` achieves perfect retrieval on unseen keys without a shared frame or counted alignment data, kill the `N >= rank` necessity claim. If shared `W_0` fails to reach `640/640` when both sides use the identical `W_0`, kill the canonical-frame claim. If Procrustes at `N=d` fails, kill the SVD identifiability claim.

---

### C3. Certified contraction-margin stopping (`ClockGate`) <-> Riemannian-gradient residual / Adaptive-K settling and hard-absorption HALT

**(a) Bare operator / invariant / obstruction.**

- State update with a fixed retrieved target `v`: `s_{t+1} = ρ s_t + (1−ρ) v`, `ρ=0.625` in the `GPU_STRIKE2` ClockGate; logit increments shrink geometrically by `ρ` per step. For top margin `d_i` and maximum rival `d_max`, the maximum further closing by any rival is `(max d − d_i) · ρ/(1−ρ)`. Stopping is **certified** if current margin exceeds this bound plus `1e-9` slack, because then no future update can change `argmax`.
- The L2 certificate uses twice the state-increment norm times the same geometric factor; looser, still 0 flips.
- The empirical rules (HALT learned freeze classifier; residual rule freeze when state change `<=0.5`) have no invariance certificate.
- On `S^2`, SpinorFlow's D'Alembert equilibrium penalty is `L_eq = λ_eq( ||s × h_eff||^2 + μ^{-1}||v||^2 )`. Exact identity (verified `1.3e-15`): `||s × h||^2 = ||h||^2 − (s·h)^2 = ||(I − ss^T)h||^2`, i.e. the squared Riemannian gradient norm plus a kinetic term. Adaptive-`K` exits when the trajectory settles at `k* < K`; no flip guarantee is given.

**(b) Exact source A <-> target B isomorphism.**

- **Source A (`GPU_STRIKE2` synthetic TRIAD-GAUGE, `71680` steps):** ClockGate `0/71680` flips and `60.496%` active steps saved (PASS); L2 `0/71680` flips and `20.939%` saved; HALT `11472/71680` flips and `50.121%` saved; residual `65992/71680` flips and `77.577%` saved.
- **Source A real-LLM (`GPU_STRIKE3`, Qwen2.5-1.5B, 512 calibration + 512 test positions):** oracle `0/512` flips and `0%` saved; strict calibration `0/512` flips and `0%` saved; residual `5/512` flips and `0.104632%` saved; entropy `8/512` flips and `3.515625%` saved. Receipt: "Only the hindsight oracle certifies." Thus the contraction-margin certificate is sound but vacuous on this real model at this probe budget: it never fires early enough to skip blocks.
- **Target B (SpinorFlow / slrn / SiliForge):** SpinorFlow's residual `||s×h||` is exactly the quantity bounding further movement of the sphere state; its Adaptive-`K` gives `1.24×–1.51×` CUDA-Graph decode speedups but no flip guarantee. slrn's HALT without hard absorption flips `98%` of answers (Exp 5). SiliForge's guarded exit is the same operator in integer sensor units: `s_{t+1}=s_t/2+256(m+2k_t)`, `E = 510(ε_Q + 2 ε_KV)`, tail `τ = d(4^r−1)/(3·4^r)`, guarded exit requires `Δ > 2(E+τ)`, with exact retries: naive flips `4732/30720` (`15.404%`) vs guarded `0/30720`; ABCD naive `998/1920` (`51.979%`) vs guarded `0`; guarded early `1282`, full-depth `51`, retries `587`; modelled traffic ratio `2.985303×`, product floor `1.529596×`, cold replay `1.829813×` (`BRAID_INTERFERENCE_REPORT.md`, `ASTRA_LOCAL48_ULTRA_RECEIPT.md`). The guarded engine preserves the exact decision-set semantics, but the bounds require reference projections, so the cost of probes/retries is not free.
- Exact operator conclusion: certified stopping = sufficient condition on a contraction modulus times a state/score error bound. The real-LLM 0% obstruction is not a proof bug; it is the gap between a global contraction/margin schedule and the actual layerwise residual dynamics of a 28-block transformer. SpinorFlow's Adam/Adaptive-K and slrn HALT sit on the uncertified side of the same dichotomy.

**(c) Anti-smuggling audit.**

- Low-synergy trap: calling SpinorFlow's `L_eq` a "physics regularizer" or ClockGate "energy" adds no content. The exact object is a squared gradient norm / contraction bound; all claims use those.
- Rejected claim: "synthetic 60.5% savings transfers to real LLM". The real measurement is the direct counterexample (`0%` saved for certified rules). The correct conclusion is to separate (i) soundness of the certificate, (ii) emptiness/vacuity of the certificate on real dynamics, and (iii) flip rate of heuristics.
- The SiliForge `E=510(ε_Q+2ε_KV)` is a worst-case Lipschitz bound with `L_Q=1`, `L_KV=2`, `ρ=1/2`, `T=8`; it is not a claim of measured layerwise Lipschitz constants. The hidden assumption is that the reference-projection probes are available and the bound is valid per prompt.

**(d) One unchanged falsifiable test + exact kill gate.**

- **Test:** Instrument the real Qwen2.5-1.5B and Dory-2.0-4B forward passes to compute, per exit depth `k`, the exact blockwise contraction factor `ρ_k` (max singular value of the residual/state transition on the observed trajectory) and the exact state/logit error bound from the last update. Apply the certificate `margin > bound` at every block. Record certified early-exit rate and flips on the same 512 calibration + 512 test positions. Separately test SiliForge's guarded rule with exact retry accounting on real prompts. Prediction: certified rules either fire on a genuinely contractive subset with 0 flips or remain near 0%; empirical rules flip whenever they save meaningfully.
- **Kill gate:** Any flip under a certified rule kills its soundness. If analytic per-layer certificates save `<10%` of steps at 0 flips on 512 held-out positions (or `0%` again), kill the margin-certificate line for this model and report the obstruction; do not replace it with a heuristic and claim certification. If a heuristic saves `>10%` but flips any answer, it is rejected.

---

### C4. Restricted witness family vs global kernel minimum: `4x10` non-cofactor weight-19 logical <-> cofactor ceilings and exact qLDPC distance (`[[990,110,22]]`, Break-65/150)

**(a) Bare operator / invariant / obstruction.**

- For a CSS code over `R = F_2[t]/(t^P−1)`, `d_Z = min{ |v| : H_X v = 0, v ∉ rowspace(H_Z) }` and sym. for `d_X`.
- Cofactor (Cramer) vectors `u_J` for `|J| = m+1` columns of a rank-`r` minor `Δ` lie in `ker H` and have weight `<= Γ_J(S) = Σ_{j∈J} perm(S[:, J−j])` (MacKay–Davey / Smarandache–Vontobel; Lean core `V23.cramer_3x4` over `Lean.Grind.CommRing`). This is a **restricted subspace** (the minimal syzygy space of the shortened matrix), not the whole kernel.
- For the pair-deleted `4x10` row-weight-8 support, `Γ_J` ceiling is `40` (`V23.ceiling_4x10`), versus `24` for all-ones `J_{3x8}` (`V23.wall_3x8`). Among all `1331` row-weight-8 `4x10` supports, `40` is the maximum and attained once; `4x11` (166,289 supports) tops out at `24`; `P=127` has least cofactor weight `36` in both sectors (`V23` report §2).
- Exact counterexample to the cofactor-as-distance proxy (`V25`): at `P=61`, `4x10` code has `n=610`, `k=122`, ranks `244/244`, row weight `8`; cofactor ceiling `24`, but a weight-19 `Z`-logical `v` exists, spanning all 10 blocks with block exponents `0:{46}`, `1:{17,43}`, `2:{47}`, `3:{24,33,50,54}`, `4:{4,48}`, `5:{16}`, `6:{27,31}`, `7:{41}`, `8:{54}`, `9:{8,12,33,37}`. `H_X v = 0`; a weight-99 cycle `x` of `H_Z` (lightest odd-overlap nullspace basis vector) meets `v` in 3 coordinates, so `d_Z <= 19 < 24`. The Lean certificate (`Dist.Witness61`, `decide +kernel`) certifies `v_cycle`, `x_cycle`, `odd_overlap`, `css`; independent Python recheck 17/17. The block-count profile is `5→24`, `6→23`, `7→21`, `10→19` at `P=61`. Why: for `|S|<=4` blocks, rank-deficient cyclotomic components at `P=61` are `F_2` and `F_{2^60}`, forcing nonzero block weight `>= P`; any light word needs `>=5` blocks, and expanding `5→10` blocks grows the kernel dimension from `P=61` to `6P=366`, permitting sparse multi-block cancellations. At `P=127`, 5-block and 6-block searches find `36`, but 7-block (`118`, 6000 iters) and full (`88`, 19,805 iters) are too weak; `d>=25` is NOT established.

**(b) Exact source A <-> target B isomorphism.**

- **Source A:** `4x10` pair-deleted monomial CSS family and the `P=61` / `P=127` distance obstruction.
- **Target B:** qLDPC challenge submissions and score ceilings:
  - `[[990,110,22]]` w=6 pair-partition CPM CSS (`unitaryfoundation/qldpc-challenge#18511`, commit `5277695b4dec896cae953d42b5e6d46db9ff13f5`, PR open): `n=990`, `k=110`, `rank X=rank Z=440`, `d_X=d_Z=22` exact (weight-22 witnesses both sides), `kd²/n = 484/9 = 53.77778` (`NANO_SUBMIT_UNITARY_990_RECEIPT.md`).
  - Break-65: `[[6660,740,25]]` w=6, score `625/9 = 69.44444`; Break-150: `[[6448,1616,26]]` w=8, score `5252/31 = 169.41935`; longer cyclic products: `[[329672,1568,132]]` w=6 score `69696/841 = 82.87277` and `[[887112,2738,236]]` w=8 score `13924/81 = 171.90123` (`QLDPC_RECTANGULAR_BREAKTHROUGH.md`).
  - The W6 family formula: `n=18P`, `k=2P`, `w=6`, exact score `484/9` at `P=55` and `529/9` at `P=84..88`; W8 family `n=8P`, `k=2P+4`, `w=8`, exact score `144 + 288/P` (`144+288/189` at `P=189` etc.); `D^2=I` exchanges X/Z so `d_X=d_Z` (`CLOUD37_ULTRA_QLDPC_EXACT_SPECS.md`).
  - Structural rank/spectral mechanism: for cyclic `3x8` w=8 pairs, a largest minor `Δ` over `R` gives `ker`/`coker` equivalence; projecting onto columns outside `J` forces `(Δ R)^{8−r}` to need at least `8−r >= 5` generators over a principal ideal domain, contradicting a three-generator module, so `d<=24` in every cyclic three-by-eight monomial pair (`QLDPC_RECTANGULAR_BREAKTHROUGH.md`). For the four-parameter w=6 family, the quotient algebra is `F_2[t]/(t^P−1)` modulo a quintic of root order 31; rank loss occurs precisely when `31 | P` and shifted parameters are proportional, explaining exceptional periods `31,62,93,124` and why the generic score is `529/9`, with `P=155` attaining `16928/279`.
- Exact isomorphism/obstruction: both are "a local certificate/witness family gives an upper bound; the true distance is a minimum over the entire kernel; enlarging the allowed support (rows/columns) can strictly lower the weight." The `[[990,110,22]]` exactness is valid only because of exhaustive distance exclusion + witnesses, not because a cofactor-family ceiling equals 22. Similarly, a `P=127` cofactor ceiling of `36` cannot prove `d>=25`; a non-cofactor word of weight `<25` would kill that escape.

**(c) Anti-smuggling audit.**

- "Spectral gap" in the parity-check context is exact rank of cyclotomic factors / module generators, not a physical energy gap. The `rank defect` mechanism uses polynomial factor `y^5+y^4+y^3+y+1` of order 31, not a vague "spectral gap".
- Reject the claim "cofactor ceiling = distance". The exact counterexample at `P=61` is weight `19 < 24`; no citation of the ceiling as a lower bound is allowed.
- Reject "w=8 has a fundamental d<=24 law": the 24 wall is a property of the cyclic three-by-eight monomial structure and support; the support-level escape at `4x10` has ceiling 40, while actual distance can still be lower. The exactness of `[[990,110,22]]` is `d=22` from exhaustive search/witnesses, not a general support ceiling.

**(d) One unchanged falsifiable test + exact kill gate.**

- **Test:** For the `P=127` pair-deleted `4x10` code (`n=1270,k=254`, ranks `508/508`, row weight 8), run a collision-ISD (Stern/Dumer) or Brouwer–Zimmermann exact lower-bound computation on the full code, plus 6..10-block structured syzygy search over `GF(2)[t]`; also test whether the weight-19 `P=61` word lifts to a P-independent 6..10-block identity. For `[[990,110,22]]`, independently re-run the exhaustive distance search with the published witness pairs and check `H_X H_Z^T=0`, ranks 440/440, and no weight `<22` logical.
- **Kill gate:** Any non-cofactor logical of weight `<=24` at `P=127` kills the `P=127` escape (and confirms the cofactor proxy fails there too). If a 6-block syzygy identity produces weight `<25` for all `P`, kill the hope that this family can reach `d>=25`; conversely a complete exact lower bound `d>=25` plus the weight-36 witness certifies the escape. For `[[990,110,22]]`, any logical of weight `<22` kills the submitted distance; any mismatch in ranks/weights kills the certificate.

---

### C5. Laver tables and 2-adic inverse limit <-> finite-precision dyadic / prefix-consistent quantization codes

**(a) Bare operator / invariant / obstruction.**

- Classical Laver table `A_m` on `{0,...,2^m−1}` (with `0` representing `2^m`) is the unique left-distributive algebra satisfying `a * 1 = a + 1 (mod 2^m)` and `2^m * b = b`, i.e. `a*(b*c) = (a*b)*(a*c)`. The reductions `π_m : A_{m+1} -> A_m`, `x ↦ x mod 2^m`, are surjective homomorphisms. The inverse limit `L = lim← A_m` has underlying set `Z_2` with one left-distributive binary operation `*`.
- Partial `V27` Lean (`Init`-only, `Row.lean`, `Table.lean` as of cutoff) defines:
  - `row M z j` in complement form (`rowAux` fuelled recursion), `Ord M z o := ∀ j, row M z j = 0 ↔ 2^o ∣ j+1` (all zeros exactly at multiples of `2^o`), `Good m := ∀ z < 2^m, ∃ o ≤ m, Ord (2^m) z o`.
  - Proved in `Row.lean`: `good_all : ∀ m, Good m` (every row has an exact power-of-two period `2^o` with `o<=m`), `row_widen` (rows are independent of ambient width), `row_reduce` (width reduction), `row_periodic`, `row_full M j = M−1−j` for `j<M`.
  - `Table.lean` defines `dot z w = row (2^z) z (2^z−1−w mod 2^z)` and proves `dot_le`, `dot_zero`, `zero_dot`, `dot_neg_one`, `dot_assoc : dot (dot z w) u = dot z (dot w u)`, `dot_mod : dot z w % 2^m = dot (z % 2^m) w`, and `laverMul m a b ...` with `laverMul_leftDistrib`, `laverMul_reduce : laverMul (m+1) a b % 2^m = laverMul m (a%2^m) (b%2^m)`, `laverMul_one`, `laverMul_zero_left/right`.
  - `IsOrd.unique` proves the period exponent is unique; `IsOrd.congr` proves `dot z w` depends only on `w mod 2^o` where `2^o` is the period of `z`; together with `dot_mod`, `dot` is 2-adically compatible in both arguments (a 1-Lipschitz triangular / T-function on `Z_2`).
- **State at cutoff:** `Table.lean` has build errors at line 167 (`rewrite` of `dot z (dot (v-1) z)`), line 191 (`z % 2^(m+0)`), and lines 293–296 and 302 (`omega`); no report generated. The prompt's claimed idempotent-coding construction is therefore **not yet audited as proven**. Only the above partially compiled statements and the prompt are evidence.

**(b) Exact source A <-> target B isomorphism.**

- **Source A:** compatible inverse system `A_m` with mod-`2^m` homomorphisms; exact period is a power of two; the limit is `Z_2`. `dot_mod` and `laverMul_reduce` say that truncation at precision `m` commutes with the operation: `f(x mod 2^m) = f(x) mod 2^m` for left multiplication.
- **Target B:** prefix-consistent dyadic / 2-adic quantization codes. A quantization code `c_m : X -> Z/2^mZ` with reconstruction `q_m(x) = c_m(x)/2^m` is prefix-consistent iff `c_{m+1}(x) mod 2^m = c_m(x mod 2^m)` for all `x,m`. This is exactly an element of the inverse limit of finite residue rings, equivalently a 2-adic integer-valued function whose lower `m` bits are determined by the lower `m` input bits (a 1-Lipschitz map with respect to the 2-adic metric, or a triangular T-function). Bit-plane packing (4-bit code + 2-bit residual, or signed Hadamard/rotation mode bits) is compatible only if truncating high bits never changes low bits; `dot`'s exact period and `dot_mod` provide a concrete certified instance of such a compatible operation. The dyadic scale/level hierarchy in LUT-4 (14-bit half scale shifted right one bit in a 16-bit header) is a finite-precision approximation to the same residue-ring filtration; any code that changes low-bit codes when precision increases violates prefix consistency and creates truncation drift.

**(c) Anti-smuggling audit.**

- The exact shared operator is **compatibility of a projective system / 1-Lipschitz triangular map on `Z_2`**, not "Laver tables are neural networks" or "Laver operation optimizes quantization". The Laver operation is a specific left-distributive operation; the transferable part is the mod-`2^m` commutativity and exact period.
- Reject the tempting claim "2-adic left-distributivity explains quantization error magnitude". No such numerical claim is supported; what is supported is a statement about truncation consistency: if a code violates `f(x mod 2^m) = f(x) mod 2^m`, high-precision refinement changes low bits, so no 2-adic limit exists.
- `V27` build failure must not be hidden: the claimed inverse-limit idempotent / second-order arithmetic result is **in progress**, not established at cutoff.

**(d) One unchanged falsifiable test + exact kill gate.**

- **Test:** For any candidate dyadic quantization code `c` (including a Laver-derived code from the V27 definitions and the LUT-4/NF4/RVQ packet codes), check the exact compatibility identity for all `x` in a concrete window and all `m=1..6`: `c_{m+1}(x) mod 2^m == c_m(x mod 2^m)`. For the Laver operation itself, check `dot z w % 2^m = dot (z % 2^m) w` and `laverMul (m+1) a b % 2^m = laverMul m (a%2^m) (b%2^m)` by execution of `Row.lean`/`Table.lean` (once build is fixed) and by independent Python. Also check whether truncating a packed LUT-4 packet to `m` bits leaves the lower-bit dequantized value unchanged.
- **Kill gate:** Any `(x,m)` where refinement changes the lower `m` bits kills prefix consistency for that code. If a claimed quantization code is offered as a 2-adic/compatible code but fails this identity, reject it. If the Laver Lean package cannot prove `dot_mod`/`laverMul_reduce` with a clean build (`lake build --wfail` + `leanchecker --fresh`), reject the claimed formal theorem until repaired.

---

### C6. Segre-Tangent rank jump (`σ_2 ∪ Tan`, tensor rank 3 at flattening rank 2) <-> boundary-rank / ill-posedness in LoRA and tensor-decomposed weights

**(a) Bare operator / invariant / obstruction.**

- Let `W = e_1⊗e_0⊗e_0 + e_0⊗e_1⊗e_0 + e_0⊗e_0⊗e_1 ∈ F_2^{2×2×2}`. Its mode-1/2/3 flattening ranks are all `(2,2,2)`, yet its tensor rank is `3` (not a sum of ≤2 rank-one tensors). It lies in the **tangent space** to the rank-≤2 Segre variety `σ_2`: `(1,0)^3 + (3,2)⊗(1,2)⊗(1,2) ≡ 2W (mod 4)` is an unrestricted `Δ=2` half-sum, and the exhaustive census says reachable halves are `σ_2 ∪ Tan(σ_2)` (`190+136−82=244/256`); the 12 missed tensors are rank 3 and non-tangent.
- Matrix analogue: the tangent space to the determinantal variety `{rank <= r}` at `W_0 = U V^T` is `{U A^T + B V^T}`; elements of this tangent space can have rank `r+1` (for `r=1`, a rank-1 base plus a rank-1 tangent update reaches rank 2). First-order rank diagnostics therefore understate the rank of a finite update.

**(b) Exact source A <-> target B isomorphism.**

- **Source A:** V26/V28 tensor-lifting classification: `μ_i=2` and `σ_2 ∪ Tan` are the exact reachable set for unrestricted `Δ=2` in `2×2×2`; the coset criterion `b + im J_D` meeting `σ_2 ∪ Tan` (not `σ_2` alone) is required. This is why `optf444` with `μ=(2,2,2)` cannot be excluded by flattening ranks alone.
- **Target B:** LoRA / low-rank adapters and tensor-decomposed weights: `W = W_0 + B A` (`rank B, A <= r`). If `W_0` has rank `r_0`, the standard "rank budget = r_0 + r" is loose; more importantly, the first-order tangent space at `W_0` includes directions that cross to higher rank. A low-rank adapter can therefore produce a weight whose actual rank jumps at the boundary, and a diagnostic based on flattening/tangent rank can accept an adapter that is not low-rank in the exact sense. For 3-way factorized projections (`Σ u_k⊗v_k⊗w_k`), `W` above is an explicit rank-3 tensor with all flattenings rank 2, so any compression scheme using only flattening ranks to bound tensor rank is unsound. This also connects to V19's additive-LoRA vs reductive-pruning reachability non-containment and V15's rigidity/prestress boundary.

**(c) Anti-smuggling audit.**

- "Tangent space" is the algebraic Zariski tangent space, not a gradient heuristic. The statement is checked by the explicit tensor `W` and the exhaustive 244/256 census. The matrix and tensor cases differ in maximum rank jump (matrix `r -> r+1`; 2×2×2 tensor `2 -> 3`), and both are stated separately.
- Reject the claim "flattening rank = tensor rank" (W-state counterexample) and "tangent-space membership = membership in the variety" (W is tangent but tensor rank 3). For matrices, the analogous tangent direction does leave rank-≤r, so the "boundary rank" warning is exact, not a metaphor.
- Do not claim that quantization/LoRA errors are literally rank-one tensors; the exact common operator is rank-stratum geometry (determinantal/Segre varieties and their tangent spaces).

**(d) One unchanged falsifiable test + exact kill gate.**

- **Test:** (i) In `2×2×2` over `Z/4Z`, enumerate all `2^16=65536` integer tensors? More precisely enumerate all pairs `x_1,x_2` with `x_1+x_2 ≡ 0 (mod 2)` and compute reachable halves; verify count `244/256` and that `W` is reachable as a half while not a sum of ≤2 rank-one tensors. (ii) For a rank-1 matrix `W_0 = u v^T` and rank-1 update `B A` chosen with `B ⟂ u` (tangent direction), verify `rank(W_0+B A)=2` while the tangent/first-order rank diagnostic at `W_0` says rank ≤1. (iii) In a real LoRA test on Dory/Qwen attention projections, compare tangent-aligned rank-1 updates vs random rank-1 updates for rank jump and output error; verify whether a flattening-rank-only pruning rule accepts any rejected update.
- **Kill gate:** Any counterexample to `rk_flatten_i(E) <= Δ` kills C1; any extraction of a rank-2 decomposition of the W-state kills C6's tensor claim; any tangent-space membership test that predicts rank ≤2 for `W` is invalid. For LoRA, if all tangent-aligned rank-r updates remain inside rank ≤r on real matrices (no boundary jump), retire the LoRA part of the transfer as non-occurring (while keeping the tensor counterexample).

---

### C7. Heavy-tail spectral effective rank vs variance-collapse separation (`W_mem` 37.2x, PR vs r99)

**(a) Bare operator / invariant / obstruction.**

- For a covariance/gram matrix `C = Σ_i λ_i u_i u_i^T` with `λ_i >= 0`, `d` dimensions:
  - participation ratio `PR = (Σ_i λ_i)^2 / (d Σ_i λ_i^2) ∈ [1,d]`;
  - 99% energy rank `r_99 = min{ r : Σ_{i<=r} λ_i >= 0.99 Σ_i λ_i }`.
  - `PR` is dominated by the top few eigenvalues; `r_99` counts cumulative tail energy. They are not monotone functions of each other in general.
- For a contractive K-step map with Lyapunov/residual contraction `λ_L < 0`, the state `s^K` collapses onto a slow manifold; after detrending, `Var(s^K) <= L^2 Var(s^0)`. An InfoNCE-trained gate on two streams converges toward inverse-variance weighting `g_d ~ 1/σ_d^2`; thus the measured gate ratio is a variance ratio estimate, not a measure of semantic memory capacity.

**(b) Exact source A <-> target B isomorphism.**

- **Source A (real-LLM `TRIAD-GAUGE`):** Qwen2.5-1.5B final residual, `4096` positions, `d=1536`: uncentred `PR=2.776`, `r_99=894`; centred `PR=20.216`, `r_99=1120`. The spectrum starts `λ_1=13731.30`, `λ_2=4880.35`, `λ_3=2920.32`, `λ_4=2324.61`, `λ_5=2186.63`. Despite tiny PR, the first perfect Procrustes probe count is `N*=1024`; at `N=512` top-5 is `640/640` but top-1 only `627/640`. Shared `W_0` is `640/640` at `N=0`.
- **Source B (SpinorFlow `W_mem`):** Fixed orthonormal `W_0` projection to `S^255`; `1,442` adapter params (`3D+2`) at `D=480`; InfoNCE `τ=0.06`, Wang–Isola cosine alignment `λ_align=2.5`; measured gate weights `g_s0=6.098` vs `g_sK=0.164`, ratio `37.2×`; `100.0%` live `8K–64K` needle recall, `93.8%` unseen paraphrase recall (`+25.0 pp` over `W_0`, `+75.0 pp` over raw `d_s`). The Flash why-peel mechanism says this is consistent with `σ²_s0/σ²_sK`; peer itself reports `λ_L=-0.2263` for its dynamical core. Evidence caveat: the 93.8% paraphrase arm uses only 32 training pairs and peer Guardrail 4 admits overfit at `D=960` (`wd_q=0.04` unscaled gave `75.0%→62.5%` on Challenger, `68.8%→50.0%` on Control B); so the capacity conclusion is thin compared with the 51,186 rational-checked rows in LOCAL43.
- **Target B (ClockGate / zero-shock expansion):** SpinorFlow's `L_eq` residual `||s×h||` and Adaptive-K measure how close the trajectory is to a fixed point, but they do not guarantee argmax invariance; ClockGate's real-LLM result (`0%` certified savings) shows why: the state evolves in a high-dimensional, weakly contractive regime where spectral concentration (`PR` tiny) does not imply low effective rank for exact decisions (`r99=894`, `N*=1024`). Zero-shock expansion (`|ΔL_0|<1e-5`, e.g. `4.77e-7` in E1.2) is a separate statement about the old→new block of the Jacobian being exactly zero, not about the spectrum of the old block.

**(c) Anti-smuggling audit.**

- "Participation ratio 2.776" is not "model lives in 3 dimensions". The exact counterexample is the spectrum itself: the leading squared channel is `59.4%` of squared energy and the first three are `69.6%`, yet `r99=894`. Reject any claim that `PR` bounds probe count, adapter rank, or LoRA rank.
- "37.2× Zeeman vs equilibrium separation" is an inverse-variance ratio under contraction, not evidence of a `37.2×` semantic advantage. Reject the analogy "high InfoNCE weight ratio => better memory"; the controlled test must compare the raw variance ratio and use matched non-semantic low-variance streams.
- "CUDA-Graph Adaptive-K 1.24–1.51× speedup" is a runtime/early-exit measurement on SpinorFlow's own tasks; it does not certify a 0-flip guarantee. Do not cite it as a certified stopping theorem.

**(d) One unchanged falsifiable test + exact kill gate.**

- **Test:** (i) On Qwen2.5-1.5B and Dory-2.0-4B final residuals, compute `PR`, `r_99`, and `d` for every layer; plot first perfect Procrustes `N*` against `PR`, `r_99`, and `d`. Prediction: `N* >= r_99` and `N*` is near `d` (or `r_99` rounded up), while `PR` is off by orders of magnitude; if active probing reduces `N*`, it must be justified by the task-relevant span, not by `PR`. (ii) For `W_mem`, compute raw stream variance ratio `σ²_s0/σ²_sK` and test matched random low-variance streams; a gate trained on a random low-variance stream should reach the same 37.2× without improving needle recall.
- **Kill gate:** If any layer has `N* < r_99` (perfect exact retrieval with fewer probes than the 99% energy rank) or `PR` predicts `N*` within 2× across layers, kill the spectral-rank proxy claim. For `W_mem`, if the 37.2× ratio is not within 2× of the raw variance ratio, or if a random low-variance stream achieves 100% needle recall with the same 1,442-param adapter, kill the variance-collapse explanation / capacity claim and report overfitting.

---

### 2.8 Additional Audited Findings (exact anchors, not promoted to top 7)

- **V23 Erdos `CLOUD17` Sec. 2.4 gap:** the monochromatic-triangle step produces equality of right quotients `g_{i,s'}g_{i,s}^{-1} = g_{j,t'}g_{j,t}^{-1}`, which are terms of `A_j A_j^*`; Lemma 5 needs left self-product `A_j^* A_j = 0`, and the induced map `(t,t') -> (s,s')` is never shown to be a fixed-point-free involution. Exhaustive exact search (`a1_ramsey_probe.py`, `Fraction` arithmetic) tested 210 four-element subsets (slopes ±1, translations 0..4): no counterexample (`4 s`); the 1,820-set pool (slopes ±1,±2) also printed "none" in a prior pass (`139 s`). Theorem A remains a candidate conditional on repairing Sec. 2.4 and Sec. 2.5; Theorem B's constants (`n > d^{7/6}/128`) were checked in Lean, but its structural lemmas were not re-proved.
- **V24 Ramsey & Parity-Deficit:** `R(4,4,4;3) >= 102` (101 vertices = `2×49 + 3` apexes, group order 147, all `C(101,4)=4,082,925` subsets checked, 0 monochromatic); `R(6,6;5) >= 87` (86 = `83+3`, group order 6,806, all `C(86,6)=470,155,077` checked, 0 monochromatic). Cayley exclusions: 11/12 groups dual-implemented (C++ bitset DFS and independent Python); `D21` C++-only (`2^31` inverse-class sets, 6,997,379 nodes, 4 s; Python recheck timed out at 120 s). `R(3,6)` at `n=17`: explicit 42-edge graph with degrees `5^16 4^1` (0 triangles, 0 independent 6-sets); all 256 circulants on `Z17` fail; Parity-Deficit theorem `17×5=85` odd forces non-regularity. Mod-4 rank-deficit lower bound `μ_i >= 2` was first formalized here and generalized in V26.
- **GPU_STRIKE2 metric falsification:** the 70/150 pointwise gate is a metric artifact on near-zero dot-product outputs: worst pointwise `0.00308241` vs relative infinity `1.20934e-06` and per-vector L2 `1.04227e-06`; ordered FP32 reference had 0 bit differences in 75/75 cases. W80 is never the best codec on any of the 40 residual tiles (rank 4 on 1, 5 on 5, 6 on 34); LUT-4 and Mixed-4 split all 40 tile wins 20/20. Scalar-4 sustains `242.444–324.766 GB/s` at B1 vs LUT-4 `163.144–244.198 GB/s` because Scalar-4's 16-entry table is shared-memory resident while LUT-4's polar table is in global memory.
- **LOCAL49 FMM oblique/lifting:** 8 improvements replayed: symmetric 4×4 rank 32 `152→126` integer sums; rank 30 `186→157` with 16 divisions by four; skew rank 22 `214→90→69`, max coefficient `2→1`; rank 20 `341→130→96`; binary 4×4 rank 47 `177→172` (earlier 169/166 remain better); binary 4×4×5 rank 60 `817→232→206`; integer 2×6×8 rank 75 `307→301`; 3×8×8 rank 146 `487→485`; 9×11×11 rank 702 max denominator `256→16`, max numerator `176→16`. `144,000` proposals incl. `44,761` flips; oblique 2×3×3 kept 24 then flips gave 20 terms at divisor 8 (known bound 15 products / 43 sums); 58 fixed oblique formulas each have an even denominator term surviving rescaling; 7 binary maps fail mod 4 incl. both 60-product rectangles; 12 integer controls lifted; 90 Lean theorems. Audit verdict FAIL 5/7 on deliverable hygiene/target-name/staged-log (PR copy fixes 19 asserts; Section D of `UPSTREAM_PR_QUEUE.md` now logs the two staged reader patches).
- **SiliForge `LOCAL48`:** 7-model braid, 42/42 plans fit; 10 seeds × 6 lengths × 32 queries = 1,920 per setting, 16 settings = 30,720; naive flips `4,732/30,720 (15.404%)`, guarded `0/30,720`; ABCD naive `998/1,920 (51.979%)`, guarded `0`; guarded early `1,282`, full-depth `51`, retries `587`; modelled speedup `2.985303×`, product floor `1.529596×`, cold replay `1.829813×`; `25` tests; 32 Lean theorems, zero axioms; PR `Moissanite-Labs/weft-loom#86` open, CI 8/8 pass, CodeQL fixed in `packed.hpp` and `braid.cpp`. Hardware timing/checkpoint quality remain unmeasured.
- **SpinorFlow/Clifford/slrn:** `L_eq` exact identity `||s×h||² = ||(I−ss^T)h||²`; zero-shock `|ΔL_0| < 1e-5` (E1.1 5/5, E1.2 `4.77e-7`); Bessel `ρ`-melt `K_new=0.35K_old`; `S_4×Z_2` `+2` heads `14.55%` vs `+4` heads `12.50%→100.00%` (`L=16/32/64`), `99.99%` at `L=128`, `87.75%–95.95%` at `L=256`, `+4` static `16.28%`; `W_mem` 1,442 params (`3D+2`), `0 B` core bloat, `100.0%` live `8K–64K` needle, `93.8%` paraphrase; `slrn#135` D0-D3 probes and `12/12` D4 seeds / `0` mismatches in `39,960` decisions; `Cl(p,q)` `Spin` double cover and `2^{n-1}` even subalgebra / `n(n-1)/2` rotor DOF (arXiv 2410.00038 is proposal-only N0).

---

## 3. Tangential Aperture (`SOP-28`) — Orthogonal Pillar Transfers

The top-2 active clusters are (1) SM 86 / LLM inference / quantization (`GPU_STRIKE2/3`, `LOCAL48`, `SpinorFlow/slrn`), and (2) pure math / Lean / qLDPC / FMM (`V23–V28`, `LOCAL49`, `LOCAL51`). The following transfers pair those with Dynamical/Spinor/Gauge Physics, Classical Algebra/Combinatorics, Numerical Linear Algebra, and Apple Silicon/UMA.

### T1. SiliForge kurtosis router (`W80`/`SphereMap v4`/`RVQ`) <-> LUT-4 per-group adaptive mode bits and LUT-4 vs NF4 raw-PPL tail

- **Bare operator.** Centered kurtosis `κ = E[(x−μ)^4]/σ^4` triggers a codebook family: `κ <= 40` -> W80 fixed lattice, `40 < κ < 80` -> SphereMap v4 scalar/circular LUT per 64-column group, `κ >= 80` -> residual vector quantization; the router uses exact integer powers/fractions (`SiliForge deliverable/README.md`). LUT-4's packet uses 2 mode bits per 64 weights to choose scalar/polar and signed Walsh rotation, and 14-bit half-scale.
- **Source <-> target.** SiliForge `LOCAL48` synthetic planner has 42/42 plans fit and models `2.9853×` speedup; GPU_STRIKE3 Dory blueprint has 64/65 adaptive wins, 1 NF4 exception (`layers.51.loop_conditioning.adapter_gate.weight`: output error NF4 `0.085495` vs adaptive `0.087539`, cosine NF4 `0.987377` vs adaptive `0.986690`, weight error adaptive `0.077518` vs NF4 `0.086536`). On Qwen, LUT v2 beats NF4 on KL (`0.066448` vs `0.073526`), Top-1 (`89.209` vs `87.646`), Top-5 (`86.582` vs `85.327`), but loses PPL (`8.721425` vs `8.643149`).
- **Anti-smuggling.** Kurtosis is a marginal fourth cumulant, not a guarantee of output error; the exact decision must be measured on input activation second moments (blueprint proxy uses 128 orthogonally mixed normalised token embeddings, not full recurrent decoding). Do not claim `κ` explains all wins.
- **Test + kill gate.** Compute exact rational kurtosis per 64-weight group and per row on all 65 Dory matrices + 12 Qwen attention matrices; route groups by the SiliForge thresholds; compare group output error and full-model PPL/KL against uniform LUT-4 and NF4. Kill gate: if kurtosis-routed groups do not beat or match uniform LUT-4 on the 65-matrix mean output error and on Qwen PPL/KL, reject the router transfer; if the single NF4 exception is not predicted by its kurtosis bin, report the mismatch.

### T2. Oblique projection deletion (FMM, `LOCAL49`) <-> subspace/outlier deletion for low-rank adapters and quantized weights

- **Bare operator.** For vectors `α, β` with `α^T β ≠ 0` and `α_h = 1`, `P = R(I − β α^T/(α^T β))` satisfies `P E = I` and `P β = 0`: a projection that discards direction `β` while preserving `E` exactly. Applied to row/column/inner deletions, it can kill terms that no coordinate deletion removes. `LOCAL49` oblique search at `2×3×3` reduced 102 terms to 97 (coordinate deletion 109; oblique 24 then flips 20 at divisor 8; known bound 15 products/43 sums). All 58 fixed oblique formulas have a term whose even denominator survives factor rescaling (`dx=ny` parity contradiction), which rules out direct binary reduction; 7 binary maps fail mod 4, including both 60-product rectangles; 12 integer controls lifted exactly.
- **Source <-> target.** LoRA/quantization: instead of orthogonal truncation of a rank-1 direction (which changes the retained output), use an oblique projection `P` with `P E = I`, `P β=0` to remove an outlier channel from an adapter or weight block while preserving the retained subspace exactly. This is the exact linear-algebra operator behind the `2x3x3` term reduction.
- **Anti-smuggling.** The FMM term "oblique deletion" is not "drop the smallest singular value"; the property `P E = I` is the exact preservation condition. Do not claim the 2x3x3 term bound implies a general rank lower bound; V23 report says no general rank lower bound follows.
- **Test + kill gate.** On a Dory/Qwen LoRA adapter `B A` (or a 64-weight quantized block), choose an outlier direction `β`, form `P = R(I − β α^T/(α^T β))` with `P E = I`, apply to the update and/or weight, and measure exact output on retained inputs and rank drop. Kill gate: any change `>1e-6` in the retained-subspace output (exact identity failure) or failure to reduce rank by 1 kills the transfer; if the resulting weight error/PPL worsens vs orthogonal truncation, report negative.

### T3. SpinorFlow `S^2/S^3` LLG + BAOAB, Hopf lift and `SO(4)` non-Abelian percolation <-> Clifford spinor gauge invariants and SM 86/Apple Silicon kernels

- **Bare operator.** State on `S^2`/`S^3`; `L_eq = λ(||s×h||^2 + μ^{-1}||v||^2)` with `||s×h||^2 = ||grad_{S^2}E||^2`; zero-shock expansion via block-triangular Jacobian (`J = [[A,0],[B,C]]`, old←new block exactly zero, `|ΔL_0| < 1e-5`; E1.1 5/5 pass; E1.2 `4.77e-7`); one-way active channels make incoming `O(1)` and outgoing `0`; Bessel `ρ`-melt `K_new=0.35 K_old`; Hopf lift `S²→S³` preserves `D_4` equivariance (`shock_v5=0.60 pp`, `1,599p→5,067p`, zero-shot `7×7` Top-1 `24.00%` vs `20.29%`, `5×5` PUCT `100.0%` vs `75.0%`); `S_4×Z_2` order 48 has 10 irreps dims `1,1,1,1,2,2,3,3,3,3`; `+2` `SO(4)` heads stay `14.55%` while `+4` jump `12.50%→100.00%` (`L=16/32/64`), `99.99%` at `L=128`, `87.75%–95.95%` at `L=256`, `+4` static `16.28%`. Clifford `Cl(p,q)` spinors: `Spin(p,q)` double covers `SO(p,q)`, rotor `v' = R v R~`, even subalgebra dimension `2^{n−1}`, rotation DOF `n(n−1)/2` (`FLASH_WHYPEEL_SLRN_CLIFFORD_TRIAD.md`).
- **Source <-> target.** The gauge frame `W_0` on `S^255` and the Clifford rotor representation are both orthogonal actions; `O(d)` gauge alignment is the same orthogonal-procrustes problem as C2. On SM 86 / Apple Silicon, the kernel-level transfer is to put the fixed orthonormal projection and LUT tables in shared/threadgroup memory and preserve orbifold/rotation equivariance exactly.
- **Anti-smuggling.** The `+2` vs `+4` `S_4×Z_2` result is an empirical optimization regularity (T1) in the Flash peel, not a proved capacity theorem; the missing control is `+2` heads with the peer's Differential-LR Birth Schedule (if it groks, "percolation" is Trap-5 LR starvation). Do not claim a proved group-theoretic threshold.
- **Test + kill gate.** Run the missing control: `+2` `SO(4)` heads with Differential-LR Birth Schedule (`lr_new=lr_peak`, old `0.35 lr_peak`) vs `+4`; kill the "percolation threshold" claim if `+2` reaches `>=99%` at `L=16/32/64`. Implement a Clifford rotor frame update on `S^3`/`S^255` and verify exact orthogonality and invariance under `Spin(p,q)` double cover; kill if it cannot represent the same `O(d)` action or loses equivariance.

### T4. Apple Silicon M1 Max UMA / Metal <-> SM 86 kernel and Dory/Qwen memory plans

- **Bare operator.** Unified memory (CPU/GPU share 52 GiB budget on M1 Max vs RTX 3080 laptop 7.2 GiB) and threadgroup/shared memory vs global memory latency. In `LOCAL48 footprints.csv`, all 42 plans fit; at 4096/16384/65536 tokens, Qwen4-35B-A3B needs `17.778/18.033/19.054 GiB` on M1 Max (vs `7.193/7.199/7.178 GiB` on RTX 3080 because RTX keeps 62/60/49 hot experts per layer); Dory-8B needs `4.671/5.445/8.545 GiB` on M1 Max vs `4.671/5.445/7.196 GiB` on RTX. The M1 Max hardware target in the Wave-3 directive is `400 GB/s` at `B=1,2,4,8,16` with `powermetrics` mJ/vector and 32-bank XOR/coprime swizzle checks (`NANO_M1_MAX_PINGPONG_WAVE3_RECEIPT.md`).
- **Source <-> target.** The SM 86 finding that `LUT-4`'s polar table in global memory is lookup-latency-bound (Scalar-4 sustains `242.444–324.766 GB/s` vs LUT-4 `163.144–244.198 GB/s` at B1 in `GPU_STRIKE3`; `GPU_STRIKE2` Why-Peel T2 explicitly names moving the weight-side codebook into registers/shared memory) maps directly to Metal threadgroup memory on Apple7 and UMA. `Dory-8B` fits M1 Max at all three context lengths; Qwen4 at 65,536 needs 19.05 GiB, still under 52 GiB. The shared `W_0` canonical frame is an especially cheap fit for UMA zero-copy cartridge swap (`weft-loom#83/#82/#80`).
- **Anti-smuggling.** `32-bank XOR/coprime swizzle` is an exact shared-memory bank conflict operator; do not claim Apple7 has the same bank count/latency as SM 86 without measuring. Metal FP16 table semantics vs CUDA FP32 accumulation can differ; do not claim bit-exact cross-platform parity (`UNLOCK_FRONTIER.md` BR-4 warns Metal FP16 LUT != Triton FP32 LUT).
- **Test + kill gate.** On M1 Max, run `kernels#67` `sphere.metal` parity vs CPU reference, bandwidth at `B=1,2,4,8,16` vs 400 GB/s, `powermetrics` mJ/vector, and 32-bank XOR/coprime swizzle test; run `weft-loom#85` threadgroup-reused 4-bit W80/LUT-4 Metal GEMV/GEMM at `4096×4096`, `4096×11008`, `11008×4096` (`B=1,4,16`) vs MLX baselines. Kill gate: any parity mismatch, bank-conflict degradation >5%, or Metal LUT-4 failing to beat MLX FP16/baseline at B=1 while SM 86 wins; if so, report hardware asymmetry and do not port the claim.

---

## 4. Top 3 Rejected / False Analogies (Law-4/Law-5 Filtering)

### R1. "Low participation ratio `PR=2.776` means the residual is 3-dimensional, so `N*≈3` probes or shared `W_0` is unnecessary"

- **Why it sounds right:** PR is an effective dimension and `2.776 << 1536`.
- **Exact counterexample:** `gauge.json` Qwen2.5-1.5B final residual: `d=1536`, `PR=2.776`, `r99=894`, `λ1=13731.30`, `λ2=4880.35`, `λ3=2920.32`, ..., first perfect tested probe count `N*=1024`; `N=512` has top-1 `627/640` despite top-5 `640/640`; shared `W_0` needs `N=0` only because it supplies the frame a priori. Centered spectrum has `PR=20.216`, `r99=1120`, not 2.776. Procrustes identifiability requires `rank(A^T B)=d`, not high spectral energy in a few directions.
- **Kill gate:** any layer where `N* < r99` achieves perfect top-1 on unseen keys would refute the rank/energy picture; conversely `PR` within 2× of `N*` across layers would rescue it. Current data kills the `PR -> N*` analogy.

### R2. "Cofactor/Cramer ceiling equals the code distance (so `d<=24` at P=61 or `d>=25` at P=127 from cofactor min 36)"

- **Why it sounds right:** Cofactor vectors are explicit kernel elements and often give the best construction.
- **Exact counterexample:** V25 `4x10` at `P=61`: cofactor ceiling `24`, yet a Lean-certified non-cofactor `Z` logical `v` has weight `19`, spans all 10 blocks (block weights `{1,2,1,4,2,1,2,1,1,4}`), `H_X v=0`, and odd overlap `3` with a weight-99 `H_Z` cycle. Block-profile minima `5:24, 6:23, 7:21, 10:19`. At `P=127`, the 5-block/6-block min 36 does not bound 7..10-block words; `d>=25` is unproved.
- **Kill gate:** any weight `<25` non-cofactor logical at `P=127` kills the cofactor escape; any proof that 5-block minimum controls all blocks would rescue it (already false at P=61).

### R3. "Flattening rank (or tangent-space membership) equals tensor rank / rank after a low-rank update"

- **Why it sounds right:** Flattening ranks are cheap, invariant, and equal tensor rank on simple tensors.
- **Exact counterexample:** `W = e_1⊗e_0⊗e_0 + e_0⊗e_1⊗e_0 + e_0⊗e_0⊗e_1` has `(rk flatten_1, rk flatten_2, rk flatten_3) = (2,2,2)` but tensor rank 3; `(1,0)^3 + (3,2)⊗(1,2)⊗(1,2) ≡ 2W (mod 4)`, so `W` is in the tangent space of `σ_2` and reachable as a Δ=2 half, yet not in `σ_2`. The 2×2×2 census: `244/256` reachable, `12` rank-3 non-tangent tensors missed. In matrices, at rank-1 `W_0=uv^T`, a tangent update `B A` with `B ⟂ u` produces rank 2.
- **Kill gate:** a rank-2 decomposition of `W` or any tensor with flattening rank ≤2 but rank >2 would kill the equivalence; exhaustive census confirms none of the 12 missed is tangent.

### Additional filtered items (not counted in top 3)

- **"37.2× gate ratio proves semantic memory capacity."** Rejected: it is consistent with inverse-variance weighting under contraction (`λ_L=-0.2263`), `Var(s^K) <= L² Var(s^0)`; paraphrase recall `93.8%` was fit on 32 pairs and fails to scale at `D=960` with unscaled `wd_q`. Test raw variance ratio and random low-variance stream; kill if ratio does not match.
- **"Even-factor restriction is necessary for the flattening-rank bound."** Rejected by V26: the unrestricted theorem uses arbitrary rank-one `x_s`; only tensor rank needs the even-factor restriction (W-state).
- **"Oblique FMM schedules can be reduced modulo 2 by rescaling factors."** Rejected by LOCAL49: 58 fixed oblique formulas each have a term with odd numerator and even denominator; `dx = ny` is even = odd, impossible. 7 binary maps fail mod 4, including both 60-product rectangles.
- **"Synthetic ClockGate 60.5% savings transfers to real LLM."** Rejected by GPU_STRIKE3 real run: oracle/calibrated `0%` saved, residual `0.105%` with 5 flips, entropy `3.516%` with 8 flips.

---

## 5. Top 5 Immediate High-Impact Next Strikes (EV/cost Ranked)

### S1. Next Pure-Math / Lean Strike (`Opus Wave 29`) — prove or refute the general `Δ=2` reachable-set theorem `Δ=2 ⇔ σ_2 ∪ Tan`

- **Exact target:** For arbitrary dimensions `a,b,c >= 2` and arbitrary integer rank-one tensors `x_1,x_2` with `x_1+x_2 = 2E`, prove in Init-only Lean 4.37.1 that `E mod 2 ∈ σ_2 ∪ Tan(σ_2)` where `σ_2 = {Σ_{i=1}^2 u_i⊗v_i⊗w_i}` and `Tan` is its Zariski tangent set; or find an explicit counterexample in `2×2×3`/`3×3×3`. In `2×2×2` the exhaustive count is already `190+136−82 = 244/256`, with the 12 missed tensors rank-3 non-tangent (`small_cases.py`, V26 report §1).
- **Why highest EV:** It upgrades V26's N2 observation to a general theorem, sharpens the exact `R+2` criterion for `47→49` (`optf444` has `μ=(2,2,2)` and cannot be excluded by flattening ranks alone), and gives a Lean-checkable certificate for future tensor-lifting work.
- **Concrete deliverable:** `lean/Mod4Lifting/Delta2.lean` with `lake build --wfail`, `leanchecker --fresh`, zero `sorry`/custom axioms, plus exhaustive `2×2×3` and `3×3×3` enumeration scripts in Python/C++ with 3-mode identical output. Deliverable also checks whether the 12 rank-3 non-tangent tensors are the only obstruction and whether `σ_2 ∪ Tan` is closed under basis changes.
- **Kill gate:** Any `E ∉ σ_2 ∪ Tan` reachable by `x_1+x_2=2E` in `2×2×3` or `3×3×3` kills the general isomorphism (record exact counterexample); any Lean theorem depending on non-standard axiom/`sorry` rejected.

### S2. Next Real-Silicon GPU Strike (`GPU_STRIKE4/5`) — Dory-2.0-4B-SphereMap-v4-LUT4 kernel + real-LLM ClockGate + raw-PPL tail

- **Kernel upgrade (SM 86):**
  1. Move the 256-entry polar pair table out of global memory into `__constant__`/shared memory or warp-shuffle broadcast; keep the 1,024-byte scalar pair table in shared memory. Target the `GPU_STRIKE2` Why-Peel T2 mechanism: global data-dependent lookup latency, not DRAM payload. Compare Design A (graph B1/128 `132.928 t/s`, `2.294 tok/J`) and Design B (hot 1.70–2.85×; graph B1/128 `116.450 t/s`, `1.739 tok/J`) across `B=1..16`.
  2. Reduce register/spill pressure: current A/B use 42/40 regs at B1 and 94/64 at B16, no spills (`methods.md`). Test `__launch_bounds__`, warp-uniform table loads, and fused prepare+decode; verify `320` packed parity cases still have `0` ordered FP32 bit differences and worst relative L2 `5.1948e-07`, infinity `8.772e-07`.
- **Dory-2.0-4B blueprint closure:** keep 4.25 bpw; route the one NF4 exception `model.layers.51.loop_conditioning.adapter_gate.weight` (adaptive output error `0.087539`, NF4 `0.085495`, cosine adaptive `0.986690` vs NF4 `0.987377`) through NF4/RVQ or a tuned mode; validate all unsampled layers and full 4-pass recurrent sequence loss (`blueprint.json` `plan.validation`). Target `65/65` adaptive-or-routed wins and no recurrent loss regression.
- **Crack real-LLM `ClockGate 0%`:** implement per-layer exact contraction/Lipschitz bounds on Qwen2.5-1.5B and Dory-2.0-4B instead of a global fixed contraction; evaluate on 512 calibration + 512 test positions. Also implement SiliForge's exact guarded retry accounting (`E = 510(ε_Q + 2ε_KV)`, `τ = d(4^r−1)/(3·4^r)`, exit if `Δ>2(E+τ)`) to measure how often a sound certificate fires on real prompts. If certified savings remain `<10%`, document the obstruction as a theorem about the residual dynamics and stop citing margin certificates for real LLM speedups.
- **Close LUT-4 vs NF4 raw-PPL gap (`8.721425` vs `8.643149`) while keeping KL `0.066448 < 0.073526`, Top-1 `89.209 > 87.646`, Top-5 `86.582 > 85.327`, Design-A `B1/128` `132.928 t/s` / `2.294 tok/J`:**
  1. Test 16-bit / finer scale (currently 14-bit half scale + 2 mode bits) or per-row outlier scale; measure PPL/KL/top-k. Hypothesis: tail/outlier columns, not high-probability tokens, drive PPL gap.
  2. Apply SiliForge kurtosis routing (`<=40` W80, `40..80` SphereMap v4, `>=80` RVQ) per 64-weight group, or reserve 1 extra residual bit for top-k kurtosis groups (budget 4.25–4.5 bpw), and compare against uniform LUT-4/NF4.
  3. Fit group scales/rotation by weighted output-error or KL surrogate instead of pure squared weight error (current method: fit scalar and polar pairs before/after signed orthonormal Walsh transform, three scale updates, retain minimum squared weight error).
- **Exact kill gates:** any regression >1% in KL, Top-1, Top-5 or Design-A graph `B1/128` tok/J rejects the codec change; PPL must reach `<=8.65` (NF4) to claim the tail gap closed. Any kernel parity failure or loss of the `320` bitwise/`5.19e-7` L2 gate rejects the kernel. Any certified exit flip rejects the exit rule.

### S3. Next Orthogonal Tangential Strike (`SOP-28`) — certified adaptive-depth on SpinorFlow `S^2/S^3` BAOAB with exact Lipschitz constants

- **Exact target:** Compute the exact Lipschitz/contraction constant of the SpinorFlow BAOAB map on `S^2`/`S^3` for its small sphere-chain models (`C<=48`, `K<=22`, mirroring LOCAL45's 87-theorem `DecisionBounds`) and derive a ClockGate-style margin bound on `||s×h|| = ||(I−ss^T)h||`. Run Adaptive-`K` with the certified bound on a sphere chain trained with `L_eq` (`λ_eq`, `μ=6`, `1.44–1.51×` speedup target from peer). Test 3 control arms: uncertified residual stop, certified bound, shared fixed `W_0` vs Procrustes-fitted frame.
- **Why orthogonal:** It bridges dynamical/spinor physics (`S^2/S^3` LLG, BAOAB, Hopf `S^2→S^3`, `SO(4)` non-Abelian) with certified run-time stopping (`ClockGate`) and gauge alignment (`W_0`), outside pure-math/qLDPC/FMM and outside SM 86 CUDA.
- **Concrete deliverable:** exact rational Lean proof of the Lipschitz modulus and margin invariance; Python/C++ oracle on sphere-chain with 3-mode bit-exact replay; report both `fp` and `K=2×` stability. Also test the missing `+2` `SO(4)` heads + Differential-LR control to separate percolation from Trap-5 LR starvation (Flash peel X3).
- **Kill gate:** If the BAOAB Lipschitz constant `L >= 1` on the tested chain, no nontrivial contraction bound exists -> abort before training and report the obstruction. If certified stopping gives any flip, or `<30%` savings at 0 flips, report failure; if `+2` heads with Differential-LR reach `(>=99%)`, retract "percolation threshold" language. If shared `W_0` vs Procrustes gives `<6e-16` error only for shared frames, confirm gauge obstruction.

### S4. Next Apple Silicon M1 Max Ping-Pong Directive (`orda-aska`) — UMA/threadgroup Metal kernel + zero-copy cartridge + certified stop

- **State at cutoff:** `NANO_M1_MAX_WATCH_DEC28.md` (2026-12-28T01:45:06Z) reports zero `orda-aska` activity since `2026-12-28T00:00:00Z`; latest observed action `2026-12-27T15:21:17Z` (holosphere#36). `kernels#67` Wave-3 directive (`#issuecomment-8135105297`) has no reply yet; `kernels#52` pointer (`#issuecomment-8135105906`) posted; recommendation `WAIT_NO_NEW_ACTIVITY`, re-check by `2026-12-28T06:00Z` and then ping `kernels#52`.
- **Exact directive content (Wave-3 receipt):**
  - P1: `kernels#67` `sphere.metal` on M1 Max UMA: parity vs CPU reference; bandwidth vs `400 GB/s` at `B=1,2,4,8,16`; `powermetrics` mJ/vector; 32-bank XOR/coprime swizzle check.
  - P2: `weft-loom#85` threadgroup-reused 4-bit W80/LUT-4 Metal GEMV/GEMM at `4096×4096`, `4096×11008`, `11008×4096` (`B=1,4,16`) vs MLX baselines.
  - P3: `weft-loom#83/#82/#80` Meridian on ARM64/NEON + zero-copy cartridge swap + ClockGate zero-flip stopping.
- **UMA-specific opportunity:** M1 Max 52 GiB holds all Dory-8B plans (`4.671/5.445/8.545 GiB` at `4K/16K/64K`) and all Qwen4-35B-A3B plans (`17.778/18.033/19.054 GiB`), while RTX 3080 laptop needs hot-expert caps (62/60/49) to fit 7.2 GiB (LOCAL48 `footprints.csv`). Keep the canonical `W_0` frame in unified memory and use zero-copy cartridge swap; test whether threadgroup-resident polar tables recover the SM 86 global-LUT latency gap (T4).
- **AMX / Metal split:** AMX is a CPU-side matrix engine (addressable via Accelerate/BLAS or raw instructions on Apple Silicon) and is not exposed to Metal shaders; the Metal path uses SIMD-group matrix / threadgroup memory. Test the exact same LUT-4/Scalar-4 and W80 GEMV/GEMM in three arms: Metal threadgroup-reused kernel, CPU AMX/BLAS (for small-`B` or CPU-only fallback), and MLX baseline. Report which arm owns which `(B, N, K)` regime and do not claim bit-exact parity between FP16 Metal tables and FP32/AMX accumulation. Also test whether the Metal LUT path's 4-bit table fits in threadgroup memory and whether `32-bank XOR/coprime swizzle` materially affects `B=1` (watch for bank conflicts on Apple7, which may differ from SM 86).
- **Kill gate:** parity mismatch vs CPU reference, bank-conflict degradation >5%, or Metal LUT-4 failing to beat MLX baseline at `B=1` while SM 86 wins -> report Apple7/SM86 asymmetry and do not port. Any `orda-aska` reply contradicting our P1-P3 must be answered with this receipt's exact numbers.

### S5. Finish in-flight wave: `V27` Laver build repair, `V28` Gr(2,16) dual cover, and `P=127` exact distance

- **V27 (Laver):** repair `Table.lean` failures at lines 167/191/293–296/302; complete `dot_assoc`, `dot_mod`, `laverMul_leftDistrib`, `laverMul_reduce`, `lake build --wfail`, `leanchecker --fresh -v LaverInverseLimit`; then prove/verify the claimed existence of infinitely many definable nonidentity idempotents without `p_m(1)->∞`. Current state: partial files only, no report. Kill gate: any use of `p_m(1)->∞` without proof, any `sorry`/custom axiom, or failure of `laverMul_reduce`/`dot_mod`.
- **V28 (prime-p/Grassmann):** run Grassmannian dual cover `{λ_k ∈ ker J_D^T : <λ_k,b>=1, P_k ⊆ ker(flatten_i(λ_k)^T)}` for the four open `4x4` cells (`f444 m3`, `path47 m2`, `atgl m3`, `c3 m1`); either prove `μ_i>=3` (kills all unrestricted local `47→49` mod-4 lifts for that scheme) or find a non-weight-1 `μ=2` witness. Formalize `prime_divisible_sum_rank_le` and `unrestricted_mod_p2_lift_bound` in Init-only Lean. Kill gate: any prime-p proof error, or any `μ=2`/`μ>=3` claim without exact dual cover/certificate replay.
- **P=127 qLDPC distance:** run Stern/Dumer collision ISD and/or algebraic 6-block syzygy identity search on `n=1270,k=254` pair-deleted `4x10` code. Kill gate: weight `<=24` logical kills the `d>=25` escape; exact proof `d>=25` plus weight-36 witness certifies it.

---

## 6. Final Verification Notes / Law-4 Epistemic Tags

- **N0 (re-verified known facts):** SM 86 GEMM/bandwidth baselines, IEEE-754 non-associativity, F2 rank/minor facts, standard Procrustes SVD identifiability, handshake parity; `V23/V24/V25/V26` Lean replays.
- **N1 (new exact computation):** GPU_STRIKE2/3 real Qwen/Dory quantization metrics, SM 86 Design A/B decode, ClockGate real-LLM `0%`, TRIAD-GAUGE real `N*=1024` / `PR=2.776` / `r99=894`, SiliForge 0/30,720 guarded flips and 42 plans, 4x10 `P=61` weight-19 logical, `[[990,110,22]]` exact code, V26 `12/21` `μ=2` cells + dual certificates, V27 partial Lean statements.
- **N2 (provisional new theorem, no prior-art search in this sweep):** V26 unrestricted mod-4 lift theorem (`Δ >= max_i μ_i(D)` via `even_sum_halves_rank_le`), general prime-p extension in V28 prompt, and the general `Δ=2` classification target.
- **Falsified / open at cutoff:** W80 tile-win premise not reproduced (never best on 40 tiles); real-LLM ClockGate savings 0%; LUT-4 raw PPL still trails NF4; `P=127` `d>=25` open; V27 build failing; V28 not started beyond prompt/log; LOCAL49 deliverable audit FAIL 5/7 on hygiene/target-name/staged-log items (PR copy assert fix and ledger entries are separate).
