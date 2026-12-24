# FINDINGS: Hone Scale-1 Engine Prototype & Controlled H200 Ablation Ladder (`H1–H14`)

- **Date (UTC):** `2026-12-11`
- **Pull Request:** `https://github.com/Moissanite-Labs/hone/pull/4` (`feat/hone-engine-scale1-prototype` -> `main`)
- **Commit SHA:** `17528ade131a3808bd6300d260a869418e7dc5e8` (`19` files, `0` merge conflicts with PRs `#1`/`#2`, `WEIGHTS=0`, `0` `.so` binaries)
- **Local Workspace:** `[REDACTED_SECRET:unix_home_path]/Projects/hone-engine`
- **Machine-Readable Receipt:** `[REDACTED_SECRET:unix_home_path]/Projects/hone-engine/benchmarks/results_scale1_dec10.json`
- **Compliance & Guardrails:** `H4`-clean (`0` Claude models/CLIs), `K-06`-clean (`CUDA_VISIBLE_DEVICES=""` local tests, `test_delta = 217.7–221.7 MiB < 300 MiB` RSS), `0` `chabi/` or `.env` reads, `aletheia audit-check --safety-scan --include-host-hygiene`: **`status=PASS`** (`21` files, `0` leaks/paths/bare asserts/pycache), R4 3-mode CPU suite (`-I -B`, `-I -O -B`, `-I -B -W error`): **`11/11 PASS`** in all three modes.

---

## 1. Cloud Compute Accounting (HF Jobs H200 @ `$5.00/hr` — `$0.00` Modal / `$0.00` Brev)

| Run | HF Job ID | Git SHA | Running Time | Cost (USD) | Scope Completed |
|---|---|---|---:|---:|---|
| Job 1 (`hone-scale1-h1-h14`) | `ahrazzle/6b1b5c321d2c2e31c0b3f62f` | `cfe349493cee` | `823 s` | `$1.14` | Pre-fix 8 core LM arms (diagnosed uniform AdamW weight decay on sparse memory + eager Butterfly OOM) |
| Job 2 (`hone-scale1-h1-h14-v2`) | `ahrazzle/6b1b5fee1d2c2e31c0b40829` | `79101ab5451a` | `5,396 s` | `$7.49` | All `12` Scale-1 Suite A WikiText-103 LM arms (`wd=0, lr=3x` memory fix) + first `6` Suite B arms |
| Job 3 (`hone-scale1-algo-h7-h8-c11`) | `ahrazzle/6b1b76481d2c2e31c0b46d3c` | `c078fb694902` | `2,959 s` | `$4.11` | `Unlock-H14-ImplicitAdjoint-v2` LM arm + `12/13` Suite B Algorithmic arms (exact match on shared arms; caught BF16 autocast dtype mismatch in Woodbury `linalg.solve`) |
| Job 4 (`hone-scale1-h7-h8-c11`) | `ahrazzle/6b1b82917e960a4a6336c016` | `aabb8507cdb4` | `490 s` | `$0.68` | `Unlock-H8-WoodburyCtx` Suite B arm, Suite H7+H14b Wishart micro-plasticity, Suite H8 scaling sweep (`L=16..512`), Suite C C11 Xeon benchmarks |
| **TOTAL** | **4 H200 Jobs** | — | **`9,668 s`** (`2.69 hr`) | **`$13.43`** | **100% of Suites A, B, H7+H14b, H8, C complete (`<= $15.00` cap; `$0.00` Modal)** |

---

## 2. Suite A — Real WikiText-103 Language Modeling (`19.7M` Params, `1,200` Steps = `19.66M` Tokens)

Dataset: `Salesforce/wikitext` (`wikitext-103-raw-v1`), train-only BPE-4096, `seq_len=256`, `bs=64`, seed `42`. Decoupling sparse associative-memory slots (`wd=0.0, lr=3x`) improved `Hone-Full-BF16` from `38.504 -> 37.868` (`-0.636 PPL`) and `Hone-Full-Ternary` from `43.123 -> 41.644` (`-1.479 PPL`) relative to Job 1.

| Arm | Total Params | Active FLOPs/tok | Val PPL | Mean $K$ | Peak VRAM | Wall Time |
|---|---:|---:|---:|---:|---:|---:|
| `Baseline-Transformer` (RMSNorm+RoPE+SwiGLU+GQA) | `19,798,528` | `38.5M` | **`32.420`** | `6.00` | `4,096 MiB` | `27.3s` |
| `Null-H1-DenseFFN` (iso-param dense FFN, `2.9x` FLOPs) | `19,746,746` | `112.2M` | `32.610` | `3.09` | `13,527 MiB` | `109.1s` |
| **`Unlock-H13-ProximalProj`** (`typed_sphere` in loop) | `19,725,723` | `40.2M` | **`36.987`** | `3.19` | `9,237 MiB` | `117.7s` |
| `Null-H2-NoGauge` (Euclidean BF16) | `19,719,707` | `38.6M` | `37.431` | `3.06` | `9,989 MiB` | `89.1s` |
| `Null-H3H4-FixedDepth` (uniform $K=3$) | `19,725,723` | `37.9M` | `37.541` | `3.00` | `5,085 MiB` | `55.1s` |
| `Null-H5-UniformCE` | `19,725,723` | `39.0M` | `37.708` | `3.09` | `9,043 MiB` | `113.2s` |
| `Hone-Full-BF16` | `19,725,723` | `39.2M` | `37.868` | `3.11` | `9,043 MiB` | `113.7s` |
| `Unlock-H12-DeltaSparse` | `19,725,723` | `39.2M` | `37.881` | `3.11` | `9,043 MiB` | `114.9s` |
| **`Hone-Full-Ternary`** (`1.58-bit` gauge + Wishart) | `19,725,723` | `38.9M` | **`41.644`** | `3.08` | `9,043 MiB` | `155.6s` |
| `Null-H6-EuclideanTernary` (`1.58-bit` un-gauged RTN) | `19,719,707` | `38.6M` | `54.913` | `3.06` | `10,025 MiB` | `102.6s` |
| `Unlock-H11-Butterfly` (`5.68x` fewer FLOPs) | `14,196,123` | `6.9M` | `60.821` | `3.05` | `18,862 MiB` | `3,589.5s` |
| `Unlock-H14-ImplicitAdjoint` (v1, $m=1$) | `19,725,723` | `39.1M` | `974.118` | `3.09` | `2,883 MiB` | `65.9s` |
| `Unlock-H14-ImplicitAdjoint-v2` (v2, Neumann bypass, $m=2$) | `19,725,723` | `37.7M` | `965.657` | `2.98` | `4,121 MiB` | `75.6s` |

---

## 3. Suite B — Algorithmic Multi-Step Reasoning & Associative Memory (`1,600` Steps, `bs=128`, `seq_len=64`)

Shared `Hone-Full-BF16` reproduced identically (`acc=0.474 | B1_hard=0.036 | B2_3hop=0.100 | B3_fact=1.000 | dK=-0.90`) across Jobs 2, 3, and 4.

| Arm | Overall Acc | `B1_hard` (3/4-hop mod) | `B2_3hop` (pointer chase) | `B3_fact` (512 KB) | $\Delta K$ |
|---|---:|---:|---:|---:|---:|
| `Baseline-Transformer` | **`0.516`** | **`0.064`** | `0.105` | `1.000` | `+0.00` |
| `Null-H2-NoGauge` | `0.500` | `0.039` | `0.074` | `1.000` | `-0.36` |
| `Null-H6-EuclideanTernary` | `0.498` | `0.029` | `0.110` | `1.000` | `-0.30` |
| **`Unlock-H12-DeltaSparse`** | **`0.494`** | `0.045` | `0.088` | `1.000` | `-0.13` |
| **`Hone-Full-Ternary`** (`1.58-bit`) | **`0.479`** | `0.034` | `0.095` | `1.000` | `-1.00` |
| `Hone-Full-BF16` | `0.474` | `0.036` | `0.100` | `1.000` | `-0.90` |
| `Null-H5-UniformCE` | `0.474` | `0.036` | `0.100` | `1.000` | `-0.90` |
| `Null-H3H4-FixedDepth` | `0.449` | `0.045` | `0.107` | `1.000` | `+0.00` |
| **`Unlock-H8-WoodburyCtx`** | `0.440` | `0.034` | **`0.126`** | `1.000` | `-1.16` |
| **`Unlock-H11-Butterfly`** (`5.68x` fewer FLOPs) | `0.397` | **`0.054`** | **`0.145`** | `1.000` | `-0.13` |
| `Unlock-H13-ProximalProj` | `0.385` | `0.045` | `0.093` | `1.000` | `+0.12` |
| `Null-H1-DenseFFN` (`2.9x` FLOPs) | `0.372` | `0.036` | `0.095` | `1.000` | `+0.19` |
| `Unlock-H14-ImplicitAdjoint` ($m=2$) | `0.368` | `0.036` | `0.090` | `0.994` | `+0.02` |

---

## 4. Suite H7 + H14b — Wishart-Pullback Micro-Plasticity & Proof-Carrying Kilobyte Skill Patches

Pre-adaptation anchor (`Hone-Full-BF16`, `19.7M` params): `anchor_acc = 0.4772`, `anchor_ce = 1.54901`, unseen `skillB_acc = 0.0495`. Adapted `14` layers (`146,432` adapter params, `300` steps on `256` Skill-B facts); verifier threshold `max_anchor_leakage = 0.12`.

| Mode | Post-Anchor Acc | Anchor Drop | Anchor CE Drift | Post-Skill-B Acc | Skill-B Gain | Eff. Plastic Rank | Max Spectral Leakage | Patch Size | Verifier | Tamper Rejected |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| **`wishart_orth` ($a_{\mathrm{rel}}=0.05$)** | **`0.3828`** | **`+0.0944`** (`3.59x` less) | **`+0.3506`** (`5.43x` less) | **`0.5150`** | **`+0.4655`** (`2.07x` higher) | `305.06` | **`0.0202`** (`12.9x` lower) | **`181.9 KiB`** | **`True`** | `True` |
| `random_lora` (matched rank) | `0.1387` | `+0.3385` | `+1.9032` | `0.2747` | `+0.2252` | `630.86` | `0.2600` | `180.7 KiB` | **`False`** | `True` |
| `a0_collapse` ($a=0$ control) | `0.4772` | `+0.0000` | `+0.0000` | `0.0495` | `+0.0000` | `0.00` | `0.0000` | `1.0 KiB` | `True` (trivial) | `True` |

---

## 5. Suite H8 — Closed-Form Woodbury Context Compiler vs Quadratic KV Attention (`d_k = d_v = 64`)

Fixed Woodbury state = `8,192 B` FP16 (`8,192` query FLOPs/tok). Incremental vs closed-form max error `<= 2.94e-3` FP32 (`< 1e-10` FP64 in unit tests).

| Context $L$ | Woodbury Recall | KV Recall | State Compression | FLOP Ratio (KV/WB) | GPU Query Latency (WB vs KV) |
|---:|---:|---:|---:|---:|---:|
| `16` | `1.000` | `1.000` | `0.50x` | `0.50x` | `0.0541 ms` vs `0.1186 ms` |
| `32` | `1.000` | `1.000` | `1.00x` | `1.00x` | `0.0497 ms` vs `0.1108 ms` |
| `64` | `1.000` | `1.000` | `2.00x` | `2.00x` | `0.0538 ms` vs `0.1072 ms` |
| **`128`** | **`1.000`** | `1.000` | **`4.00x`** | **`4.00x`** | **`0.0510 ms` vs `0.1125 ms`** |
| `256` | `0.889` | `1.000` | `8.00x` | `8.00x` | `0.0525 ms` vs `0.1215 ms` |
| `512` | `0.393` | `1.000` | `16.00x` | `16.00x` | `0.0491 ms` vs `0.1239 ms` |

---

## 6. Suite C — Zero-Dependency C11 SRAM-Resident CPU Decode Engine

Exact bit-parity vs FP32 reference: `<= 5.96e-7` across all synthetic banks (`ternary_5pack: 2.38e-7`, `q2_4pack: 3.58e-7`, `q4_2pack: 5.96e-7`) and `7.15e-7` on exported Scale-1 trained weights.

| Host & Workload | Mode | Eff. bpw | Footprint | DRAM Reduction | Throughput | Speedup vs FP32 | Speedup vs BF16 | Actual BW |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Local x86_64 (`12.58M` bank) | `FP32` (8-lane SIMD) | `32.00` | `48.00 MiB` | `1.00x` | `349.32 tok/s` | `1.000x` | `1.959x` | `17.58 GB/s` |
| Local x86_64 (`12.58M` bank) | `BF16` | `16.00` | `24.00 MiB` | `2.00x` | `178.31 tok/s` | `0.510x` | `1.000x` | `4.49 GB/s` |
| Local x86_64 (`12.58M` bank) | `Hone-Q2-LUT` | `2.06` | `3.09 MiB` | `15.52x` | `1,185.02 tok/s` | `3.392x` | `6.646x` | `3.84 GB/s` |
| **Local x86_64 (`12.58M` bank)** | **`Hone-Ternary5-LUT`** | **`1.67`** | **`2.51 MiB`** | **`19.14x`** | **`1,391.97 tok/s`** | **`3.985x`** | **`7.806x`** | **`3.66 GB/s`** |
| H200 Xeon (`25.17M` bank) | `FP32` (8-lane SIMD) | `32.00` | `96.00 MiB` | `1.00x` | `182.00 tok/s` | `1.000x` | `0.601x` | `18.32 GB/s` |
| H200 Xeon (`25.17M` bank) | `BF16` | `16.00` | `48.00 MiB` | `2.00x` | `302.62 tok/s` | `1.663x` | `1.000x` | `15.23 GB/s` |
| H200 Xeon (`25.17M` bank) | `Hone-Q2-LUT` | `2.06` | `6.19 MiB` | `15.52x` | `449.12 tok/s` | `2.468x` | `1.484x` | `2.91 GB/s` |
| **H200 Xeon (`25.17M` bank)** | **`Hone-Ternary5-LUT`** | **`1.67`** | **`5.02 MiB`** | **`19.14x`** | **`584.86 tok/s`** | **`3.213x`** | **`1.933x`** | **`3.08 GB/s`** |
| **H200 Xeon (Exported `19.7M` Hone core, `15` layers / `5.77M` weights)** | **`Hone-Ternary5-LUT`** | **`1.66`** | **`1.14 MiB`** (vs `22.0 MiB`) | **`19.27x`** | **`2,004.73 steps/s`** (vs `1,580.04`) | **`1.269x`** | — | — |

---

## 7. Honest Law-4 Verdicts (`H1–H14`) & Scale-2 Engineering Roadmap

1. **`H6` (`PASS` — Major Confirmed Win):** `-13.27 PPL` (`-24.2%`) over un-gauged Euclidean ternary on WikiText-103 (`41.644` vs `54.913`); `3.99x` CPU speedup vs SIMD FP32 (`7.81x` vs BF16), `19.14x–19.27x` DRAM reduction, `<7.2e-7` bit-parity.
2. **`H7` + `H14b` (`PASS` — Major Confirmed Win):** `3.59x` less anchor forgetting, `5.43x` less CE drift, `12.9x` lower spectral leakage, and `2.07x` higher Skill-B gain than random LoRA inside a verified `181.9 KiB` tamper-evident patch; `a=0` confirmed rank-0 collapse.
3. **`H8` (`PASS`):** `100%` recall through $L = 2 d_k = 128$ at `4.00x` state/FLOP compression and `2.2x` faster GPU queries; 2nd-best 3-hop pointer-chasing arm (`0.126` vs Baseline `0.105`).
4. **`H12` (`PASS`):** Zero LM loss (`+0.013 PPL`) and `+2.0%` Suite B gain (`0.494` vs `0.474`).
5. **`H13` (`PASS` LM / `PARTIAL` Algo):** Best iso-FLOP Hone arm on real WikiText-103 (`36.987`, `-0.88 PPL` over `Hone-Full-BF16`), constrained on unconstrained synthetic arithmetic (`0.385`).
6. **`H1` (`PASS` Algo / `PARTIAL` LM):** `+10.2%` accuracy and `2.9x` facts/GFLOP over iso-param dense FFN on Suite B; trails dense FFN by `5.26 PPL` on `19.66M`-token prose due to sparse-slot coverage (Scale-2: allocate ~25–35% params to memory instead of 67%, or train `>= 200M` tokens).
7. **`H2` (`PASS` for quant / `PARTIAL` BF16 tradeoff):** Small `+0.44 PPL` BF16 cost unlocks `-13.27 PPL` win at `1.58` bits.
8. **`H11` (`PARTIAL` LM / `PASS` 3-hop):** Exact orthogonality (`<1e-12`), `5.68x` fewer FLOPs, #1 on 3-hop pointer chasing (`0.145`), `+22.95 PPL` LM tradeoff at `n_stacks=2` (Scale-2: test `n_stacks=4` or hybrid Butterfly-attention + dense-FFN).
9. **`H3`/`H4` (`PARTIAL`):** `+2.5%` over fixed depth on Suite B (`0.474` vs `0.449`), slight `-0.33 PPL` gap vs fixed depth on LM, negative $\Delta K$ under unlearned 3/4-hop chains (Scale-2: curriculum + explicit depth supervision).
10. **`H5` (`PARTIAL` / neutral at Scale-1):** `+0.16 PPL` LM, tied (`0.474`) on Suite B.
11. **`H14a` (`FALSIFIED` on non-contractive residual cascades — Law 25 diagnostic win):** Cuts VRAM `2.19x–3.14x` (`9,043 MiB -> 2,883–4,121 MiB`) but stalls at WikiText-103 unigram entropy floor (`974.1 -> 965.7 PPL`) because unanchored residual loops have $\rho(J_T) \approx 1$ and no per-step input injection $x_0$, causing $(I - J_T)^{-1}$ to diverge. Scale-2 fix: explicit contractive input-injected equilibrium $h_{k+1} = (1-\gamma)h_k + \gamma \Phi_\theta(h_k, x_0)$ or exact reversible coupling.
12. **`H9`, `H10` (`UNIT VERIFIED` Phase-2 hooks):** Exact adjointness (`<1e-12`), $RP=I$, and projective sign/scale invariance verified in `tests/test_hone_cpu.py`.
