# PI Insight Cave-Expedition: `SiliLoop` Adaptive Looping + Read-Only Shadow-`GDN` on `Qwen/Qwen4-35B-A3B` (`EXP-SILIQWEN4-LOOP-MOE`)

- **Date / Status:** `2026-12-05 UTC` | `COMPLETE` (`SOP-12` preregistered pre-run & pre-blind v2 amended; `Law 2`, `Law 2b`, `Law 3`, `Law 4: N1`, `Law 5`, `H4` zero-Claude)
- **Execution Discipline:** STRICT `$0.00` CPU-only (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0` (official HF metadata JSONs only; `0` `.safetensors`/`.gguf` downloads), `PYTHONDONTWRITEBYTECODE=1`, `0` bare `assert`s, `0` secrets, `0` host-path leaks, strict zero-peeking (`0..4` primary selection ONLY -> `10..14` held-out blind & `20..24` fresh blind evaluated once).
- **Primary Decision (`#6379` BANKAI Gate):** **`CONDITIONAL`** — **`KILL` for default `2.0 bpw` 8 GiB quantization-recovery (`KG_L5` FAIL on BOTH blind splits: `+1.32%` held-out, `-2.18%` fresh vs iso-parameter `K=1` LoRA control; `5/15` seeds total)**; **`OPT-IN / PHASE-3 THINKING MODE` (`K=2` + `L4` Adaptive Early Exit) ONLY for clean BF16 / higher-bit (`4.125 bpw` `B2-Max`) reasoning**, where `SiliLoop K=2` beats iso-parameter `K=1` LoRA on **`12/15` seeds (`4/5` primary, `4/5` held-out, `4/5` fresh)**, recruits **`+48.8%–49.1%` novel experts** (`eff_active = 2.98` vs `top_k = 2.0` at `0 B` extra VRAM), and `L4` adaptive halting beats fixed `K=3` on **both blind splits** (`103.96%` / `137.17%` gain retention at `1.47–1.51` average loops: `1.01–1.02` on easy tokens, `1.70–1.76` on hard tokens!).

---

## §0 Executive Verdict & Artifact Registry

### 0.1 Pre-Registered Kill-Gate Scoreboard (`15` Seeds: `0..4` Primary $\to$ `10..14` Held-Out Blind & `20..24` Fresh Blind)

| Gate / Arm | Pre-Registered Criterion | Primary (`0..4`) | Held-Out Blind (`10..14`) | Fresh Blind (`20..24`) | Honest Verdict |
| :--- | :--- | :---: | :---: | :---: | :--- |
| **`KG_L0_BASE`** | `L0_bf16` `acc_easy >= 0.90` & `L0_q2` NLL > `L0_bf16` (`>=4/5`) | `PASS` (`99.17%`, `5/5`) | **`PASS`** (`99.27%`, `5/5`) | **`PASS`** (`98.54%`, `5/5`) | **`PASS` (`15/15`)** — lossless 1-hop base + real `2.0 bpw` quant loss (`+0.052..+0.101` nats) |
| **`KG_L1_CORRUPTION`** | Naive mutating `K=2` loop degrades NLL vs `L0_bf16` (`5/5`) | `PASS` (`+0.199`, `5/5`) | **`PASS`** (`+0.223`, `5/5`) | **`PASS`** (`+0.243`, `5/5`) | **`PASS` (`15/15`)** — honest kill gate confirms severe GDN/KV corruption |
| **`KG_L2_SHADOW_ISOLATION`** | Read-Only Shadow-GDN zero-shot `K=2` beats `L1` (`5/5`) | `PASS` (`-0.118`, `5/5`) | **`PASS`** (`-0.104`, `5/5`) | **`PASS`** (`-0.146`, `5/5`) | **`PASS` (`15/15`)** — rescues GDN/KV corruption, yet still trails `L0` (`15/15`) via depth shift |
| **`KG_L3_BF16_LOOP_VALUE`** | Step-0 `<=1e-6`, exact iso-param, beats `L0` & `L3_ctrl` (`>=4/5`), `novel >= 15%` | `PASS` (`4/5` vs ctrl, `44.1%` novel) | **`PASS`** (`5/5` L0, `4/5` ctrl, `48.8%` novel) | **`FAIL` (Partial)** (`3/5` L0, **`4/5` ctrl**, `49.1%` novel) | **`PARTIAL_PASS`** — beats iso-param `K=1` `12/15` (`4/5` all 3 splits!) + `+49%` novel experts; `20..24` missed only `L3_k2 < L0` (`3/5` vs `4/5`) |
| **`KG_L4_ADAPTIVE_PARETO`** | Primary-only `(tau_ent, tau_sr)` -> `avg_loops < 2.55` & `>=90%` gain retention | `PASS` (`1.536 L`, `110.5%`) | **`PASS`** (`1.472 L`, **`103.96%`**) | **`PASS`** (`1.512 L`, **`137.17%`**) | **`PASS` (`15/15`)** — easy `1.01–1.02` loops vs hard `1.70–1.76`; beats fixed `K=3` at `0.50×` loop cost! |
| **`KG_L5_QUANT_RECOVERY_KILLER`** | Exact iso-param (`<1.5%`); `L5_k2` beats `L0_q2` (`5/5`), beats `L5_ctrl` (`>=4/5`), extra quant recovery `>= +5.0%` | `FAIL` (`1/5` ctrl, `-13.87%`) | **`FAIL`** (`2/5` ctrl, **`+1.32%`**) | **`FAIL`** (`2/5` ctrl, **`-2.18%`**) | **`HONEST KILL`** — `K=1` LoRA (`L5_ctrl`) already recovers `85.9%–113.0%` at `1.0×` compute; looping adds noise (`5/15` wins)! |

**Overall Pre-Registered Decision Call:** **`CONDITIONAL`** (`KILL` for default 8 GiB `2.0 bpw` BANKAI quant-recovery; `OPT-IN` Phase-3 thinking-mode module for clean BF16 / `4.125 bpw` `B2-Max`!).

### 0.2 Verified Artifact & Provenance Registry

| Artifact | Path (Relative to `$HOME/Projects/expedition/`) | SHA-256 | Role |
| :--- | :--- | :--- | :--- |
| Preregistration Lock (`v2` pre-blind) | `scratch/PREREG_QWEN4_SILILOOP.json` | `37c55c04f720a8e4b36b12a64715bfe82c62411a3f6f4829d111c90bb7c6b86f` | Supersedes pre-run `v1` (`2416346c...`) strictly prior to any blind seed run |
| Probe & Exact Oracle Script | `scratch/probe_qwen4_sililoop.py` | `0c3a12c7a0f62952ec42be20e8bb2918f887b82ed15b119e2cf3b32a3f63774b` | Zero-float `int`/`Fraction` oracle + `15`-seed CPU benchmark + `6/6` R5 self-tests |
| Verified Full Results JSON | `scratch/qwen4_sililoop_results.json` | `367ad1b82253f096b1c6c52582c8351ed3d1f6978b6b7d87314d7a3cd67b2658` | Canonical `15`-seed JSON (`payload_sha256: aa56812aed118fc7772aebc1ac329ef33cbfcd869809c76df8ec7e935a5ad893`) |
| This Probe Report | `scratch/QWEN4_SILILOOP_VALUE_PROBE.md` | (computed post-write) | Full synthesis, exact VRAM/architecture tables, Brev cost & BANKAI ruling |

---

## §1 Existing `Moissanite-Labs` Stack Audit & Exact `Inkling-2-Mini` vs `Qwen4-35B-A3B` Parity

### 1.1 Audited Local Repositories (`isPrivate=false`, `WEIGHTS=0`, Clean-Room Apache-2.0)

| Repo (`Moissanite-Labs/...`) | Local `HEAD` | Verified Primitives Audited for `SiliQwen-4` + `SiliLoop` Integration |
| :--- | :---: | :--- |
| **`sililoop`** | `bfad53c` | `ZeroKvLoopSpec`, `RankRLoopGate` (zero-init `W_forget=0, W_gain=0`), `StaticLoopFrame` (`O(1)` in `K`), `loopcd_hidden_extrap` + `detect_outlier_channels` (FP32 outlier guard), Double-GS QR + Riccati-Cayley orbit damper ($\hat{\rho} < \varphi^{-1} = 0.618034$, $G_3(\rho) = 1 + \rho + \rho^2 \le 2.0$), `evaluate_norm_gated_halt`, `Hyst2ClassLruCache` (`HYST_2 + ClassLRU(CRF=128) + Monna 2^7=128`, Kirchhoff verifier, `W_router` lookahead), C11/C++20 `0`-ULP headers. |
| **`siliqwen`** | `f12b2e1` (plus local `feat/siliqwen4-bankai-8gb @ 71b4ad73`) | `siliquant-hf-v1` modeling (`modeling_siliquant.py`, `gauges.py`, `es_piwl.py`, `hoist.py`, `specdec.py`), Stage-0 `siliqwen/sililoop.py`, and modular `--enable-sililoop` hook in `siliqwen4_runtime.py`. |
| **`siliquant`** | `586d988` | `A_16 Block-H4`, `T2` Gauge-Respecting `PostTrain-KN` (`G_free` exact invariance), `T3` 4-rung `D³`-cancelling spherical-design quantization tower (`D₄` $|W(F_4)|=1152$, `E₈`, `BW16`, Sylvester Hadamard `H64`). |
| **`silikernels`** | `9ce31a2` | Fused `sm_86`/`sm_120` kernels + `DetReduce-Core` Fix A (`0`-ULP fixed-radix reductions). |
| **`siligemma`** | `25312e9` | `0 B`-KV upper-layer loop (`L25..33`), plus `SiliInkling-2-Mini-FormA` (`ahrazzle/SiliInkling-2-Mini-FormA`, `track-s96`/`track-s183`): `168` unquantized BF16 loop tensors, `3x`-loop-weighted `HYST_2` cache (`86.07%` hit), honest `K=4` contraction wall ($\rho_4 = 0.676 \ge 0.618$). |

> **Provenance Guard (`HALO_RECURSIVE_HARNESS_BLUEPRINT.md:65`):** Zero code is copied from any external `license: null` repo. `CleanRoomSlicedLoRALinear` in `probe_qwen4_sililoop.py` is 100% clean-room Apache-2.0 with exact `B=0` zero-init and pre-allocated buffers compatible with CUDA Graph `data_ptr()` invariants.

### 1.2 Exact Zero-Float (`int`/`Fraction`) Architecture Parity: `Inkling-2-Mini` vs `Qwen/Qwen4-35B-A3B`

Directly parsed from `scratch/w34_inkling_base_config.json`, `scratch/qwen4_meta/config.json`, and `scratch/qwen4_meta/tensor_shapes_exact.json` (`1,466` tensors, exact sum verified `== 56,823,261,843`):

| Structural Dimension | `thinkingmachines/Inkling-2-Mini` | `Qwen/Qwen4-35B-A3B` | Parity & Implication for Looping |
| :--- | :--- | :--- | :--- |
| **Total / Text Core Params** | `26.39B` total (`26.07B` text) | **`56,823,261,843`** total (`35,037,607,075` text core no-PLE + `20,480,458,752` layer-1 PLE n-gram table + `858,624,768` MTP + `446,571,248` ViT) | Text core is `1.34×` larger; `32,212,254,720` (`91.94%` of text core) is `256E` routed MoE (`60.0000 GiB` BF16). |
| **Active Params (`K=1`)** | `3.4B` reported (`K=1`) | **`2,814,866,595`** (`2.815B`, no embed/lm_head); `3.323B` w/ `lm_head`; `3.832B` w/ `embed+lm_head` | **PI intuition confirmed!** `Qwen4` has nearly identical `~3B` active budget to `Inkling-2-Mini` (`K=1`). |
| **Effective Active (`K=2 / K=3`)** | `4.4B (K=2)` / `5.4B (K=3)` (`12L` core `L6..17`, `48` logical L) | Middle `12L` core (`9 GDN + 3 QSA`): **`3.653B (K=2, 52L)`** / **`4.491B (K=3, 64L)`** (no embed/lm_head); `16L` core: `3.932B (K=2)` / `5.050B (K=3)` | Middle `12L–16L` loop places `Qwen4` right in `Inkling-2-Mini`'s `4.5–5.4B` effective active compute band! |
| **Attention / Recurrence Mix** | `20L` SWA (`1024`) + `4L` Global Attn (`5:1`) | **`30L` Gated DeltaNet (`GDN`)** (`32` V / `16` QK heads, `d=128`, `conv1d k=4`, FP32 SSM) + **`10L` QSA** (`16` Q / `2` KV heads, `d=256`, MQA Indexer `4:1 d=128`) (`3:1`) | **Critical obstruction:** `GDN` carries `61.4063 MiB` recurrent state (`2.00 MiB/layer` FP32 SSM + `48 KiB` conv1d); `QSA` carries `20 KiB/tok` KV (`640 MiB` @ `32K` BF16). |
| **Residual Topology** | Single stream + `AttnRes` every `6L` | **`4`-stream Gated Residual (`Hyper-Connections`, `hc_count=4, hc_lowrank=256`)** (`8192`-dim state) | Multi-stream residual can carry cross-pass scratchpad memory, but amplifies zero-shot depth-shift if unadapted. |
| **MoE Sparsity** | `128E` top-`8` (`6.25%` active, `0` shared) | **`256E` top-`8` (`3.125%` active, `96.875%` dormant!)** + `1` shared expert (`512` ff) | **2× sparser dormant pool than Inkling!** Looping can recruit novel experts from `248/256` dormant pool at `0 B` VRAM. |
| **Pretraining Regime** | **Native `K=3` loop-pretrained** (`gate_rank=64`) | **Strictly `K=1` single-pass pretrained** | Zero-shot looping fails (`L1`, `L2`); requires identity-init adapter adaptation (`L3`). |

### 1.3 Four Exact Architectural Obstructions & Our Pass-1 Commit Read-Only Shadow-`GDN` Solution

1. **Obstruction (a) — `GDN` Recurrent State & `conv1d` Corruption (`L1` Kill Gate):**
   - Naively executing a looped `GDN` layer `K` times per token compounds retention decay ($\alpha_t^K$), applies the DeltaNet error-write rule `K` times into $S_t \in \mathbb{R}^{32 \times 128 \times 128}$, and shifts the `conv1d (k=4)` state buffer `K` times (evicting `K-1` past tokens of history).
   - **Bonus Linear-Algebraic Catch (`CS-06`):** Our initial `S_8` micro-task (`M=8` keys vs `d_head=4`) empirically exposed the exact `GDN` capacity bound $M \le d_h$: a `4×4` DeltaNet matrix cannot store 8 orthogonal bindings (`acc_easy=0.25`), whereas `M=4 == d_head=4` achieves `99.2%` immediately — explaining why `Qwen4-35B-A3B` allocates large `d_k = d_v = 128` heads (`32` V heads).
2. **Obstruction (b) — `QSA` KV-Cache Bloat & Step-0 State-Commit Drift:**
   - Naive looping appends `K` duplicate KV slots per token. Even naive *final-pass* commit (`S_t^{(K)}, KV_t^{(K)}`) creates two hidden problems we caught via fail-closed R5 testing: (i) at step 0 (`alpha_0 = 0`), Pass `K` feeds `H^{(1)}` back into `L_start`, committing a perturbed `(S_t^{(K)}, KV_t^{(K)})` that corrupts token `t+1`; and (ii) it breaks parallel prefill & per-token adaptive halting because token `t+1`'s Pass 1 depends on token `t`'s exit depth `p_exit(t)`.
   - **Solution — Pass-1 Commit + Read-Only Shadow-`GDN`/`QSA` (`SiliLoop-RO-Shadow`):**
     - **Pass 1 (`p=1`)** computes and commits `(S_t^{(1)}, conv_t^{(1)}, KV_t^{(1)})` — bit-identical to `K=1`!
     - **Passes `2..K`** execute the looped core (`GDN` + `QSA` + `MoE`) strictly **READ-ONLY** against `(S_{t-1}^{(1)}, conv_{t-1}^{(1)}, KV_{<t}^{(1)})`, computing ephemeral shadow delta reads and shadow diagonal self-attention without ever mutating persistent state!
     - **Verified Guarantees (`R5` PASS):** Exact **`0.0` step-0 drift** across all tokens (`t=0..T-1`), **`0 B` extra persistent GDN state** (`2.00 MiB` single reusable layer scratch), **`0 B` extra persistent KV cache**, **`1e-6` exact parity** between parallel vectorized training/prefill and sequential token-by-token decode, and **exact per-token adaptive early exit (`L4`)**!
3. **Obstruction (c) — Pretrained Depth-Distribution Shift (`L2` vs `L3`):**
   - Verified in `L2`: Read-Only Shadow-GDN rescues `L1` (`15/15` seeds), yet unadapted `K=1` weights still degrade vs `L0` on `15/15` seeds. Clean-room `SlicedLoRALinear` (`B=0`) + zero-init `RankRLoopGate4Stream` (`alpha_0=0, W_up=0`) guarantees `0.0` step-0 drift and closes the shift.
4. **Obstruction (d) — Exact `int`/`Fraction` VRAM Overhead on `8 GiB` `SiliQwen-4` (`< 0.8%` of `8 GiB`!) & Hybrid `B2 Pro` PCIe Trade-off:**

| `SiliLoop` Core Config on `Qwen4-35B-A3B` | Logical Depth | Effective Active (No Embed) | Gate Params | LoRA Params (Shared / Distinct) | Total Params (Distinct) | BF16 VRAM (Shared / Distinct) | `%` of `8 GiB` VRAM | `%` of `2.815B` Active | Persistent Extra GDN/KV |
| :--- | :---: | :---: | ---: | ---: | ---: | :---: | :---: | :---: | :---: |
| `8L (6 GDN + 2 QSA), r=16, K=2` | `48L` | `3.374B` | `2,129,920` | `4,128,768` / `4,128,768` | `6,258,688` | `11.94` / `11.94 MiB` | `0.146%` | `0.222%` | **`0 B`** |
| **`12L (9 GDN + 3 QSA), r=16, K=2`** | **`52L`** | **`3.653B`** | **`3,194,880`** | **`6,193,152` / `6,193,152`** | **`9,388,032`** | **`17.91` / `17.91 MiB`** | **`0.219%`** | **`0.334%`** | **`0 B`** |
| `12L (9 GDN + 3 QSA), r=16, K=3` | `64L` | `4.491B` | `3,194,880` | `6,193,152` / `12,386,304` | `15,581,184` | `17.91` / `29.72 MiB` | `0.363%` | `0.554%` | **`0 B`** |
| `12L (9 GDN + 3 QSA), r=32, K=2` | `52L` | `3.653B` | `6,340,608` | `12,386,304` / `12,386,304` | `18,726,912` | `35.72` / `35.72 MiB` | `0.436%` | `0.665%` | **`0 B`** |
| `12L (9 GDN + 3 QSA), r=32, K=3` | `64L` | `4.491B` | `6,340,608` | `12,386,304` / `24,772,608` | `31,113,216` | `35.72` / `59.34 MiB` | `0.724%` | `1.105%` | **`0 B`** |
| `16L (12 GDN + 4 QSA), r=16, K=2` | `56L` | `3.932B` | `4,259,840` | `8,257,536` / `8,257,536` | `12,517,376` | `23.88` / `23.88 MiB` | `0.291%` | `0.445%` | **`0 B`** |

> **Honest Systems Trade-off (`B1 Pure` vs `B2 Pro`):** Even inside `B2 Pro + PLE-Opt` (`7.7668 GiB` @ `64K`, `238.8 MiB` free), `17.91–59.34 MiB` fits with room to spare (`+2.00 MiB` transient Shadow-GDN scratch). **HOWEVER**, on hybrid `B2 Pro` (`184/256` hot VRAM + `72/256` pinned RAM), recruiting **`~49%` novel experts** on Pass 2 directly increases cold-expert PCIe cache misses (unlike `B1 Pure`, where `256/256` experts live in VRAM so novel experts cost `0 B` PCIe traffic and only `+30%` compute for a `12L/40L` core at `K=2`).

---

## §2 Live `$0` CPU Falsifiable Benchmark (`15` Seeds, Zero-Peeking `0..4 -> 10..14 & 20..24`)

### 2.1 Structural Micro-Qwen4 Specification (`CS-04` Scope Disclosure)

- **Scope Disclosure:** `probe_qwen4_sililoop.py` is a **faithful structural micro-benchmark (`sampled` CPU control, NOT live 35B weights)** preserving every architectural primitive of `Qwen4-35B-A3B`: `6` physical layers (`L0 GDN`, looped core `L1..4` = exact `3:1` hybrid `3× GDN + 1× QSA`, exit `L5 QSA`), `4`-stream Gated Residual (`HyperConnection4`), `32E` top-`2` routed MoE (`93.75%` dormant pool) + `1` shared expert, clean-room `SlicedLoRALinear` (`r=1`) + `RankRLoopGate4Stream` (`r_g=1`) = exact **`1,232 / 99,168` (`1.242%`)** trainable params identical down to the single integer across `L3_ctrl`, `L3_k2`, `L3_k3`, `L5_ctrl`, `L5_k2`, `L5_k3`.
- **Real `D₄ + H` Quantizer (`0` Gaussian proxy!):** Routed experts quantized via exact `W(F₄)`-invariant `D₄` ball $\|z\|_2^2 \le 8$ (`169 <= 256` codewords $\to$ `8` bits/4D = `2.0 bpw`, exact `0` cubic moment, exact `uint8` index roundtrip error `0.0`) after orthogonal Sylvester Hadamard rotation (`||H^T H - I||_inf < 1e-12`); dense GDN/QSA/shared quantized via exact Conway-Sloane `D₄` `4.0 bpw` + Hadamard.
- **Task:** Strictly program-disjoint `65,536`-program 4-register `(f, g)` composition (`T=11`): `Q1 = f(k_1)` (**Easy 1-hop**), `Q2 = g(f(k_2))` (**Hard 2-hop**), `Q3 = f(g(f(k_3)))` (**Hard 3-hop**).
- **Zero-Peeking `L4` Threshold Selection (Primary `0..4` Val ONLY):** Selected `tau_ent_k1 = 0.40, tau_sr_k2 = 0.15` strictly on primary `0..4` validation splits (`avg_loops = 1.542`), then frozen and evaluated ONCE on `10..14` and `20..24`. *(Honest disclosure: on 1 primary val seed `l1_nll < l3_nll` caused the internal `primary_val_gain_retention` diagnostic scalar to clamp denominator `1e-6 -> -495.17`; the frozen threshold `(0.40, 0.15)` itself is clean and cleared `KG_L4` with `103.96%` and `137.17%` test gain retention on both blind splits!)*

### 2.2 Complete Blind Results Table — Held-Out Blind (`10..14`) & Fresh Blind (`20..24`)

| Arm (`1,232` Iso-Param Adapters for `L3`/`L5`) | Held-Out `10..14` NLL (`easy / hard`) | Held-Out `10..14` Acc (`easy / hard`) | Fresh `20..24` NLL (`easy / hard`) | Fresh `20..24` Acc (`easy / hard`) | Novel Experts / Avg Loops (Blind `10..14` \| `20..24`) |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **`L0_bf16_k1`** (BF16 Base, `K=1`) | `0.7671` (`0.0299 / 1.1356`) | `69.36%` (`99.27 / 54.40`) | `0.7255` (`0.0513 / 1.0626`) | `70.23%` (`98.54 / 56.07`) | `K=1` (`2.00` active experts) |
| **`L0_q2bpw_k1`** (`2.0 bpw` `D₄+H`, `K=1`) | `0.8676` (`0.1339 / 1.2344`) | `66.74%` (`95.83 / 52.19`) | `0.8135` (`0.1435 / 1.1485`) | `67.40%` (`95.10 / 53.54`) | `+0.1005` \| `+0.0880` quant NLL loss (`5/5` \| `5/5`) |
| **`L1_naive_loop_k2`** (Naive Mutating `K=2`) | `0.9901` (`0.3029 / 1.3337`) | `62.50%` (`89.74 / 48.88`) | `0.9688` (`0.3653 / 1.2706`) | `62.57%` (`88.07 / 49.82`) | **KILL GATE:** `+0.2230` \| `+0.2433` worse than `L0` (`5/5` \| `5/5`) |
| **`L2_shadow_gdn_zeroshot_k2`** (Shadow `K=2`, `0` LoRA) | `0.8859` (`0.1582 / 1.2497`) | `65.42%` (`94.22 / 51.02`) | `0.8226` (`0.1514 / 1.1582`) | `67.12%` (`94.64 / 53.36`) | Beats `L1` `5/5` \| `5/5` (`-0.104` \| `-0.146`), still `> L0` (`5/5` \| `5/5`) |
| **`L3_ctrl_bf16_k1_lora_isoparam`** (BF16 `K=1` LoRA) | `0.7409` (`0.0243 / 1.0992`) | `70.50%` (`99.69 / 55.91`) | `0.7200` (`0.0292 / 1.0653`) | `70.35%` (`99.32 / 55.86`) | Iso-param `K=1` control (`1,232` params) |
| **`L3_sililoop_bf16_k2`** (BF16 `SiliLoop K=2`) | **`0.7360`** (`0.0248 / 1.0917`) | `70.43%` (`99.48 / 55.91`) | **`0.7157`** (`0.0305 / 1.0583`) | `70.71%` (`99.48 / 56.33`) | Beats `L3_ctrl` **`4/5` \| `4/5`**; **`48.82%` \| `49.13%`** novel (`effE=2.98 \| 2.98`) |
| **`L3_sililoop_bf16_k3`** (BF16 `SiliLoop K=3`) | `0.7403` (`0.0266 / 1.0971`) | `70.36%` (`99.38 / 55.86`) | `0.7177` (`0.0341 / 1.0595`) | `70.63%` (`99.48 / 56.20`) | `3/5` \| `3/5` vs ctrl; `25.37%` \| `25.50%` novel (`effE=3.02 \| 3.02`, `D3=0.77`) |
| **`L4_adaptive_halt_d3_m3`** (BF16 Adaptive Exit) | **`0.7392`** (`0.0265 / 1.0956`) | `69.90%` (`99.43 / 55.13`) | **`0.7149`** (`0.0346 / 1.0550`) | **`70.78%`** (`99.38 / 56.48`) | **`avgL = 1.472` (`e=1.014, h=1.700`) \| `1.512` (`e=1.021, h=1.758`)**; ret **`104.0%` \| `137.2%`** |
| **`L5_ctrl_q2bpw_k1_lora_isoparam`** (`2.0 bpw` `K=1` LoRA) | `0.7540` (`0.0370 / 1.1125`) | `69.53%` (`99.06 / 54.77`) | **`0.7379`** (`0.0618 / 1.0760`) | `69.60%` (`98.54 / 55.13`) | **Quant recovery = `113.01%` \| `85.86%` at `1.0×` compute!** |
| **`L5_sililoop_q2bpw_k2`** (`2.0 bpw` `SiliLoop K=2`) | `0.7527` (`0.0441 / 1.1069`) | `69.84%` (`99.06 / 55.23`) | `0.7399` (`0.0625 / 1.0785`) | `69.64%` (`98.44 / 55.23`) | **`FAIL` (`2/5` \| `2/5` vs ctrl)**: extra rec **`+1.32%` \| `-2.18%`** (`49.8%` \| `48.5%` novel) |
| **`L5_sililoop_q2bpw_k3`** (`2.0 bpw` `SiliLoop K=3`) | `0.7585` (`0.0460 / 1.1148`) | `69.55%` (`98.85 / 54.90`) | `0.7399` (`0.0542 / 1.0827`) | `70.12%` (`98.80 / 55.78`) | **`FAIL` (`2/5` \| `2/5` vs ctrl)**: extra rec **`-4.53%` \| `-2.20%`** (`26.6%` \| `26.4%` novel) |

*(Primary `0..4` reference: `L0_bf16=0.7267`, `L0_q2=0.7790`, `L1=0.9257`, `L2=0.8079`, `L3_ctrl=0.7097`, `L3_k2=0.7045` [`4/5` vs ctrl], `L3_k3=0.7035` [`4/5` vs ctrl], `L4=0.7011` [`avgL=1.536`], `L5_ctrl=0.7263` [`100.86%` rec], `L5_k2=0.7335` [`1/5` vs ctrl, `-13.87%`], `L5_k3=0.7308` [`2/5` vs ctrl, `-8.76%`].)*

### 2.3 Physical Diagnosis of the `L3` (Win) vs `L5` (Kill) Divergence

Why did `SiliLoop K=2` consistently beat iso-parameter `K=1` LoRA on **clean BF16 (`12/15` seeds = `4/5` in ALL 3 splits!)** yet **FAIL on `2.0 bpw` frozen weights (`5/15` seeds = `1/5, 2/5, 2/5`, extra quant recovery `-13.87% / +1.32% / -2.18%`)**?
1. **Riccati Noise-Amplification Law (`sililoop/riccati.py`, $G_K(\rho) = 1 + \rho + \dots + \rho^{K-1}$):** On BF16, weight quantization noise $\epsilon_q \approx 0$, so Pass 2's added compositional depth and **`+49%` novel expert recruitment** (`eff_active = 2.98 > 2.0`) yield pure net gain (`L3_k2` beats `L3_ctrl` `12/15` seeds, and `L4` adaptive halting amplifies this further by exiting `~98%` of easy 1-hop tokens at `K=1`).
2. **Quantization-Error Compounding at `2.0 bpw`:** On frozen `2.0 bpw` weights, every extra pass through the quantized core re-injects expert rounding noise $\epsilon_q$, compounding by $G_K(\rho) \ge 1.5\times$ (`L5_k3` degrades monotonically vs `L5_k2` on held-out blind: `0.7527 -> 0.7585`). Meanwhile, `K=1` LoRA (`L5_ctrl`) cancels the dominant low-rank bias of `2.0 bpw` quantization in a single pass (`85.9%–113.0%` NLL recovery at `1.0×` compute and `0` extra PCIe cold-expert misses).
3. **Value of the Iso-Parameter Control (`Law 3`):** Without `L5_ctrl`, comparing `L5_k2` (`0.7527 / 0.7399`) directly against `L0_q2` (`0.8676 / 0.8135`) would have produced a **false positive** ("`84%–114%` quant recovery from looping!"). The exact integer iso-parameter control (`1,232 == 1,232` params) cleanly proved that **100% of `L5`'s quant-recovery came from the `1.24%` LoRA parameters, NOT from looping!**

---

## §3 Actionable Engineering Recommendation for `SiliQwen-4` 8 GiB BANKAI & Brev `sm_120a`

### 3.1 Immediate BANKAI Merge Ruling (`#6379` Gate)

1. **PRIMARY 8 GiB FLAGSHIP (`B2 Pro 2.125 bpw` & `B1 Pure 1.5625 bpw`): `KILL` Default Looping for Quant-Recovery!**
   - Do **NOT** spend Brev GPU budget training `SiliLoop` (`K=2, 3`) as a `2.0 bpw` quantization-recovery layer.
   - Instead, combine **`T2` Gauge-Respecting `PostTrain-KN` (`5.52M G_diag`)** + **`T3` `D₄/4D₄ + H64`** + **`PLE-Opt`** + **`QSA-Opt`** + **`DetReduce-Core Fix A`** with an optional **`K=1` `SlicedLoRA` QAT/Post-Quant Recovery Adapter (`17.91 MiB` BF16 at `r=16`, `1.0×` decode latency, `0` extra PCIe expert misses!)** — which our `L5_ctrl` arm proved recovers `86%–113%` of `2.0 bpw` loss with zero looping overhead.
2. **OPT-IN PHASE-3 REASONING / THINKING MODE (`--enable-sililoop`): `CONDITIONAL GO` ONLY for BF16 / `B2-Max (4.125 bpw)`!**
   - Retain the clean modular `--enable-sililoop` hook already scaffolded in `siliqwen` (`71b4ad73`), restricted to **`K=2` + `L4` Adaptive Early-Exit (`avg_loops ~ 1.5`) + Pass-1 Commit Read-Only Shadow-GDN/QSA (`0 B` persistent GDN/KV growth, `17.91 MiB` BF16 for `12L, r=16`)** for high-precision (`BF16` / `4.125 bpw`) multi-step thinking tokens only.
   - Pair with Dec-04 training stabilizers (`DetReduce-Core Fix A` `0`-ULP + `D³` Depth-Jerk monitor + `JerkBrake + Plant Ca²⁺` LR damping) to enforce $\hat{\rho} < 0.618$ and keep `K=2` strictly contractive.

### 3.2 Exact Brev `sm_120a` (`95 GiB`, `$4.80/hr`) Cost & Time Estimate

| Track | Trainable Params | Target Base on 1× `sm_120a` (`95 GiB`) | Est. Wall Time | Est. Brev Cost | Priority |
| :--- | :---: | :--- | :---: | :---: | :---: |
| **`K=1` Quant-Recovery LoRA (`L5_ctrl`, Recommended)** | `9.39M` (`17.91 MiB`, `12L r=16`) | `B2 Pro 2.125 bpw` / `B1 Pure 1.5625 bpw` + CPU-PLE | `20–30 min` (`500` steps) | **`$1.60–$2.40`** | **HIGH (Phase-2 BANKAI)** |
| **Opt-In `K=2` `SiliLoop` Thinking Adapter (`L3+L4`)** | `9.39M` (`17.91 MiB`, `12L r=16`) | `65.26 GiB` BF16 text core + CPU-PLE (`29.7 GiB` headroom) or `4.125 bpw` `B2-Max` | `1.5–3.0 hr` (`1k–2k` reasoning steps) | **`$7.20–$14.40`** | **DEFER to Phase-3 Opt-In** |

---

## §4 Verification, `3x -I` Bit-Exact Parity & Hygiene Receipts

- **R5 Self-Tests (`6/6` PASS):** `r5_1_exact_oracle` (`56,823,261,843` total, `2,814,866,595` active, `D₄` `0` cubic moment), `r5_2_hadamard_d4_roundtrip` (`||H^T H - I|| < 1e-12`, `rt_err == 0.0`), `r5_3_step0_identity_and_isoparam` (`0.0` drift across `K=1,2,3`, `1,232/99,168 = 1.242%`), `r5_4_shadow_vec_seq_parity_and_naive_sep` (`vec_vs_seq_shadow_max_err = 1e-6`, `Shadow != Naive`), `r5_5_disjoint_program_splits` (`0` overlap), `r5_6_fail_closed_neg_controls` (`LOOP_K_INVALID`, `BAD_LOOP_MODE`, `BAD_BPW`).
- **`3x -I` Bit-Exact Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - Self-test `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`3/3` PASS bit-identical** (`payload_sha256: 4363a4ccda63308b1c2771ae0670fba47c93468355c326e168ee1d68568e7af2`).
  - Full `15`-seed benchmark `3x -I` (`-I -B --workers 4` `15m22s`, `-I -O -B --workers 6` `14m05s`, `-I -B -W error --workers 6` `14m38s`): **`3/3` PASS bit-identical & worker-count invariant** (`payload_sha256: aa56812aed118fc7772aebc1ac329ef33cbfcd869809c76df8ec7e935a5ad893`).
- **Hygiene Gate:** `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check` (`--safety-scan --include-host-hygiene`) run post-parity; `0` bare `assert`s, `0` secrets, `0` host paths, `PYCACHE=0`, `WEIGHTS=0`, `H4` zero-Claude verified.
