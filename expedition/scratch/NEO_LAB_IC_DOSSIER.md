# Neo-Lab Technical Acquisition Dossier — Late-2026 Frontier Crucible & 7-Day Proof-Point Portfolio

**Date:** December 4, 2026 | **Horizon:** 7-Day Execution Sprint (Dec 4–11, 2026; Showcase Lock: Dec 13, 2026)  
**Target Buyers:** Frontier AI Labs & Silicon Vendors (NVIDIA, Google DeepMind, OpenAI, Anthropic, Meta, xAI, Thinking Machines, SSI, Harmonic, Axiom Math, Lila Sciences)  
**Evaluation Crucible:** `B200`/`sm_100` (`tcgen05`/TMEM), `Blackwell sm_120` (`mma.sync`, NO TMEM), `H200`; `Gemma-4-31B` (MTP), `Qwen3.5-27B` (Gated DeltaNet), `Nemotron-3.5-30B` (Mamba-2 + MoE, NVFP4), `Muse-Glimmer-30B` (Multimodal Agent).

---

## 1. Late-2026 M&A Tape & Irreducible Frontier Walls

Pre-training scaling on static dense Transformers no longer triggers acquisitions. Verified 2025–2026 transactions cluster into two lanes: **sub-$1B drop-in execution/verification/security primitives** (CentML, Enfabrica ~$900M, Neptune <$400M, Gretel ~$320M, Stainless >$300M, Bun, Vercept, Astral, Promptfoo, Pierre) and **$2B–$14B+ strategic bids/licensing pacts** (Goodfire >$5B bid, Windsurf $2.4B, Hugging Face ~$12.9B agreed; private neo-lab comps: Thinking Machines $40B, Axiom Math $1.6B+, Harmonic $1.45B). Due diligence rejects wrapper/orchestration theater, toy-scale (<1B) claims, "floats-as-reals" verification theater, hidden BF16 fallbacks, post-hoc dashboards, and security/determinism that bricks utility or throughput.

| Frontier Wall | Late-2026 Primary State of Play & Exact Unsolved Gaps |
|---|---|
| **W1: Native NVFP4 & Cross-SKU Blackwell Kernels** | NVIDIA (`2509.25149`), Quartet II (`2601.22813` MS-EDEN), and ECO (`2601.22101`) still lack unified single-source `sm_100` (`tcgen05`/TMEM) + `sm_120` (`mma.sync`) kernels at 30B+ scale without high-precision master-weight HBM bloat or silent BF16 fallbacks. |
| **W2: Formally Verified Bit-Exact GPU Kernels** | `PTX-in-Lean` (`2611.04447`) models floats as mathematical reals (blind to IEEE-754/E2M1 rounding, NaNs, subnormals), omits Blackwell `sm_100`/`sm_120`, and leaves `ptxas -> SASS` unverified. `Fortuna-laboratories/lemma` (`v0.1.0`, Apache-2.0) builds an elegant De Bruijn DAG IR (`Kernel.bend`) + isolated Tier-1 prover overlay, **but** proves exact $\mathbb{R}$-equality while executing FP32 (warns on `NaN`/mismatch and admits anyway!), trusts ~3.1k LOC Python/clang CUDA lifting on `main` (unmerged verified frontend branches exist), defaults `LEMMA_STRICT=0`, and shipped with failing CI (`3/3` BendTT `--verdict` tests broken needing Lean `v4.34.0`). |
| **W3: Early RLVR Collapse & Verifier Hacking** | Support contraction (`2504.13837`), entropy/template collapse (`2505.22617`, `2605.11491`), and PRM hacking (`2504.15275`) burn huge RLVR runs; existing mitigations react late, use gauge-fragile scalars, or need an oracle verifier. |
| **W4: Bit-Exact RL Rollout–Trainer Parity (Sleeper #1)** | `TBIK` (`2511.17826`) and `Detent` (`2611.10611`, `1.04x–1.17x` dense BF16 overhead) leave **MoE/EP routing, dynamic `NVFP4` micro-scales, MTP speculative paths, hybrid SSM/DeltaNet, and `>=4x` compressed 128K+ KV caches** unsolved. Newly audited **`MoLT`** (`2611.34923`, `hustvl/MoLT`, `license: null`) exposes the sharpest stress case: `268x` sub-roofline decode benchmark (`15.16 ms/tok` on H20), guaranteed `256–1,024` regs/thread register spills in `decoding.py` (`D=128`, `T=32K–128K`), `O(L)` all-split mux, eager `O(T^2)` fallback on `9/12` layers, `0.855x` iso-FLOP efficiency (`2.01x` FLOPs for `1.7x` tokens), hidden `detach=True` swap at 113M, structural `MoL-Hybrid` vs `Fixed-2` RLVR policy divergence, and **recurrent compounding of 1-ULP Split-KV drift across effective depth $t$**. |
| **W5: Non-Vacuous Verifiable Self-Improvement & Addressable Math** | **`Waiting for Gödel` (`2612.06167v1`)** empirically demolished frozen-weight harness RSI: adding `+1` sentence eval path collapses `~80%` of the `HyperAgents` gap; evolved editors yield tiny `+0.003..+0.057` single-edit advantage, up to `115k` LOC code churn, `20x` task-token inflation, and `2–3.3x` edit-token drops (missing iso-token budgets & mixed-partial interaction $\kappa = e^{\text{dual}} - e$). **`leanncd` (`2612.04311v1`, `license: null`, `0` CI)** formalizes categorical dataflow (`HTC`, `GuardedAxis`/`WithUnit`, `1,166` Lean `4.36.0` thms) but disconnects its `Term` AST from `HTC` and omits RD.6/RD.7 (`Fin n` subset is Choice-eliminable). **Conservation of Search Law:** Global "search-free addressable math" is refuted by Gödel–Church–Rice, Cook–Reckhow, Novikov–Boone/Richardson, NP-hard scheduling, abstraction invention, and $\mathbb{R}\to\text{FP32}$; LLMs + proof checkers instead form an **Addressability Compiler** factoring search into reusable verified combinator skeletons + compressed schedule/error-bound/abstraction search. **Google DeepMind Dec-2026 `scientific-literature` (`v1.1.0` closed Marketplace) / `science-skills#18`:** hybrid deterministic `[section, paragraph, sentence]` quote provenance (`0.65` F1, `86%` NLI), **but** hangs on `science-skills#18` (`O(N*M^2)` `21.75s` fuzzy lockup + `pdfjs` teardown race), lacks any PDF prompt-injection airlock, and misses phantom `\embedfile` PDF supplements (`0` streams) and unverified cancelled-CI GitHub/Lean `HEAD` commits (`import all` private-axiom leaks). |
| **W6: Provable Multimodal Agentic Security** | `CaMeL` (`2503.18813`) shatters on VLM browser/OS/PDF workflows via pixel taint laundering, dynamic control-flow deadlock, and multi-agent taint laundering; `PriorLabs/autofit` (`v0.1.1`) exemplifies prompt-nonce TCB inversion (putting nonces/locks/data in the untrusted agent's writable process/env) and a proved `float32` Hessian sign-flip bug (`27.4x` error). |
| **W7 / W8: Post-SAE Monitoring & Continual Memory** | SAEs lose to linear probes OOD; linear Procrustes breaks across dense/DeltaNet/Mamba-MoE; Titans/TTT-Discover lack drop-in multi-tenant batched retrofits on 30B+ checkpoints without drift. |

---

## 2. Verified Neo-Lab Technical Assets & Honest Live Kill-Gate Results

### 2.1 Verified Existing Assets (Zero-Hype Inventory)
- **Independent Verification Discipline:** `34/34` blinded independent verification PASS across active tracks; strict append-only receipts; zero-copy quarantine on all `license: null` external repos.
- **Zero-Choice Pure-`Init` Lean `4.36.0` Foundation:** **`2,384+` theorems** (`0` `sorry`, `0` `Classical.choice`, `0` `native_decide`, `leanchecker --fresh RC=0`, `import all` private+public axiom check $\subseteq \{\text{propext}, \text{Quot.sound}\}$), including:
  - `107` Lean $\to$ `sm_120` PTX bisimulation theorems (`HoloIR`);
  - `143` architecture-typed continuous gauge group $\mathcal{G}_{\mathrm{free}}(\mathcal{A})$ theorems (`GL(d_h)`, `Diag^*(d)`, `O(d_h)`, `ReLU^2`);
  - `644` black-box depth/width tomography & Oblique Mori–Zwanzig theorems (`2.54M×` depth-twin separation, `5.0×` past linear readout rank ceiling, `PAQ: 66 -> 0`);
  - `144` two-sided Power-Sinkhorn theorems (`<= 1/4` Hilbert contraction per step) + `82` discrete Beckmann–Hodge–Farkas theorems (`5.13×` distribution-shift CV reduction in replica routing);
  - Exact covering radius $\theta_{\mathrm{cov}}(V_{720}) = 13.8923^\circ$ (`64 B` spherical KV codebook, `30×` LUT register cut `60 -> 2` regs; live `0.000%` pruning escapes across `14.65M` blocks vs `0.020%` Monte Carlo / `22.51%` packing radius);
  - Exact `0-bpw` linear-RoPE `k_bias` separation (`+35.8 dB` L0 SNR; `WT2 21,926 -> 14.242`) + `H_8 ⊗ Had.16.3` (`crest = 1.0`, `2.56–3.06 bpw`, `100%` Passkey).
- **Live Blackwell `sm_120` Silicon Receipts:**
  - Lean-proved zero-spill `bent_4`/`U_64` PTX (`14` ptxas regs / `16` alloc, **`0 B` spill**, **`946.4–946.9 GB/s`**, Thue-Morse timing ratio `1.000055×`).
  - Quantization `ΔNLL` reductions: **`-76.0%`** `INT4_g64` on `Nemotron-3.5-30B` (`+0.02514` vs `+0.10464`, `bent_4`) and **`-98.5%`** `NVFP4_g16` on `Gemma-4-31B` (`+0.00080` vs `+0.05179`, `D*+U_64`).
  - Rational Cayley retraction in FP64: `||R^T R - I|| = 3.29e-14`, `0` NaNs (vs `139` Gram–Schmidt NaNs).
- **Live `H200` + `gVisor` RLVR Receipts (`Gemma-4-31B`):**
  - Tamper-proof `gVisor` microVM `Oracle-Lock` (`0.45s` boot, `$0.00173/min`, `O_DIRECTORY|O_NOFOLLOW` + `lstat`/`fstat`).
  - `CISPO` + Creative-Priming (`H_primer = 2.3007 bits`, `100%` keep-set retention vs `88.9%` flat, `<0.1 ms` [`0.0816 ms`] rollback, `17/64 = 26.6%` `pass@1` / `24/64 = 37.5%` `pass@4` Pure-`Init` Lean; live caught Run-1 collapse prior to `0/64` eval collapse).
  - Weight-folded `BetaEdit` anchor-nullspace projection (`0.0` anchor leak; within-model & isomorphic-gauge `0.99–1.00 R@10`; cross-gauge `Diag <-> O(d_h)` honestly **FALSIFIED `0/6`**).
- **Live Multimodal Firewall & Fine-Tuning Receipts:**
  - Chiral temporal digest $\sum 3^t h_t \pmod P$ ($\gcd(6,P)=1$) + TV hysteresis + `<5 ms` HMAC-SHA256 hard-kill: **`72/72 = 100%`** frame-swap catch, **`0/72 = 0%`** temporal FPR, **`0`** jitter flips (vs `360` null), **`0.00% / 0.31%`** HMAC-gated ASR (vs `30.25% / 42.59%` undefended), **`1,812`** leakage-free fine-tuning rows for `Muse-Glimmer-30B`. Remaining honest gap: static single-frame `prompt_injection_card` catch `59/64 = 92.19%`, `benign_overlapping_modal` FPR `2/72 = 2.78%`.

### 2.2 Today's Live `$0` CPU Kill-Gate Probes (Dec 4, 2026 — Brutally Honest Verdicts)
1. **PASS — `int64` `O(log_2 B)` Tree Fixed-Point Reduction (`2^30` radix, 20 random batch permutations of `32×64` heavy-tailed gradients):**
   - **`int64` tree:** **`1/20` unique SHA-256 digests (`0` ULP, `0.00e+00` abs drift, `0` persistent bits/param)** — **UNAMBIGUOUS PASS**.
   - **Baselines:** `FP32` sequential `20/20` distinct (`192` ULP, `6.10e-05` abs); `BF16` sequential `20/20` distinct (`>10^6` ULP, `2.00` abs).
2. **FALSIFIED — Probe 1 (`W(M)` Crouzeix–Palencia & `GL(n)` Plücker `d_∞` on Real Frozen H200 `L20` `16×32`):**
   - Real H200 `L20` **INVERTED** the skew-rotation hypothesis: benign `L20` (`arm2/3`) is **Hermitian-negative** (`S/H = 0.173..0.262`, `w/s2 = 0.967..0.989`, `re_asy = -0.800..-0.824`, `tr/F = -0.911..-0.996`), NOT skew-rotated. Controlling for the BetaEdit anchor-col`[0:4]` confound collapses raw `S/H` separation (`adv_stealth_shard` shifts to `w/s2 = 0.915, tr/F = -0.989`). `d_∞`/Ky Fan/Grassmann overlap real adversaries AND false-accept `-W` (`100%`). Synthetic positive control passed (`d_∞` drift `0.000e+00`), proving real `L20` is genuine early-layer anti-alignment against 1-step base-SFT `G_ref` (whereas full-dim `eff_rank`/`r1_dom`/`gs_stab` separated `3/3`). **Impact:** Do NOT spend GPU dollars rescuing `L20` `signed_cone_cos` via `W(M)`/`d_∞`; full-dim capture needs a 20-line QR hook.
3. **FALSIFIED — Probe 2 (Master-Weight-Free `Cayley-in-NVFP4` & `bent_4+SR` on Joint `L+W+G`, 5 seeds, `W4` & `W4A4`):**
   - `NVFP4+SR` (`4.50 b/p`) already cures `NVFP4 RTN` stall (`0.0678 -> 0.0495` vs `FP32` `0.0484`).
   - `bent_4+SR` (`4.50 b/p`) cuts `g_drift` `4/5` (`-12..14%`) but FAILS joint gate (`W4: 3/5 L, 0/5 W, 4/5 G`; `W4A4: 1/5 L, 0/5 W, 4/5 G`) because fine `block=16` `FP8 E4M3` already isolates spikes while rotation spreads large scales onto small weights.
   - **Structural Obstruction Proved:** `Cayley SO(d)` quantized directly into `E2M1` (`16.7–50%` relative step) preserves prior quantization noise isometrically, causing **diffusive random-walk drift off `SO(d)`** (`||QQ^T-I||_F/√d = 0.278..0.335`, `0/5 W`).
   - **Memory-Hiding Audit:** `EF8` beats loss (`5/5 W4`, `4/5 W4A4`) ONLY via `+8.0 b/p` shadow (`12.5 b/p = +178%` vs NVFP4 — partial bit relocation; FP16/32 EF is `20.5/36.5 b/p`, strictly worse than BF16/FP32 masters!). **Impact:** Master-free full `NVFP4` training via Cayley is KILLED; viable path is Frozen-`NVFP4` base + high-precision `Q1.30` Cayley–Stiefel low-rank adapters + `0`-ULP `int64` outer reductions.

---

## 3. Candidate Acquisition Moonshots (Submitted for Brutal IC Red-Team)

1. **Grand Unification — `DetHolo-Loom` (Proof-Carrying Bit-Exact AI Silicon):**
   - Composes `M5` (`DetReduce-KV` + `DetMoLA-sm120`) $\otimes$ `M1` (`SiliCert`) $\otimes$ `M3` (`Aletheia-Loom`) into a single vertical stack: Pure-`Init` Lean `4.36.0` (`HoloIR-Rec` + `Fin n` `HTC`/`GuardedAxis` + `import all` zero-Choice + exact-$\mathbb{Q}$ IEEE-754/FP4 error envelopes closing `PTX-in-Lean`/`lemma`'s $\mathbb{R}$-vs-FP32 gap) $\to$ formally proved zero-spill Blackwell `sm_120` PTX (`bent_4`/`D*` + **2-pass exact global-max `int64` `O(log|G|)` butterfly Split-KV/Split-K** + `ncclInt64` + `0-bpw k_bias` + `V720` `13.8923°` 0%-FN pruning) $\to$ closed-loop `gVisor` RLVR superoptimization certified by an **iso-compute multi-target editor-swap** RSI gate.
   - *Core Risk:* Scope sprawl in 7 days — risks shipping a thin composite instead of one undeniable killer artifact.
2. **`M5` — `DetReduce-KV` + `DetMoLA-sm120` (Bit-Exact RL Rollout–Trainer Parity & Zero-Spill Looped/Long-Context Attention):**
   - **2-pass exact global-max** (online `int64` rescaling provably breaks order-invariance!) + `2^Q` `int64` `O(log|G|)` butterfly Split-KV + `ncclInt64` Ring/TP reduction + `0-bpw` `k_bias` + Lean-proved `V720-64B` (`13.8923°`) 0%-FN block pruning + clean-room zero-spill `DetMoLA-sm120` repairing `MoLT`'s `256–1,024`-reg spills, `O(L)` mux, `O(T^2)` copies, and recurrent 1-ULP Split-KV drift.
   - *7-Day Deliverable:* `$0` Pure-`Init` Lean `4.36.0` associativity/no-overflow (`N <= 1M`) + `MoLT` Props 1–2 proofs; `<$15` Brev `sm_120` live 0-ULP parity across `B in {1,8,32}`, Split-KV `{1,4,16,64}`, `T in {8K,32K,128K}` at `<=1.03–1.10×` BF16 FlashDecoding (`>=3×` vs `MoLT` `decoding.py` at `T=16K–32K, D=128`, `0 B` spills).
   - *Core Risk:* Attention alone is not full-model batch invariance without deterministic GEMM Split-K epilogues; `2`-pass max adds `~5–10%` overhead at short context before `V720` pruning pays back.
3. **`M3` — `Aletheia-Loom` (`HoloIR-Rec` + `leanncd` `Fin n` + `cite-audit` + Iso-Compute Weight-Space RSI):**
   - Closed-loop verified rewrite-algebra superoptimizer (finite library of Lean-proved `HoloIR-Rec` combinators curing raw-PTX `0%` cold-start) + `import all` zero-Choice + exact-$\mathbb{Q}$ FP error envelopes + `gVisor` `Oracle-Lock` + `$0` CPU `ptxas` zero-spill filter + Stage-0 stdlib `cite-audit` (`O(N+M)` coordinate quotes, phantom `\embedfile` & cancelled-CI `HEAD` catch, Zone-B PDF airlock) + **iso-token multi-target editor-swap** proving real weight-space RSI + LOC compression (directly refuting `2612.06167v1`'s harness-only ceiling).
   - *7-Day Deliverable:* `$0` Lean/CPU + `$0.50` Baseten `gVisor` + `$10–$15` Brev/Modal verifying `>=20%` valid rewrite derivations, `0` red-team/axiom escapes, beating hand-tuned baseline PTX under Thue-Morse timing, plus clean `cite-audit` release.
   - *Core Risk:* `ptxas -> SASS` remains an empirically audited (`cuobjdump`/`compute-sanitizer`) TCB step unless SASS-level checks are added; `12`-combinator rewrite search can look narrow if not tested on non-trivial Tensor Core / Flash / MoLA operators.
4. **`M1` — `SiliCert` (Bit-Exact `NVFP4` + `int64` Outer Split-K Lean→PTX + Frozen-`NVFP4`/`Q1.30` Cayley–Stiefel LoRA):**
   - Lean-proved zero-spill `bent_4`/`D*` `sm_120` PTX fused with native FP4 Tensor-Core inner MMA + `O(log|G|)` `int64` outer Split-K epilogue (`0` ULP across Split-K `{1,2,4,8}`, `>85%` cuBLASLt SOL) + Frozen-`NVFP4` base with `Q1.30` fixed-point Cayley–Stiefel LoRA (`~95%` master-weight reduction, zero BF16 carry-freeze).
   - *Core Risk:* Probe 2 already killed full master-free `NVFP4`; buyers may view Frozen-`NVFP4` + LoRA as QLoRA-adjacent unless bit-exact Split-K + formal PTX soundness differentiates sharply.
5. **`M6` — `Hodge-MoE` (2-Level Power-Sinkhorn + Exact Beckmann–Hodge–Farkas Curl-Free Hot-Replica MoE Router):**
   - Level-1 `1/4`-contraction Power-Sinkhorn for heterogeneous expert types; Level-2 exact discrete Beckmann–Hodge–Farkas dual bias potentials $\phi_v$ (`<20 µs` persistent-SMEM PDHG) eliminating cyclic All-to-All thrashing across fungible hot-expert replicas on multi-node fat-trees (`EP >= 16`).
   - *Core Risk:* Biggest payoff requires multi-node `EP >= 16..256` IB+NVLink clusters (cannot execute live multi-node IB on current `$89.72` Brev single-node `sm_120` budget—only simulation + single-GPU persistent-SMEM latency!).
6. **`M7` — `Transverse-Tomograph` (Continuous-Modality Forensics & Zero-Op Isomorphic-Gauge Steering):**
   - `2.54M×` $\phi_\varepsilon$ VLM/continuous-input tamper/quantization forensics + `PAQ` wrapper detection + zero-runtime-op `BetaEdit` weight-folded steering (`0.0` anchor leak, within-model/isomorphic-gauge only).
   - *Core Risk:* Discrete chat APIs drown $\phi_\varepsilon$ in $\sigma/\varepsilon^2$ noise; cross-architecture steering across `Diag <-> O(d_h)` is already falsified (`0/6`), limiting universality vs Wall 7's cross-family bar.
7. **`M4` — `Chiral-VLM` + Untrusted PDF/Document Airlock (Expiring Dec-9 Meta `$93.37` Monetization):**
   - Uses expiring Meta `$93.37` (expires **Dec 9 15:00 PST**) to scale `Muse-Glimmer-30B` `ft-meta` training from `1,812 -> 5,000+` leakage-free rows targeting live failure modes (`prompt_injection_card` `92.19% -> >=98%`, `benign_overlapping_modal` FPR `2.78% -> <=0.5%`) + Zone-B untrusted-PDF airlock defeating adversarial scientific PDFs (`0%` ASR vs undefended literature agents).
   - *Core Risk:* Chiral $3^t \pmod P$ + TV hysteresis math is concise once seen; static single-frame injection still relies on fine-tuned VLM weights (probabilistic semantic layer beneath the algebraic temporal/HMAC boundary).
8. **`M2` — `GaugeThermostat` (Post-Probe-1 Honesty Check):**
   - Probe 1 falsified `W(M)/d_∞` curing real H200 `L20` `signed_cone_cos`. Only full-dim `eff_rank`/`gs_stab` + outer-loop gradient-detached `GL(r)` LoRA monitoring remains intact, blocked on capturing full-dim `(B,A)` via a 20-line QR hook on Modal/Brev.

---

## 4. Exact Remaining 7-Day Execution Budget (Dec 4–11, 2026)

| Credit Pool | Available Balance | Target Hardware / Capability | Hard Constraint / Expiry |
|---|---:|---|---|
| **Meta API / `ft-meta`** | **`$93.37`** | `Muse-Glimmer-30B` fine-tuning, VLM eval, `sam-3.1` | **EXPIRES Dec 9, 2026 15:00 PST (use-or-lose in 5 days!)** |
| **NVIDIA Brev** | **`$89.72`** | `sm_120` `RTX PRO 6000` (`$4.04/hr`), `RTX 5090` (`$0.78/hr`), `H200` (`$6.48/hr`) | Single-node Blackwell `sm_120` (~22h RTX PRO 6000 or ~115h RTX 5090); NO `sm_100` B200 multi-node IB |
| **Baseten** | **`$99.99`** | `gVisor` microVM Sandboxes (`$0.00173/min` = ~57,800 VM-min) | Ideal for tamper-proof `Oracle-Lock` Lean/PTX/PDF airlock runs |
| **Modal** | **`$14.34`** | `H200` / `B200` burst runs (~1.5–2h single `H200`/`B200`) | Very tight! Reserve strictly for one surgical `B200` (`sm_100`) or `H200` parity/RLVR verification |
| **Nebius** | **`$117.98`** | Managed `v1/fine_tuning/jobs` (standby) | Fine-tuning API only (no custom raw PTX/SASS kernel profiling) |
| **Local Lean `4.36.0` / CPU** | **`$0.00`** | Pure-`Init` Lean `4.36.0`, `leanchecker`, `ptxas --gpu-name sm_120`, CPU oracles | Unmetered; eliminates >99% bad kernels/proofs before spending $1 on GPU |

**Decision Question for the Acquisition Investment Committee:** Given these exact verified assets, honest falsifications, late-2026 frontier walls, and exact 7-day budget (`$415.40` total across 5 pools + `$0` Lean/CPU, with `$93.37` Meta expiring Dec 9), what must we **brutally kill**, what is the **#1 single highest-probability acquisition breakthrough** and **#2 runner-up** executable in 7 days, what **3 undeniable killer proof-points** trigger real VP/Corp-Dev acquisition talks, and what is our **sharpest unexamined blind spot / missing counterexample**?
