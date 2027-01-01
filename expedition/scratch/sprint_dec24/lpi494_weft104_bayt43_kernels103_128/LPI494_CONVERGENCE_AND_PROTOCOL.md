# `LPI-494` Phase-1 Convergence & Preregistration Protocol (`@portal-ring-neon`)

**Date:** 2027-01-01 | **Scope:** Unified Phase-1 Convergence, Adversarial Trap Audit & Preregistered Experimental Protocol covering **Track 1 (`Moissanite-Labs/kernels#128`)** and **Track 2 (Triad: `Foundation-0/bayt-al-hikma#43` $\to$ `Moissanite-Labs/weft-loom#104` $\to$ `Moissanite-Labs/kernels#103`)**
**Cross-Family Coordination:** Grok-4.7 `xhigh` Swarm AG (`grok-kernels128-algebraic-multiplier`) & Swarm AH (`grok-triad-bayt43-weft104-kernels103`)
**Host Hardware Baseline Verified T0:** NVIDIA GeForce RTX 3080 Laptop GPU (`SM_86`, `8192 MiB` VRAM, max SM clock `2100 MHz`, consumer `1:64` FP64 ratio) + Intel Core i9-11900H (`16` threads, `AVX-512F/DQ/BW/VL/VNNI/IFMA`), `31 GiB` RAM.

---

## Executive Convergence Thesis (Why Both Tracks Share One Structural Discipline)

Both `kernels#128` (`zero-aska`) and the Triad `bayt#43 -> weft#104 -> kernels#103` (`ahrazzle`) ask the **exact same scientific question in two different substrates**:

> *Does changing the intermediate algebraic/conceptual representation strictly increase useful verified computation (exact algebraic output or task-relevant reasoning accuracy) per unit of **end-to-end** silicon time, memory, and energy — once conversion/encoding, decoding, strongest fair baselines, negative controls, and failure boundaries are fully paid for?*

Both tracks share three identical failure modes that this protocol eliminates before execution:
1. **Strawman-baseline inflation** (`kernels#127` comparing split INT8 against 4,096 unbatched Python-loop FP32 GEMMs; lexical-overlap metrics confusing coarsening collisions with semantic preservation).
2. **Hidden boundary costs** (omitting `encode -> pack -> mod -> CRT -> decode` in Track 1; hiding parser/graph-construction, residual storage/access, and training supervision in Track 2).
3. **Unreported regime boundaries & negative controls** (omitting $\mathbb{R}$ ordinary real GEMM and consumer 1:64 FP64 throttling in Track 1; omitting quotation/wordplay failure controls, order-reversed non-binding discourse pairs, and oracle-vs-deployable separation in Track 2).

---

# TRACK 1: `Moissanite-Labs/kernels#128` — End-to-End Algebraic Arithmetic Compute Multiplier

## 1.1 Forensic Audit of Shipped `#127` (`studies/silicon-nt-rns-sm86/`) & `#126` (`certified_rns_schur/`)

Inspecting `bench_sm86_rns_tc.py`, `RECEIPT_GPU.json`, `ozaki_schur.py`, and `aligned_crt_rns.py` exposes **five concrete measurement holes** that `#128` must close:

1. **Five timing flaws in `k127` `bench_sm86_rns_tc.py`:**
   - *(a) Launch-bound strawman baseline:* `run_naive()` loops `for _ in range(4096): torch.mm(na, nb)` in Python (`1333.7 ms` for `Cl(0,6)` at $N=1024$), whereas the same split `8192×8192` FP32 GEMM (`fp32_reduced_ms`) took `105.60 ms` vs. `54.59 ms` for `int8_ms` (**`1.93×` GEMM-only**, not `24.43×`!).
   - *(b) Unmeasured end-to-end pipeline:* `int8_ms` timed only a single pre-packed `torch._int_mm`; `time_basis_transform` timed encode/decode separately on random `[-12, 12]` tensors with **no modular reduction, no multi-prime loop, and no CRT reconstruction**.
   - *(c) Asymmetric dtype-cast tax:* `run_fp32()` (`L305`) and `run_fp64()` (`L309`) call `a.float()` / `a.double()` *inside* the timed loop, charging input casting to FP32/FP64 but not to INT8.
   - *(d) Consumer 1:64 FP64 confound:* RTX 3080 Laptop (`SM_86`) throttles FP64 to 1/64 of FP32 (`~0.3 TFLOPS` vs. `~19 TFLOPS` FP32 vs. `~150 TOPS` INT8 TC). Raw INT8/FP64 speedups (`~70–127×`) largely measure consumer silicon throttling, not algebraic efficiency, and **must never be extrapolated to 1:2 datacenter FP64 GPUs**.
   - *(e) Missing idle/thermal telemetry & negative control:* `RECEIPT_GPU.json` logged `0 B` VRAM teardown cleanly (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`), but omitted `nvidia-smi` SM clocks, power draw (W), temperature (C), spread (IQR/min/max), batch scaling, and the ordinary real $\mathbb{R}$ negative control.

2. **Critical Mathematical Correction — Real vs. Mod-$p$ Bilinear Rank (`NO` Free MAC Collapse!):**
   Independently verified in Python (`Howell–Lafon 1975` non-commutative matrix test = `True` on $6\times 6$ non-commuting integer quaternion matrices):
   - **$\mathbb{R}$ (Negative Control):** $M_1(\mathbb{R})$, `1×` MACs. Zero algebraic advantage; RNS is pure overhead until precision exceeds exact FP64 (`> 53` output bits).
   - **$\mathrm{Cl}(0,6)$ ($\mathrm{Spin}(6)$):** Already splits **over $\mathbb{R}$ and $\mathbb{Z}[1/2]$** as $M_8(\mathbb{R})$ (`det = 2^96`). A **single packed $(8N)\times(8N)$ FP32/FP64 real GEMM** already achieves the full **`8×` MAC collapse** (`4096 -> 512`) **without RNS**! RNS competes *only* via INT8 TC throughput + $O(B)$ wide-integer scaling vs. $O(B^2)$ Ozaki.
   - **Hurwitz $\mathcal{O}_{D_4}$ ($\mathbb{H}$):** Over $\mathbb{R}$, non-commutative **Howell–Lafon-8** (verified matrix-safe over $\mathbb{Z}$, exact division by 2 on even sums) achieves **`8 N^3` MACs (`2×` collapse, identical to $M_2(\mathbb{F}_p)$!)** via 8 $N\times N$ real GEMMs (+1-bit sum expansion & 16 matrix adds); Gauss-12 achieves `12 N^3` with no `/2`. Split $M_2(\mathbb{F}_p)$ wins only on **monolithic $(2N)\times(2N)$ launch/cache consolidation + INT8 TC + linear-$B$ wide RNS**.
   - **Dirac $\mathrm{Cl}(1,3) \cong M_2(\mathbb{H})$:** Applying Howell–Lafon-8 to $M_2(\mathbb{H})$ over $\mathbb{R}$ already achieves **`64 N^3` MACs (`4×` collapse, identical to $M_4(\mathbb{F}_p)$!)** via 8 real $(2N)\times(2N)$ GEMMs.
   - **Coxeter $E_8$ / Zorn mod 256:** Non-associative octonion matrix multiplication breaks naive matrix-level Cayley–Dickson Karatsuba (`d*b` vs `b*c*` order mismatch!), so `Zorn(Z/256Z)` (`32 N^3`, `2×` collapse via low-byte `& 0xFF` mask, zero modular division) genuinely reduces bilinear GEMM count vs. `64 N^3` real schoolbook and `48 N^3` block-Gauss.

3. **Critical Bit-Width Ceiling Trap — `input_bits` vs. `output_bits` (`333.88`-Bit Single-Byte Odd-Prime Pool Limit):**
   - All **53 odd primes $\le 251$** have product capacity $\lfloor \log_2 \prod p \rfloor = \mathbf{333.88\text{ bits}}$ (exact odd-prime pool in `#127`).
   - An $N\times N$ matrix product in a $d$-dimensional algebra with $B_{\text{in}}$-bit signed inputs requires $B_{\text{out}} = 2 B_{\text{in}} + \lceil\log_2(N d)\rceil + 1$ output bits (at $N=1024$):
     - $B_{\text{in}} = 64 \implies B_{\text{out}} = 140\text{–}146\text{ b}$ (`19–20` primes, **fits 8-bit pool**).
     - $B_{\text{in}} = 128 \implies B_{\text{out}} = 268\text{–}274\text{ b}$ (`38–39` primes, **fits 8-bit pool**).
     - $B_{\text{in}} = 180 \implies B_{\text{out}} = 372\text{–}378\text{ b}$ (**EXCEEDS 333.88-bit 8-bit odd-prime pool!**).
     - $B_{\text{in}} = 256 \implies B_{\text{out}} = 524\text{–}530\text{ b}$ (**EXCEEDS 8-bit pool!**).
   - **Mandatory Disambiguation Rule:** Track 1 MUST explicitly test **BOTH**:
     - **Regime I (Exact Output Dynamic Range `B_out ∈ {64, 128, 180, 256}` bits)** — matching `#126`'s CRT-180 definition (`B_in <= 25, 57, 83, 121` bits at $N=1024$), where single-byte odd-prime RNS (`<= 251`) fits natively (`10, 19, 26, 37` primes); AND
     - **Regime II (Wide Input Precision `B_in ∈ {64, 128, 180, 256}` bits)** — explicitly documenting the `333.88`-bit single-byte prime ceiling and switching `180/256`-bit inputs to **2-limb/INT16 primes (`p <= 32749`) or composite moduli** (and reporting the exact overhead of breaking single-byte INT8 packing!).

## 1.2 Preregistered Experiment 1 Matrix (Strongest Fair Baselines & Full E2E Telemetry)

### Algebras & Shapes
- **Algebras (5):** `R` (**mandatory negative control**), `Hurwitz O_{D4}` ($d=4$), `Dirac Cl(1,3)` ($d=16$), `Cl(0,6) / Spin(6)` ($d=64$), `Zorn-E8 mod 256` ($d=8$, modular ring $\mathbb{Z}/256\mathbb{Z}$).
- **Dimensions & Batches:** $N \in \{64, 128, 256, 512, 1024\}$ (within 8 GiB VRAM cap for $d=64$), batch $B_{\text{batch}} \in \{1, 4, 16\}$ (for $N \le 256$).
- **Precision Tiers (Apples-to-Apples Bit-Exact):**
  1. **Exact small-integer / mod-256 tier:** `B_out <= 24` (exact FP32), `B_out <= 31` (exact INT8->INT32), `B_out <= 53` (exact FP64), and `Zorn mod 256` (`K <= 33,286` signed, 8-GEMM schedule).
  2. **Wide exact integer tiers:** `B_out ∈ {64, 128, 180, 256}` AND `B_in ∈ {64, 128}` (plus ceiling characterization at `B_in = 180, 256`).

### Required Fair Baselines (Same Input/Output Representation, Zero Strawmen)
For every `(algebra, N, precision)` cell where exactness holds, compare:
1. **`schoolbook_fp64/int64`:** Direct $d^2$ component GEMMs (batched, no Python cast inside timed loop!).
2. **`alg_opt_real` (Strongest Real Algebraic Baseline):**
   - `R`: single `torch.mm` (FP64/FP32) / `int64` CPU OpenBLAS/AVX-512;
   - `Hurwitz`: **Howell–Lafon-8** (`8` $N\times N$ GEMMs) & **Gauss-12** (`12` $N\times N$ GEMMs);
   - `Cl(1,3)`: **$M_2(\mathbb{H})$ + Howell–Lafon-8** (`8` $(2N)\times(2N)$ GEMMs);
   - `Cl(0,6)`: **Real $M_8(\mathbb{R})$ split** (`1` $(8N)\times(8N)$ GEMM, exact over $\mathbb{Z}[1/2]$);
   - `Zorn-E8`: Direct 64-GEMM schoolbook + 32-GEMM mod-256 Zorn in FP64/FP32/INT8.
3. **`ozaki_fp64` & `ozaki_fp32` (Strongest Wide-Integer FP Baselines from `#126`):** Concat-fused & symmetric-Gram Ozaki schedules ($\beta = \lfloor(53 - \lceil\log_2(2K)\rceil)/2\rfloor$ for FP64, $\beta_{32} = \lfloor(24 - \lceil\log_2(2K)\rceil)/2\rfloor$ for FP32 — note FP32 avoids consumer 1:64 FP64 throttling!).
4. **`split_int8_rns`:** Complete `encode (mod p_i + basis map) -> int8 pack -> torch._int_mm -> mod p_i -> inverse basis -> Garner/CRT -> decode`.
5. **`mp_cpu_exact`:** Exact CPU multiprecision (`Python int` / GMP-backed if present) baseline for small $N$ & reference oracle.

### Complete End-to-End Stage Breakdown & Cold vs. Amortized Reuse
Every timed row MUST record **separate stage wall times (ms)** and their exact sum:
- `t_h2d_ms` (host-to-device input transfer bytes + time, cold only)
- `t_encode_pack_ms` (modular reduction + basis change + int8 packing)
- `t_gemm_ms` (core `torch._int_mm` / `torch.mm` launches)
- `t_mod_crt_decode_ms` (post-GEMM `% p_i`, inverse basis, Garner/CRT reconstruction)
- `t_d2h_ms` (device-to-host output transfer, cold only)
- **Cold single-shot ($R=1$):** `t_cold = t_h2d + t_encode_pack + t_gemm + t_mod_crt_decode + t_d2h`
- **Amortized reusable-packed ($R \in \{1, 4, 16, 64\}$ steps, e.g., fixed packed weight $W$ or multi-step recurrence):** `t_amort(R) = (t_encode_pack_W)/R + t_encode_X + t_gemm + t_mod_crt_decode` (and fully-in-RNS $R$-step chains where CRT runs only once at step $R$!).
- **Telemetry & Guarded Idle Hardware Protocol (`K-06`):**
  - Run strictly via `host_resource_guard.py --require-gpu-idle`.
  - Pre-run warmup (`>= 5` reps), timed repeats (`>= 10` reps for $N \le 512$, `>= 5` for $N=1024$), report **median, IQR, min, max**, kernel launch count, peak allocated VRAM (bytes), total bytes transferred, and **0 B VRAM teardown**.
  - Sample `nvidia-smi --query-gpu=clocks.sm,clocks.mem,power.draw,temperature.gpu,pstate` BEFORE, DURING (100 ms polling thread), and AFTER; report `energy_mJ = mean_power_W * median_wall_ms` (explicitly marked board-level NVML, NOT wall-socket) and tag `UNCONTROLLED_LAPTOP_NOT_CLAIMED` if SM clock drifts $> 5\%$ or mobile thermal throttling engages.
  - **Independent Bit-Exact Verification Gate:** Every cell verifies `0` discrepancies against arbitrary-precision Python `int` oracle on **4 adversarial input distributions**: (i) uniform signed `[-cap, cap]`, (ii) extreme alternating-sign cancellation (zero true output from maximal partial products), (iii) exact accumulator ceiling $K \cdot r \cdot B_{\max}^2 = 2^{31}-1$ (and $2^{53}-1$ for FP64), and (iv) intentional overflow witness (`+1` past cap must trigger explicit guard error, never silent wrap!).
  - **Strict Metric Separation:** Never multiply `op_collapse_ratio`, `crt_bits`, and `wall_speedup` into one composite number; print three separate columns (`alg_mac_ratio`, `crt_bit_range`, `measured_e2e_speedup_vs_strongest_fair`).

## 1.3 Preregistered Experiment 2 (Cost-Model Selector & Real Workloads)

- **Cost Model Selector `select_representation(algebra, M, N, K, B_in, B_out, reuse_steps, signed, device_profile)`:**
  - Predicts total latency & energy from calibrated hardware roofline parameters `(T_int8_tops, T_fp32_tflops, T_fp64_tflops, BW_gbps, launch_us, crt_us_per_prime)` plus exact accumulator feasibility constraints ($r K m_{\max}^2 < 2^{31}$ for INT8, $2 K (2^\beta-1)^2 < 2^{53}$ for Ozaki-FP64, $B_{\text{out}} \le 333$ for 8-bit odd-prime pool).
  - **Negative Control Gate:** On `algebra == "R"`, selector MUST route to standard real GEMM (`fp64`/`fp32`/`int8`) for all `B_out <= 53` and ONLY invoke real RNS when wide-integer `B_out > 53` beats Ozaki-FP64/FP32!
  - **Evaluation:** Compare automatic selector against EVERY single fixed representation across a 40+ workload grid; report win/tie/loss count and worst-case regret (`T_selected / T_oracle_best - 1`).
- **Two Real End-to-End Demonstrations (Bit-Exact Matched Semantics):**
  1. **Scientific Exact Linear Algebra (from `#126` & Buckmaster certificates):** Certified exact Schur-complement block update $S = D - C A^{-1} B$ (cleared integer denominator / adjugate / Gram block $G = A^\top A$) at `64/128/180`-bit exact output — comparing naive multiprecision, Ozaki-FP64/FP32, and selector-chosen RNS (measuring full encode->compute->CRT->decode).
  2. **Geometric / Spinor Neural Layer:** Bit-exact `Cl(0,6)` ($\mathrm{Spin}(6)$) and Hurwitz quaternion linear projection $Y = X W + b$ (`batch_tokens ∈ {64, 256, 1024}`) comparing schoolbook, packed real $M_8$/Howell–Lafon-8, and split-INT8 RNS (cold vs. reusable packed weights $W$). **Strict Scope Guard:** Report strictly as structured layer kernel throughput; make **ZERO** claims about neural model accuracy or general transformer serving!

---

# TRACK 2: Shared Triad (`bayt-al-hikma#43` $\to$ `weft-loom#104` $\to$ `kernels#103`)

## 2.1 Synthesis of Historical Lessons Across All Three Repos (Must-Test Obstructions)

Every design choice below directly enforces a verified finding from prior studies so the Triad cannot reproduce known blind spots:

1. **Root-Coarsening Reversal (`bayt-al-hikma` `AUDIT-091-V2` §2.2):** Absolute Jaccard overlap rose monotonically `raw < rasm < stem < root`, but per-layer $B=250$ shuffle-null lift **reversed strictly** (`raw 2.11× > rasm 1.68× > stem 1.65× > root 1.49×` at $W=20$) due to homography/coarsening collision inflation (`rasm_homography_collision_inflation`). **Rule:** Never score a candidate conceptual representation $C$ on raw lexical/edge overlap; ALWAYS score **(i) task-relevant inference recovery, (ii) false-merge collision rate on adversarial minimal pairs, and (iii) null-normalized lift**.
2. **Lexical Loss $\neq$ Semantic Loss (`bayt-al-hikma` `AUDIT-094-V2` & `s92`):** Published `34–46%` same-lemma, `68–73%` cross-lemma, and `91.76%` cross-discipline lexical-edge losses vary from `24.3%` to `64.0%` by stemmer/stoplist. **Rule:** `bayt#43` must output a **2×2 decoupling table**: `(lexical overlap high vs. low) × (semantic inference preserved vs. broken)`.
3. **Bottleneck Erasure of Negation & Scope (`kernels#103` PR `#106`):** Narrow unwhitened bottlenecks wiped out negation directions (`72/72` possessive negations written as facts). **Rule:** Report **negation/scope/evidentiality minimal-pair accuracy as a hard veto gate**, never buried inside overall accuracy!
4. **Non-Binding Discourse & Order/Recency Bias (`kernels#103` PR `#110`):** Lazy provenance graph achieved `62/72` clean 512K retrieval but accepted non-binding entries `31/72` (`31/36` when placed last!). **Rule:** Every discourse/evidentiality test pair MUST include **binding-status reversal AND presentation-order swap**!
5. **Single-Threshold Impossibility (`weft-loom#97`):** With valid singleton `1/4 <` invalid competitor `1/2 <` true winner `3/4`, no scalar threshold separates valid singletons from contested winners. **Rule:** Arm D (Adaptive Residual Access) and graph cores MUST decouple **ambiguity/abstention gating** from **contested-candidate selection**!
6. **Batch-Invariance & Determinism (`kernels#103` BF16 `+0.083 -> -0.181` drift):** CPU-scale Track 2 runs strictly in deterministic FP64/FP32 with an explicit **batch-1 vs. batch-$B$ invariance check** (`max |Δlogit| < 1e-6`).
7. **Synthetic Analytical Probes (`Foundation-0/math0#632–638`):** Include a lightweight synthetic probe inspired by `#634` (abelian signed transport vs. non-abelian boundary) and `#637` (skew-majority cycle lock) contrasting **irreversible/lossy pooling updates** (which erase polarity/role/evidentiality distinctions) against **reversible/persistent typed state**.

## 2.2 Shared Benchmark Schema (`Bayt al-Hikma #43` $\to$ Delivered to `Weft-Loom #104` & `Kernels #103`)

- **Permissive & Reproducible Corpus (`CPU-scale`, zero external spend):**
  - **5 Typologically Distinct Languages:**
    1. **Arabic (`ar`)** — non-concatenative trilateral root + *wazn* derivational morphology (`Form I` vs. causative `Form II/IV` vs. reflexive `Form V/VIII`, dual/gender agreement, explicit negation `لا/لم/ليس`).
    2. **English (`en`)** — analytic SVO, auxiliary/scope/modal syntax, lexicalized causatives & evidential hedges (`reportedly`, `allegedly`).
    3. **Turkish (`tr`)** — agglutinative SOV with **obligatory grammatical evidentiality** (`-di` direct witnessed past vs. `-miş` indirect/hearsay past — a classic case where an English-centric invariant `C` would falsely erase task-relevant epistemic truth!).
    4. **Japanese (`ja`)** — SOV with explicit topic/focus particles (`は` vs. `が` scope), case markers (`を/に`), and evidential/hearsay markers (`そうだ / らしい`).
    5. **Swahili (`sw`) — STRICTLY HELD-OUT UNSEEN LANGUAGE** (agglutinative Bantu noun-class agreement + tense/negation prefixes `ha-`), **never seen during encoder/model training**, used exclusively for cross-lingual zero-shot/transfer evaluation!
  - **Independent Surface Realization (Anti-Translationese):** Every semantic world generates **native-structure paraphrases within each language** AND **independent language realizations from the world state** (NOT chain-translating English $\to$ Arabic!), plus a small **qualitative classical/scientific passage probe** (e.g., Ibn al-Haytham / al-Bīrūnī excerpts from pinned `bayt-al-hikma` corpora with contested interpretations explicitly labeled `UNCERTAIN` rather than flattened to ground truth!).
- **Strict Split Isolation (Zero Leakage):**
  - Split **by underlying semantic world ID AND composition/template family AND held-out language (`sw`)** — NEVER random sentence splits!
  - Splits: `train_worlds` (60%), `val_worlds` (20%, used for hyperparameter & threshold selection), `test_unseen_worlds` (20%, disjoint entities, disjoint templates, unseen composition depths, plus `test_unseen_lang_sw`).
- **6 Task Families + Paired Adversarial Minimal Pairs:**
  1. **Relational reasoning** (2-hop / 4-hop kinship, mentorship, causal chains),
  2. **Logical entailment** (quantifiers `all/some/none`, conditional `if-then`, contrapositive),
  3. **Numerical problem solving** (exact quantities, unit/ratio transfers, arithmetic updates),
  4. **Multi-hop recall & distractor scaling** (sequence lengths $L \in \{32, 64, 128, 256, 512\}$ tokens via matched distractor clauses; depths $D \in \{1, 2, 4\}$),
  5. **Contradiction, correction & retraction** (order-swapped binding vs. non-binding statements, live updates vs. quoted/hypothetical non-updates),
  6. **Mandatory Failure Controls (Exact Quotation & Wordplay/Morphological Pun):** Queries whose answer *intrinsically depends on expression residual $R$* (e.g., *"Which exact word/root appeared inside the quotation marks?"*, Arabic *jinās*/root-homograph pun, English/Turkish surface-form count) — where **Arm B (invariant-only) MUST fail** and **Arm D (adaptive residual) is tested on selective recovery**!
- **Adversarial Minimal-Pair Battery (High Surface Overlap, Opposite Semantic Label):**
  - Negation (`X is Y` vs `X is not Y`, including possessive/embedded forms),
  - Agent/patient role swap (`Ali taught Maya` vs `Maya taught Ali`; Arabic `Form I` vs `Form IV` causative swap!),
  - Quantifier & scope flip (`All A are B` vs `Some A are B`; `Not every A...` vs `Every A is not...`),
  - Temporal/tense & modality (`completed` vs `will` vs `might`),
  - **Evidentiality** (`witnessed` `-di` vs `hearsay/reported` `-miş` / `そうだ` — testing whether $C$ preserves evidential certainty!),
  - **Ambiguous coreference** (explicit ground-truth label `UNCERTAIN` — penalizing models that fabricate canonical facts!).
- **Strict `C` vs. `R` JSONL Record Schema:**
  - `world_id`, `template_family`, `split`, `lang`, `task_family`, `hop_depth`, `seq_len_bucket`, `minimal_pair_id`, `pair_perturbation_type`
  - `surface_text` (exact UTF-8 input bytes), `query_text`, `target_lang`, `gold_answer`, `ambiguity_flag` (`CERTAIN | UNCERTAIN`), `requires_residual` (`bool`)
  - `diagnostic_gold_C` (**ORACLE DIAGNOSTIC ONLY — FORBIDDEN to deployable arms!** Typed hypergraph: entities, typed edges/roles, polarity, quantifier/scope, tense, modality, evidentiality, numeric values, uncertainty flags)
  - `diagnostic_gold_R` (language ID, surface word order, register, exact quoted spans, morphological root/form metadata)
  - **Anti-Leakage Runtime Guard:** Deployable arm runners MUST receive stripped records with `diagnostic_gold_C` and `diagnostic_gold_R` **physically absent** from the input dictionary (verified by SHA-256 input contract & mutation test!).

## 2.3 Matched Arms `A–F` + 6 Controls (`Weft-Loom #104`)

All deployable learned arms use **matched parameter counts ($\pm 5\%$), identical training worlds, identical optimizer budget, and 5 paired random seeds** (`seeds = [101, 202, 303, 404, 505]`, reporting mean $\pm$ std + paired Wilcoxon/sign-test & Holm-Bonferroni across families):

| Arm / Control | Representation & Information Access | What Hypothesis It Isolates |
|---|---|---|
| **Arm A1** | Ordinary Token Transformer (raw surface tokens) | Standard attention baseline |
| **Arm A2** | Matched Token Recurrent / GRU baseline | Constant-state recurrence baseline |
| **Arm B** | **Invariant-Only:** Learned $E(x) \to C$ (trained *only* on train-world alignment); discards tokens & $R$ before core; decodes to `target_lang` | Strongest language-as-interface hypothesis (expected to fail quotation/wordplay!) |
| **Arm C** | **Split Representation:** Core reads *only* $C$; $R$ stored separately strictly for output realization (core blocked from reading $R$) | Separates reasoning-time vs. realization-time residual value |
| **Arm D** | **Adaptive Residual Access:** Core runs on $C$, emits learned uncertainty/gate query (decoupled from contested-margin head per `weft#97`) to fetch bounded $R$ spans when needed | Tests whether selective $R$ access recovers quotation/evidentiality/ambiguity at net compute win |
| **Arm E** | **Dual Stream:** Surface token stream + conceptual graph/latent stream with gated cross-attention (ablate fixed vs. learned fusion) | Tests interactive text+concept co-reasoning |
| **Arm F** | **Non-Graph Conceptual Latent:** Identical cross-language supervision & bottleneck bit-budget as Arm B/C, using continuous compressed latent sequence (**no graph**) | Separates **abstraction/alignment gain** from **explicit graph topology gain** |
| **Ctrl-1** | Matched generic pooling/compression (same bottleneck bits, NO cross-language semantic alignment) | Rules out generic compression artifact |
| **Ctrl-2** | Learned graph WITHOUT cross-language alignment | Isolates cross-lingual invariance supervision |
| **Ctrl-3** | Single-pivot-language translation (`x -> en -> Arm A1`) | Tests whether "language-independent $C$" beats simply pivoting to English |
| **Ctrl-4** | Retrieval-only baseline with equal information access | Rules out shallow lexical/span retrieval shortcuts |
| **Ctrl-5** | **Shuffled graph** (negative control: randomly permutes edge endpoints/roles) | Verifies graph structure is genuinely used (must collapse on relational/role-swap!) |
| **Ctrl-6** | **Oracle conceptual graph (`diagnostic_gold_C`)** | **DIAGNOSTIC CEILING ONLY** — strictly separated from deployable arms! |

## 2.4 Full End-to-End Cost Instrumentation & Pareto Promotion Gate (`Kernels #103`)

**CPU-First Mandate:** Execute strictly on the shared CPU fixture first; **zero duplicate GPU/training runs** until an arm passes semantic and end-to-end CPU Pareto gates!

- **Un-Hidden End-to-End Cost Accounting (Every Arm, Every Seed, Every $L \in \{32, 64, 128, 256, 512\}$ and Depth $D \in \{1, 2, 4\}$):**
  1. `encode_construct_flops` & `encode_construct_ms` (tokenization + encoder $E(x)$ + graph/latent construction),
  2. `state_bytes` (`input_bytes`, `concept_C_bytes`, `concept_edges_count`, `residual_R_bytes`, `output_bytes`),
  3. `core_reason_flops` & `core_reason_ms` (transformer / recurrent / graph-core updates),
  4. `residual_access_flops` & `residual_access_ms` (Arm C/D/E retention, gating, span lookup, recomputation),
  5. `decode_realize_flops` & `decode_realize_ms` (output decoding into `target_lang`),
  6. `train_align_flops` (reported explicitly as separate amortization overhead — never hidden!),
  7. `peak_mem_bytes` (`tracemalloc` peak) & `energy_proxy` (measured CPU RAPL Joules if readable, otherwise explicitly labeled `FLOPs_per_correct_answer` & `wall_ms_per_correct_answer` — never mislabeled as measured Joules!).
- **Strict Promotion & Kill Gates (Preregistered):**
  - **Gate P1 (Semantic Integrity):** Held-out world + minimal-pair accuracy (negation, role-swap, scope, evidentiality, order-swapped non-binding) must NOT drop by $> 2.0$ pp vs. matched Arm A1/A2; ambiguity (`UNCERTAIN`) abstention $\ge 80\%$.
  - **Gate P2 (Failure-Control Honesty):** Arm B MUST exhibit measurable failure on quotation/wordplay controls (validating the benchmark!); Arm D is evaluated on recovering $\ge 85\%$ of Arm A1's failure-control accuracy while triggering residual fetch on $< 35\%$ of non-quotation queries.
  - **Gate P3 (End-to-End Pareto Win):** Deployable arm strictly dominates Arm A1, Arm A2, Ctrl-1 (generic compression), Ctrl-3 (pivot-`en`), and Arm F (if claiming graph advantage) in **total end-to-end FLOPs/wall-ms per correct answer** across 5 paired seeds (Holm-Bonferroni $p_{\text{adj}} \le 0.05$), with explicit sequence-length crossover $L^*$ documented.
  - **Negative-Result Commitment:** If ALL gains vanish once `encode + graph + residual + decode` or matched compression (`Ctrl-1` / `Arm F`) are counted, record **`DO_NOT_PROMOTE`** honestly and publish the exact semantic-erasure / overhead breakdown!

---

## Cross-Family Injection Checklist (Swarms AG & AH)

1. **Inject into Swarm AG (`grok-kernels128-algebraic-multiplier`):**
   - Warn `@k128-exact-baselines` & `@k128-e2e-gpu-bench` about: (i) the **5 specific flaws in `k127_bench.py`** (no dtype casts inside timed FP32/FP64 loops, no unbatched 4096-call strawman!), (ii) **exact non-commutative Howell–Lafon-8 (`8 N^3`) for Hurwitz & $M_2(\mathbb{H})$ (`64 N^3`) for `Cl(1,3)` + real $M_8(\mathbb{R})$ (`512 N^3`) for `Cl(0,6)`** as mandatory strongest real baselines, (iii) the **`333.88`-bit single-byte odd-prime pool ceiling** requiring explicit `B_out` vs `B_in` disambiguation at `180/256` bits, and (iv) consumer RTX 3080 **1:64 FP64 throttle** disclosure (add FP32 Ozaki + real INT8 RNS baselines!).
2. **Inject into Swarm AH (`grok-triad-bayt43-weft104-kernels103`):**
   - Equip `@bayt43-benchmark`, `@weft104-arms-engine`, and `@kernels103-cost-profiler` with: (i) **`bayt` root-coarsening reversal** (must score collision rate + null-normalized lift, never raw overlap!), (ii) **`kernels#103` `#106`/`#110` traps** (possessive negation bottleneck erasure + order-swapped non-binding recency bias!), (iii) **`weft#97` threshold impossibility** (decouple Arm D's ambiguity gate from contested margin!), (iv) **physical stripping of `diagnostic_gold_C/R`** from deployable arm inputs + batch-invariance check, and (v) **`math0#634/#637` synthetic lossy-vs-reversible state control**.
