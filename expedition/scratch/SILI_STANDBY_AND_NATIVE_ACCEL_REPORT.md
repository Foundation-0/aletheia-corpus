# SOP-12 Auto-Dispatch Report: Preemptible K-06 Local Standby Worker & Whole-Stack Native C11/CUDA Acceleration

- **Date (UTC):** `2026-12-05T08:55:00Z`
- **Protocol:** Aletheia Method Laws 1–5; `SOP-7`, `SOP-12` (`CS-33` zero-drop auto-dispatch + `#6525`/`#6527`/`#6529` amendments), `SOP-20` (`K-06` Host Guard), `SOP-22b`
- **Preregistration Receipt:** `$HOME/Projects/expedition/scratch/PREREG_STANDBY_AND_NATIVE_ACCEL_DEC05.md` (`sha256:c91bfdd56b37107b2fedd913f5b120b2fd585a667618114516ddc1acf7c2b4be`)
- **Artifact Directory:** `$HOME/Projects/expedition/scratch/sili_standby_accel/`
- **Silicon Tested:** Intel Core i9-11900H (AVX2/FMA/AVX-512, `cpu_feats=0x7`), 31 GiB RAM, NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB VRAM, Ampere `sm_86`, GCC 16.2.1, CUDA 13.4)
- **Law-4 Novelty / Scope Tag:** `N1` (verified engineering implementation + live hardware micro-benchmarks + exact-oracle parity; local-vs-frontier quality percentages are empirical triage priors anchored to `P443` DuoDiscover and `SiliQwen-4` live 3-pass silicon telemetry)

---

## Executive Verdict & Preregistered Kill-Gate Scoreboard

| Track / Experiment | Preregistered Kill Gates | Observed Result | Verdict |
| --- | --- | --- | --- |
| **Track A: `EXP-SILI-STANDBY-WORKER-V1`** (`sili_standby_worker.py`) | `KG-STANDBY-1..6` (`127.0.0.1` only; K-06 `flock`/`SIGUSR1`/`/yield` -> `<50 MiB` + `503 GPU_YIELDED`; `idle_ttl=120s`; `<=76 C` / `0x0EC` thermal guard; `P443` `tau>=0.5` + Victory Auditor gate; Dogfood JSONL + A/B switchboard; `>=8` R5; `3x -I`; `audit-check`) | **`12/12` R5 PASS**, `3x -I` bit-exact (`stderr=""`, payload `sha256:7b3e65e6...`), `aletheia audit-check PASS` (`0` leaks/asserts/findings) | **`PASS` (`PROMOTE_LOCAL_STANDBY`)** |
| **Track B Kernel 1: `EXP-NATIVE-DETREDUCE127-V1`** (`detreduce127.{h,c,cu}`) | `KG-DETRED-1..4` (exact parity vs Python `int`; `0` cross-order drift vs `float64`; `<=48` regs `0 B` spill `LDL/STL=0`; `ASan+UBSan stderr=""` + `>=6` R5; `>=10x` C11 at `N=1M`) | `3/3` `sm_86` kernels **`20..24` regs**, `0 B` spill, `LDL=0/STL=0`; `ASan+UBSan stderr=""`, **`9/9` R5 + CUDA overflow `-5` PASS**; **`117.75x`** C11 / **`1,419.90x`** `sm_86` kernel (`30.83x` E2E) at `N=1M` | **`PASS` (`PROMOTE_NATIVE_KERNEL`)** |
| **Track B Kernel 2: `EXP-NATIVE-BRAID-HYPERGRAPH-V1`** (`braid_hypergraph.{h,c,cu}`) | `KG-BRAID-1..4` (100% parity on real `operator_cards.json`; `<=48` regs `0 B` spill `LDL/STL=0`; `ASan+UBSan stderr=""` + `>=6` R5; `<1.0 s` & `>=10x` at `N=4,096`) | `5/5` `sm_86` kernels **`29..48` regs**, `0 B` spill, `LDL=0/STL=0`; `ASan+UBSan stderr=""`, **`8/8` R5 PASS**; **100% parity** on live `63` cards (`203.28x` C11); **`N=4,096`**: **`6.54 ms` (`1,159.86x` C11)** / **`5.50 ms` (`1,379.11x` `sm_86` kernel, `16.27 ms` E2E)** | **`PASS` (`PROMOTE_NATIVE_KERNEL`)** |
| **GPU Safety (`K-06` / `SOP-20`)** | Guarded via `host_resource_guard.py --min-mem-gib 4 --require-gpu-idle --timeout-seconds 60`; post-exit `nvidia-smi < 50 MiB` | Guarded wall `12.05 s`; post-exit **`2 MiB / 8,192 MiB`**, **`0` compute apps**, `60 C`, `21.17 W` | **`PASS`** |

---

## 1. Track A — Always-On Preemptible `K-06`-Safe Local Standby Worker (`sili_standby_worker.py`)

### 1.1 Architecture & Critical Hardware-Safety Design Choices
1. **Strict Loopback Isolation (`127.0.0.1` ONLY):**
   - `validate_loopback_host()` enforces `type(host) is str and host == "127.0.0.1"`, rejecting `"0.0.0.0"`, `"::"`, LAN IPs, `"localhost"`, and whitespace-padded strings fail-closed with `NON_LOOPBACK_FORBIDDEN` (`HTTP 403`).
2. **Process-Isolated GPU Subprocess Lifecycle (Solving the `207 MiB` CUDA Primary-Context Retention Trap):**
   - Live `Moissanite-Labs/sili-vertical` telemetry established that PyTorch/CUDA retains a ~`207 MiB` primary driver context until process exit even after `torch.cuda.memory_allocated() == 0 B`. Hosting CUDA inside the long-lived HTTP server process would therefore violate BOTH the `< 50 MiB` VRAM yield target AND `host_resource_guard.py`'s `0 competing compute apps` check.
   - `SiliVerticalSubprocessBackend` isolates the GPU runtime in a dedicated child worker process while keeping the parent HTTP daemon strictly CUDA-free (`0 MiB` VRAM). On any preemption trigger, reaping the child (`SIGTERM` -> `0.5 s` -> `SIGKILL`) destroys the CUDA context at OS level, dropping `nvidia-smi` to `~2 MiB` (`<< 50 MiB`) and `0` compute apps in `< 1.0 s`.
3. **Exact `K-06` Cooperative Preemption (`host_resource_guard.py` Parity):**
   - Verified exact lock path in `scripts/host_resource_guard.py:107-110`: `$XDG_CACHE_HOME/aletheia-locks/heavy_model_loader.lock` (default `$HOME/.cache/aletheia-locks/heavy_model_loader.lock`), plus compatibility watch on `$HOME/.cache/aletheia/heavy_model_loader.lock`.
   - `probe_k06_lock_file()` walks parent directories with `O_DIRECTORY | O_NOFOLLOW` and opens leaf files with `O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC`, refusing symlinks fail-closed (`LOCK_SYMLINK_REFUSED`), and tests contention non-blockingly via `fcntl.flock(fd, LOCK_SH | LOCK_NB)`.
   - Preemption triggers on (a) `K-06` lock contention, (b) POSIX `SIGUSR1`, or (c) `POST /yield`, immediately returning HTTP `503` (`error.code == "GPU_YIELDED"`) until cleared (and `POST /resume` refuses to clear while the `K-06` lock or thermal ceiling remains tripped).
4. **Center-2 Laptop Thermal, Acoustic & Power Guard:**
   - Lazy load-on-demand (`0 MiB` VRAM at boot -> `~13.5 W` laptop idle instead of `70.4 W` active draw).
   - `idle_ttl_s = 120.0` s auto-unload drops VRAM to `0 MiB` when swarm requests pause.
   - NVML thermal ceiling `max_temp_c = 76 C` (strictly below the `85 C` hard cliff) and active 64-bit thermal/power throttle mask `0x0EC` (`SW_POWER_CAP | HW_SLOWDOWN | SW_THERMAL | HW_THERMAL | HW_POWER_BRAKE`), explicitly excluding healthy Ampere boost-voltage ceiling `0x400` so normal laptop operation never falsely trips.
5. **First-Class 3-Family Local Standby Roster (`#6525` / `#6529`, Verified Against `ahrazzle/*` HF & `$HOME/hf-releases/`):**

| Model ID | Public HF Repo (`ahrazzle/*`) | Local Artifact / Status | Est. VRAM / RAM | Role & Exact Victory Auditor |
| --- | --- | --- | --- | --- |
| **`siliqwen-4-b2-pro`** | `ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro` | `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/siliqwen4_b2.slqw` (`READY_ON_DISK`, `11.952 tok/s`) | `6.99 GiB` / `2.23 GiB` | General `$0` triage, diff hygiene, JSON/card extraction, non-Claude pre-screen |
| **`siliqwen-2.0`** | `ahrazzle/SiliQwen-2.0` | `$HOME/hf-releases/SiliQwen-2.0/siliqwen_2.0_u1_mxfp8.slqw` (`READY_ON_DISK`) | `~2.34 GiB` / `1.46 GiB` | Ultra-light rapid triage / low-thermal-headroom fallback |
| **`silinkling-2.0`** | `ahrazzle/SilInkling-2.0` (also `SilInkling-1.0`, `SilInkling-2-Mini-FormA`) | `PUBLISHED_HF_CACHEABLE` (note: local `Inkling-2-Mini-Siliquant-A16-H1` is 2-layer probe `is_full_conversion=false`) | `~4.49 GiB` / `1.76 GiB` | Fast recurrent-loop MoE candidate generator under `P443` DuoDiscover yardstick |
| **`siligoedel-v3`** | `ahrazzle/SiliGoedel-V3` | `FIRST_CLASS_STANDBY_IN_FLIGHT` (`#6526`, `7.402 GiB @ 32K`) | `~7.40 GiB` / `2.34 GiB` | 3rd first-class local worker for Lean 4 tactic drafts paired with `lake build && lake env leanchecker --fresh` exact 0-hallucination Victory Auditor |

6. **Dogfood Flywheel (`sili_dogfood_telemetry.jsonl`) & Matched-Seed A/B Feature Switchboard (`#6529`):**
   - Every completion appends a canonical JSONL telemetry record (`O_WRONLY|O_CREAT|O_APPEND|O_NOFOLLOW`, `0o600`) logging quantitative metrics (`ttft_ms`, `decode_tok_s`, `vram_used_mib`, `vm_rss_mib`, `majflt`, `nvml_power_w`, `energy_j_per_tok`, `temp_c`, `sm_mhz`, `exact_oracle_pass`) + qualitative tags (`failure_mode`, `observation_notes`).
   - Built-in `variant_a` vs `variant_b` matched-seed switchboard toggles `packed_q5` vs `fp32` KV cache, `K=1` LoRA, Center-2 `MADV_WILLNEED`, PLE prefetch, and decoding knobs, exposing live rollups via `GET /telemetry/summary`.

### 1.2 Empirical Law-4 Local-Worker Quality Gate (`P443` DuoDiscover Convergence Invariant)
Per `#6524`/`#6527` (`P443` DuoDiscover exact-`Q` audit), fast local/cheap models (`SiliQwen-4`, `SilInkling`, `SiliGoedel`) beat frontier search (`2.10x` vs `1.97x` at `0.72x` cost) **ONLY** under a noise-filtered Kendall `tau >= 0.5` (`2*sigma` UCB, `p <= 0.05`) fast yardstick AND a sole-writer clean-room Victory Auditor. `sili_standby_worker.py` enforces this fail-closed (`HTTP 422 YARDSTICK_AUDITOR_FAILED` / `ESCALATE_TO_FRONTIER`) when `--enforce-quality-gate` is active:

| Task Class | Local Standby Admission | Est. Frontier Parity | Mandatory Yardstick / Victory Auditor | Recommended Worker |
| --- | :---: | :---: | --- | --- |
| `evolutionary_candidate_search` | **ADMIT (`$0`)** | **95% (`2.10x` search)** | **REQUIRED:** Kendall `tau >= 0.5`, `2*sigma` UCB + clean-room Victory Auditor | `silinkling-2.0` / `siliqwen-4-b2-pro` |
| `triage_classification` | **ADMIT (`$0`)** | 88% | Optional deterministic schema check | `siliqwen-4-b2-pro` |
| `hygiene_diff_prescreen` | **ADMIT (`$0`)** | 82% | Followed by `aletheia audit-check` | `siliqwen-4-b2-pro` |
| `json_operator_card_extract` | **ADMIT (`$0`)** | 80% | **REQUIRED:** `braid_matcher` fail-closed `OPERATOR_CARD_V2` schema check | `siliqwen-4-b2-pro` |
| `lean_routine_tactic_draft` | **ADMIT (`$0`)** | 74% | **REQUIRED:** `lake build && lake env leanchecker --fresh` (`0`-hallucination kernel) | `siligoedel-v3` |
| `local_non_claude_council_prescreen` | **ADMIT (`$0`)** | 72% | H4 zero-Claude first-pass defect filter before external council | `siliqwen-4-b2-pro` |
| `short_context_loop_draft` | **ADMIT (`$0`)** | 71% | Fast local recurrent-loop drafting | `silinkling-2.0` |
| `frontier_security_audit` | **ESCALATE (`422`)** | 42% (`< 70%`) | Multi-arch blinded external council (`SOP-11`) | Cloud Frontier Council |
| `public_release_signoff` | **ESCALATE (`422`)** | 40% (`< 70%`) | Independent blinded external pass (`SOP-11`/`SOP-23`) | Cloud Frontier Council |
| `novel_theorem_synthesis` | **ESCALATE (`422`)** | 35% (`< 70%`) | Deep proof architecture & counterexample synthesis | Cloud Frontier Council |

### 1.3 Standby Worker Verification Receipt (`12/12` R5 Controls, `3x -I` Bit-Exact)
- **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** Identical stdout SHA-256, `stderr == ""` (`0 B` across all 3 runs, catching and fixing Python 3.14 `HTTPError` `ResourceWarning` via explicit `exc.close()`), deterministic payload SHA-256 `7b3e65e6f8f8da93b2bd5ef2594235ca9b70b1ac85ec9ee1fdb87136054f948c`.
- **12 Domain-Valid `R5` Controls (`12/12 PASS`):** `R5_01` wildcard `0.0.0.0` rejected; `R5_02` LAN/`::`/`localhost`/trailing-space rejected; `R5_03` real `fcntl.flock` K-06 contention triggers instant unload (`0.0 MiB < 50 MiB`) + `503 GPU_YIELDED` + clean recovery; `R5_04` `POST /yield` + `503` + `POST /resume`; `R5_05` real POSIX `os.kill(pid, SIGUSR1)` preemption; `R5_06` `idle_ttl_s=120` auto-unload; `R5_07` `temp_c=77 > 76 C` thermal unload while `0x400 @ 64 C` passes; `R5_08` NVML active throttle mask `0x420` trips fail-closed; `R5_09` symlink lockfile refused (`LOCK_SYMLINK_REFUSED`); `R5_10` Quality Gate `422 ESCALATE_TO_FRONTIER` + `NaN` JSON `400` + unknown model `404`; `R5_11` `P443` DuoDiscover `tau=0.35` / `auditor=False` rejected (`422`) + live hot-swap `siliqwen-4-b2-pro -> silinkling-2.0 -> siligoedel-v3`; `R5_12` `sili_dogfood_telemetry.jsonl` + matched-seed `variant_a`/`variant_b` switchboard + invalid variant `400`.

---

## 2. Track B — Whole-Stack 7-Pillar Pure-Python -> Native Speedup Map

Ranked by **Speedup x Leverage x Transferability** across all 7 expedition pillars (clearly separating **LIVE VERIFIED** kernels built in this dispatch from **NEXT-WAVE PROJECTED** targets per Law 4):

| Rank | Pillar & Hotspot Target | Current Pure-Python Bottleneck (Verified Path) | Native C11 AVX2 / `sm_86` Pattern | Speedup (Status) | Leverage x Transferability |
| ---: | --- | --- | --- | --- | --- |
| **1** | **Verification & Swarm (`braid_matcher.py` 3-way/4-way hypergraph braiding)** | `tools/braid_matcher.py` (`3,647` LoC): Python `dict`/`set`/`Fraction` loops over `OPERATOR_CARD_V2` (`63` live cards; `14,222` `epistemic_rag.sqlite` edges) | Bitmask `LOCK x KEY` firewall + CSR + exact integer `Q` Smith score (`braid_hypergraph.{c,cu}`, `<=48` regs, `LDL/STL=0`) | **`203x–1,160x` C11 / `1,379x` `sm_86` kernel (`466x` E2E)** (**LIVE VERIFIED**) | **10/10:** Enables sub-second (`16 ms`) whole-corpus 4,096-card emergent braiding & reusable typed constraint-graph solver |
| **2** | **Bio-Connectome + RL + Consensus (`DetReduce-127b` deterministic contraction)** | Exact-`int` Python contraction loops (`S102` MaleCNS, `HALO` RLVR TSD, `Kindelia` consensus, `sili-vertical` `OrthTriad`) vs drifting `float64` | 2x-unrolled 4-wide AVX2 carry-tracked `__int128` + `sm_86` PTX `add.cc.u64`/`addc.u64` warp shuffle (`detreduce127.{c,cu}`, `20..24` regs, `LDL/STL=0`) | **`118x–174x` C11 / `1,420x` `sm_86` kernel (`31x` E2E)** (**LIVE VERIFIED**) | **10/10:** Drop-in 0-ULP reproducible reduction primitive across PyTorch/RLVR, scientific HPC, and deterministic consensus |
| **3** | **Optimization & Quantization (`math0` / `SiliQuant` lattice covering & SVP search)** | `publish/siliquant/experiments/{e8-gain-*,lattice-vs-scalar-*,incentre-vortex-*}/*.py` & `repos/math0`: Python loops over $D_4$/$E_8$/$A_{16}$ coset quantization & Voronoi radius sweeps | AVX2/AVX-512 batched Babai/Conway-Sloane nearest-point + `sm_86` warp-tiled lattice codebook search (`<=40` regs) | `80x–600x` C11 / `1,500x+` `sm_86` (*PROJECTED — Next Wave*) | **9/10:** Accelerates `SiliQuant` codebook synthesis, `math0` covering-radius certs, and Track 2B `D4*` `1.5625 bpw` packing |
| **4** | **Verification & Anti-Slop Security (`aletheia` corpus/AST/safety scanner)** | `publish/aletheia-s168-velocity-engine/aletheia/{audit_check.py,safety.py,lean_r13b.py}` (`5,599` LoC): regex + per-byte Python scans over multi-MB repos & `AUDIT_LOG.md` | C11 SIMD (`AVX2` `vpmovmskb`) Aho-Corasick / NFKC-hidden-Unicode / ELF-CRLF-secret scanner + zero-copy `mmap` (`O_NOFOLLOW`) | `40x–150x` C11 (*PROJECTED — CPU-only, 0 GPU needed*) | **9/10:** Cuts every swarm wave's `audit-check` latency from seconds to `< 20 ms`; directly reusable external OSS CLI |
| **5** | **Architecture & Silicon (`wc-opti` `ZoneAirlockGate` & `OrthTriad` streaming guard)** | `wc-opti` PDF/UTF-8/zlib airlock + streaming `D^3` jerk & cumulative-anchor verification (`#6522` `57/57` R5 controls) | C11 single-pass DFA PDF token/stream filter + branchless fixed-point `D^3` ring buffer + `detreduce127` anchor hash | `30x–120x` C11 (*PROJECTED*) | **8/10:** Sub-millisecond inline firewall for HALO Dec-13 (`<=5 ev/s` gate) and real-time `sili-vertical` runtime guard |
| **6** | **Physical Engineering (`OptiFab` $h \ge 4$ Kerr ODE / transfer-matrix sweeps)** | `publish/optifab-v04-p0-q-core/{loop.py,studies/schur-metrology-closure/*.py}`: Python/SciPy parameter sweeps over $L$-stage photonic ring cascades & Schur bounds | C11 AVX2/FMA batched RK4/transfer-matrix integrator + `sm_86` 1-thread-per-trajectory parameter sweep (`<=48` regs) | `60x–300x` C11 / `2,000x+` `sm_86` (*PROJECTED*) | **8/10:** Unlocks $10^5$-point $h \ge 4$ nonlinear optical phase diagrams locally in `< 1 s` before 3D FDTD spend |
| **7** | **Historical Heritage & RAG (`epistemic_rag_graph.py` / `bayt-al-hikma` FTS & graph traversal)** | `tools/epistemic_rag_graph.py` (`1,855` LoC, `996` nodes / `14,222` edges): Python BM25/Jaccard/multi-hop scoring | C11 CSR + SIMD bitset intersection / MinHash inverted index (shares CSR substrate with `braid_hypergraph.c`) | `25x–90x` C11 (*PROJECTED*) | **7/10:** Instant `< 5 ms` Turn-0 `SOP-19` interposition across the entire `14,000+`-edge expedition corpus |

---

## 3. Live Verified Native Kernel 1: `detreduce127` (`C11 AVX2 __int128` + `sm_86` PTX `add.cc`/`addc`)

### 3.1 Compiler, Zero-Spill SASS & Sanitizer Audit
- **C11 Build & Sanitizers:** `gcc -std=c11 -Wall -Wextra -Werror -O1 -g -march=native -fsanitize=address,undefined -fno-sanitize-recover=all` -> `PASS`, `stderr == ""`, **`9/9` R5 negative controls PASS** (`NULL` vals/out, `n=0`, `stride=0`, misaligned ptr, signed 127-bit `+`/`-` overflow `DET127_ERR_OVERFLOW (-5)`, `NaN`/`+Inf` rejection, out-of-range `frac_bits`).
- **CUDA `sm_86` `ptxas -v` & `cuobjdump --dump-sass` (`-maxrregcount=48`):**

| `sm_86` CUDA Kernel | Registers (`<=48`) | Stack Frame | Spill Stores / Loads | Shared Mem | SASS `LDL` / `STL` |
| --- | :---: | :---: | :---: | :---: | :---: |
| `det127_reduce_i64_stage1_kernel` | **24** | 0 B | 0 B / 0 B | 128 B | **0 / 0** |
| `det127_reduce_pair_stage1_kernel` | **24** | 0 B | 0 B / 0 B | 160 B | **0 / 0** |
| `det127_reduce_stage2_kernel` | **20** | 0 B | 0 B / 0 B | 160 B | **0 / 0** |

SASS confirmed **`205` `IADD3.X` / `SHFL`** carry-chain + warp-shuffle instructions and **zero** `LDL`/`STL` (including predicated forms).

### 3.2 Adversarial Catastrophic Cancellation & Cross-Order Drift (`N = 4,096`, `5` Permutations, Exact Value = `1,280.0`)

| Accumulator | Unique Outputs Across 5 Permutations | Max Absolute Error vs Exact `Q` | Bit-Exact Cross-Order Invariance |
| --- | :---: | ---: | :---: |
| **`detreduce127` (exact 127-bit fixed-point)** | **`1 / 5`** | **`0.0`** | **EXACT (`0` LSB drift)** |
| IEEE-754 `float64` naive sequential (`acc += x`) | `4 / 5` | `1,280.0` (`100%` signal lost) | FAILED |
| IEEE-754 `float64` Kahan compensated | `3 / 5` | `694.0` (`54.2%` error) | FAILED |

### 3.3 Live Silicon Throughput & Speedups (`Py exact int` vs `C11 AVX2` vs `sm_86` CUDA)

| `N` (`int64` full-range) | Py `int` Exact (ms) | C11 AVX2 `__int128` (ms) | `sm_86` Kernel (ms) | `sm_86` E2E H2D+K+D2H (ms) | C11 vs Py | `sm_86` Kernel vs Py | `sm_86` E2E vs Py | Bit-Exact Parity |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `65,536` | `2.1346` | `0.01229` | `0.00771` | `0.3926` | **`173.64x`** | **`276.72x`** | `5.44x` | **100% EXACT** |
| `262,144` | `9.0579` | `0.05526` | `0.00915` | `0.3481` | **`163.91x`** | **`990.18x`** | **`26.02x`** | **100% EXACT** |
| `1,048,576` (`1M`) | `42.2138` | `0.35849` | **`0.02973`** | `1.3692` | **`117.75x`** | **`1,419.90x`** | **`30.83x`** | **100% EXACT** |

*(At `N = 1,048,576`, `8.39 MB / 0.02973 ms = ~282 GB/s` sustained `sm_86` VRAM bandwidth on RTX 3080 Laptop, `12.06x` faster than single-core AVX2. CUDA 2-limb `det127_t` parity + signed 127-bit overflow detection `rc = -5` also verified live.)*

---

## 4. Live Verified Native Kernel 2: `braid_hypergraph` (`C11 AVX2+OpenMP` + `sm_86` Bitmask 3-Way `LOCK x KEY`)

### 4.1 Zero-Spill `sm_86` Optimization & Sanitizer Audit
- **Key Ampere Engineering Win:** Initial naive CUDA implementation spilled `44 B` / `108 B` under `-maxrregcount=48` due to 64-bit software `%`/`/` inside Euclidean GCD and holding multiple 56-byte `braid_card_t` structs live in registers. Replacing 64-bit `%`/`/` with **binary Stein GCD (`__ffsll` + shifts, zero division macros)**, streaming individual struct fields from L1, and decoupling triple deduplication (`count`/`index`) from 1-thread-per-triple exact-`Q` scoring eliminated **100% of local-memory spills** across all 5 kernels:

| `sm_86` CUDA Kernel | Registers (`<=48`) | Stack Frame | Spill Stores / Loads | SASS `LDL` / `STL` |
| --- | :---: | :---: | :---: | :---: |
| `braid_pairwise_count_kernel` | **40** | 0 B | 0 B / 0 B | **0 / 0** |
| `braid_pairwise_emit_kernel` | **47** | 0 B | 0 B / 0 B | **0 / 0** |
| `braid_triplewise_count_kernel` | **30** | 0 B | 0 B / 0 B | **0 / 0** |
| `braid_triplewise_index_kernel` | **29** | 0 B | 0 B / 0 B | **0 / 0** |
| `braid_triplewise_score_kernel` | **48** | 0 B | 0 B / 0 B | **0 / 0** |

- **C11 ASan + UBSan:** `PASS`, `stderr == ""`, **`8/8` R5 negative controls PASS** (`NULL` graph/counts, `n_cards=0`, invalid holder/key space bitmasks, zero rational denominator, non-monotonic CSR offsets, insufficient output buffer capacity, forbidden-overrides-compatible precedence, self-card key suppression).

### 4.2 Exact Real-Corpus Parity (`cartography/operator_cards.json`, `63` Live Cards)
- Verified **100.000% exact set, DI-hazard bitmask, and reduced rational Smith `EV/cost` parity** across `tools/braid_matcher.py` == `C11 AVX2` == `sm_86 CUDA`:
  - `pairwise_count = 153`, `rejection_count = 5`, `unresolved_count = 15`, `triplewise_count = 152`, exact FNV-1a checksum `0xa3893e50b721fd4a` (identical C11 == CUDA).
  - Latency on `63` cards: Pure Python pairwise+triplewise `5.170 ms` (`match_all` `34.145 ms`) -> **`C11 AVX2 0.0254 ms` (`203.28x` faster!)** -> `sm_86` CUDA kernel `0.4352 ms` (E2E `0.6148 ms`; honest Law-4 note: C11 AVX2 wins on tiny `< 500`-card graphs where PCIe/launch overhead dominates).

### 4.3 Live Whole-Corpus Synthetic Scaling (`N = 256`, `1,024`, `4,096` Cards — `100%` Exact Parity Py == C11 == CUDA)

| `N` Cards (`L` Locks) | Pairwise / Rejects / 3-Way Triples | Py Exact (ms) | C11 AVX2+OMP (ms) | `sm_86` Kernel (ms) | `sm_86` E2E (ms) | C11 vs Py | `sm_86` Kernel vs Py | `sm_86` E2E vs Py | Parity (Py=C11=GPU) |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `256` (`32`) | `7,572` / `10,860` / `20,714` | `437.41` | **`3.969`** | `4.810` | `5.672` | **`110.20x`** | `90.93x` | `77.12x` | **100% (`0x1a660df45a60a610`)** |
| `1,024` (`128`) | `30,241` / `43,487` / `82,363` | `1,770.68` | `18.400` | **`4.805`** | `8.052` | `96.23x` | **`368.53x`** | **`219.91x`** | **100% (`0x506be8761667144f`)** |
| **`4,096` (`512`)** | **`122,143` / `172,769` / `328,396`** | **`7,587.08`** | **`6.541`** | **`5.501`** | **`16.274`** | **`1,159.86x`** | **`1,379.11x`** | **`466.22x`** | **100% (`0xb7838c3bafddc90a`)** |

**Sub-Second Whole-Corpus Proof:** At `N = 4,096` cards (`328,396` 3-way co-lock convergences + `294,912` lock×key firewall evaluations), native execution finishes in **`6.54 ms` (C11 AVX2+OMP)** and **`5.50 ms` kernel / `16.27 ms` E2E (`sm_86` CUDA)** versus **`7.59 s`** in Pure Python — **`> 1,150x–1,379x` faster** with **zero float approximations and bit-identical exact rational scores**.

---

## 5. Artifact Inventory, SHA-256 Receipts & Reproducibility

| File (relative to `$HOME/Projects/expedition/scratch/`) | SHA-256 | Hygiene / Audit |
| --- | --- | --- |
| `PREREG_STANDBY_AND_NATIVE_ACCEL_DEC05.md` | `c91bfdd56b37107b2fedd913f5b120b2fd585a667618114516ddc1acf7c2b4be` | `audit-check PASS` |
| `sili_standby_accel/sili_standby_worker.py` | `2aea9f7cb999fb21bcec67daf7c74c54350611da16127f61063fdfd662f22bbc` | `3x -I` + `12/12` R5 + `audit-check PASS` |
| `sili_standby_accel/detreduce127.h` | `eb84abc060c42ae13db9210eb67eb927c3b1c960184971f57026d30df3b3d126` | `-std=c11 -Wall -Wextra -Werror` |
| `sili_standby_accel/detreduce127.c` | `1045373bb9594f78cd7b39df7a35ee1f0fef8bdb013798812331bb1981609c2f` | `ASan+UBSan` clean (`stderr=""`) |
| `sili_standby_accel/detreduce127.cu` | `60a6f0319933be7787b51aae6e09394aa097532ea025630d2ed4bd3da004eeb1` | `sm_86` `20..24` regs, `LDL/STL=0` |
| `sili_standby_accel/test_detreduce127.c` | `796858410d266b2e4388d93975ad08bf90274458f0fcab380becf47a780b4641` | `9/9` R5 controls PASS |
| `sili_standby_accel/braid_hypergraph.h` | `208c5d203d461a4f4da453b4b9d418bd80c2b0d361973e8dc0425728b7494eb4` | `-std=c11 -Wall -Wextra -Werror` |
| `sili_standby_accel/braid_hypergraph.c` | `7359764a55fe7e811b1bc8f1e70153c38f3507bc31eb4c751344a0091f3ff2f0` | `ASan+UBSan` clean (`stderr=""`) |
| `sili_standby_accel/braid_hypergraph.cu` | `fde10dbd9e1d4c6147d0f8fe19a96cfc75ae37d34b394e9f28449f52fc608580` | `sm_86` `29..48` regs, `LDL/STL=0` |
| `sili_standby_accel/test_braid_hypergraph.c` | `1d03362d8961b3e8904ffe6f1b44bd961f733d50b19ade65fc67830713bfd2af` | `8/8` R5 controls PASS |
| `sili_standby_accel/Makefile` | `4c94bacf5f9595ffd1bef2706eb10bd78b377ac1a55d74dd301d8215624daffe` | `make test-san && make sass-audit` |
| `sili_standby_accel/bench_native_kernels.py` | `70ead6b05a51d87478446a51fba0c3e1a829a4fd601fb5433258e93171c0207f` | `audit-check PASS` |
| `sili_standby_accel/gpu_bench_results.json` | `6831cefc050973ce6aa010828d6aef9dad7a3fe95d77d3afb3d12973160e34ad` | `audit-check PASS` |

### Repro Commands
```bash
export PYTHONDONTWRITEBYTECODE=1
cd "$HOME/Projects/expedition/scratch/sili_standby_accel"
make test-san && make sass-audit
python3 -I -B sili_standby_worker.py --cpu-selftest
python3 -I -O -B sili_standby_worker.py --cpu-selftest
python3 -I -B -W error sili_standby_worker.py --cpu-selftest
python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
  --exec --min-mem-gib 4 --require-gpu-idle --timeout-seconds 60 -- \
  python3 -I -B bench_native_kernels.py --mode gpu --out-json gpu_bench_results.json
```
