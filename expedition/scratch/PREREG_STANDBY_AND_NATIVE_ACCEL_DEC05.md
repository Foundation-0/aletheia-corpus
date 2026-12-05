# Preregistration Amendment: K-06 Local Standby Worker & Whole-Stack Native C11/CUDA Acceleration

- **Amendment ID:** `PREREG-STANDBY-NATIVE-ACCEL-2026-12-05`
- **Timestamp (UTC):** `2026-12-05T08:35:00Z`
- **Protocol:** Aletheia Method Laws 1–5; `SOP-7`, `SOP-12` (`CS-33` zero-drop auto-dispatch), `SOP-20` (`K-06` Single-Loader Host Guard), `SOP-22b` (Emergent Multi-Thread Braiding)
- **Workspace:** `$HOME/Projects/expedition/scratch/sili_standby_accel/`
- **Host Silicon Target:** Intel Core i9-11900H (AVX2/FMA/AVX-512), 31 GiB RAM, NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB VRAM, Ampere `sm_86`, GCC 16.2.1, CUDA 13.4)
- **Exact K-06 Lock Path Verified:** `$XDG_CACHE_HOME/aletheia-locks/heavy_model_loader.lock` (default `$HOME/.cache/aletheia-locks/heavy_model_loader.lock`, per `scripts/host_resource_guard.py:107-110`), plus legacy watch compatibility on `$HOME/.cache/aletheia/heavy_model_loader.lock`.

---

## 1. Track A — Preemptible K-06-Safe Local Standby Worker (`EXP-SILI-STANDBY-WORKER-V1`)

### Hypothesis (`H-STANDBY-1`)
A localhost-only (`127.0.0.1` strictly enforced) OpenAI-compatible HTTP daemon (`sili_standby_worker.py`) wrapping `Moissanite-Labs/sili-vertical` (`Slqw4NativeRuntime`, with pluggable backend registry supporting `SiliQwen-4`, `Inkling-2-Mini`, and future `SiliGoedel-V3` once materialized) can operate as a `$0` preemptible local team worker on an 8 GiB RTX 3080 laptop without interfering with foreground GPU experiments or burning idle laptop power (`70 W`), satisfying all of:
1. **Strict Loopback Isolation:** Refuses any non-loopback bind address fail-closed.
2. **Hard Cooperative `K-06` Preemption:** Detects exclusive `flock` contention on `$HOME/.cache/aletheia-locks/heavy_model_loader.lock` (and legacy `$HOME/.cache/aletheia/heavy_model_loader.lock`), `SIGUSR1`, or `POST /yield`, immediately releasing resident GPU/runtime state (`< 50 MiB` VRAM within `< 1.0 s`) and returning HTTP `503` (`error.code == "GPU_YIELDED"`) to inference requests until lock release and explicit/automatic recovery.
3. **Center-2 Thermal, Power & Acoustic Guard:** Event-driven lazy loading (0 GiB VRAM at startup), idle auto-unload after `idle_ttl_s = 120` s, and NVML thermal/throttle protection (`temp_c > 76 C` or active thermal/power throttle mask `0x0EC`) triggering throttle/unload so the laptop avoids sustained `70 W` idle draw.
4. **Verification:** `--cpu-selftest` passes `3x -I` bit-exact parity (`-I -B`, `-I -O -B`, `-I -B -W error`) with `>= 8` domain-valid `R5` negative controls and `aletheia audit-check --safety-scan --include-host-hygiene` `PASS`.

### Matched Control & Law-4 Local-Worker Quality Gate
- **Baseline:** Cloud frontier LLM API calls (`>$0` per token, rate-limited) vs local `SiliQwen-4` (`11.952 tok/s` thermally soaked, `6.989 GiB` VRAM, `2.23 GiB` RAM, `$0/tok`, 3-pass deterministic).
- **Quality Admission Bar:** Empirical triage split defining tasks admitted to `$0` local standby (`>= 70%` parity with frontier on triage, diff/hygiene pre-screening, structured JSON/operator-card extraction, Lean 4 routine tactic drafts, local non-Claude council pre-screen) versus tasks strictly retained on frontier models (adversarial multi-file security audits, novel theorem synthesis, subtle concurrency/memory-model bugs, public release sign-offs).

### Falsifiable Kill Gates (`KG-STANDBY-1..4`)
- **`KG-STANDBY-1`:** Any non-loopback host (`0.0.0.0`, `::`, LAN IP, external hostname) accepted instead of raising fail-closed error -> **`HONEST_KILL`**.
- **`KG-STANDBY-2`:** Active `K-06` `flock`, `SIGUSR1`, or `POST /yield` fails to unload runtime state within `< 1.0 s` or serves `200` instead of `503 GPU_YIELDED` -> **`HONEST_KILL`**.
- **`KG-STANDBY-3`:** Exceeding `idle_ttl_s` or NVML `temp_c > 76 C` / active thermal throttle mask fails to auto-unload/throttle -> **`HONEST_KILL`**.
- **`KG-STANDBY-4`:** Fewer than `8` domain-valid `R5` negative controls pass, or `3x -I` output SHA-256 differs, or `aletheia audit-check` fails -> **`HONEST_KILL`**.

---

## 2. Track B Kernel 1 — `detreduce127` (`EXP-NATIVE-DETREDUCE127-V1`)

### Hypothesis (`H-DETRED-1`)
Clean-room C11 AVX2 `__int128` (`detreduce127.c`) + Ampere `sm_86` PTX `add.cc`/`addc` (`detreduce127.cu`) exact signed 127-bit deterministic reduction kernels over fixed-point / integer contraction streams (`S102` MaleCNS / `HALO` / `Kindelia` / `DetReduce-Core`) achieve:
1. **Exact Bit-for-Bit Parity:** `0` bit error against pure-Python arbitrary-precision `int` across forward, reversed, interleaved cancellation, and deterministic random permutations (`1/K` unique digests = `0` cross-order drift), contrasted against matched IEEE-754 `float64` direct & Kahan baselines exhibiting measurable catastrophic cancellation drift.
2. **Zero-Spill `sm_86` Compliance:** `ptxas <= 48` registers/thread, `0 B` stack frame, `0 B` spill stores/loads, and `cuobjdump --dump-sass` `LDL = 0` and `STL = 0` (including predicated instructions).
3. **Memory Safety & R5 Controls:** `ASan + UBSan` (`-fno-sanitize-recover=all`, `detect_leaks=1`, `stderr == ""`) and `>= 6` domain-valid `R5` negative controls (signed 127-bit overflow detection, NULL pointer, misaligned buffer, zero-length/bad-stride, non-finite float conversion, invalid lane count).
4. **Performance Gate:** At `N = 1,048,576` elements, C11 AVX2 achieves `>= 25x` speedup over pure-Python `int` reduction and `sm_86` CUDA kernel achieves `>= 100x` kernel-time speedup over pure-Python `int` (with end-to-end H2D+kernel+D2H timing also reported honestly per Law 3/4).

### Falsifiable Kill Gates (`KG-DETRED-1..4`)
- **`KG-DETRED-1`:** Any 1-bit mismatch vs Python `int` oracle or any cross-permutation digest drift -> **`HONEST_KILL`**.
- **`KG-DETRED-2`:** `ptxas > 48` registers OR any `spill > 0 B` OR any `LDL`/`STL > 0` in `sm_86` SASS -> **`HONEST_KILL`**.
- **`KG-DETRED-3`:** Non-empty `ASan`/`UBSan` `stderr` OR `< 6` domain-valid `R5` negative controls passing -> **`HONEST_KILL`**.
- **`KG-DETRED-4`:** C11 speedup `< 10x` vs pure Python at `N = 1,048,576` -> **`HONEST_KILL`**.

---

## 3. Track B Kernel 2 — `braid_hypergraph` (`EXP-NATIVE-BRAID-HYPERGRAPH-V1`)

### Hypothesis (`H-BRAID-1`)
Compiling typed `OPERATOR_CARD_V2` structures into compact bitmask/CSR arrays (`uint64_t` compatible/forbidden state-space masks, DI-hazard bitmasks, pillar bitmasks, exact integer `ev_num/ev_den/cost_num/cost_den` rational Smith scoring) and executing C11 AVX2/OpenMP (`braid_hypergraph.c`) + Ampere `sm_86` CUDA (`braid_hypergraph.cu`) 3-way `LOCK x KEY` + firewall-exclusion kernels achieves:
1. **Exact Real-Corpus Parity:** `100%` exact parity against `tools/braid_matcher.py` on real `cartography/operator_cards.json` (`59` cards: `129` pairwise matches, `5` firewall rejections, `10` unresolved locks, `50` triplewise co-lock convergences, exact rational Smith `EV/cost` scores and DI hazard sets).
2. **Zero-Spill `sm_86` Compliance & Safety:** `ptxas <= 48` registers, `0 B` spill, `LDL = 0` / `STL = 0`, `ASan + UBSan stderr == ""`, `>= 6` domain-valid `R5` negative controls (NULL ptrs, invalid state-space mask, zero/negative rational denominator, self-card key suppression, forbidden-overrides-compatible precedence, output buffer capacity overflow).
3. **Whole-Corpus Scaling Gate:** Synthetic scaling benchmark at `N = 256`, `N = 1,024`, and `N = 4,096` cards (`Py` vs `C11 AVX2` vs `sm_86` CUDA) achieves sub-second (`< 1.0 s`) total native execution at `N = 4,096` and `>= 20x` speedup over pure Python `BraidIndex`.

### Falsifiable Kill Gates (`KG-BRAID-1..4`)
- **`KG-BRAID-1`:** Any mismatch on real `59`-card `operator_cards.json` pairwise, rejection, unresolved, triplewise sets, or exact rational Smith scores -> **`HONEST_KILL`**.
- **`KG-BRAID-2`:** `ptxas > 48` registers OR any `spill > 0 B` OR any `LDL`/`STL > 0` in `sm_86` SASS -> **`HONEST_KILL`**.
- **`KG-BRAID-3`:** Non-empty `ASan`/`UBSan` `stderr` OR `< 6` domain-valid `R5` negative controls passing -> **`HONEST_KILL`**.
- **`KG-BRAID-4`:** Native `N = 4,096` execution `>= 1.0 s` OR `< 10x` speedup over pure Python -> **`HONEST_KILL`**.

---

## 4. Whole-Stack 7-Pillar Audit & GPU Safety Constraints (`K-06` / `SOP-20`)
- Audit Pure-Python hotspots across all 7 expedition pillars (`braid_matcher.py`, `DetReduce-127b`, `aletheia` corpus/AST/safety scanner, `wc-opti` `ZoneAirlockGate`/`OrthTriad`, `math0`/`SiliQuant` lattice covering/SVP search, `OptiFab` `h>=4` Kerr ODE/transfer sweep, and `epistemic_rag_graph.py` / heritage scanner), ranking by **Speedup x Leverage x Transferability** using empirically inspected codepaths.
- Wrap all CUDA micro-benchmarks (`< 20 s` each, `0` multi-GB PyTorch loads) in:
  `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 4 --require-gpu-idle --timeout-seconds 60 -- <cmd>`
- Confirm post-run `nvidia-smi` VRAM `< 50 MiB`, `PYTHONDONTWRITEBYTECODE=1`, `0` secrets, `0` host-path leaks.

---

## 5. SOP-12 Addendum (`#6525` / `#6527` / `#6529`): First-Class 3-Model Roster, `P443` DuoDiscover Yardstick+Auditor Gate, Dogfood Telemetry & A/B Switchboard
- **Timestamp (UTC):** `2026-12-05T08:48:00Z`
- **First-Class Local Standby Roster (`#6525` / `#6529`):** Native K-06 hot-swap across our already-built/in-flight models:
  1. **`SiliQwen-4`** (`ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro`, local `siliqwen4_b2.slqw`, plus compact `ahrazzle/SiliQwen-2.0`),
  2. **`SilInkling`** (`ahrazzle/SilInkling-2.0`, `ahrazzle/SilInkling-2-Mini-FormA`, `ahrazzle/SilInkling-1.0`),
  3. **`SiliGoedel-V3`** (`ahrazzle/SiliGoedel-V3`, paired directly with `lake build` + `lake env leanchecker --fresh` as exact 0-hallucination Victory Auditor per `P443`).
- **`P443` DuoDiscover Routing Invariant (`#6527`):** Fast local models (`SiliQwen-4` / `SilInkling` / `SiliGoedel`) outperform frontier search (`2.10x` vs `1.97x` at `0.72x` cost) **ONLY** when paired with a noise-filtered Kendall `tau >= 0.5` (`2*sigma` UCB, `p <= 0.05`) fast yardstick AND a sole-writer clean-room Victory Auditor. Enforced fail-closed in `sili_standby_worker.py` (`422 YARDSTICK_AUDITOR_FAILED` / `YARDSTICK_AUDITOR_REQUIRED`, verified in `R5_11`).
- **Dogfood Flywheel & Matched-Seed A/B Feature Switchboard (`#6529`):**
  - Append-only `O_NOFOLLOW` JSONL telemetry logger (`sili_dogfood_telemetry.jsonl`) capturing quantitative silicon telemetry (`ttft_ms`, `decode_tok_s`, `vram_used_mib`, `vm_rss_mib`, `majflt`, `nvml_power_w`, `energy_j_per_tok`, `temp_c`, `sm_mhz`, `exact_oracle_pass`) + qualitative tags (`failure_mode`, `observation_notes`).
  - Deterministic matched-seed `variant_a` vs `variant_b` A/B switchboard (`packed_q5` KV, `K=1` LoRA, Center-2 `MADV_WILLNEED`, PLE prefetch, decoding knobs) exposed via `/v1/chat/completions` & `GET /telemetry/summary`, verified in `R5_12`.
- **Additional Kill Gates (`KG-STANDBY-5..6`):**
  - **`KG-STANDBY-5`:** Accepting search/Lean tasks without `kendall_tau >= 0.5`, `ucb_sigma >= 2.0`, and `clean_room_victory_auditor=True` under `--enforce-quality-gate` -> **`HONEST_KILL`**.
  - **`KG-STANDBY-6`:** Invalid A/B variant accepted OR telemetry JSONL fails atomic append / schema validation -> **`HONEST_KILL`**.

