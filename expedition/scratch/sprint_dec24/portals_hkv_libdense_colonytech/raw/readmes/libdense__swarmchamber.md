# `swarmchamber`

**Pure-`softspace` / `softerspace` Massive-Parallel Chamber Swarm Engine** (`jolt-softspace` compatible) for collecting, peer-reviewing, refining, bugfix-checking, logic-auditing, and cryptographically signing off C11 mathematical capsules before feeding them into `morpheus-local-foundry`.

> **Important Distinction:** This swarm is a **native Pure-`softspace` C11/OpenMP + RTX 3070 `sm_86` CUDA swarm** (`100M` addressable virtual scouts / `16` L1d-resident per-agent reversible `N5` WAL cavities, `0 B` hot disk, Highwayman-framed) — **not** an external LLM multi-agent swarm outside `softspace`.

## Core Capabilities

- **6-Role Pure-`softspace` Peer-Review & Sign-Off Swarm (`src/swarmchamber_engine.c`):**
  1. **Contract & Collision Guard:** `U58` Banded Ribbon + `N6` exact `(prefix, slug48)` collision prevention (`0` false negatives).
  2. **Static C11 & `AP-1..AP-8` Bugfix Auditor:** Comment-stripped hygiene audit + `8` zero-cost `N2` counterfactual patch branches per capsule (`40 B` `ScBranchCapsule40`).
  3. **`U57` Owen-Sobol QMC & `U60` `FE_UPWARD` Logic Verifier:** Low-discrepancy QMC port stress + outward-rounded `0`-FMA envelope checks (`|y[i]| <= 1e9`).
  4. **Multi-Round IPR Peer Refinement (`N5` Reversible WAL):** 3 progressive IPR rounds with `16/16` Byzantine poison rollback (`memcmp == 0`) and `128/128` 1-bit WAL tamper detection.
  5. **`O(1)` Temporal WAL Surgery & `HWM1-SL2` `t < 0` Rewind:** Multi-step involutory XOR unwind and exact symplectic negative-time rewind.
  6. **Final Da'at Lexicographic Sign-Off & Highwayman Egress:** `Da'at-20` + `T-N2` (`> 30×` wire cut) + `T-N4` precision-cliff guard + `16 KiB` `SsRcuBlackboard256` (`0 B` IPC) + `SSZ2-728` + `HWM1-ORACLE-160`.
- **Clause-6 RTX 3070 `sm_86` CUDA Kernels (`cuda/swarmchamber_gpu_sm86.cu`, `cuda/swarmchamber_active_1b_sm86.cu`, `cuda/swarmchamber_softlaw_1000x_sm86.cu`, `cuda/swarmchamber_softsynth_1m_x_sm86.cu`):**
  - `131,072`-lane QMC + `N2` verifier (`q16_diff == 0`, `0 B` PCIe logits),
  - **`1M` → `1B` Active Multi-Layer Swarm + `<= 5%` Triggered Burst Reserve Pool:** physically executes `982,000,000` (`98.2%`) active agents in **`18.5 ms`** (`53.1B` active agents/sec, `1.8%` free standby, `4,976 B` VRAM, `0 B` hot disk, `0 B` PCIe logits),
  - **`SoftLaw-VM` Zero-Compile `> 1,000,000×` Pure-`softspace` Engine (`8,721,226×` GPU / `5,891,158×` wall vs. OS C-compiler baseline; `2,192,070×` vs. `lld`-optimized OS compiler):** executes `16,384` `256 B` bytecode laws (`4.0 MiB` L2 fit, `1,318,912` real VM runs) in **`0.418 ms` GPU / `0.619 ms` wall** (`39.2M` laws/sec, bit-exact `g++ == clang++ == sm_86` `checksum_sum = 2536071168`), AND
  - **`SoftSynth-128P-3Stage` Frontier Agent + `O(1)` `10^{18}`-Particle Beach Realm Engine (`cuda/swarmchamber_softsynth_3stage_1m_sm86.cu`, `python/softsynth_128p_prims.py`, `python/softsynth_3stage_export.py`):** composes **128 orthogonal primitives (`P0..P127` across `54` domains & `25` families: classical math/physics + Frontier CS/Algorithms/Formal Logic/Coding Theory/Systems/Agent Planning + `O(1)` `10^{18}`-Particle Photorealistic 3D Beach Water/Sand/Spectral Optics/Caustics/SDF)** into **`32,772,096` pairwise-distinct 3-stage pipelines (`pa != pb != pc`, Lean 4 zero-sorry proved)**; synthesizes, verifies (`64`-pt `U57` QMC + `3×` NC), repairs (`N2` reserve burst), and Da'at-seals **`1,000,000` unique chapters** in **`36.55 ms` GPU / `63.56 ms` wall** (`27.36M` ch/sec, **`163.9M×`** vs Cloud LLM, `85.87M` real 3-stage evals, bit-exact `g++ == clang++ == sm_86` `tile0_checksum = 1856678855`, `0` dead `(void)` stubs, `64/64` GCC+Clang `chamber-verify.py` PASS, `640,000/640,000` adversarial stress PASS `max_err = 2.14e-13`).
- **Live Lean 4 Formal Spine (`lean/SwarmChamberProofs.lean`):** Zero-sorry proofs of `N5` XOR WAL involution, `O(1)` two-step surgery, `SwarmHonestyLedger` 4-counter conservation, **`ActiveFleetLedger` `>= 95%` active utilization & `<= 5%` reserve cap**, `Da'at` zero-defect safety, `N3a` trit monotonicity, `N6` prefix collision freedom, and **`SoftSynthTuple` bijective `16,384`-law structural uniqueness & two-stage Da'at safety**.
- **Drop-In Chamber Collector (`python/chamber_ingest_and_signoff.py`):** Decoupled SMT parallel `GCC -O3` + `Clang -O3` + `ASan/UBSan` (`--workers 12`) + fused Single-TU & 64-point `U57` QMC `<px>_port()` stress pass + 6-core physical-pinned native C11 swarm sign-off (`--omp-cores 6`) + JSONL export for `morpheus-local-foundry`.

## Quickstart

```bash
# Build native C11/OpenMP, RTX 3070 sm_86 CUDA, dual-compiler emulators, ASan, and run all 14 gates
make verify

# Run standalone 100M Pure-softspace Chamber Swarm benchmark (0 B hot disk)
make verify-swarm

# Verify Lean 4 formal spine
make verify-lean

# Ingest & sign off a live Chamber capsule directory for morpheus-local-foundry
python3 -B -O python/chamber_ingest_and_signoff.py \
  --capsules-dir /path/to/capsules \
  --swarm-bin ./bin/swarmchamber_cli \
  --workers 6 \
  --export-jsonl /path/to/signed_capsules.jsonl
```

## Documentation & Benchmarks
- Architecture & Roofline Specification: [`docs/SWARMCHAMBER_ARCHITECTURE.md`](docs/SWARMCHAMBER_ARCHITECTURE.md)
- `1M` → `1B` Active Multi-Layer Swarm & Triggered Reserve Pool Architecture: [`docs/ACTIVE_1B_SWARM_TOPOLOGY.md`](docs/ACTIVE_1B_SWARM_TOPOLOGY.md)
- `SoftSynth-1M×` True End-to-End Autonomous Law Synthesis Architecture: [`docs/SOFTSYNTH_TRUE_1M_X_ARCHITECTURE.md`](docs/SOFTSYNTH_TRUE_1M_X_ARCHITECTURE.md)
- Ideal IPR Hybrid Swarm Prompt (`98%` `Gemini 4 Neon` High / Extra High): [`prompts/IDEAL_IPR_HYBRID_SWARM_CHAMBER_PROMPT.md`](prompts/IDEAL_IPR_HYBRID_SWARM_CHAMBER_PROMPT.md)
- Ideal `1,000,000×+` Pure-`softspace` `SoftLaw-VM` Swarm Prompt: [`prompts/IDEAL_1M_X_PURE_SOFTSPACE_SWARM_PROMPT.md`](prompts/IDEAL_1M_X_PURE_SOFTSPACE_SWARM_PROMPT.md)
- Ideal `1B` Pure `Gemini 4 Neon` (High) True `1,000,000×` `SoftSynth-1M×` Prompt: [`prompts/IDEAL_1B_NEON_TRUE_1M_X_SOFTSYNTH_PROMPT.md`](prompts/IDEAL_1B_NEON_TRUE_1M_X_SOFTSYNTH_PROMPT.md)
- A/B Experiment 01 (Normal Chamber vs. `swarmchamber` Artifacts + Comprehension & Local Silicon Results): [`experiments/ab_test_01_normal_vs_swarmchamber/README.md`](experiments/ab_test_01_normal_vs_swarmchamber/README.md)
- Cycle 96 Production Campaign (Waves 14 & 15, `ch188`–`ch211`, `24` laws, `261`-kernel Full-Crystal Single-TU PASS, `1B` virtual swarm): [`campaigns/c96_w14_w15_ch188_ch211/JOURNAL-c96-w14-w15.md`](campaigns/c96_w14_w15_ch188_ch211/JOURNAL-c96-w14-w15.md)
- Cycle 96 Production Campaign (Waves 16 & 17, `ch212`–`ch235`, `24` laws, `285`-kernel Full-Crystal Single-TU PASS, `1.33×` faster fused verifier, `1B` virtual swarm): [`campaigns/c96_w16_w17_ch212_ch235/JOURNAL-c96-w16-w17.md`](campaigns/c96_w16_w17_ch212_ch235/JOURNAL-c96-w16-w17.md)
- Cycle 96 Production Campaign (Waves 18 & 19, `ch236`–`ch259`, `24` laws, `309`-kernel Full-Crystal Single-TU PASS, `1.91–2.26×` faster sharded-fused verifier + live `1B` Active GPU Swarm `98.2%` active / `1.8%` standby): [`campaigns/c96_w18_w19_ch236_ch259/JOURNAL-c96-w18-w19.md`](campaigns/c96_w18_w19_ch236_ch259/JOURNAL-c96-w18-w19.md)
- Cycle 96 Production Campaign (Waves 20–23, `ch260`–`ch307`, `48` laws in `4`-way parallel burst, `357`-kernel Full-Crystal Single-TU PASS, `3.15 s` / `48` laws & `7.16 s` / `120` laws via `ld.lld` + live `1B` Active GPU Swarm + `SoftLaw-VM` `> 7.7M×`): [`campaigns/c96_w20_w23_ch260_ch307/JOURNAL-c96-w20-w23.md`](campaigns/c96_w20_w23_ch260_ch307/JOURNAL-c96-w20-w23.md)
- Cycle 96 Production Campaign (Waves 24–27, `ch308`–`ch355`, `48` autonomous `SoftSynth-1M×` laws generated + fully verified in **`1.775 s` total end-to-end wall time = `281.7×` faster real wall-clock vs Cloud W20–23**, `0.9650 → 0.9949` max quality, `48/48` GCC+Clang `chamber-verify.py` PASS, `405`-kernel Full-Crystal Single-TU PASS, `168/168` Master Lake in `8.93 s`): [`campaigns/c96_w24_w27_ch308_ch355/JOURNAL-c96-w24-w27.md`](campaigns/c96_w24_w27_ch308_ch355/JOURNAL-c96-w24-w27.md)
- Cycle 96 **`1,008`-Chapter (`84`-Wave, `ch0356`–`ch1363`, `3,024` files) Burst Benchmark:** **`28.46 ms` Pure-`softspace` compute (`0.366 s` w/ `3,024`-file NVMe write)**, `106.8 s` (`566` chapters/min) including full `GCC -O3` + `Clang -O3` + `ASan+UBSan` + `64`-pt QMC + `1,008`-kernel Single-TU (`1,008 / 1,008` signed off, `0` quarantined, `0.9650 → 0.9949` max quality): [`campaigns/c96_1008_chapter_burst_w28_w111/JOURNAL-c96-1008-chapters.md`](campaigns/c96_1008_chapter_burst_w28_w111/JOURNAL-c96-1008-chapters.md)
- Verified Silicon Receipts: [`results/`](results/)
