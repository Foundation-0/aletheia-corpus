# AUDIT FLASH — GPU_STRIKE10 blindsided 7-gate verdict

**VERDICT: PASS**

| Defect class | Count |
| --- | --- |
| R1_critical | 0 |
| R2_major | 0 |
| R3_minor | 0 |

Audit mode: blinded, adversarial, CPU-only (`CUDA_VISIBLE_DEVICES=""`,
`PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`). The RTX 3080 was never
touched; no GPU kernel was executed. Source deliverable was treated read-only;
all compilation/replay ran in a `/tmp` sandbox that has been deleted.

Subject: `deliverable/` of
`scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/`
(76 manifest files + SHA256SUMS, 1,968,759 bytes = 1.878 MiB).

---

## Gate receipts

### Gate 1 — Manifest, size, weights, hygiene, apros: PASS
- `sha256sum -c SHA256SUMS`: **76/76 OK, 0 failures** (re-verified after
  teardown: still 76/76, manifest SHA-256 unchanged at
  `0d7622e921dd1b8fed4e1575fc1df9a4554fba039092627384f4e96ef0647fcd`,
  matching the receipt claim).
- Total size 1,968,759 bytes < 15 MiB. Model weights (`*.pt/pth/bin/safetensors/gguf/ckpt/npy/npz`): **0**.
  ELF/shared objects (magic + `file`): **0**. `.lake`/`__pycache__`/`*.pyc`: **0**.
  `.log` entries in SHA256SUMS: **0**.
- Hygiene greps over the entire tree (text and binary): `/home/`, `/Users/`: **0**;
  em dashes: **0**; internal IDs (`GPU_STRIKE*`, `OPUS56_*`, `EXP-Q*`, `SOP-*`,
  `LPI-*`, `CS-*`, `Track S*`): **0**; secret patterns: **0**; vendor/model/CLI
  names in README.md/RESULTS.md prose: **0** (NVML appears only as a documented
  measurement API; `pynvml`/`torch_version` appear only as telemetry provenance
  keys inside result JSONs).
- Uncontrolled-laptop board-only NVML disclaimer present in **README.md:55**,
  **RESULTS.md:5**, and **all 10 raw `*.nvml.json`** files
  (`energy_power_status: UNCONTROLLED_LAPTOP_NOT_CLAIMED` + full disclaimer text).
- `verify_apros_gate.py README.md RESULTS.md --dupes --strict`: **0 failures,
  0 warnings** (exit 0).
- Cross-check vs `GPU_STRIKE10_RECEIPT.md`: design.json SHA-256
  `75c116eb...bb6583` and manifest SHA-256 `0d7622e9...f47fcd` both match the
  receipt's claims exactly; no internal receipt names leak into `deliverable/`.

### Gate 2 — CPU-only 3-mode byte-identical replay: PASS
- Sandbox copy hash-verified, then `reproduce_cpu.sh` exit 0, plus each mode run
  explicitly: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` —
  all **exit 0**, all **stderr empty**.
- stdout SHA-256 identical across all 3 modes:
  `14c870962f0b99e2561dfaadc26e0a520ab3d85193c067b555f53f1c296c51d0`
  (matches the receipt's claimed summary digest).
- Per-mode regenerated `summary.json`, `paired.svg`, `RESULTS.md` all
  **byte-identical** (`cmp`) to the shipped artifacts.

### Gate 3 — CUDA + Python static hygiene: PASS
- All 5 `.cu` files compiled for **sm_86** with
  `nvcc -std=c++17 -O3 -arch=sm_86 -Xcompiler -Wall,-Wextra,-Werror,-Wconversion`
  (toolkit 13.4), each in three configurations (base, `-DPAIR_TABLE`,
  `--shared` link): **15/15 exit 0, 0 warnings**. Compile-only; no kernel run.
- Throwaway AST audit over all **19 `.py` files**: **0** bare `assert`,
  **0** shadowed nested loop variables, **0** mutable default arguments,
  **0** unguarded `eval`/`exec`/`compile`/`__import__`.

### Gate 4 — Zero-shared-code numerical recomputation: PASS
- Fresh stdlib-only script (no shared code with `src/replay.py`) recomputed
  every reported number from the raw JSON/CSV.GZ/MIB files only:
  **512 checks, 0 discrepancies** against `summary.json`, `README.md`,
  `RESULTS.md`, and the receipt.
- Exp 1: KL/Top-1/Raw-PPL/Fitted-PPL recomputed from per-position observations
  (mean/exp of raw columns) for all arms; median tok/s and tok/J per arm
  (19.5738/24.7101/31.2331/36.8849/34.1554 and 0.266549/0.349526/0.463778/
  0.540099/0.513074); paired median ratios (1.8804/2.0256, 1.4891/1.5357,
  1.1797/1.1670, 1.0789/1.0541) and round min/max; six-axis booleans and strict
  wins (2/6/6/6); **0/384 greedy flips, max abs diff 0.0 x6, 6/6 logit hashes**;
  prototype first kernel 30.915412 tok/s = 0.9895x/0.9405x library; profile
  trace wall/queued from step tps and kernel-name sums (project/direct/fmha/
  gemm_4bit) partitioning the kernel total exactly.
- Exp 2: all 12 isolated checks diff=0 with exact value counts; W=4/6/8
  speedups 2.4829/2.8553/2.8578 (LUT4) and 2.3665/2.2205/2.8480 (BF16) as
  medians of per-round paired ratios; Suite A 59.4579 tok/s = 1.6438x Turbo /
  3.0730x reference, Suite B 0.9999x; **2304/2304 exact tokens, 18/18 final
  cache hashes** ([384,384,384] tokens and [3,3,3] states per round per suite);
  accepted 774/798 (A) and 0/0 (B); per-prompt blocks/accepted/scalar and
  median-of-round ratios; mean lookup 7.85267 us/345 calls (A), 5.27063 us/
  1089 calls (B); snapshot 430,424,064 B = 410.48 MiB.
- Exp 3: accuracy/hard-accuracy/loss recomputed from predictions vs targets
  (hops>=3 for hard) for seeds 11/22/33 x arms A/B/C; exit % as complement of
  the deep flag (65.48/64.01/65.43); C/B paired medians 1.3021/1.2921/1.3016
  speed and 1.3011/1.2881/1.2904 tok/J; repeat parity (identical output hashes
  across all 5 rounds per arm); B-A gaps (33.496/97.030, 35.107/97.558,
  33.105/95.763 pp); 672,513 params per arm; design thresholds all met.
- NVML: all 10 stages — sample_count equals CSV rows inside the stage window;
  measured ~100 Hz (99.9997-100.0003); independent trapezoid integration with
  linear endpoint interpolation reproduces `nvml_avg_power_w` and
  `energy_wh_run` to 1e-6; CSV peak equals `nvml_peak_mib`, max 4771.1875 MiB
  (4.659363 GiB) <= 5.8 GiB gate; `cleanup_bytes == 0` (live bytes) and post
  2 MiB < 50 for all stages; sum of stage energies 11.683773 Wh; RESULTS board
  table and receipt telemetry table match recomputation.
- Auditor transparency note: an early version of the ZSC script flagged 20
  items; each was traced to an auditor-side wrong assumption (library kernel
  name `gemm_4bit_simt` not in the matcher; per-prompt ratios are medians of
  per-round ratios, not pooled; exit % is the complement of the deep flag;
  [384,384,384] is per-suite). After correction: 0 defects. No deliverable
  number was ever found wrong.

### Gate 5 — Honest scope / anti-overclaim: PASS
- Exp 1 second iteration disclosed: RESULTS.md:62 states the first kernel
  reached 30.915 tok/s (0.9895x library speed, 0.9405x efficiency — a failure
  against the control) before the final variant; README.md:23 describes both
  variants. Zero replication claims anywhere in the deliverable (grep
  `replicat`: 0 hits).
- Exp 2 isolation honesty: README.md:29 — "A read here means a load in the
  kernel. The board measurements give no count of physical memory transactions."
  Workspace memory disclosed: RESULTS.md — 410.48 MiB state snapshots "in
  addition to graph storage", host draft uses no device memory; miss penalty
  honestly reported (RESULTS.md:102, Suite B 0.9999x).
- Exp 3 scope honesty: README.md:43 — depth requirement "follows from the
  chosen mask. It says little about a transformer with unrestricted causal
  attention"; README.md:45 — "makes no claim that the recurrence converges to
  a fixed point." Synthetic bounded message passing only.
- Overclaim language scan (proves/guarantees/SOTA/breakthrough/generalizes):
  only hits are the disclaimers themselves. Energy claims bounded by the
  uncontrolled-laptop disclaimer in both documents.

### Gate 6 — SOP-27 Retrodictive Future-Back Inversion & Why-Peel: PASS
- Written to `SOP27_WHY_PEEL_GPU_STRIKE10.md` (sprint directory, outside the
  public deliverable): Stage A->B bare-operator extraction for all three wins
  (half2 LUT + uint4 coalesced decode + precomputed modulation; weight-read
  amortization + exact reduction-tree associativity + zero-weight suffix
  speculation; causal bounded-depth monotonicity + static two-graph zero-sync
  dispatch); future-back inversion of the 19.57 -> 36.885 -> 59.46 tok/s puzzle
  (weights and arithmetic exonerated; width-one data-movement pattern
  convicted; first-kernel ablation isolates hoisting + pair table); 5-layer
  recursive Why peel per win; explicit T1-T4 false-bedrock sieve (all four
  tempting bed rocks FALSE with evidence); bare-operator transfer matrix to
  LPI-411 medium deconvolution / static mirror-aberration equalization,
  SphereMap, Weft, and Dory, with hypothesis transfers flagged as requiring
  their own proofs.

### Gate 7 — Teardown: PASS
- Deleted: `/tmp/audit_g10_sandbox`, `/tmp/audit_g10_zsc.py`,
  `/tmp/audit_g10_ast.py`, `/tmp/audit_g10_m/`, `/tmp/audit_g10_obj/`,
  `/tmp/audit_g10_repro_out.txt`, `/tmp/audit_g10_repro_err.txt`,
  `/tmp/audit_g10_zsc_out.txt`. `ls /tmp/audit_g10*`: no such file or directory.
- Source deliverable untouched: post-teardown `sha256sum -c SHA256SUMS` still
  **76/76 OK, 0 failures**; manifest SHA-256 still
  `0d7622e921dd1b8fed4e1575fc1df9a4554fba039092627384f4e96ef0647fcd`;
  77 files on disk (76 manifest entries + SHA256SUMS); no file newer than the
  manifest.

---

## Command/digest receipts (key lines)

```
sha256sum -c SHA256SUMS                       -> 76 OK, 0 FAILED (pre- and post-teardown)
sha256sum SHA256SUMS                          -> 0d7622e921dd1b8fed4e1575fc1df9a4554fba039092627384f4e96ef0647fcd
sha256sum results/design.json                 -> 75c116eb45d63badf6761cf14d7f99a27169a28473bc370882fe9f9db9bb6583
du -sb deliverable                            -> 1968759 bytes (1.878 MiB)
reproduce_cpu.sh / 3 explicit modes           -> exit 0 x3, stderr 0 bytes
replay stdout SHA-256 (all 3 modes)           -> 14c870962f0b99e2561dfaadc26e0a520ab3d85193c067b555f53f1c296c51d0
nvcc sm_86 -Wall -Wextra -Werror -Wconversion -> 15/15 compilations exit 0, 0 warnings
AST audit (19 .py)                            -> 0 asserts / 0 shadowed loops / 0 mutable defaults / 0 eval-exec
verify_apros_gate.py --dupes --strict         -> 0 failures, 0 warnings
ZSC recomputation                             -> 512 checks passed, 0 defects
```

## Verdict

**PASS.** All seven gates clear with zero critical, major, or minor defects.
The package's manifest, hygiene, 3-mode CPU replay, CUDA/Python static
hygiene, every reported number (independently recomputed from raw telemetry
with zero shared code), honest-scope disclosures, and teardown integrity all
verify. The SOP-27 why-peel document is filed alongside this verdict. No GPU
was touched at any point; the source deliverable is byte-unchanged.
