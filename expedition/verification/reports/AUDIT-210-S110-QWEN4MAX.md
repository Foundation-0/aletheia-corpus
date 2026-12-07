# AUDIT-210-S110-QWEN4MAX: Track S110 Independent Verification & Statistical Audit (Verifier 1)

- **Audit ID:** `AUDIT-210-S110-EXT` (`#3093`, Verifier 1)
- **Date (UTC):** `2026-11-25`
- **Target:** `track-s110-geosphere-net-gpu/` (`16` files, `42/42` RTX 3080 runs + `2` microbenches + pure-stdlib CI certifier, `REPORT_S110_GPU_EVAL.md` SHA-256 `76040b330e1fc5ff2ffc38e2dc2aa1b4e0ca36a18ed7856016034677c0f3826a`, `s110_geosphere_certificate.json` `cert_sha256 = ff1a88bf...b742`)
- **Provenance:** `qwen 0.28.4 -m qwen4-max --advisor off --approval-mode yolo --exclude-tools edit write_file ...` (`sessionId: 3aa96f01-4688-449f-bc70-20916d1f99b6`), strictly read-only on repository (`16/16` pre/post SHA-256 `OK` verified independently), CPU-only (`CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1`), `SOP-11` zero-model-pollution prompt.
- **Final Verdict:** **`NEEDS_FIX`** — evidence, statistics, certificate, and all execution gates are independently **`VERIFIED`**; two editorial documentation defects (`D1` stale `PREFLIGHT_REPORT.md`; `D2` false `|H/E| < 0.025` Rayleigh bound at `REPORT_S110_GPU_EVAL.md:97` where frozen Cayley-arm data reaches `0.070645`) require correction. No GPU re-run or evidence regeneration is needed.

---

## Verdict

**NEEDS_FIX** — evidence, statistics, certificate, and all execution gates are independently **VERIFIED**; two documentation-level defects (`D1`, `D2`) require editorial correction. No GPU re-run or evidence regeneration is needed.

## Executive Summary

- **Integrity:** 16/16 track files bit-identical pre/post audit (SHA-256), both immutable prereg pins exact, `WEIGHTS=0`, 0 `__pycache__`/`*.pyc`, 0 home-directory leaks, 0 bare asserts (AST, 5 `.py` files). `/tmp` listing hash unchanged; track sizes/mtimes unchanged.
- **Gates:** stock `/usr/bin/python3` (torch=None, numpy=None) certifier `--check` bit-identical across `-I -B`, `-I -O -B`, `-I -B -W error`; `--standalone --json` byte-parity with `s110_geosphere_certificate.json` (8,164 B) in all 3 modes; R5 suite **6/6 OK, 0 stdout bytes** x3; venv CPU preflight **10/10** x3, live `payload_sha256=cb603cb4...` equals frozen receipt; `aletheia audit-check` **PASS**, `r4_scripts_passed=2/2` (and **3/3** with preflight added), all hygiene counters 0.
- **Statistics:** independent pure-stdlib recomputation reproduces **every** headline number and locked verdict: 42/42 runs (14 arms x seeds [42,137,2026]; the 2 microbenches are separate pre-gate executions, 44 live GPU runs total), Shell1 `CONFIRMED` (`z=+3.8242`, `p_Holm=0.0002624`), Shells 2/3/4 `INCONCLUSIVE/FALSIFIED/FALSIFIED`, `H10b_Geosphere_Full` `FALSIFIED` (0/4 LOSO Holm-positive, loses 4/4 N0), 15M parity max `0.2701%`, `nan_steps=0`, `pre_norm_faithfulness=1.0` x42, `[C,K]=0` x15 Cayley runs, 3/3 Zone-B clean, N1 / `n2_claims=0`.
- **Defects:** `D1` stale `PREFLIGHT_REPORT.md` (wrong payload SHA, wrong G3 value, wrong launch commands); `D2` **false** `|H/E| < 0.025` Rayleigh bound in `REPORT_S110_GPU_EVAL.md:97` — frozen Cayley-arm data reaches **0.070645**.
- **R7 boundary:** keyless digests => R7 is an integrity/recomputation gate, not an authenticity gate; partial tampering is provably caught (R5 6/6), a fully re-signed evidence rewrite would pass. External prereg pins (verified against the actual `notes/...` files) are the trust anchor.

## Integrity, `-I x3` Preflight, Pure-Stdlib Certifier & `audit-check` Results

| Check | Result |
|---|---|
| Pre/post SHA-256, 16 files + 2 preregs | **0 mutations**; prereg `2e645597...d0fe`, amend1 `a41399fd...928a` match pins exactly |
| Weights / bytecode / leaks / bare asserts | 0 / 0 / 0 (grep) / 0 (AST) |
| Stock `s110_geosphere_audit.py --check` x3 modes | rc=0, 164 B stdout bit-identical, 0 stderr: `OK track-s110-geosphere-net-gpu runs=42 microbench=PARTIAL H10a=PARTIAL H10b=FALSIFIED cert_sha256=ff1a88bf...b742` |
| `--standalone --json` x3 vs certificate bytes | **byte-identical** (8,164 B) all modes; cert `payload_sha256`/`certificate_sha256` independently recomputed OK |
| `test_s110_geosphere_audit_r5.py` x3 | **Ran 6 tests, OK**, stdout=0 B (unittest -> stderr) |
| Venv `s110_cpu_preflight.py` x3 (CPU-only) | **10/10 PASS**, 116 B stdout bit-identical, `payload_sha256=cb603cb411de...0012` == frozen receipt == main report citation |
| `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded` | **PASS**; 16 files / 5 py / 9 json scanned; crlf=0, pycache=0, leaks=0, syntax=0, bare_assert=0, unseeded=0, json_err=0, ancestor=0, safety=0, symlinks=0; **r4 2/2** (audit 164 B x3; tests 0 B, 6 ran x3); 3-script variant **r4 3/3** (preflight 116 B x3) |
| Hygiene snapshots | track name/size/mtime unchanged; `/tmp` listing hash unchanged; 0 pyc delta in track and `publish/aletheia-fix-lean-gates-v2`; `/dev/shm`: 0 `tmp*` residuals (R5 scratch redirected via `TMPDIR=/dev/shm`, self-cleaned); 3 pre-existing `aletheia_mut_*` dirs (10.2-14.5 h old) untouched; empty `torchinductor` cache dir touched by venv torch (see N6) |

## Code, Preregistration & Audit-Boundary Review (Defects `D#` vs Nits `N#`)

**Prereg fidelity (verified):** `S110ModelConfig.validate()` (`track-s110-geosphere-net-gpu/s110_geosphere_models.py:828-833`) fail-closed rejects all 4 Amendment-1 pruned traps (`causal_sinkhorn`, `dense_cayley_lu`, `telluric_direct_skip`, `bingham_post_renorm`); G6 confirms 4/4 rejection; 9->4 pruning honored in `build_s110_arm_configs` (`s110_geosphere_models.py:1303-1423`). Corpus disjointness enforced by construction (`s110_train_eval.py:114-208`: SHA-256-mod-5 file split, `overlap_count==0` require, domain caps); train 2,946,710 B / eval 1,990,548 B, `file_overlap_count=0`, identical across h10a/h10b/cert/report. All RNG seeded (`torch.manual_seed`, `cuda.manual_seed_all`, `random.Random(seed)`; `DEFAULT_SEEDS=(42,137,2026)`). BPB = fp32 log-softmax, BOS excluded, EOS scored (`s110_train_eval.py:259-327`). Holm step-down with running-max monotonicity correct in both `s110_train_eval.py:537-568` and `s110_geosphere_audit.py:283-301`. No checkpoint writes anywhere (`WEIGHTS=0`).

**Defects**
- **D1 — stale `PREFLIGHT_REPORT.md` (documentation integrity).** `:8` cites `payload_sha256=cef0bf8b19ce...9534`, but the frozen receipt and all 3 live re-runs produce `cb603cb411de...0012`. `:61` claims G3 `par-vs-seq = 2.38e-7`; actual receipt/live value `2.682209e-7`. `:88-89, :96-97` launch commands use `--steps 1500` + single-parquet `--corpus-path`, while the executed protocol was **600 steps + `--multidomain`** disjoint corpus (all 42 run records `train_steps=600`; corpus tag `multidomain_disjoint_wikitext2_py_docs_v1`). Fix: regenerate the preflight report from the frozen receipt.
- **D2 — false Rayleigh bound in `REPORT_S110_GPU_EVAL.md:97`.** Claim: "Across every trained Cayley arm ... `|H/E| < 0.025`". Frozen counterexample: `H10b_LOSO_NoACTDraft` (`h10b_gpu_results.json:2018`, values `:2039-2042`) `beltrami_rayleigh_by_pass = [-0.053808, -0.068652, -0.070645, -0.035332]` — **all 4 passes exceed the bound**, max `|H/E| = 0.070645` (~2.8x). Cayley-arm max over 60 values = `0.070645`; non-Cayley violators also exist (Shell2 s42 `0.03379`; NoCayley s42 `0.055285`, s137 `0.025632`; nGPT_Unlooped s42 `0.046358`). `measure_trace_beltrami_rayleigh` (`s110_geosphere_models.py:614-629`) is exactly the quoted `H/E = <h,Ch>/||h||^2`. The certificate does not encode this bound and R7 never checks it, so the certifier passes despite the overclaim. Fix: correct/scope the sentence (the `[C,K]=0` and `<=1.2e-7` moment-drift parts of the same sentence **are** verified, 15/15).

**Nits**
- **N1** `s110_geosphere_models.py:8,282` docstrings still say "Hillis-Steele" but `parallel_ema_scan` (`:316-329`) is cuFFT `rfft/irfft`; the eager Hillis-Steele variant that produced `s110_sm86_microbench_eager_hillis.json` has no flag in the current harness (`s110_train_eval.py:654-836`) — that frozen JSON is hash-pinned historical evidence, not regenerable from the current tree.
- **N2** `s110_geosphere_audit.py:466` error message inverted: `"expected Geosphere_Full < {anc}"` while `mean_gain < 0` asserts the opposite (behavior correct).
- **N3** R7 trusts recorded `gate_status` labels (`s110_geosphere_audit.py:472-473`) and corpus metadata fields rather than recomputing overhead from `op_ms`/re-hashing corpus sources (corpus lives outside the track). Recomputed independently below — consistent.
- **N4** `verdicts` dict literal (`s110_geosphere_audit.py:476-481`): H10a `PARTIAL` is not guarded against >=2 Holm-significant shells (only Cayley confirmation checked, `:443`); Rayleigh bound unchecked (enabled D2). Data shows exactly 1/4, so no current impact.
- **N5** All 3 Zone-B receipts carry end-telemetry `clocks_event_reasons.bitmask=0x400` with `decoded_reasons=[]` (unknown bit to the mlos decoder; `thermal_throttled/slowdown_active=false`). `clean_hardware_run` is self-attested telemetry, not cryptographic hardware attestation.
- **N6** `/dev/shm` (RAM scratch, outside `/tmp` and repos): venv torch created/touched an **empty** `torchinductor` cache dir during preflight; 3 pre-existing `aletheia_mut_*` scratch dirs left untouched (read-only mandate). R5 suite scratch fully self-cleaned; 0 residuals.

**Can anything spoof R7?** Partial tampering: **no** — R5 tests 02-05 (all passing x3 modes) prove rejection of re-signed verdict flips (`EVIDENCE_RECOMPUTATION_MISMATCH`), dropped runs, mutated faithfulness/overlap/nan, embedded-SHA tamper, weights, symlinks, CRLF, duplicate keys, NaN. Full rewrite: **yes, in principle** — every binding (`payload_sha256`, `certificate_sha256`, embedded doc SHAs) is keyless SHA-256, and the prereg "pin" inside the audit is a string constant compared to JSON fields (`s110_geosphere_audit.py:336-339`), not a hash of the actual prereg files. Authenticity therefore rests on out-of-band pins: the `notes/sphere_pi_forces_2026_11_25/` prereg hashes (independently verified here against the real files) and the report Section 6 evidence hashes (all match). Recommend pinning `certificate_sha256=ff1a88bf...b742` in the living ledger if not already.

## Independent 42/42-Run & R7 Statistical Recomputation vs `REPORT_S110_GPU_EVAL.md`

All values below recomputed from raw `runs` arrays with independent pure-stdlib code (mean/SE ddof=1, paired `z=mean/SE`, one-sided `p=0.5*erfc(z/sqrt(2))`, Holm step-down `m=4`, 2000-resample bootstrap `Random(42)`), matching certificate and report to display rounding (two exact half-digit displays confirmed: Shell2 `2.37825 -> 2.3782`, Mono M1-H1 `2.1725 -> 2.172`).

| Claim | Recomputed | Status |
|---|---|---|
| Shell1 BPB-512 | **2.303283 +/- 0.026575 SE** | matches `2.3033 +/- 0.0266` |
| Baseline-Shell1 | **+0.094350 +/- 0.024672**, `-3.94%`, **z=+3.8242**, raw `p=6.56e-5`, **p_Holm=0.0002624**, bootstrap `CONFIRMED` | matches |
| Shell2 / Shell3 / Shell4 | `+0.019383 z=1.0324 Holm 0.45284313 INCONCLUSIVE` / `-0.143803 z=-5.6325 FALSIFIED` / `-0.136547 z=-6.7422 FALSIFIED` | matches |
| Shell1 vs 4/4 N0 (512) | `z = +3.1386 / +2.6349 / +2.4677 / +5.4751` (`-3.91 / -5.03 / -5.70 / -11.00%`) | matches `"2.47..5.48"` |
| Shell1 vs N0 (1024) | `+0.087152+/-0.066622 z1.31`; `+0.019216+/-0.060757 z0.32`; `+0.107601+/-0.03314 z3.25`; `+0.160915+/-0.052813 z3.05` | matches Section 4.2 |
| R=6 wall / cure | Shell1 **6.621781** vs base `2.912391`; NoDarcyEMA **2.938912**, Full `3.067826` vs fixed-depth NoACTDraft **5.629685** -> variable-depth ACT cure supported | matches |
| H10b Full | **2.697586 +/- 0.022873**; vs Shell1 **+0.394303**; vs N0 `z = -23.4553 / -6.0187 / -12.2819 / -7.8127` (4/4 losses) | matches, `FALSIFIED` |
| LOSO (abl-full) | NoCayley `-0.006499 z-0.1409`; NoBingham `-0.047855 z-2.3941`; NoDarcy `-0.225470 z-6.8220`; NoACT `-0.243368 z-3.3454`; **all p_Holm=1.0, 0/4 significant** | matches |
| Secondary axes | Shell2 M1-H1 `-14.28% z2.25`; Shell3 M1-H1 `-25.84% z13.42` (`1.6213`), ctx `-39.85% z2.29`, KL `-8.98% z2.85`; Shell1 KL `+28.3%`; Full ctx `0.110389` (`-57.8%`); **NoACTDraft M1-H1 = 1.012** | matches |
| Microbenches | overheads recomputed from `op_ms/ref_block_ms`: `28.87/13.27/47.19/1.21/4.53%` -> **3/5 PASS**; Cayley step **+15.55%**; Darcy **96.33->20.97%** (ratio **4.594 approx 4.6x**), VRAM **-682.22 MiB**; G3 cuFFT-vs-sequential **2.682209e-7 < 1e-6**; peak `2128.47 MiB`; `16.0` sparse passes; all gate labels consistent with arithmetic | matches |
| Parity / hygiene | max param dev **0.2701%** (`<=0.50%`); FLOP dev `<=2.6535%` (`<=5%`); `nan_steps=0`, faith=1.0, self-patch err=0 x42; `[C,K]||_F=0.0` + drift `<=1.19e-7` x15 Cayley runs; MTP-8 acc table (`0.1824/0.1828/0.1803/0.1798/0.1793`) exact | matches |
| Zone-B / novelty | 3/3 `clean_hardware_run=true`, `anomalies=[]`, exit 0; durations `10.3 s / 800.7 s / 1750.4 s`; **N1, n2_claims=0, weights_count=0**; embedded `payload_sha256` of all 5 JSONs recomputed OK | matches |
| Rayleigh bound | Cayley max `|H/E| = 0.070645` | **D2 — report claim false** |

## Exact Verification Commands Executed

All under `export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1` (plus `TMPDIR=/dev/shm` for call 2); `$VENV_PY` = aletheia-gpu venv python; no CUDA runtime, `nvidia-smi`, or `gpu-lease` invoked; no file writes.

1. **Pre-hash + static gates** (repo root): `/usr/bin/python3 -B -I -V`; `sha256sum track-s110-geosphere-net-gpu/<16 files> notes/sphere_pi_forces_2026_11_25/PREREG_S110_GEOSPHERE_PLANETARY_ARCHITECTURE.md notes/sphere_pi_forces_2026_11_25/PREREG_S110_AMENDMENT1_COUNCIL_PRUNING.md`; `/usr/bin/python3 -B -I -` heredoc (inventory, AST `ast.Assert` scan, torch/numpy import probes).
2. **Execution gates**: `/usr/bin/python3 -B -I -` orchestrator heredoc running, with cwd `track-s110-geosphere-net-gpu/`:
   - `/usr/bin/python3 {-I -B | -I -O -B | -I -B -W error} s110_geosphere_audit.py --check s110_geosphere_certificate.json`
   - `/usr/bin/python3 <same 3 modes> s110_geosphere_audit.py --standalone --json` (byte-compared to certificate)
   - `/usr/bin/python3 <same 3 modes> test_s110_geosphere_audit_r5.py`
   - `$VENV_PY <same 3 modes> s110_cpu_preflight.py`
   - `PYTHONPATH=publish/aletheia-fix-lean-gates-v2 $VENV_PY -B -m aletheia audit-check track-s110-geosphere-net-gpu --strict-ancestors --safety-scan --strict-unseeded --scripts s110_geosphere_audit.py test_s110_geosphere_audit_r5.py --json` (then the same with `s110_cpu_preflight.py` added -> 3/3)
   - plus `/tmp`, `/dev/shm`, track, and pycache before/after snapshots.
3. **Independent recomputation + post-hash**: `/usr/bin/python3 -B -I -` heredoc (16/16 SHA parity vs embedded pre-hashes, 42-run/Holm/bootstrap/microbench/Beltrami/Zone-B recomputation, staleness probe). One initial formulation was denied by the read-only guard because Python `>` comparison operators matched the redirect deny rule; it was re-issued verbatim with `<`-only comparisons (no semantic change).
4. **Resolution micro-check** (<20 lines, `/usr/bin/python3 -B -I -`): final 16/16 SHA parity, Cayley-only Rayleigh max + violator identification, half-rounding confirmation, `/dev/shm` entry ages/emptiness; followed by targeted reads (`s110_geosphere_models.py:613-638`, `h10b_gpu_results.json:1989-2050`) to pin D2.

**Bottom line:** the experimental record is sound and fully reproducible on CPU — Shell1 Cayley2x2's `-3.94%` BPB win and the Anti-Kitchen-Sink `FALSIFIED` verdict for Geosphere-Full stand exactly as reported. Correct `D1` (regenerate `PREFLIGHT_REPORT.md` from the frozen receipt `s110_cpu_preflight_receipt.json`) and `D2` (correct or properly scope the `|H/E| < 0.025` claim at `REPORT_S110_GPU_EVAL.md:97` against the frozen `beltrami_rayleigh_by_pass` data); both are editorial-only fixes requiring no re-training, after which the track re-audits as `VERIFIED`.
