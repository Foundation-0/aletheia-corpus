# Remediation Receipt — `Foundation-0/wc-opti` Round 03 Audit Findings (`R1 -> R2 Ready`)

- **Target Repository:** `Foundation-0/wc-opti` (`isPrivate=true` verified via `gh repo view`)
- **Commit:** `main@76fdabce26e2e5b017b5006e325fcc115b220d97` (pushed `d753038..76fdabc`)
- **Issue Signpost:** `https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7379174669` (`5` lines, zero internal expedition/swarm IDs)
- **Source Audit:** `$HOME/Projects/expedition/verification/reports/AUDIT_WC_OPTI_R03_R1.md` (`P0=0 | P1=7 | P2=8`)
- **Compute / Law-4 Posture:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `$0` GPU burn). **Zero live GPU/CPU16 raw measurements were modified** (structural diff against `d753038` confirmed `results.json` changed ONLY top-level key `honest_scope`).

---

## 1. Closed Audit Findings (`7/7` P1 + `8/8` P2)

| ID | Status | Closure Summary |
|---|---|---|
| **P1-1** | **CLOSED** | Added `62`-control in-memory R5 negative-control suite (`verify.py --test`) using `unittest.TestCase.assertRaisesRegex` covering JSON hardening, schema/disclosures, E2E/Part-1/Part-3/CPU16 raw re-derivations, `_strict_eq` type/key/float parity, hard gates, and all `6` `REPORT.md` tables. `aletheia mutate` improved **`0/24` (`0.0%`) -> `60/60` (`100.0%`, `--no-boundaries`)** and **`72/72` (`100.0%`, with boundary flips, `0` survivors, `null_mutant=passed`)**. |
| **P1-2** | **CLOSED** | Upgraded `verify.py` to re-derive ALL E2E metrics (`tok/s`, `median/mean/std`, `speedup_vs_bf16/nvfp4`, VRAM deltas & fit flags, `step1`/`mean_loss_2_25`/`max_abs`/rel-diffs, 6-dp `P2a` loss identity, NVML physics), `K=1152` (`11.930x`), `24L` (`57.222x`, `14.281x`, `dequant_cut_pct`, `max_inter_layer_tier0_bytes==0`, `tier1_evictions==0`), `r5_fault_injection_gpu` (`total_faults==caught_count==6`), `Qwen3-4B` (`1.556x`/`1.560x`, tokens/VRAM/NVML), all `16/16` `*-cpu16` rows + all `5` summary geomeans, and programmatic parity across all `6` Markdown tables (`35` rows) in `REPORT.md`. |
| **P1-3** | **CLOSED** | Reworded `REPORT.md §3.1` & added `honest_scope.row0_audit_scope_disclosure` distinguishing `8`-expert CPU-ref `audit_nvfp4_bank_row0` (`bank.data[:8]`) from full `128`-expert GPU `torch.equal` (`Δ=0.0`), and scoping `§3.1` row-0/single-dequant audits to `nvfp4` (`8` `mxfp8` banks covered via 24L/E2E + CPU subnormal unit test; dedicated GPU `mxfp8` row-0 deferred). |
| **P1-4** | **CLOSED** | Relabeled E2E NVML columns in `REPORT.md §2.1/§2.2` as `Whole-Run (W / J/step [÷25] / tok/J / Wh)` and added explicit disclosure in `REPORT.md` & `honest_scope.nvml_window_disclosure` citing `wall_s=108.645 s` vs `sum(raw_step_times_s)=66.297 s` (`nvfp4_full_stack`) and `nvfp4_glu_head_p2b`'s `76.381432 s` step-1 compile spike (`wall_s=246.576 s`, `3,329.31` vs `3,276.84 J/step`). |
| **P1-5** | **CLOSED** | Reconciled CPU hardware row (`Modal cpu=16 requested; host reports cpu_count=32, sched_affinity=32 SMT logical CPUs; Rayon capped to n_threads=min(16,32)=16`), preserved live `hardware.cpu16={32, 32}`, added explicit `signals_measured: false` & `pinned_cpu_limit_measured: false` booleans + `unmeasured_prereg_gates_disclosure` in `results.json` & `REPORT.md §1`. |
| **P1-6** | **CLOSED** | Re-scoped `REPORT.md §4` & `honest_scope.b1_cpu16_scope_and_miss_disclosure` as standalone direct-kernel sweep (`_run_direct_p1_sweep`, NOT HALO `datasets.map(num_proc=16)`), explicitly disclosing the **`1.2252x < 1.50x`** B1 miss (`gemma4-26b-a4b-tokenization-cpu16 = 0.994x`) vs **`5.6567x`** `16T` Rayon, and removed dead `live_halo_preparation_16t` print in `infra/modal_round3_cpu16.py`. |
| **P1-7** | **CLOSED** | Added explicit **Deferred / Unexecuted Preregistration Scope** section in `REPORT.md §1` and `honest_scope.deferred_preregistration_arms` cataloging deferred `Arm A1`, `Arm A3`, `Arm A4`, full `inkling2-mini` `32k`/`b=max`/`--repeats 3` + `0.99x` repeat-median gate, and live `datasets.map(num_proc=16)`. |
| **P2-1..P2-8** | **CLOSED** | Documented float64 rounding provenance (`P2-1`, aligned `-79.695 GiB` in `experiments/INDEX.md` & `README.md`), sparse microbench NVML `sample_count=1/2/3/7` & synthetic `total_tokens=8192` (`P2-2`), cumulative `24L` `c_24g` cache stats (`tier1_hits=408, misses=120`, `P2-3`), `_integrate_joules` `[first_ts, last_ts]` boundary intervals (`P2-4`), `glu_combine`/`fused_head` counter scope (`P2-5`), `28.2 min` `h200-r2` & `1,226.0 s` `cpu16-r2` timeout provenance (`P2-6`/`P2-7`), and timed `add_special_tokens=False` + 3-pass ref parity (`P2-8`). |

---

## 2. Modified Files & SHA-256 Manifest (`wc-opti@76fdabce26e2`)

| File | SHA-256 |
|---|---|
| `experiments/round_03_nvfp4_multitrack/PREREGISTRATION.md` (unchanged) | `00505e55acc7529172747f3e83d47778ec2cb37fe1989297eb64fa46e2b60580` |
| `experiments/round_03_nvfp4_multitrack/REPORT.md` | `796e43a1e07c5d98212b5af149f3cc16dfba07462d8bee07236c6e09fd787742` |
| `experiments/round_03_nvfp4_multitrack/results.json` | `d367e81e3b9f000444b4987561d82671500c1939bce10b0af63027f55a86cb9d` |
| `experiments/round_03_nvfp4_multitrack/verify.py` | `37f734a9ba7d17500f931e4795499d652d812b05bc85ac30dd8d5302d057372f` |
| `infra/modal_round3_cpu16.py` | `3a653f94278428f09266bece633c1978e2a0d76ab9037120cee12a281804dd4b` |
| `experiments/INDEX.md` | `83e81d1c03431c3f132898b9a4b66ce3422fee9e8e25deea2f7fed4c5bcffd97` |
| `README.md` | `5c472739c056d5eb287eecf9ef0c704f055627a59fdeaa26141e110a437eff61` |

---

## 3. Deterministic CPU-Only Verification Receipts

- **`pytest` (`$HOME/.venvs/aletheia-gpu/bin/pytest -q -p no:cacheprovider tests/`):** **`22 passed in 1.92s`** (`RC=0`).
- **Pure-`Init` Lean `4.36.0` (isolated temp copy of `lean/`):** `lake build` (`RC=0`), `lake env lean VerifyAxioms.lean` (`33/33` theorems, `0` `Classical.choice`/`sorryAx`, `RC=0`), `lake env leanchecker --fresh OptiEquiv` (`RC=0`).
- **`3x -I` Bit-Identical Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `R01 verify.py`: **PASS** (`sha256=1ab0fe1fd7e720c7c2f611d73948c0f0678d8f0b51286b5642aa4c8bc33552a3`, `749 B`).
  - `R02 verify.py`: **PASS** (`sha256=b28fe5f128a027f052474c36c16569a80b6cc410937b484b4938ad26ad0f9135`, `1,177 B`).
  - `R03 verify.py` (zero-arg): **PASS** (`sha256=bcd665bc2197dad1e60683290dbbd5350fc3e50ce619f575693190747ba63bd4`, `1,892 B` — exact match to pre-fix canonical output).
  - `R03 verify.py --test`: **PASS** (`sha256=802f2b7e24d865564f7a0b2214c074becfbd60c49fd00a675ab9f52a693743c6`, `1,763 B`, `62/62` R5 negative controls).
  - `scripts/check_submission_readiness.py --repo $HOME/Projects/wc-opti`: **PASS** (`sha256=a6d39c2fc617ce2a653c23ef412ffc04174b26938cd27cece19636ec6b1692eb`, `73 B`, `0` errors).
- **`aletheia mutate` (`verify.py --test-cmd "... {target} --test" --guards require --workers 4 --timeout 10 --max-mutants 0`):**
  - `--no-boundaries`: **`PASS` — `60/60` killed (`100.0%`, `0` survivors, `null_mutant=passed`)**.
  - Full (with boundary flips): **`PASS` — `72/72` killed (`100.0%`, `0` survivors, `null_mutant=passed`)**.
- **`aletheia audit-check`:**
  - `experiments/round_03_nvfp4_multitrack --scripts .../verify.py --safety-scan --include-host-hygiene --strict-ancestors`: **`PASS` (`0` findings, `r4_scripts_passed=1/1`)**.
  - Full `$HOME/Projects/wc-opti --safety-scan --include-host-hygiene --lean-audit --allow-project-import OptiEquiv`: **`PASS` (`0` findings across `72` files, `2` Lean files)**.
- **Post-Free-GPU Future Work (Explicitly Scoped, Not Required for R2 Verification):** Live `mxfp8` GPU row-0/single-dequant audit, steady-window `n=20` NVML slicing, `judging.py` `signals <= 1.25%` + `PINNED_CPU_LIMIT <= 1.05` runtime instrumentation, live HALO `datasets.map(num_proc=16)` pool run, and deferred `EP4`/`EP8`/`32k`/`--repeats 3` arms.
