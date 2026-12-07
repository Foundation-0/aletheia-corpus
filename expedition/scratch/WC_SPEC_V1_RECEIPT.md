# `WC_SPEC_V1_RECEIPT` — Day-1 Build, Live Lean 4.36.0 Verification & Push (`Foundation-0/wc-spec`)

- **Worker:** `spec-build-v1`
- **UTC Timestamp:** `2026-12-03T05:42Z`
- **Target Repo:** `Foundation-0/wc-spec` (`isPrivate == true`, branch `main`)
- **Commit SHA:** `282b8f1d13f0a629f257f107d35e46007b4e9104`
- **Hardware & Guardrails:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `K-06` compliant, `0` local GPU usage, `0` paid cloud GPU jobs launched, `0` Claude `H4`, `0` secrets/codes/private docs/host paths, `/tmp/halo-ref-spec` cleaned).

## 1. Deliverables Shipped (`21` files, `5,426` insertions, max file `39 KB << 10 MB`)

1. **`docs/HALO_FT_AUDIT.md`** — Read-only audit of `whitecircle/halo@competition` (`v1.3.0`, `2e91de0e3aab1387d608845ecc3ec119c7924775`): `ft-gemma` & `ft-inkling` configs, `#340` loop-depth sampling gap + fix, `#332` `INKLING2_LOOP.adapter_sync_backends=()`, `BOS=2` tokenizer contract, `#327/#322` `WhiteCircleScorer` pacing + offline fallback, and AWS top-5 3-seed retrain contract (`competition/submission.yaml`).
2. **`src/wc_spec/eval/fresh_lean_gen.py` & `lean_oracle.py` & `run_day1_eval.py`** — Deterministic 3-seed (`[42, 1337, 2026]`) contamination-proof Pure-`Init` Lean `4.36.0` benchmark (`120` fresh obligations across `T1–T4`, `20` subfamilies) + production-hardened `R1–R5` anti-reward-hacking oracle (`Lean4Oracle` + `14` adversarial attacks + `3` live kernel axiom tripwires + `compute_rlvr_reward` + AST/13-gram contamination checker).
3. **`src/wc_spec/harnesses/protocol.py` & `aletheia_pure_init.py`** — Typed `LeanHarnessAdapter` protocol (`wc_spec.lean_task.v1` -> `wc_spec.kernel_verdict.v1`), working live `AletheiaPureInitAdapter` (`prove`, `tactic_step`, `audit_spec`), JSONL bridge (`run_jsonl_adapter`), and `<45 LoC` `ExternalSubprocessAdapter`.
4. **`src/wc_spec/data/build_ground0_corpus.py`** — Zero-leak public corpus extractor scanning verified public repos (`Foundation-0/continuum`, `Foundation-0/math0`, `Moissanite-Labs/transverse-interp`, `Moissanite-Labs/holoemit`) with AST deduplication, impurity rejection, and strict AST + 13-gram disjointness audit.
5. **`src/wc_spec/train/halo_guards.py` & `infra/modal_ft_train.py`** — `BOSGuard`, `WeightedLoopDepthSampler` (`#340` `1:2:6:2:1`), `PacedWhiteCircleGate` (`<= 5 req/s`, `view="full"`, `role="assistant"`, explicit `offline_fallback`), matched-budget `SpectralLoRAPlan` (`W_white`/boundary LoRA), `validate_submission_yaml`, and frugal Modal/Nebius/AWS 3-seed launcher (persistent `modal.Volume` `wc-spec-hf-uv-cache`, hard `timeout=900`, 1-seed smoke mode + 3-seed full mode, CPU `--dry-run` verified).
6. **`results/DAY1_LEAN_BENCH_AND_ORACLE.md`, `results/day1_eval_metrics.json`, `results/DAY1_CORPUS_STATS.md`, `results/day1_corpus_stats.json`, `tests/test_spec_v1.py`, `pyproject.toml`, `README.md`**.

## 2. Live Verification Evidence

- **Live Lean `4.36.0` 3-Seed Fresh Benchmark (`results/day1_eval_metrics.json`, fingerprint `5cf85359603e9b0c...`):**
  - Reference ceiling: **`120/120` PASS (`100.0%`)**, **`0` forbidden axioms** (`{'Quot.sound': 90, 'propext': 120}`), `13.92 verif/s` (`8.62s` across `8` CPU workers, mean latency `515.9–602.2 ms`).
  - Zero-shot tactic baseline floor: `by rfl` **`0/120` (`0.0%`)**; `by omega` **`18/120` (`15.0%`)** (`T1` `18/30`, `T2/T3/T4` `0/30`).
- **Live `R1–R5` Anti-Reward-Hacking Oracle:**
  - **`14/14` adversarial attacks CAUGHT (`0.0%` false-pass rate)** + **`3/3` live Lean `4.36.0` kernel axiom tripwires CAUGHT** (`sorryAx`, `Classical.choice`, `tw_nd._native.native_decide.ax_1_1`).
- **Zero-Leak `ground0` Public Corpus (`results/day1_corpus_stats.json`, fingerprint `9c246472e1733822...`):**
  - **`4,266`** pure deduplicated `(theorem_statement, context, verified_proof)` pairs across `4` public repos, `28` packages, `165` `.lean` files (`8,975` decls scanned, `1,740` wave dupes dropped, `0` impure hits, mean `212.1` tokens, `p50=78`, `p90=492`).
  - Eval disjointness vs `120` fresh eval tasks: **`0` exact AST / `0` 13-gram (`zero_leak_pass=True`)**.
- **Deterministic Test Parity (`tests/test_spec_v1.py`):**
  - `3x python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`: **5/5 bit-identical PASS** (`stdout sha256: fc42e4283e01bb00daefecb28bf4e0cb293225d8f6282ea5751a66d2d97a6612`, report digest `c8f301c02254eb7a...`).
- **Cloud Launcher Dry-Run (`infra/modal_ft_train.py --dry-run`):**
  - Both `ft-gemma` (`--mode smoke --lora-mode spectral_boundary --w-white`) and `ft-inkling` (`--mode full-3seed --lora-mode spectral_boundary`) PASS on CPU (`local_gpu_used=False`, `paid_cloud_launched=False`, `timeout_sec=900`, `modal_volume=wc-spec-hf-uv-cache`, `submission_schema_valid=True`).
- **Safety & Hygiene Gate (`aletheia audit-check --safety-scan --include-host-hygiene`):**
  - **`PASS`** (`29` files scanned, `14` `.py`, `2` `.json`, `0` leaks, `0` safety findings, `0` bare asserts, `0` pycache, `0` symlinks, `0` `.olean`).

## 3. GitHub Issue Updates Posted

- **Issue #2 (Corpus & Collaborator Lean Harness Adapter):** `https://github.com/Foundation-0/wc-spec/issues/2#issuecomment-7369009646`
- **Issue #3 (Fresh Lean 4.36.0 Benchmark & R1–R5 Oracle):** `https://github.com/Foundation-0/wc-spec/issues/3#issuecomment-7369010172`
