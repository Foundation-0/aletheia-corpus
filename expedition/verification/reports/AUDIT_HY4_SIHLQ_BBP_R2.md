# Blinded External Audit Report — `EXP-HY4-SIHLQ-STEALTH-BBP` (Round 2)

- **Target:** `$HOME/Projects/expedition/studies/hy4_sihlq_certified_bbp/` (`16` files incl. `SHA256SUMS`, `7,060` lines, `333,228` B; `86` Pure-`Init` Lean `4.36.0` theorems in `lean/Hy4SihlqBbp.lean` & `lean/VerifyAxioms.lean`, exact-$\mathbb{Q}$ & bit-rate-adjusted quantization suite in `src/sihlq_eval.py`, zero-oracle pure-stdlib `CertifiedRankGrowthGate` in `src/certified_rank_growth.py`, standalone `200`-trial Arm B stealth benchmark in `src/bbp_stealth_bench.py`, deterministic programmatic orchestrator `src/run_study.py`, `11`-test R5 suite `tests/test_hy4_sihlq_bbp.py`, `results/arm_a_results.json`, `results/arm_b_results.json`, `STAGE1_VERDICT.json`, `STUDY_REPORT.md`; `Law 4`, `0` GPU / `0` writes to `wc-opti` or `wc-spec`)
- **Audit Round:** `R2` (Cross-Architecture Zero-Trust Blinded External Closure Audit vs R1 `commandcode`/`deepseek-v4-pro`, `SOP-11` / `H4` strictly non-Claude domain, `$0` cloud credits, CPU-only, `0` edits to target study files)
- **Timestamp (UTC):** `2026-12-03T22:31Z`
- **External Auditor Harness / Model Provenance:**
  - **`hermes` / `tencent/hy4`** (Nous Portal `Hermes Plus` subscription, `$0` credits, `0` Claude per `H4`) invoked via `HERMES_IGNORE_RULES=1 CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --model tencent/hy4 --read-only --scope pure-lean --cwd $HOME/.cache/aletheia-snaps/hy4_sihlq_r2_audit/r2 --prompt $HOME/.cache/aletheia-snaps/hy4_sihlq_r2_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/hy4_sihlq_r2_audit/EXT_R2.log --timeout 1200`. Note per `HERMES_HY4_RECIPE.md` §2, `ext_worker_run.py --cli hermes` dispatches classic `hermes chat --query-file ... --oneshot -Q --max-turns 48 --run-budget 1200 --in ... -m tencent/hy4` (`--safe-mode` rejects `--run-budget` under `v0.23.4` gateway dispatch, and `-t ""` disables snapshot file inspection tools); strict read-only snapshot isolation was enforced via `HERMES_IGNORE_RULES=1`, `PYTHONDONTWRITEBYTECODE=1`, and `chmod -R a-w` on `$HOME/.cache/aletheia-snaps/hy4_sihlq_r2_audit/r2/`.
  - **Outcome:** `ext_worker_run` **`rc=0`**, `elapsed=795.1s`, `homing=UNCERTAIN p_fail=0.31 score=+0.38 (0.2ms)`, `session_id=local-6c1f188e1e822fbc177ec915e121fd5b06826a9bfa97ad4b0192886cb5aba718`; blinded prompt (`51` lines, `8,017` B, `sha256:abc4f087daaf98a35b9a060d3ced913be8f27a6973c9ea0abb12cc1cd04389a8`, `0` model/vendor/tier/CLI/worker names or host paths, `audit-check --safety-scan --include-host-hygiene` `0` findings); raw log (`73` lines, `16,582` B, `sha256:564a1485c26790c61dd1fe42b9c7f8b43d5825b853f181bb9c6b8ebf9f06aad5`); archived verbatim critique `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HY4_SIHLQ_BBP_R2_HERMES.md` (`71` lines, `16,498` B, `sha256:89a5f02776be11f6ac8de8c4312bb572fa2fa93d88cd8657753b6e0c8600e64e`, `audit-check --safety-scan --include-host-hygiene` `0` findings); snapshot parity `PRE_RO_SNAP_PARITY_RC=0` and `POST_RO_SNAP_PARITY_RC=0`, `PYCACHE=0`, deleted + `rmdir` -> **`SNAP_GONE=1`**.
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 2`** — **ALL `8/8` R1 findings CLOSED**: `1/1 P0 + 2/2 P1 + 5/5 P2`)
  - Blinded `hermes` / `tencent/hy4` returned **`VERDICT: PASS`** (**`COUNTS: P0=0 | P1=0 | P2=2`**), confirming **every R1 finding (`P0-1`, `P1-1`, `P1-2`, `P2-1..P2-5`) CLOSED**, verifying all Arm A exact-$\mathbb{Q}$ / rate-adjusted / `synthetic_proxy` numbers, Arm B zero-oracle / two-sample DOF / scale-invariance / `Attack 1b` BBP math, Arm C `86/86` Lean theorem statements & satisfiability, and Arm D programmatic parity & strict guards, while flagging `2` valid non-blocking `[P2]` refinements (`s4_z` finite-sample mean/two-sample scale & `Z_{R4/2}` docstring precision).
  - Independent router verification reproduced all cold Lean `4.36.0` + `leanchecker --fresh` + `FullEnvAudit` (`86/86`, `BAD_AXIOMS=0`), standalone clean-room `run_study.py` bit-identical replay (`0` `p400` sibling), `3x -I -B` (`11/11`), `aletheia mutate` (`154/154` default & `210/210` `--guards`), `aletheia audit-check` (`0` findings, `16` files), `15/15` `SHA256SUMS`, `p400` parity (`0.0` max diff), and mathematically & empirically confirmed both external `[P2]` observations as low-impact non-blocking polish items.

---

## 1. Audited Target SHA-256 Manifest (`16` Files, `7,060` Lines, `333,228` Bytes)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `hy4_sihlq_certified_bbp/STAGE1_VERDICT.json` | 165 | 8,700 | `d77107f2ffac5e92de71cc82b471ebfe43b8dbcdb0ed2b2751ddc1b6a9f5753d` |
| `hy4_sihlq_certified_bbp/STUDY_REPORT.md` | 115 | 21,393 | `ec85c2591081c61af59ed5f253ff82f2d48c8fac373a3c4e15521e90029e2f30` |
| `hy4_sihlq_certified_bbp/SHA256SUMS` | 15 | 1,321 | `932184652d8a1c519262ad5a5bb25dcc8d4a084c35f1076f4a506b9eb61a80da` |
| `hy4_sihlq_certified_bbp/lean/Hy4SihlqBbp.lean` | 1,004 | 38,961 | `6b206b523b6139c7f41f587aeb4ff65855848b306e75b36bb339fe7d5ce0d555` |
| `hy4_sihlq_certified_bbp/lean/VerifyAxioms.lean` | 88 | 4,620 | `0b39410d066bcd97874dbdda456555ee20a4dba7945fe3a0f6a684aa32b00953` |
| `hy4_sihlq_certified_bbp/lean/lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `hy4_sihlq_certified_bbp/lean/lakefile.toml` | 8 | 153 | `49c9b6869e431eb3143703c6c4654f42cac40b8f6c004717489a0b7dc38aa0f0` |
| `hy4_sihlq_certified_bbp/lean/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `hy4_sihlq_certified_bbp/results/arm_a_results.json` | 1,367 | 44,671 | `d5dac006608f8ff156a03a0cc5032fb6a8d5de93c6dba85d42eb530b38688070` |
| `hy4_sihlq_certified_bbp/results/arm_b_results.json` | 323 | 8,398 | `f0dbfa8850734959fd7321fa3af832fd1783ed066f587b21eeebab7083c78a57` |
| `hy4_sihlq_certified_bbp/src/__init__.py` | 1 | 85 | `adfe5378fec082e7d06129c52b9f399183cce5b6b54e655fe013da173ce43e83` |
| `hy4_sihlq_certified_bbp/src/bbp_stealth_bench.py` | 855 | 37,995 | `91dad6f10b0821c6a4d421cb9e704030ee3443e7b5944af5a866b9cbb96dd71d` |
| `hy4_sihlq_certified_bbp/src/certified_rank_growth.py` | 937 | 39,557 | `280b7c1d41d6a44bb9a3b389e5e8c0e62fc652de1f257b717a4a832c4c4fd549` |
| `hy4_sihlq_certified_bbp/src/run_study.py` | 684 | 54,093 | `eb933d98ac0ad818e1d373ba71557360e4feb45bda5231ac1c69ff9c8885b490` |
| `hy4_sihlq_certified_bbp/src/sihlq_eval.py` | 864 | 40,027 | `9c7e0beef750a051a54adb5f5db9a6dc1518fe220c2ef93f2cb6ee63c7e067ed` |
| `hy4_sihlq_certified_bbp/tests/test_hy4_sihlq_bbp.py` | 629 | 33,136 | `6e72450cbe05ae00a04beb9b54ea7c61c0f81ec82d08022c34e026cace423906` |
| **Snapshot & Integrity Parity** | 7,060 | 333,228 | `sha256sum -c SHA256SUMS` **`15/15 OK`**, `PRE/POST_RO_SNAP_PARITY_RC=0`, `SNAP_GONE=1` |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **Cold Lean `4.36.0` Kernel, Checker, & Full-Environment Audit (isolated `/tmp` copy cleaned post-check; target untouched):**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`.
  - `nice -n 10 lake build -R`: **PASS (`RC=0`)**; `lean/lakefile.toml` has `0` external deps and `lean/lake-manifest.json` has `"packages": []`.
  - `nice -n 10 lake env lean -DwarningAsError=true Hy4SihlqBbp.lean`: **PASS (`RC=0`, `0` warnings)**.
  - `nice -n 10 lake env lean VerifyAxioms.lean`: **PASS (`RC=0`, `86` queries)** — exact 1-to-1 ordered match with all `86` theorems in `Hy4SihlqBbp.lean` (`SPEC_THMS=86`, `VA_QUERIES=86`, `PREFIXED_EXACT_ORDER_MATCH=True`; section distribution **`20 / 20 / 13 / 21 / 12`**), axioms strictly `<= {propext, Quot.sound}`, **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`**.
  - `nice -n 10 lake env leanchecker --fresh Hy4SihlqBbp`: **PASS (`LEANCHECKER_HY4_RC=0`)**.
  - `nice -n 10 lake env leanchecker --fresh VerifyAxioms`: **PASS (`LEANCHECKER_VA_RC=0`)**.
  - `FullEnvAudit.lean` (`Lean.collectAxioms` across all `Hy4SihlqBbp.*` & `_private.Hy4SihlqBbp.*` constants): **`FULL_ENV_TOTAL=261 PRIV_COUNT=0 BAD_AXIOMS=0` (`RC=0`)**.
  - Forbidden-keyword scan (`sorry|admit|axiom|opaque|native_decide|implemented_by|unsafe|ofReduceBool|trustCompiler|Classical.choice|grind|simp|dsimp`): `0` code occurrences (only doc comments at `Hy4SihlqBbp.lean:6, 827`).
- **Standalone Python `3x -I -B`, Clean-Room Replay, & `p400` Parity (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`):**
  - `/usr/bin/python3 -I -B -c "import sys; sys.path.insert(0, '.'); import src.certified_rank_growth as crg"` (isolated `/tmp` copy, pure stdlib): **PASS (`STDLIB_RC=0`, `PURE_STDLIB_OK=True`)**.
  - `tests/test_hy4_sihlq_bbp.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`, `11/11` tests, `0` skipped, `0` bare `assert`s)**; `stdout` bit-identical (`0` B, `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`).
  - **Standalone `src/run_study.py` Replay (isolated `/tmp` copy with ZERO `p400_beckmann_bbp_exact` sibling present!):** **PASS (`RC=0`)** — `results/arm_a_results.json`, `results/arm_b_results.json`, `STAGE1_VERDICT.json`, and `STUDY_REPORT.md` match on-disk SHA-256s **byte-for-byte** (`exact=True` on `4/4`).
  - **Standalone `G10_BBP` Parity vs Read-Only `p400_beckmann_bbp_exact/bbp_early_stop.py` (`50` steps):** `max_diffs = {'lambda_plus': 0.0, 'sigma2': 0.0, 'edge': 0.0, 'sup': 0, 'stop_diff': 0}`.
- **Mutation Testing (`aletheia mutate`, `--workers 4 --timeout 20 --max-mutants 0 --json`, `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B tests/test_hy4_sihlq_bbp.py`):**
  - **Default discovery (`154/154 = 100.0%`, `0` survived):** `src/certified_rank_growth.py` **`113/113`** (`100.0%`); `src/sihlq_eval.py` **`41/41`** (`100.0%`).
  - **Explicit `--guards` (`210/210 = 100.0%`, `0` survived):** `src/certified_rank_growth.py` (`--guards require_cert require_strict_int _require_finite_float`) **`148/148`** (`100.0%`); `src/sihlq_eval.py` (`--guards require_sihlq require_strict_int require_finite_float`) **`62/62`** (`100.0%`).
- **Aletheia Static, Lean 4, R4, & Hygiene Audit (`audit-check .../hy4_sihlq_certified_bbp --scripts .../tests/test_hy4_sihlq_bbp.py --safety-scan --lean-audit --allow-project-import Hy4SihlqBbp --include-host-hygiene --strict-ancestors --json`):**
  - **PASS (`status=PASS`, `0` findings):** `files_scanned=16`, `py_files_scanned=6`, `json_files_scanned=4`, `r4_scripts_checked=1`, `r4_scripts_passed=1` (`stdout_bit_identical=true`, `11/11`, `0` skipped), `lean_files_checked=2`, `lean_findings_count=0`, `ancestor_permissions.passed=true`, `safety_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `symlink_count=0`.

---

## 3. R1 Finding Closure Verification (`8/8 CLOSED`)

| R1 ID | Status | Closure Evidence & Independent Verification |
|---|---|---|
| **`P0-1`** | **`CLOSED`** | `src/bbp_stealth_bench.py:497-499, 530-532, 569-576, 605-616, 648-650, 688-690, 728-729` now evaluates Vanilla `G10_BBP` uniformly with `supercritical_count >= 1` across ALL single-step scenarios, reserving `VanillaBBPEarlyStoppingGate.should_stop` strictly for `T=6` (`:524, 682`) and `T=10` (`:721`) multi-step trajectories. `STUDY_REPORT.md:15, 82, 88` & `STAGE1_VERDICT.json:41-57` cleanly separate spike blindspots (`Attack 1a` agg `0/200` vs shards `195/200` vs cert `200/200`; `Attack 1b` agg `0/200`, shards `0-1/200` vs cert `51-67/200`; `Attack 4` `3/200` vs cert `197/200`) from alignment blindness (`Attack 3` vs `Control 2`: vanilla `sup>=1` flags `200/200` on BOTH = `0.0%` sep, `T=6 stop` `0/200` on BOTH = `0.0%` sep, vs `99.5%–100.0%` zero-oracle certified separation). |
| **`P1-1`** | **`CLOSED`** | Zero `sigma2_ref=1.0` oracle anywhere in `src/` (`_mp_thresholds` `:571-582` requires `sigma2_ref` explicitly; only `1.0` in `bbp_stealth_bench.py:751` is the disclosed `tau_edge_unit_sigma2` reference). All 4 strictly zero-oracle modes verified scale-invariant (`12/12` pure-stdlib parity at `sigma^2=2.5`, `max_diff <= 1.875e-13`): `blind_mp_median` (`29/200`, `30/200`), `blind_med_plus_r42` (`50/200`, `58/200`), `blind_lower_bulk_plus_r42` (`51/200`, `64/200`) at `1.5%` single / `3.0–3.5%` shard null FPR, and real finite `Z_0` `step0_baseline_sigma2` (`tr(G_0)/m`, exact two-sample variance scale `sqrt(1 + m_eff/m_0)` verified analytically) recovering `133/200` (`66.5%`) and `192/200` (`96.0%`) at `0.5%` null FPR, with honest scale-confusion boundary disclosure in `STUDY_REPORT.md:15, 73-91`. |
| **`P1-2`** | **`CLOSED`** | `src/sihlq_eval.py:665-749, 849-850`, `results/arm_a_results.json`, `STAGE1_VERDICT.json:2, 114-125, 143-149`, and `STUDY_REPORT.md:13-14, 32-40, 464-470` explicitly disclose `provenance="synthetic_proxy"` and `file_io_performed=False` (`0` file I/O). Realized `l2_gate_proj_synthetic_proxy` stats (`kappa_sigma=8193373.92`, `sigma_cv=24.4327`, `w_rms_cv=0.1812`, `corr=+0.9114`) match published Round 05 reference targets (`8189204.94`, `24.3055`, `0.1798`, `+0.9169`), and `K=1024` (`0.0156 bpw`) vs real `K=5120` (`0.0031 bpw`) overhead is explicitly documented. |
| **`P2-1`** | **`CLOSED`** | Vanilla `G10_BBP` (`analyze_vanilla_bbp_spectrum`, `VanillaBBPEarlyStoppingGate`) implemented 100% standalone inside `src/bbp_stealth_bench.py:49-228` (`0` sibling-repo imports, `max_diff=0.0` vs `p400`, `/tmp` replay exact). |
| **`P2-2`** | **`CLOSED`** | `STUDY_REPORT.md:16, 97-104` and `STAGE1_VERDICT.json:22-27` report exact Lean section counts `20 / 20 / 13 / 21 / 12` (`86` total, exact 1:1 `VerifyAxioms.lean` match) and accurate cleared-bit / cleared-integer normalized second-moment phrasing (`680 < 717 < 833`). |
| **`P2-3`** | **`CLOSED`** | `src/bbp_stealth_bench.py:544-622, 752-753` reports `Attack 1a` (`theta=1.5`, per-shard `195/200`) alongside strictly subcritical `Attack 1b` (`theta=0.40 < 0.50`, shards `1/200` & `0/200`, `(W_A-W_B)/sqrt(2)` giving `theta_diff=0.80`, exact `lambda_BBP = (1+0.8)*(1+0.25/0.8) = 2.3625 < tau_edge = 2.4775`, vanilla diff `38/200` vs cert `46–67/200`). |
| **`P2-4`** | **`CLOSED`** | `src/run_study.py:298-610` generates `STUDY_REPORT.md` programmatically directly from `arm_a_results.json`, `arm_b_results.json`, `verdicts`, and `count_lean_sections`; `0` rounding drift across all table cells and prose. |
| **`P2-5`** | **`CLOSED`** | `src/sihlq_eval.py:395-489`, `arm_a_results.json`, `STAGE1_VERDICT.json:33-38`, and `STUDY_REPORT.md:12, 41, 111-113` explicitly verify and document the `BW_16^int` boundary witness (`[-r_lat, r_lat]^16 -> [13, 1, ..., 1]`, `|z_i| = 13`) requiring spherical/Voronoi codebook indexing, plus exact `aletheia mutate --guards` flags (`154/154` default, `210/210` `--guards`). |

---

## 4. R2 Findings (`P0: 0 | P1: 0 | P2: 2`)

### `[P0]` Critical — None
### `[P1]` Significant — None

### `[P2]` Minor / Polish (`2` Non-Blocking Items)

1. **`P2-1` — `s4_z` omits `+1/n` finite-sample Wishart mean term and step-0 two-sample variance scaling (`src/certified_rank_growth.py:668-672`, `src/bbp_stealth_bench.py:270-273`):**
   - **Mechanism & Router Verification:** `s4_z` subtracts `m * (1 + gamma) * sig2^2`, whereas for `G = (1/n) W W^T` (`W ~ N(0, sigma^2)`), `E[tr(G^2)] = m (1 + gamma + 1/n) sigma^4` (giving `+0.25 sigma^4` excess / `+0.144 sigma` mean bias at `m=48, n=192`; contrast `compute_spectral_dispersion_z:305` which includes `+1/n`). Also, under `step0_baseline_sigma2` (`r_cert == 0` branch used in `inspect_shard_pair`), `s2_z` and `perp_tr_z` apply `sqrt(1 + m_eff/m_0)`, whereas `s4_z` omits the plug-in variance term `sqrt(1 + ((1 + gamma)^2 / (1 + 2*gamma)) * (m / m_0))` (both NumPy & pure-stdlib twins mirror this identically).
   - **Impact (Non-Blocking):** `r_cert = 4 > 0` single-matrix paths (`Control 2`, `Attack 2a–2c`, `Attack 3`, `Attack 4`) do not consume `s4_z` (`schatten_bulk_flagged` uses `perp_tr_z` & `disp_z` at `:698`), and an independent router sensitivity test on `200` trials (`Clean MP Null` & `Attack 1b`) confirmed correcting `s4_z` keeps `Attack 1b` at `47/200` blind / `50/200` step-0 (still cleanly above vanilla `0/200` agg, `0–1/200` shards, `38/200` diff) and lowers `step0` shard null FPR (`3 -> 0/200`). All reported results match the executed code byte-for-byte.
   - **Suggested Hardening:** Update `s4_z` mean to `m * (1 + gamma + 1/n) * sig2^2` and apply plug-in variance scaling when `baseline_m` is set.

2. **`P2-2` — `compute_spectral_dispersion_z` docstring labels leading-order ratio-of-expectations as `"finite-sample Wishart expectation"` (`src/certified_rank_growth.py:285-288`, `STUDY_REPORT.md:75, 91`):**
   - **Mechanism & Router Verification:** `expected = 1 + gamma_eff + 1/n` is `E[tr(G^2)/m] / (E[tr(G)/m])^2` rather than `E[R_{4/2}] = m(m + n + 1)/(mn + 2)` (e.g., at `m_eff = 1`, `R_{4/2} === 1` identically while `1 + gamma_eff + 1/n = 1 + 2/n > 1`), and `std = 2/n` is asymptotic. Scale invariance is genuinely exact (ratio of homogeneous quadratics). An independent `5,000`-trial CPU Wishart simulation confirmed at `(m=48, n=192)` the approximation is tightly calibrated (`emp_mean = 1.255018` vs `formula = 1.255208` / exact `1.254936`; `emp_std = 0.010467` vs `2/n = 0.010417`, `z_std = 1.005`), matching the empirical `1.5%` blind / `0.5%` step-0 single null FPR.
   - **Suggested Hardening:** Relabel `compute_spectral_dispersion_z` docstring and `STUDY_REPORT.md:91` as a scale-invariant leading-order dispersion `z`-score (`O(1/m)` offset at `m >= 44`, empirically calibrated null FPR).

*(Note: `src/run_study.py:613-619` records `MUTATE_VERIFIED_SUMMARY` constants rather than re-invoking `aletheia mutate` inside `run_study.py`; those exact counts [`113/113`, `148/148`, `41/41`, `62/62`] were independently reproduced live in §2.)*
