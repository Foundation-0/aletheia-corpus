# Blinded External Audit Report — `EXP-SIGMA-QUARTER-OPTIMALITY` (Round 1)

- **Target:** `$HOME/Projects/expedition/studies/sigma_quarter_commensurability/` (`13` tracked files, `8,011` lines, `387,479` B; `HEAD` `132e06753e1c4bd47b1ff1b705b9098b27c625f3`, plan commit `a2b225cd0272253b1ed53a0d7fc3c87b153ec5aa`, `PREREGISTRATION.md` untouched `sha256:1a4720d19cdb4cdc1d6af86c4fa87a1380f7ad2ff08b61fb4d9b3740cebfa5d3` [`0` diff lines across `a2b225c..132e067`]; `157` Pure-`Init` Lean `4.36.0` public theorems in `Spec.lean` & `VerifyAxioms.lean`, exact-$\mathbb{Q}$ verifier + `5`-seed simulation + `18` R5 controls in `verify_sigma_quarter.py`, `test_sigma_quarter.py`, `results.json`, `REPORT.md`; `Law 4: N1`)
- **Audit Round:** `R1` (Concurrent Blinded Cross-Family External Audit, `SOP-11` / `SOP-11b` / `H4` strictly non-Claude domain, CPU-only / `0` GPU / `0` edits to target study files)
- **Timestamp (UTC):** `2026-12-03T19:20Z`
- **Auditor Harness / Model:** `commandcode` / `deepseek-v4-pro` (invoked via `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli commandcode --model deepseek-v4-pro --scope pure-lean --read-only --cwd $HOME/.cache/aletheia-snaps/sigma_q_audit/r1 --prompt $HOME/.cache/aletheia-snaps/sigma_q_audit/PROMPT_R1.md --log $HOME/.cache/aletheia-snaps/sigma_q_audit/EXT_R1.log --timeout 1200`, `rc=0`, `elapsed=402.3s`, `durationMs=401308`, `sessionId=a6e78c42-9d83-4a26-be21-ba20fac411d5`, `10` turns, `27` strictly read-only tool calls [`19 read_file + 4 grep + 3 read_directory + 1 glob`, `0` tool errors, `0` write/edit/bash/subagent calls], `subtype=success`, `stopReason=end_turn`, `usage={inputTokens: 1404573, outputTokens: 55072, cacheReadTokens: 1209984, cacheWriteTokens: 0}`; `prompt_bytes=7841`, `prompt_sha256=f2dafb0b283b84dc4b708532c2bcb3eeb903ac260f576d5af6d2631b7b0dc52b`, `raw_log_bytes=84335590`, `raw_log_sha256=06e436b9635542e41729d33a7a5d7c4d2ebdedd09c0e12661b28a261baf7ca7a`; extracted critique saved at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SIGMA_Q_R1.md` [`53` lines, `7,094` B, `sha256=00c03a3d2317572c69a0ee473920db16f77e15d4f94005af171aa5fe3ad0460b`, `aletheia audit-check --safety-scan --include-host-hygiene` `PASS` `0` findings]; isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt `0` model/vendor/tier/CLI names, `POST_RO_SNAP_PARITY_RC=0`, cleaned + `rmdir` -> `SNAP_GONE=1`)
- **Audit Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 5`**)
  - Blinded `commandcode`/`deepseek-v4-pro` independently returned **`VERDICT: PASS` (`P0=0 | P1=0 | P2=3`)** after full read-through of all study files (`Spec.lean`, `VerifyAxioms.lean`, `PREREGISTRATION.md`, `verify_sigma_quarter.py`, `test_sigma_quarter.py`, `results.json`, `REPORT.md`), confirming zero soundness/vacuity/axiom/math/simulation-fairness/R5/JSON-hygiene defects and flagging `3` non-blocking `P2` items (`P2-1..P2-3`). Router independently confirmed all `3` plus `2` minor hardening/documentation notes (`P2-4..P2-5`).

---

## 1. Audited Target SHA-256 Manifest (`13` Files, `8,011` Lines, `387,479` Bytes)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `sigma_quarter_commensurability/.gitignore` | 5 | 47 | `2448bd6a1ce866f6613e63d5e86d089fba828c0611d720657e7ce64f05ef5ae7` |
| `sigma_quarter_commensurability/PREREGISTRATION.md` | 124 | 16,481 | `1a4720d19cdb4cdc1d6af86c4fa87a1380f7ad2ff08b61fb4d9b3740cebfa5d3` |
| `sigma_quarter_commensurability/REPORT.md` | 154 | 18,228 | `fefb32f030d92026dfe0ea12229b93d068649f8e1494525365e3c173e940d35c` |
| `sigma_quarter_commensurability/Spec.lean` | 4,641 | 248,558 | `8e0ca717fcadc8a0a75310ff81ebb786ad038bafa4a3421007f9214c4930c66f` |
| `sigma_quarter_commensurability/VerifyAxioms.lean` | 159 | 5,962 | `d558e03773cb64223838660d511c050bc69a4960d7534323fd603f3680ea384f` |
| `sigma_quarter_commensurability/cartography/frontier_portals.md` | 11 | 1,190 | `5dac8cfef74bcdac4cdce335dd7073fba77854011f7053c1d2e5f00b3c380f3a` |
| `sigma_quarter_commensurability/lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `sigma_quarter_commensurability/lakefile.toml` | 8 | 146 | `9b640b592a59882c22adc69e97475e8b4de3fe6e0ca5959c6cb8bb5ed721b4aad` |
| `sigma_quarter_commensurability/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `sigma_quarter_commensurability/results.json` | 1,207 | 28,154 | `db4c3c861de35e809c5a6241bb1d3feba21a04190ebea0e7c8ae0516fead2650` |
| `sigma_quarter_commensurability/test_sigma_quarter.py` | 654 | 27,351 | `064ce3fe229d22dec4ba5d1036eb416cc34a155e9d95561e8b4d505af87f0258` |
| `sigma_quarter_commensurability/verification/AUDIT_LOG.md` | 5 | 1,199 | `511982642afed846bc86514b60771168e58b8fb02f0c2a6fda0ac54c7e5c6845` |
| `sigma_quarter_commensurability/verify_sigma_quarter.py` | 1,038 | 40,045 | `6f70a71b4a4212aa41f67d5e37cf4caa78626dd55d91e5aed62b2300a220b147` |
| **Snapshot Parity (`diff -rq`)** | 8,011 | 387,479 | `POST_RO_SNAP_PARITY_RC=0` (`0` `.lake`, `0` `__pycache__`, `SNAP_GONE=1`) |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **Preregistration Lock Integrity (`PREREGISTRATION.md`):**
  - `sha256sum`: `1a4720d19cdb4cdc1d6af86c4fa87a1380f7ad2ff08b61fb4d9b3740cebfa5d3` (identical to `PREREG_LOCKED_SHA256` and `results.json:1109`; `git -C studies/sigma_quarter_commensurability diff a2b225c 132e067 -- PREREGISTRATION.md` = `0` lines).
- **Isolated Lean `4.36.0` Kernel, Checker, & Full-Environment Audit (isolated temp copy cleaned post-replay; target tree untouched):**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`.
  - `nice -n 10 lake build -R`: **PASS (`BUILD_RC=0`, `7/7` jobs)**; `lakefile.toml` has `0` external deps and `lake-manifest.json` has `"packages": []`.
  - `nice -n 10 lake env lean -DwarningAsError=true Spec.lean`: **PASS (`STRICT_SPEC_RC=0`)**.
  - `nice -n 10 lake env lean VerifyAxioms.lean`: **PASS (`VERIFY_AXIOMS_RC=0`, `157` lines)** — exact 1-to-1 ordered match with all `157` public theorems in `Spec.lean` (`SPEC_PUBLIC_THMS=157`, `VA_QUERIES=157`, `EXACT_ORDER_MATCH=True`; `68` Core + `31` Part A [`11` A.1 + `15` A.2 + `5` A.3] + `58` Part B [`24` B.1 + `22` B.2 + `9` B.3 + `3` B.4]): `7` axiom-free (`[]`) + `17` `[propext]` + `133` `[propext, Quot.sound]`, **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`**.
  - `nice -n 10 lake env leanchecker --fresh Spec`: **PASS (`LC_SPEC_RC=0`)**.
  - `nice -n 10 lake env leanchecker --fresh VerifyAxioms`: **PASS (`LC_VA_RC=0`)**.
  - `FullEnvAudit.lean` (`Lean.collectAxioms` over all `Spec.*` & `_private.Spec.*` declarations): **`FULL_ENV_TOTAL=884 PRIV_COUNT=305 BAD_AXIOMS=0` (`FULL_ENV_RC=0`)**.
  - Forbidden-keyword grep (`sorry|admit|axiom |opaque |native_decide|implemented_by|unsafe |ofReduceBool|trustCompiler|Classical\.choice`): `0` code occurrences (`Spec.lean:14-15` comments only).
- **Zero-Env `3x -I -B` Python Determinism & Exact Disk Parity (`$HOME/.venvs/aletheia-gpu/bin/python3`, `env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, `nice -n 10`):**
  - `verify_sigma_quarter.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`), BIT-IDENTICAL** `stdout` (`28,154` B, `sha256: db4c3c861de35e809c5a6241bb1d3feba21a04190ebea0e7c8ae0516fead2650`, **identical byte-for-byte to disk `results.json`**; `wall_s=3.8940..6.6854`, `max_rss_kb=77360..83440`, telemetry strictly to `stderr`).
  - `test_sigma_quarter.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`RC=0/0/0`), BIT-IDENTICAL** `stdout` (`66` B, `sha256: 9191f1823ffde5e3e327172988ed217f914638460fbcf88a259ff9cbdcea91ff`, `{"r5_controls_verified": 18, "status": "PASS", "tests_passed": 4}`, `stderr=''`).
  - Bare `/usr/bin/python3 -I -B verify_sigma_quarter.py`: fails closed as expected (`RC=1`, `ModuleNotFoundError: No module named 'numpy'`).
  - Programmatic parity & cross-checks on `results.json` & `REPORT.md`: `14/14` simulation table rows (all means, percent deltas, and `5/5` winners) match `results.json` with `diffs=[]`; `S14_U64 < S12_U64` holds strictly across all `16/16` `(regime, quantizer)` pairs × `5` seeds (`80/80` comparisons); exact `kappa=100` (`121/202`, `-40.099010%`), correlated witness (`441 < 451 < 505 < 802`, `chebyshev_gap=297/1`), `xParam` battery (`4/4` rows), and inter-block witness (`29184` vs `116736` vs `65536`, `32/57`) all match `REPORT.md` & `Spec.lean`.
- **Mutation Testing (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine nice -n 10 $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia mutate .../verify_sigma_quarter.py --work-root .../sigma_quarter_commensurability --test-cmd "$HOME/.venvs/aletheia-gpu/bin/python3 -I -B test_sigma_quarter.py" --guards require_ok --workers 4 --max-mutants 0 --json`):**
  - **PASS (`87/87` killed, `100.0%`)**, `0` survived, `truncated=false`, `null_mutant="passed"`.
- **Aletheia Static, Lean 4, R4, & Preregistration Audit (`audit-check .../sigma_quarter_commensurability --safety-scan --include-host-hygiene --prereg-check --plan-commit a2b225c --data-commit 132e067 --lean-audit --allow-project-import Spec --strict-ancestors`, both exact brief command and `.venvs/aletheia-gpu` `--scripts verify_sigma_quarter.py test_sigma_quarter.py --json`):**
  - **PASS (`status=PASS`, `0` findings)**: `files_scanned=13`, `py_files_scanned=2`, `json_files_scanned=2`, `r4_scripts_checked=2`, `r4_scripts_passed=2` (`stdout_bit_identical=True` for both `verify_sigma_quarter.py` [`db4c3c86...`] and `test_sigma_quarter.py` [`9191f182...`]), `lean_files_checked=2`, `lean_findings_count=0`, `lean_notices_count=0`, `prereg_check.passed=True` (`a2b225cd... < 132e0675...`), `ancestor_permissions.passed=True`, `safety_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`, `symlink_count=0`.

---

## 3. Enumerated R1 Findings (`P0: 0 | P1: 0 | P2: 5`)

### `[P0]` Critical — None

Zero Lean soundness or axiom defects (`884/884` constants clean, `leanchecker --fresh RC=0`), zero vacuous/finite-only substitutions on universal theorems (`A.1..A.19`, `B.1..B.11`), zero floating-point contamination in exact-$\mathbb{Q}$ checks, fair shared-seed/shared-covariance simulation with proper non-symmetric transpose inverse (`U_64^T`, `Had.16.3^T`), `18/18` genuine R5 refusals, and `87/87` (`100.0%`) mutation kill rate.

### `[P1]` Major — None

Blinded external `deepseek-v4-pro` confirmed `0` P0 and `0` P1 defects (`VERDICT: PASS`).

### `[P2]` Minor / Hardening / Documentation Polish (`5` Items: `P2-1..P2-3` External + `P2-4..P2-5` Router)

| ID | File:Lines | Observation & Mechanism | Impact | Suggested Hardening |
|---|---|---|---|---|
| **P2-1** | `PREREGISTRATION.md:64` | Locked H-B2 prose states `S_{64}(B_{16} x) - S_{64}(U_{64} x) = (3/4)(M - 4 b)(M + 4 b)`. Under the same normalization as line 63 (`S_{16}(U_{64} x) - S_{16}(B_{16} x) = (3/4) M b + 3 b^2`) and line 58 (`b=0`: `M^2/4 - M^2/16 = (3/16) M^2`), the exact coefficient is **`(3/16)`**, not `(3/4)`. `Spec.lean:4203-4206` (`768 = 4096 * (3/16)`) and `verify_sigma_quarter.py:501-510` prove/verify the true exact cleared identity. | Precision typo in locked preregistration prose (`M > 4 b` threshold, sign, and all code/Lean/reported tables are exact). Because `PREREGISTRATION.md` is locked (`a2b225c`), do NOT alter it post-hoc. | Add a brief Law-4 disclosure note in `REPORT.md` clarifying that `PREREGISTRATION.md:64`'s `(3/4)` prose factor is `(3/16)` under the line-58/line-63 scaling (`768 / 4096 = 3/16`). |
| **P2-2** | `REPORT.md:45-48` | Four identifier names in the "Key Headline Theorems" table column are paraphrases or slightly mismatched vs `Spec.lean` (`sumPairs_pos_of_nonneg_exists_pos` vs `sumQ_pos_of_nonneg_exists_pos` at `Spec.lean:824`; `twoScale_kappa100_exact_ratio` vs `twoScale_kappa100_exact` at `:1726`; `witness_corr_strict_overshoot_chain` vs `witness_correlated_four_way_chain` at `:2106`; `phiPow_reflection_symmetry` vs `phiPow_symm` at `:2304`). | Documentation cross-reference mismatch only (`VerifyAxioms.lean` queries all `157` exact identifiers 1:1). | Update `REPORT.md:45-48` to use exact `Spec.lean` theorem identifiers. |
| **P2-3** | `verify_sigma_quarter.py:99-128` | `_check_finite_tree` checks `math.isfinite` (accepting `-0.0` / underflow-to-zero), and `load_strict_json_text` checks duplicate keys and `NaN`/`Infinity` constants without a `parse_float` overflow/underflow guard (`1e999 -> inf`, `1e-999 -> 0.0`) or calling `_check_finite_tree` on parsed dicts. | Untriggered on valid study inputs/outputs (all payload floats are non-negative rounded MSE values). | Optionally add `_parse_finite_float` (`isfinite` + overflow/underflow + `-0.0` guard) to `load_strict_json_text` and signed-zero check to `_check_finite_tree`. |
| **P2-4** | `verify_sigma_quarter.py:696-749` | `verify_simulation_phase_gates` asserts per-seed `S14_U64 < S12_U64` across all 4 quantizers in `regime_intra_heavy` (`:707-713`) and `g64` in `regime_corr_overshoot` (`:733-742`), omitting explicit assertions for `regime_intra_subgauss`, `regime_inter_het`, and `g16` of `regime_corr_overshoot` despite `PREREGISTRATION.md:97` stating "`Sigma^{1/2} + U_64` strictly degrades vs `Sigma^{1/4} + U_64` everywhere". | Minor gate-coverage gap in the Python helper; router independently verified `S14_U64 < S12_U64` holds across all `16/16` `(regime, quantizer)` cells × `5` seeds (`80/80`) in `results.json`. | Add the remaining per-seed `S14_U64 < S12_U64` loop over all 4 regimes and quantizers inside `verify_simulation_phase_gates`. |
| **P2-5** | `verify_sigma_quarter.py:1028-1029`, `REPORT.md:10` | `main()` writes optional `--out` via `args.out.write_text(...)` directly rather than atomic `O_NOFOLLOW` `.tmp` + `os.replace`; `REPORT.md:10` cites `max_rss_kb <= 83,212 KB`, whereas standalone `3x -I -B` runs observed `77,360–83,440 KB` (`~75.5–81.5 MiB` hardware/run variance). | Cosmetic / defensive CLI hardening only (`results.json` is captured cleanly from deterministic `stdout`). | Use atomic `O_NOFOLLOW` temp-write + `os.replace` for `--out`, and quote RSS as `~80–83.4 MB` / `max_rss_kb <= 84,000 KB`. |
