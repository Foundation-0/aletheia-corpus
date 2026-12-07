# Cross-Architecture External Audit Report — `AUDIT-FNS-FORK-EXT` (`Moissanite-Labs/fractal-neural-synthesis`, `feat/su2-procedural-transport-and-s73-audit @ 0a29666d`)

- **Audit ID / Queue Item:** `AUDIT-FNS-FORK-EXT` (`#3596` / `#3601(2)`)
- **Repository / Branch / Commit:** `Moissanite-Labs/fractal-neural-synthesis` (`isPrivate == false` verified), branch `feat/su2-procedural-transport-and-s73-audit` at `0a29666d4e2230eedec9cd3c613776f68b372eff` (1 DCO-signed commit off `origin/master` at `be57087b8b368490e6ed49deb7ed60f0ff0b2fd0`)
- **Timestamp (UTC):** `2026-11-26T10:33:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `opencode v2.4.1` (`--auto --standalone -m opencode-go/kimi-k3.1-pro`, resumed session `ses_de8a5f9ceffe4RzvBkKZcd1MCa`) — strict read-only isolated worktree snapshot (`443` files)
  2. `qwen 0.28.4` (`-m qwen4-max --approval-mode yolo`, resumed session `33986cda-4bb7-4692-b956-c43f67e51431`) — strict read-only isolated worktree snapshot (`443` files)
  3. **Direct Router Verification:** Directly verified rollback-sum discrepancy (`59,358 != 59,428`), `audit-check PASS`, `-I -B` verifier/test/receipt gates, `git merge-tree origin/master HEAD RC=0`, and `443/443 PRE == POST` on both collaborator snapshots.

---

## 1. Overall Verdict: **NEEDS_FIX** (`1` Doc-Integrity Blocker `B1` + `3` Advisories; All Executable Gates Pass)

Both independent cross-architecture collaborators converged on every mathematical, cryptographic, mutation, isolation, license, and hygiene check:
- **All executable verification, isolation, AST pure-$\mathbb{Q}$/log-free, cryptographic SHA-256, `88/88` mutation (both default & `--guards require_ok`), `14/14` `BoolOp`, `audit-check PASS`, and `git merge-tree` gates PASSED.**
- **One publication-integrity blocker (`B1`) fails:** `contrib/su2_procedural_transport/README.md:39` asserts **`"59,428 total verified rollbacks"`**, whereas summing all 8 per-generator rollback counters (`checkpoint_16b_rollbacks_executed`) in the SHA-256-pinned receipt `results_su2_transport_and_s73.json` yields **`59,358`** (`A5 = 29,409`, `S3 = 29,949`, **discrepancy `-70`**). All rollback drift checks do hold (`0.0` everywhere, `all_rollbacks_zero_drift: true`).

---

## 2. Additive Isolation, License Compatibility, Clean-Room & Pure-$\mathbb{Q}$ / Law-4 Audit

- **Additive Isolation & DCO:** `git diff --name-status origin/master..HEAD` returns exactly **`5` `A`-status files** (`+4,045/-0`) exclusively inside `contrib/su2_procedural_transport/`:
  - `contrib/su2_procedural_transport/README.md`
  - `contrib/su2_procedural_transport/results_su2_transport_and_s73.json`
  - `contrib/su2_procedural_transport/run_s73_adaptive_and_su2_transport.py`
  - `contrib/su2_procedural_transport/su2_procedural_transport_verify.py`
  - `contrib/su2_procedural_transport/test_su2_procedural_transport_r5.py`
  - **0 edits** to `paper1_v4/`, `src/`, `docs/`, `k3_umbral_niemeier/`, or any upstream file. Commit author and `Signed-off-by: shahid arifuddin <shahid@askaconsult.com>` match. `git merge-tree --write-tree origin/master HEAD` -> **`RC=0`** (`a972b4d76f11f6705577db4ef96609371ce46be9`).
- **License & Clean-Room Boundaries:** Upstream repo root `LICENSE:1` is `Business Source License 1.1` (Change Date `2030-01-01` -> Apache-2.0, `TÜRKPATENT TR 2026/016285` notice at `:40`). `contrib/su2_procedural_transport/README.md:3` declares an original clean-room contribution from `Moissanite-Labs` contributed compatibly. Verifier imports stdlib only; runner imports only the local verifier plus lazy `numpy`/`scipy` strictly inside `--run` (`:1176-1177`), with zero imports from upstream modules.
- **Pure-$\mathbb{Q}$ / Log-Free Verifier AST:** `su2_procedural_transport_verify.py` uses only stdlib (`argparse`, `ast`, `fractions.Fraction`, `hashlib`, `hmac`, `json`, `pathlib`, `struct`, `typing`), with **`0` float constants, `0` `float()` calls, `0` `log`/`log2`/`log10` calls, `0` `numpy`/`torch`/`math` imports, `0` bare `assert`**, and `require_ok` fail-closed guard (`45×`). `test_su2_procedural_transport_r5.py` is also float-free (`0` bare `assert`). All runtime gates run clean without `numpy`/`scipy`.
- **Public & Energy Hygiene:** `0` collaborator handles (`@` matches are matrix multiplication), `0` `CS-*`/`W16-OBS-*`/`EXP-Q*`/model/harness names, `0` `/home/` or `/Users/` paths, `0` uncontrolled laptop energy claims (`run_s73_adaptive_and_su2_transport.py:47,51` defines `ENERGY_POLICY_STATUS = "CPU_ONLY_NO_LAPTOP_ENERGY_CLAIMS"` and `FORBIDDEN_ENERGY_SUBSTRINGS` deny-list).
- **Honest Law-4 Framing:** `s73_uci_cv_benchmark.summary.verdict` = `"FALSIFIED"` (`wins_vs_fns_static_p_holm_lt_0_05 = 0`); README §1.2 explicitly reports `+0.31 / +0.06 / -0.10 pp` (`p_Holm = 1.000`, `0/3` wins against static `24 B` FNS and `0/3` vs equal-budget `8 B` PRNG ELM/RFF). Zoom-matched smooth controls are explicitly scoped in §1.1 (`fourier_matched_scale` and `chebyshev_matched_scale` match/exceed at known zoom scale; `S3` `p_Holm = 0.033306 > 0.01` is not claimed significant).

---

## 3. Executed Gates & Mathematical Cross-Check

| Gate | Command / Target | Observed Result |
|---|---|---|
| **3-Mode Verifier** | `su2_procedural_transport_verify.py --json` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **RC=0 ×3**, identical digest (`d349b93dfb2c61f74ea506a49333e615386415e72f26a61c91d23aab913fe040` piped / cert `sha256 baa806b2...`) |
| **3-Mode R5 Tests** | `test_su2_procedural_transport_r5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **RC=0 ×3**, **`0` stdout bytes** |
| **3-Mode Receipt Verify** | `run_s73_adaptive_and_su2_transport.py --verify-receipts` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **RC=0 ×3**, `PASS RESULTS_SU2_TRANSPORT_AND_S73 result_sha256=d724872447cad97e56ecf0cedb99e789e2f5252902ce8910d26630fdcd3a1034` |
| **Mutation (Default)** | `aletheia mutate contrib/su2_procedural_transport/su2_procedural_transport_verify.py --max-mutants 0 --workers 4` | **PASS `88/88` killed (100.0%, `0` survived, null-mutant PASS)** |
| **Mutation (`--guards require_ok`)** | `aletheia mutate ... --guards require_ok --max-mutants 0 --workers 4` | **PASS `88/88` killed (100.0%, `0` survived)** |
| **AST `BoolOp` Sweep** | Whole-file `OP_SWAP` + `SUBCOND_DEL` over all 4 `BoolOp` nodes (`:241,446,448,450`) | **PASS `14/14` killed (100.0%, `0` survived)** |
| **`aletheia audit-check`** | `audit-check contrib/su2_procedural_transport --strict-ancestors --safety-scan --strict-unseeded --json` | **`PASS`** (`passed: true`, `files_scanned: 5`, `py_files_scanned: 3`, `json_files_scanned: 1`, `leak_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `safety_findings_count: 0`) |
| **Git Merge-Tree** | `git merge-tree --write-tree origin/master HEAD` | **RC=0** (`a972b4d76f11f6705577db4ef96609371ce46be9`, zero conflicts) |
| **Receipt Re-Derivation & Tamper** | `A5 = 92.375% ± 5.16%`, `S3 = 69.625% ± 14.37%`, `ell=0..16` cliff (`38/256`, `delta_zero=1.0`, `fourier_rank=0.0`), `3/3` lemniscates & Cayley `det=1`, live-vs-embedded cert SHA | All receipt statistics, Holm corrections, UCI SHA-256 pins, and canonical hashes match — **EXCEPT** `README.md:39` rollback count (`59,428 != 59,358`) |

---

## 4. Findings (`1` Blocker, `3` Advisories) & Hygiene

- **[BLOCKER `B1`] Rollback count contradiction (`contrib/su2_procedural_transport/README.md:39`):** README claims **`59,428` total verified rollbacks with `0.0` max drift**. Directly summing all `checkpoint_16b_rollbacks_executed` entries in `contrib/su2_procedural_transport/results_su2_transport_and_s73.json` yields **`59,358`** (`A5 = 5,949 + 7,808 + 7,775 + 7,877 = 29,409`; `S3 = 6,439 + 7,833 + 7,800 + 7,877 = 29,949`), a **`-70`** discrepancy. All `8` entries do confirm `0.0` drift. **Required fix:** Update `README.md:39` from `59,428` to `59,358` (or re-generate both atomically).
- **[ADVISORY `A1`] Standalone `validate_certificate` missing fixed count pins (`su2_procedural_transport_verify.py:648-649`):** `validate_certificate` checks `lf["radius_monotonicity_steps_ok"] == lf["radius_monotonicity_steps_total"]` and `orbit_monotonicity_steps_ok == orbit_monotonicity_steps_total` without pinning expected totals (`5`/`4`), so a standalone artificially crafted cert with `0/0` and matching recomputed `result_sha256` passes `validate_certificate`. The main runner path (`run_s73_adaptive_and_su2_transport.py:1145-1150`) closes this by asserting equality against `su2v.build_certificate()["result_sha256"]`, but pinning expected counts directly in `validate_certificate` closes standalone callers too.
- **[ADVISORY `A2`] Docstring mentions CLI flag syntax (`contrib/su2_procedural_transport/test_su2_procedural_transport_r5.py:4`):** Docstring says `--guards require_ok`; consider neutral phrasing if keeping public test comments free of audit-harness flag syntax.
- **[ADVISORY `A3`] Explicit upstream license citation (`contrib/su2_procedural_transport/README.md:3`):** Currently states *"under terms compatible with the upstream repository license"*; citing `Business Source License 1.1` / `TR 2026/016285` explicitly clarifies legal provenance.

### Strict Read-Only & Environment Hygiene
- `PRE == POST` byte-exact across all **`443/443`** files in both collaborator snapshots (`repo_1` and `repo_2`), `DIRTY=0`, `PYC=0`, `ELF=0`, `REMOTE_REF=0`.
- Source repo unchanged (`0a29666d...`), `/tmp/boolop_sweep` & snapshot directories removed, GPU untouched (`CUDA_VISIBLE_DEVICES=""`), zero pushes executed.
