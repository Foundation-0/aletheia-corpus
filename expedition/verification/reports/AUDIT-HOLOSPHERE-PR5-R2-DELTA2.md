# Cross-Architecture External Audit Report — `AUDIT-HOLOSPHERE-PR5-R2-DELTA2` (`Moissanite-Labs/holosphere#5`, `feat/holosphere-v3-e2e-cuda-engine @ e1b3d87c`)

- **Audit ID / Queue Item:** `AUDIT-HOLOSPHERE-PR5-R2-DELTA2` (`#3599` / `#3601(1)`, delta follow-up to `#3548` `AUDIT-HOLOSPHERE-PR5-R2-DELTA`)
- **Repository / Branch / Commit:** `Moissanite-Labs/holosphere` (`isPrivate == false`), branch `feat/holosphere-v3-e2e-cuda-engine` at `e1b3d87c238cd5b200cc900513688da7ccd44888` (strict fast-forward `+1` DCO commit atop `dede69cb397bd0b173074987a47752bf0e67cc87`, `8` files changed, `+284/-93`, `0` `.cu` diff lines)
- **Timestamp (UTC):** `2026-11-26T10:37:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `claude 2.1.332` (read-only `--permission-mode dontAsk`, resumed session `a86b3f...` / `claude_pr5_delta2_resumed`) — strict read-only isolated worktree snapshot
  2. `grok 1.0.92` (`-m grok-4.7-build-fast`, resumed session `01a21758-3543-75f1-97c7-1cf7388f2e1f`) — strict read-only isolated worktree snapshot
  3. **Direct Router Verification:** Executed direct `B1`/`B2`/`B3` energy-guard repros on `e1b3d87c`, full **`125/125`** `e2e_engine.py` + **`11/11`** `e2e_inference.py` mutation passes (both default & `--guards require_ok`), `git merge-tree` against local PR #4 branch `holosphere-issue4-followups`, and final `PRE == POST` / `DIRTY=0` / `PYC=0` / `ELF=0` checks.

---

## 1. Overall Verdict: **NEEDS_FIX** (`3` Blockers `B1`–`B3` in Energy-Policy Guard; All Prior `233+` Payloads & Executable Gates `PASS`)

Commit `e1b3d87c238c` cleanly fixed the prior Zone-B provenance hardening gaps (`#3548`): all **`233+`** previously tested snake_case/`mJ/tok`/`watts` keys and strings (including non-allowlisted `execution.*` / `summary.*` `power_draw_w` and stringified allowlisted `power_draw_w = "29.3 watts"`) are now rejected with `E2E_ENERGY_POLICY`, and **all executable gates—including `125/125 = 100.0%` & `11/11 = 100.0%` mutation in both guard modes, `33/33 ×3 -I`, `audit-check PASS`, bytecode-identical `cuda-verify-e2e`, and `2/2 git merge-tree RC=0`—PASS**.

However, **both independent cross-architecture collaborators converged on `NEEDS_FIX`** due to **3 remaining re-signed energy-policy guard bypasses (`B1`–`B3`)** in `holosphere/e2e_engine.py:56-71, 388-409`:
1. **`[BLOCKER B1]` Narrow key regex (`holosphere/e2e_engine.py:56-58`):** Accepts re-signed JSON claims using `power_mw`, `kwh`, `energy_j`, `energy_wh`, `j_per_tok`, `uJ_per_tok`, `avg_power`, `tdp`, `energy_mj`, `metric_unit="W"`.
2. **`[BLOCKER B2]` Narrow value regex (`holosphere/e2e_engine.py:60-62`):** Accepts bare uppercase `W`, `mW`, `kWh`, `kW`, `J/tok`, or `joules` strings (`"45.2 W"`, `"45W"`, `"0.001 J/tok"`, `"0.5 kWh"`, `"45.2 mW"`, `"12.5 joules"`) inside training, inference, Zone-B, and `ptxas` receipts.
3. **`[BLOCKER B3]` Untyped allowlisted Zone-B telemetry subtree (`holosphere/e2e_engine.py:64-71, 397-401`):** `_ZONE_B_ALLOWED_TELEMETRY_PATHS` exempts the key itself and recursively permits arbitrary `dict` / `list` / `str` subtrees attached under `start_gpu_telemetry.power_draw_w` or `end_gpu_telemetry.power_draw_w` unless caught by the narrow regex (`{"note": "45.2 W"}` passes re-signed!).

---

## 2. Energy-Guard Red-Team Matrix (`e1b3d87c`)

Under canonical re-signing (`result_sha256` / `receipt_sha256` + matching Zone-B receipt binding) tested directly against `verify_e2e_live_receipts` (`:457`) and `verify_e2e_ptxas_receipt` (`:248`):

| Adversarial Payload / Vector | Target Receipt(s) | Observed Result (`e1b3d87c`) |
|---|---|---|
| Prior **`233/233+`** payloads (`MJ_PER_TOK`, `mj_per_tok`, `watts`, `watt`, `mean_watts`, `power_draw_w`, `joules_per_tok`, `energy_reduction_x`, `"1.1728 mJ/tok"`, `"3.318x energy reduction"`, `"29.3 watts"`, `[{"watt": 50}]`, `execution.power_draw_w=90`, `start_gpu_telemetry.power_draw_w="29.3 watts"`) | Training, Inference, Zone-B, `ptxas` | **REJECTED (`E2E_ENERGY_POLICY`)** — prior gap closed |
| **`[B1]` Key miss:** `{"energy_mj": 1.17, "note": "45.2 W"}`, `{"power_mw": ...}`, `{"kwh": ...}`, `{"energy_j": ...}`, `{"avg_power": 45.2}` (re-signed) | Training, Inference, Zone-B, `ptxas` | **PASSES (`_has_forbidden_energy_claim == False`)** — bypass confirmed directly (`TR_ENERGY_CLAIM: False`, `PTX_ENERGY_CLAIM: False`) |
| **`[B2]` Value miss:** `"45.2 W"`, `"45W"`, `"0.001 J/tok"`, `"0.5 kWh"`, `"measured 45.2 mW"`, `"12.5 joules"`, `metric_unit="W"` (re-signed) | Training, Inference, Zone-B, `ptxas` | **PASSES** — bypass confirmed by both collaborators & directly |
| **`[B3]` Allowlisted dict/str/list injection:** `start_gpu_telemetry.power_draw_w = {"note": "45.2 W"}` (re-signed Zone-B) | Zone-B receipt | **PASSES (`_has_forbidden_energy_claim == False`)** — `ZB_ALLOWLIST_DICT_INJECT: False` confirmed directly; should require finite non-negative `int`/`float` (`not isinstance(v, bool)`) only |

---

## 3. Executable Gates, Provenance & Merge-Tree Matrix

| Gate | Command / Target | Directly Observed Result |
|---|---|---|
| **Git Provenance & Diff Scope** | `HEAD` (`e1b3d87c`) vs `dede69cb` | Strict-FF `+1` DCO (`Signed-off-by: shahid arifuddin`), `8` files `+284/-93`, `0` `.cu` diff lines (`CU_DIFF_LINES == 0`) |
| **Merge-Tree (Main & PR #4)** | `git merge-tree --write-tree` vs `origin/main` & PR #4 (`holosphere-issue4-followups`) | **2/2 RC=0**: `e4fe2bb3669cc60a14713f4606559e853003fad6` (vs `origin/main`) & `54b885a937ca428bfcdcdd6a10d543bc95f4e0da` (vs PR #4 local branch) |
| **3-Mode Isolated Suite (`tests/run_all.py`)** | `aletheia-gpu` venv (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`33/33` ×3 PASS** (`0` skips, `0` errors), identical `summary_sha256`: `8c0cf8e62123db8adaf1cd0c1535e88e80f2f82d39e5dacda5bea041d4c6c58a` |
| **Torch-Free R5 Subset** | `/usr/bin/python3 -I -B tests/test_e2e_engine_r5.py` | `Ran 4 tests, OK (skipped=1)` (expected `requires torch` skip) |
| **Two-Python CLI Determinism (`make cuda-verify-e2e`)** | System Python vs GPU venv Python | **Both RC=0, byte-identical JSON (`2206 B`)**: `SHA-256 = 6d3e0849423b6319b8c2e9469fb2b88622300e1f527ed2770933d621a229959f` |
| **Mutation (`holosphere/e2e_engine.py`)** | Default AND `--guards require_ok` (`--max-mutants 0 --workers 4`) | **`125/125 = 100.0%` PASS (Default)** & **`125/125 = 100.0%` PASS (`--guards require_ok`)** (`0` survived, `null_mutant: passed`, `truncated: false`) |
| **Mutation (`holosphere/e2e_inference.py`)** | Default AND `--guards require_ok` (`--max-mutants 0 --workers 4`) | **`11/11 = 100.0%` PASS (Default)** & **`11/11 = 100.0%` PASS (`--guards require_ok`)** (`0` survived) |
| **`aletheia audit-check`** | `audit-check . --lean-audit --strict-ancestors --safety-scan --strict-unseeded --json` | **`PASS`** (`failures: []`, `pycache_count: 0`, `bare_assert_count: 0`, `safety_findings_count: 0`, `5/5` Lean files clean) |

---

## 4. Residual Advisories & Read-Only Hygiene

- **[ADVISORY `A1`] Residual older non-e2e `mJ/tok` scorecard lines:** Under the standing energy policy, `README.md:68,70-71` (`0.4105 mJ/tok`, `1.431 mJ/tok`, `-40.1% mJ/tok`, `0.80×`/`0.76× mJ/tok`) and `holosphere/kernels/csrc/README.md:16,22` (`0.4105 mJ/tok` NVML, `0.989 mJ/tok`) still state uncontrolled laptop `mJ/tok` claims on prior non-e2e rows (`S117/S114`), even though the `S117` e2e engine row (`README.md:69`) and e2e section (`csrc/README.md:5-12`) are cleanly scrubbed (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`). Recommend scrubbing/re-scoping those older lines across the PR if policy applies repo-wide to PR #5.

### Suggested Exact Hardening Fix for `B1`–`B3`
1. Expand `_FORBIDDEN_ENERGY_KEY_RE` (`holosphere/e2e_engine.py:56-58`) to match `power`, `avg_power`, `power_mw`, `pkg_w`, `tdp`, `kwh`, `energy`, `energy_j`, `energy_mj`, `energy_wh`, `j_per_tok`, `uj_per_tok`, `mwh_per_tok`, `watt`, `joule` (plus normalized dotted/separated variants).
2. Expand `_FORBIDDEN_ENERGY_VALUE_RE` (`holosphere/e2e_engine.py:60-62`) case-sensitively / word-boundedly for `\d+\s*(?:W|mW|kW|kWh|Wh|J|mJ|uJ|J/tok|mJ/tok)\b` and `joules?`.
3. Type-constrain `_ZONE_B_ALLOWED_TELEMETRY_PATHS` (`holosphere/e2e_engine.py:397-401`): permit allowlisted `power_draw_w` / `power_limit_w` leaves **ONLY** when `v is None` or `(isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(v) and v >= 0.0)`, rejecting dicts/lists/strings on allowlisted telemetry paths.

### Strict Read-Only & Environment Hygiene
- `PRE == POST` byte-identical across all files in both collaborator snapshots (`repo_claude` and `repo_grok`), `DIRTY=0`, `PYC=0`, `ELF=0`, `HEAD` unchanged (`e1b3d87c...`).
- Scratch `/tmp/e2e-*` and audit snapshot dirs removed, GPU untouched (`CUDA_VISIBLE_DEVICES=""`), zero pushes executed.
