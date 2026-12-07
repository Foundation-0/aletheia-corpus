# AUDIT-HOLOSPHERE-PR5-R2-DELTA — Cross-Architecture Verification Report (`Moissanite-Labs/holosphere#5`, R2 Delta)

- **Target Repository / Branch:** `Moissanite-Labs/holosphere` (`isPrivate == false`) — `publish/holosphere-pr4-e2e-engine` (`#5` R2 delta)
- **Evaluated Commit:** `05a84a156a88802f92c03e66ac6f5b7619975192` (parent `HEAD^ == dede69cb397bd0b173074987a47752bf0e67cc87`, DCO `Signed-off-by` present; `8 files, +232/-93`, `CU_DIFF_LINES=0`)
- **Timestamp (UTC):** `2026-11-26T09:40:00Z`
- **Verdict:** **`NEEDS_FIX`** (Unanimous `NEEDS_FIX` across both independent external reviews + live exploit verification)
- **External Review Provenance (`SOP-11` zero-model/harness-pollution prompts, read-only):**
  1. **Mistral Vibe CLI (`vibe 3.1.4`, `--model deepseek-v4-1-flash-1017`):** Session `c27d41a3-0cce-a01d-9886-73e509a040da` (resumed output `16,672 B`) -> **`NEEDS_FIX`**
  2. **Claude Code CLI (`claude 2.1.332`):** Session `f2d9b437-5e60-429d-b83e-17693d70ed8a` (resumed output `9,026 B`) -> **`NEEDS_FIX`**

---

## 1. Executive Verdict & Blocking Finding (`B1`)

All functional determinism checks, CUDA kernel immutability checks, mutation gates (`122/122` and `11/11 = 100.0%` under both default and `--guards require_ok`), `audit-check`, and `merge-tree` conflict checks **PASS** cleanly, and **Item 1** (`mJ/tok`/`W`/`3.318×` removal + `UNCONTROLLED_LAPTOP_NOT_CLAIMED` framing in `README.md`, `holosphere/kernels/csrc/README.md`, and live JSONs) is properly implemented on docs and artifacts.

However, **Item 2**'s runtime regression guard is **unanimously flagged `NEEDS_FIX` (`B1`)** because `_FORBIDDEN_ENERGY_KEYS` in `holosphere/e2e_engine.py:55-62, 374-384, 414-417` fails open against trivial re-introduced energy/power key variants, case variants, string claims, and injection into Zone-B/`ptxas` receipts.

### Blocker `B1` — Closed 4-Key Energy Regression Guard Fail-Open (`holosphere/e2e_engine.py:55-62, 374-384, 414-417`)
- **Mechanism:**
  1. `_FORBIDDEN_ENERGY_KEYS` (`holosphere/e2e_engine.py:55-62`) is a closed exact case-sensitive 4-key `frozenset`:
     - `"mj_per_tok"`
     - `"mj_per_tok_6L_fwd_bwd"`
     - `"cuda_graph_mj_per_tok"`
     - `"energy_reduction_vs_slot6_3p89mj_x"`
  2. `_has_forbidden_energy_key` / `_verify_live_result_binding` (`holosphere/e2e_engine.py:374-384, 414-417`) checks only nested dict keys against that exact 4-key set and only inside the bound live training/inference result payloads — **not** inside `mlos_zone_b_s117_e2e_engine.json` (`execution`/summary) or `ptxas_e2e_engine_zero_spill_receipt.json`, and **not** inside string values.
- **Exploit Proof (Independently Reproduced by Both External Audits):**
  - Re-signing a fixture with `"watts"`, `"watt"`, `"mean_watts"`, `"power_draw_w"`, `"MJ_PER_TOK"`, `"mJ_per_tok"`, `" mj_per_tok"`, `"joules_per_tok"`, `"energy_reduction_x"`, a string value `"1.1728 mJ/tok"`, OR injecting `"mj_per_tok"` directly into `zb.execution` / the `ptxas` receipt **all PASS (`PASSED_NO_ERROR`)**!
  - Existing `tests/test_e2e_engine_r5.py` exercises only `mj_per_tok` and `cuda_graph_mj_per_tok`.
- **Required Fix:**
  - Broaden energy/power key rejection with normalized matching (case-insensitive / whitespace-trimmed pattern matching covering `mj_per_tok*`, `watt*`, `power_draw*`, `joule*`, `energy_reduction*`), recursively scan Zone-B (`mlos_zone_b_s117_e2e_engine.json`) and `ptxas` (`ptxas_e2e_engine_zero_spill_receipt.json`) artifacts alongside live result JSONs (allowing only explicitly disclaimed/allowlisted fields if Zone-B raw telemetry keys remain), and check string claim values / unit strings for forbidden uncontrolled `mJ/tok` / speedup assertions, with matching negative tests in `tests/test_e2e_engine_r5.py`.

---

## 2. Non-Blocking Advisories

- **`A1` — Zone-B Raw `power_draw_w` Telemetry:** `mlos_zone_b_s117_e2e_engine.json` retains raw `power_draw_w` telemetry (`29.32 W` / `13.32 W`), which is explicitly disclaimed in `holosphere/kernels/csrc/README.md:7` (consistent with owner energy policy when clearly disclaimed, though tightening `B1` should account for whether `power_draw_w` is allowlisted under disclaimer or removed cleanly).
- **`A2` — One-Way Zone-B -> Result Binding:** Result binding flows one-way from Zone-B to result artifacts.
- **`A3` — `row3_15m_B2_T8192_train_fused_nogc` Scope:** Verified via `result_sha256` integrity binding.

---

## 3. Item 1 & Artifact Hash Verification

- **CUDA Kernels (`CU_DIFF_LINES=0`):**
  - `holosphere_v3_ext.cu`: `SHA-256 = 492715cb0179ff25f96a6888a8dcecdb5f4e1962613915f4362ae97d55491f46` (byte-identical to `HEAD^`)
  - `holosphere_v3_infer_sm86.cu`: `SHA-256 = dd79c5d220e533e1d84cf789710fc2adb975f9357cc484255b9abc10d35b057d` (byte-identical to `HEAD^`)
- **Bound Receipts & Live Results:**
  - `mlos_zone_b_s117_e2e_engine.json` (`d2260e5c...`): `git_head == dede69cb...`, `receipt_sha256 == 6744af511bb00d20dd470d5c184690b688ca59a8eb9842cc9382fd2acf6165fa`
  - `s117_e2e_training_live_results.json` (`54f0b25b...`): `result_sha256 = 1101ee79c595f63d6806959cccac58f66b2526a1f7a1e75fccdb0787788202b5`
  - `s117_e2e_inference_live_results.json` (`906188fe...`): `result_sha256 = 6465c9cba1eea5f4eda0831addbc519c3f812f0ec761609cf6365e6547623371`
  - `ptxas_e2e_engine_zero_spill_receipt.json` (`6e3f459e...`): rebound `6744af51...`, `0` `zone_b_pre_refactor_cu_sha256`, `99/56` regs scoped to `nvcc 13.4.92`
- **Owner Energy Policy / Documentation Alignment:** `README.md:69`, `holosphere/kernels/csrc/README.md:5-12`, and both live JSONs removed uncontrolled laptop `mJ/tok` / `W` / `3.318×` claims and explicitly scope MLOS Zone-B to source binding and functional/determinism provenance only (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`).

---

## 4. Deterministic Gate Results (Directly Executed, `PRE == POST` Zero-Drift Verified)

| Gate / Check | Command / Scope | Result |
|---|---|---|
| Snapshot Integrity | `79` tracked files `PRE == POST`, `DIRTY=0`, `ELF=0`, `PYC=0` | **PASS** (`0` diff) |
| Full Suite (3-mode) | `tests/run_all.py` ×3 (`-I -B`, `-I -O -B`, `-I -B -W error`, venv torch Python) | **PASS** (`33/33, skipped=0` ×3; `summary_sha256 = 8c0cf8e62123db8adaf1cd0c1535e88e80f2f82d39e5dacda5bea041d4c6c58a`) |
| R5 Energy Binding Test | `tests/test_e2e_engine_r5.py` | **PASS** (`4/4 OK`, `skipped=0` venv torch; `skipped=1` system python without torch) |
| CUDA Verify Target | `make cuda-verify-e2e` (both venv & system Python) | **PASS** (`RC=0` both) |
| Mutation Score (`e2e_engine.py`) | `aletheia mutate holosphere/e2e_engine.py` (default & `--guards require_ok`) | **PASS** (**`122/122 = 100.0%`** both) |
| Mutation Score (`e2e_inference.py`) | `aletheia mutate holosphere/e2e_inference.py` (default & `--guards require_ok`) | **PASS** (**`11/11 = 100.0%`** both) |
| Repo Static/Lean Audit | `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --strict-unseeded` | **PASS** (`79` files, `5` Lean) |
| Merge Conflict Check | `git merge-tree --write-tree` vs `origin/main` | **PASS** (`RC=0`, `3b36ff0c5643a5d249b36ff52ebf17d3d5248275`) |
| Merge Conflict Check | `git merge-tree --write-tree` vs `holosphere-issue4-followups` | **PASS** (`RC=0`, `cb9314e534fab86fc8c88e6a655ad92c83fff01e`) |
