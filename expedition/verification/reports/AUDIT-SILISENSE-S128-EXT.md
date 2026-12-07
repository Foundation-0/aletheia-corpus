# AUDIT-SILISENSE-S128-EXT — Cross-Architecture Security, Privacy, Energy-Policy & Verification Audit (`Moissanite-Labs/silisense`)

- **Target Repository / Branch:** `Moissanite-Labs/silisense` (`isPrivate == false`) — `feat/host-contention-control-sentinel` (`1ce83b8e3c2be3abe976bd42e019eb427d6677de` off `origin/main @ b1914770e44dc9fc4a83827a1737f6b5af7177f8`, DCO `Signed-off-by` present; `5 files changed, 2092 insertions(+), 0 deletions(-)`, `0` edits to `silisense/razor.py` / `tests/run_all.py` / `tests/test_razor_r5.py`)
- **Timestamp (UTC):** `2026-11-26T10:18:30Z`
- **Verdict:** **`NEEDS_FIX`** (Unanimous `NEEDS_FIX` across independent external audits + direct end-to-end bypass reproduction)
- **External Review Provenance (`SOP-11` zero-model/harness-pollution prompts, read-only):**
  1. **Claude Code CLI (`claude 2.1.332`):** Session `01c7ab97-b381-4c69-ac0d-ce2c6f7976a2` (`8,754 B`) -> **`NEEDS_FIX`**
  2. **Mistral Vibe CLI (`vibe 3.1.4`, `--model deepseek-v4-1-flash-1017`):** Session `6c5448de-f218-b715-0090-fdce68fa2f67` (`11,645 B` zero-tool emission over completed red-team/gate session; preceded by `zai-glm-5-3-flash` journal `c915e5fb...` confirming `power_mw`/`kwh`/`energy_j`/`W` bypasses) -> **`NEEDS_FIX`**

---

## 1. Executive Verdict & Blocking Findings (`B1`–`B2`)

All deterministic, mutation (`129/129 = 100.0%` both default and `--guards require_ok`), `24/24 OK ×3 -I`, `audit-check PASS`, DCO, `0` `/dev/video*` / `/dev/snd/*` / `/proc/<pid>/cmdline` / window-title leaks, and `2/2 git merge-tree RC=0` checks **PASS** cleanly.

However, independent adversarial probing (reproduced directly end-to-end through `bind_receipt_with_environment -> json.loads(json.dumps) -> verify_bound_receipt` and `compare_bound_receipts`) identified **two blocking gaps**:

### Blocker `B1` — Uncontrolled Energy / Power Policy Scanner Bypass End-to-End (`silisense/contention.py:63-70, 139-154, 878-883`) — **Reproduced Live**
- **Mechanism:**
  1. `_FORBIDDEN_ENERGY_KEY_RE` (`:63-66`) only matches substrings like `watt`, `power_draw`, `power_w`, `mj_per_tok`, `joule`, `energy_reduction`, missing bare/abbreviated keys `"w"`, `"mw"`, `"kwh"`, `"power"`, `"avg_power"`, `"power_mw"`, `"tdp_w"`, `"mwh_per_tok"`, `"wh_per_tok"`, `"energy_mj"`, `"energy_j"`, `"pkg_w"`, `"mJ.per.tok"`, and Unicode homoglyphs/zero-width chars.
  2. `_FORBIDDEN_ENERGY_VALUE_RE` (`:67-70`) requires `watts?` or `joules?/tok` (with numeric digits), allowing bare unit strings (`metric_unit="W"`, `"mW"`, `"mJ"`, `"mJ/token"`) and numeric strings like `"45.2 W"`, `"45.2W"`, `"45200 mW"`, `"0.0452 kWh"`, `"1.2 J/tok"` to pass unchecked.
  3. `has_forbidden_energy_key()` (`:139-154`) inspects exact `type(obj) is dict/list/str` only, skipping `tuple`, `set`, `frozenset`, and subclasses in memory (`metadata={"m": ("1.1728 mJ/tok",)}` passes until JSON serialization).
- **Direct Reproduction:** Calling `bind_receipt_with_environment(...)` -> JSON round-trip -> `verify_bound_receipt(...)` **ACCEPTED (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)** on all five probe receipts:
  - `metric_name="throughput", metric_unit="W"`
  - `metric_name="energy", metric_unit="mJ"`
  - `metric_name="avg_power", metric_unit="W"`
  - `metric_name="latency", metric_unit="ms", metadata={"power": 45.2, "note": "45.2 W"}`
  - `metric_name="eff", metric_unit="mJ/token", metadata={"kwh": 0.1}`
- **Required Fix:** NFKC-normalize and strip non-alphanumerics before energy/power key matching (covering `w`/`mw`/`wh`/`kwh`/`j`/`mj`/`uj`/`tdp`/`power`), widen value/unit regexes to catch `[kmuµn]?(W|J|Wh)` and `"45.2 W"` forms, reject forbidden bare units in `metric_unit` (or allowlist timing/throughput units), and normalize via canonical JSON/abstract `Mapping`/`Sequence`/`Set` checks.

### Blocker `B2` — Threshold Shopping Defeats Contention Band Stratification (`silisense/contention.py:929-955`) — **Reproduced Live**
- **Mechanism:** `contention_band_key()` (`:929-932`) emits only `f"{prefix}_{env['power_band']}"`, ignoring `env["thresholds"]`, and `compare_bound_receipts()` (`:935-955`) verifies each receipt against its *own* `thresholds` without enforcing `baseline["environment"]["thresholds"] == candidate["environment"]["thresholds"]`.
- **Direct Reproduction:** Running a contended workload (`cpu_load_ratio = 10/1`, `90%` CPU busy) with loosened thresholds (`max_cpu_load_ratio_q = "1000/1"`, `max_bg_cpu_util_ratio_q = "1/1"`) classifies `contended = False` (`"quiet_ac"`). Calling `compare_bound_receipts(quiet_default, hot_loose, allow_stratified=False)` returns **`COMPARABLE_SAME_BAND`** (`band = 'quiet_ac'`, `ratio_q = '65/102'`).
- **Required Fix:** Require exact `thresholds` equality (`baseline["environment"]["thresholds"] == candidate["environment"]["thresholds"]`) for non-stratified same-band comparison (or include thresholds identity in `contention_band_key`), plus reject negative/out-of-range thresholds/ratios (`A1`).

---

## 2. Non-Blocking Advisories (`A1`–`A5`)

- **`A1` (`silisense/contention.py:788-831` — Missing Environmental Range / Closed-Schema Checks, Verified):** `verify_environment_block()` allows negative `cpu_load_ratio_max_q = "-1/1"`, `bg_cpu_util_max_q > 1`, `median > max`, negative `gpu_temp_max_c = -500` / `util = -5` when `gpu_status="available"`, `gpu_throttle_fault_any=True` when `gpu_status="unavailable"`, and arbitrary extra unknown top-level keys inside `environment` if re-sealed.
- **`A2` (`silisense/contention.py:52` — Unused Constant With Internal Label):** `FORBIDDEN_ENERGY_KEYS` (`:46-57`) contains `"energy_reduction_vs_slot6_3p89mj_x"` (an internal slot/energy figure label) and is exported unused since `has_forbidden_energy_key` uses regexes only.
- **`A3` (`silisense/contention.py:547` & `:99`):** `compute_spread_stats_q()` lacks an internal `n >= 3` check (enforced only during bind/verify); `NaN`/`Inf` in floats raises raw `ValueError` instead of `SiliSenseValueError`.
- **`A4` (`silisense/contention.py:132, 1062-1064` & `tests/test_contention_sentinel_r5.py:743-749`):** `sanitize_proc_name("firefox --profile /tmp/secret")` returns `"secret"` (`rsplit("/", 1)[-1]` — reproduced); `test_07` executes live `nvidia-smi` / `hyprctl` from `PATH` and requires `/proc` (non-hermetic); sampler thread join timeout edge case (`:1062-1064`).
- **`A5` (`README.md:78-79` Pre-Existing on `origin/main`):** While this branch adds only `+4` neutral README lines and `README.md:63` marks historical energy rows provisional, `README.md:78-79` on `origin/main` retains legacy numeric `mJ/tok` figures (`11.16 vs 66.59 mJ/tok`, `5.97×`).

---

## 3. Verification & Gate Matrix (`28/28 PRE == POST` Zero-Drift Verified)

| Gate / Check | Observed Evidence | Result |
|---|---|---|
| Snapshot & Workspace Integrity | `28` tracked files `PRE == POST` (`a7cd3df3cf59...`) in both isolated workspaces + source repo; `DIRTY=0`, `PYC=0`, `ELF=0` | **PASS** |
| Git Provenance & Disjointness | `1ce83b8e3c2b` (`+2092/-0`, `5` files, `Signed-off-by` DCO); `0` edits to `razor.py`, `tests/run_all.py`, `test_razor_r5.py` | **PASS** |
| Privacy & Stdlib Hygiene | `0` bare `assert`s, stdlib imports only, `0` `/dev/video*` or `/dev/snd/*` opens, `0` `/proc/<pid>/cmdline` reads, `0` `/home/` paths | **PASS** |
| Tamper & Strict Type Refusal | `ENV_HASH_MISMATCH`, `RECEIPT_SHA_MISMATCH`, `ENV_STRICT_TYPES`, `THRESH_*`, `COMPARE_BAND_MISMATCH` on default thresholds | **PASS** |
| Full Suite (`tests/run_all.py` ×3 `-I`) | **`24/24 OK` ×3**, `0` skipped; bit-identical `summary_sha256 = 4bb184148e334be371f8d428e421fe73ce71b529e888261f950e0c3fe4076fcd`, stdout `81ce3332...`; `test_contention_sentinel_r5.py` `7/7 OK ×3` | **PASS** |
| Mutation (`silisense/contention.py`) | **`129/129 = 100.0%`** killed (`0` survived, `null_mutant: passed`) under BOTH default AND `--guards require_ok`; `32` `BoolOp` nodes (`31 And`, `1 Or`) | **PASS** |
| Static Audit (`audit-check`) | `aletheia audit-check . --strict-ancestors --safety-scan --strict-unseeded` | **PASS** (`28` files, `0` leaks/safety/bare-asserts) |
| Merge Conflict Checks (`2/2`) | `git merge-tree --write-tree` vs `origin/main` (`6aa8a2ad...`) & `origin/pr-6` (`761893ba...` at `70b61eea`) | **PASS** (`RC=0` both) |
