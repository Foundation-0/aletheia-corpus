# Cross-Architecture External Delta Audit Report — `AUDIT-HOLOSPHERE-PR5-R2-DELTA3` (`Moissanite-Labs/holosphere#5`, `feat/holosphere-v3-e2e-cuda-engine @ 35924dc8`)

- **Audit ID / Queue Item:** `AUDIT-HOLOSPHERE-PR5-R2-DELTA3` (`#3665`, follow-up to `AUDIT-HOLOSPHERE-PR5-R2-DELTA2`)
- **Repository / Branch / Commit:** `Moissanite-Labs/holosphere` PR `#5`, branch `feat/holosphere-v3-e2e-cuda-engine` at `35924dc81c17c3bf7656f99b6184ff86eff9bf73` (single parent `dede69cb397bd0b173074987a47752bf0e67cc87` == `origin/feat/holosphere-v3-e2e-cuda-engine`; `8` changed paths, `0` `.cu` diff lines)
- **Timestamp (UTC):** `2026-11-26T11:41:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `opencode` (`--auto --archived --standalone -m opencode-go/kimi-k3.1-pro`) -> **`NEEDS_FIX`** (`1` blocker: terminal-punctuation bypass of `_FORBIDDEN_ENERGY_VALUE_RE`; all enumerated vectors, lineage, receipts, hygiene PASS)
  2. `grok 1.0.92` (`-m grok-4.7-build-fast --reasoning-effort low --always-approve`) -> **`PASS`** on all enumerated vectors, but independently flagged the **same residual** (`"45.2 W."`, `"45.2×W"` miss the post-unit lookahead at `holosphere/e2e_engine.py:89`)
  3. **Direct Router Reproduction & Gates:** reproduced the bypass live and re-ran all gates (below).

---

## 1. Overall Verdict: **NEEDS_FIX** (`1` small Blocker `B1`; everything else PASS)

All prior `B1`–`B3` from `AUDIT-HOLOSPHERE-PR5-R2-DELTA2` are closed: `22/22` re-signed key/unit/Zone-B red-team payloads are rejected by `_has_forbidden_energy_claim` (NFKD + `Cf`/`Mn` strip, camelCase split, compact SI keys, separator variants, bare units, and typed non-negative Zone-B pins), and the legitimate receipt shape (`energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED` at root with `allow_top_status=True`, `grad_W_q`, `grad_w_su2`, `power_draw_w: None` under the four pinned Zone-B paths) passes cleanly.

### Blocking Finding

- **`B1` — Terminal punctuation bypasses the energy-value guard (`holosphere/e2e_engine.py:85-96`, lookahead at `:89`, bare-unit branch at `:88`):** directly reproduced — `_has_forbidden_energy_claim({"note": v})` returns `False` for `"45.2 W."`, `"45.2W!"`, and `"W?"`. The numeric-unit lookahead `(?=[\s\]\)\}},;:/]|$)` omits `.`, `!`, `?` (and `×`), and the bare-unit branch anchors `\s*$`. The external reviewer also showed these strings pass `verify_e2e_ptxas_receipt()` / `verify_e2e_live_receipts()` inside correctly re-hashed receipts. **Fix:** use a non-alphanumeric boundary (e.g. `(?![a-z0-9_])`) after the unit in both branches, and add re-signed full-verifier negative controls for the three payloads in `tests/test_e2e_engine_r5.py`. (Same gap exists in the sibling `silisense` guard — see `AUDIT-SILISENSE-S128-DELTA2` `B3`.)

### Advisory

- **`A1`:** tuple/set/`bytes` values are not walked by `_has_forbidden_energy_claim` (`:448-472`); unreachable through `json.loads`, so non-blocking.

---

## 2. Re-Executed Verification Gates

| Gate | Observed Result |
|---|---|
| Lineage | `HEAD = 35924dc8…`, `HEAD^1 = dede69cb…` = remote branch tip; `CU_DIFF_LINES = 0` |
| Merge-tree | `git merge-tree --write-tree` vs `origin/main` and `origin/fix/pep639-remove-license-classifier`: **`2/2 RC=0`** |
| 3-mode `-I` | `tests/test_e2e_engine_r5.py` RC=0 ×3 (stdout `0 B`); `tests/run_all.py` RC=0 ×3, identical SHA `5ab14595…` |
| Torch-enabled suite | `aletheia-py -I -B tests/test_e2e_engine_r5.py`: **`4/4 OK`, `0` skipped**; `aletheia-py -I -B tests/run_all.py`: **`33` tests, `0` failures/errors/skips** (`summary_sha256 = 8c0cf8e6…`) |
| Red-team | `22/22` key/unit/Zone-B payloads rejected; `3/3` terminal-punctuation payloads **accepted** (`B1`) |
| Mutation (torch venv test cmd) | `holosphere/e2e_engine.py` **`119/119 = 100.0%`**; `holosphere/e2e_inference.py` **`11/11 = 100.0%`** |
| Static audit | `aletheia audit-check . --lean-audit --strict-ancestors --strict-unseeded`: **PASS** (`79` files, `47` `.py`, `7` `.json`, `5` `.lean`, `0` leaks/CRLF/pycache/bare asserts) |

> [!NOTE]
> Running `mutate` with `/usr/bin/python3` (no `torch`) silently skips the torch test and reports a misleading `102/119` and `2/11`; the authoritative numbers above use the project's torch venv interpreter.

### SHA-256 Manifest
- `holosphere/e2e_engine.py`: `c07852d5056c80a2b8883ad95e03807017a719bcc588dbda9d9b048053977b6a`
- `holosphere/e2e_inference.py`: `9cd762010a8d90347f0dc4dea0070e4e95be172d0bb071318cbd356d34b146fb`
- `tests/test_e2e_engine_r5.py`: `63d8311e061bcc4724cb54ea256c9ce9edcb0eea0102ca29708b4bbbf5c39227`
- `holosphere/kernels/csrc/holosphere_v3_ext.cu`: `492715cb0179ff25f96a6888a8dcecdb5f4e1962613915f4362ae97d55491f46`
- `holosphere/kernels/csrc/holosphere_v3_infer_sm86.cu`: `dd79c5d220e533e1d84cf789710fc2adb975f9357cc484255b9abc10d35b057d`
