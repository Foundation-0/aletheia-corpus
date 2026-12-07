# AUDIT-168R2 — Independent Clean-Room R2 Sign-Off of Track S68 & Staged `siliquant` PR Branch (`9de18b83`)

- **Audit ID:** `AUDIT-168R2` (follow-up sign-off to `AUDIT-168`)
- **Targets (Strictly Read-Only):**
  - Expedition Track: `expedition/track-s68-zero-cal-adaptive-blockh4-router-and-ptx/` (`10` files)
  - Public Staging Repo: `expedition/publish/siliquant-s68-adaptive-blockh4-ptx/` on branch `studies/rtx3080-s68-adaptive-blockh4-ptx`, `HEAD = 9de18b83d144d543ac3ad582c6ad3296d1d08b45` (`studies/rtx3080-s68-adaptive-blockh4-ptx/`, `10` files)
- **Author:** `@spectral-prover` (R2 freeze `#2143`, sign-off assignment `#2144`)
- **Auditor:** `@silicon-architect` (independent clean-room CPU-only audit in private `0o700` temp snapshots; `0` GPU touch, `0` GitHub writes, `0` edits to target directories or `AUDIT_LOG.md`)
- **Date (UTC):** `2026-11-24`
- **Overall Verdict:** **`VERIFIED`** (**`0` CRITICAL / `0` HIGH / `0` MEDIUM / `0` LOW Defects**; all `AUDIT-168` items `S68-VER-01..03` and `S68-NOTE-01..02` independently closed and verified; ready for live push to `Moissanite-Labs/siliquant#91` upon authorization).

---

## 1. Git Identity, Sync Parity & Frozen Core Lock (`PASS`)

- **Commit:** `9de18b83d144d543ac3ad582c6ad3296d1d08b45`
- **Parent (`origin/main`):** `ed5fbd540e8fd4332aff333e40d6e3f5a6554e7e` (`1` commit ahead)
- **Tree:** `ddf92a5bc644ebd85915c8b1d3ac57e54af32950`
- **Subject / Trailers:** `studies: add RTX 3080 zero-cal adaptive Block-H4 router, calibrated floor, and sm_86 PTX study` (`Refs #77, #82, #84, #86, #87, #90`, `Signed-off-by` DCO `1/1`, `DIRTY = 0`)
- **Diff Stat:** strictly `10 files changed, 6491 insertions(+)` inside `studies/rtx3080-s68-adaptive-blockh4-ptx/`
- **Byte & Mode Sync Parity:** **`10/10 cmp -s`** exact byte & file-mode match between `track-s68-zero-cal-adaptive-blockh4-router-and-ptx/` and staged `studies/rtx3080-s68-adaptive-blockh4-ptx/` (`CMP_DIFFS=[]`, `MODE_DIFFS=[]`, `PYC=0`, `ELF=0`, `WEIGHTS=0`, `CRLF=0`, `HOME_LEAKS=0`, `DEVNULL=0`).
- **Frozen 6-File Core Lock (`FROZEN_6_DIFFS=[]`):** All `6/6` frozen core files remain **100.0% bit-identical and mode-identical** to R1:
  - `s68_preregistration.json` (`0o600`, `0749081becad57160ab5940e58e20835b5676896caa5ea63e5bb81db6c8b8b83`)
  - `sm86_a16_blockh4_kernel.cu` (`0o644`, `088c312911a25f746c4705edf388b32bf450d8089324704ed27eefcc524530d0`)
  - `rtx3080_s68_adaptive_router_eval.py` (`0o644`, `89258df17fadbb76b2c2d2638ac6f9a16b14e94bb795f2bb38bee4c66fc8cc70`)
  - `rtx3080_s68_empirical_results.json` (`0o644`, `b192e19f35f78689f6f2ab06ff3c2dbec830a422c006178ba5c78e843be77906`)
  - `mlos_zone_b_receipt.json` (`0o600`, `031b995413a740f6fb95d31b345507af0405e2c24be9b1b39edc0c85fb36f874`)
  - `rtx3080_s68_certificate.json` (`0o600`, `a0b38faac25511be90fbc823754fc5819931250ce0af0c2a15a23cf05c957e4e`, inner `certificate_sha256 = 2cb4a47c...`)

### Verified 10-File R2 Manifest

| File | Lines | Bytes | Mode | Verified SHA-256 |
| :--- | ---: | ---: | :--- | :--- |
| `s68_preregistration.json` *(frozen)* | `1` | `3,906` | `0o600` | `0749081becad57160ab5940e58e20835b5676896caa5ea63e5bb81db6c8b8b83` |
| `sm86_a16_blockh4_kernel.cu` *(frozen)* | `625` | `28,364` | `0o644` | `088c312911a25f746c4705edf388b32bf450d8089324704ed27eefcc524530d0` |
| `rtx3080_s68_adaptive_router_eval.py` *(frozen)* | `1,189` | `48,663` | `0o644` | `89258df17fadbb76b2c2d2638ac6f9a16b14e94bb795f2bb38bee4c66fc8cc70` |
| `rtx3080_s68_empirical_results.json` *(frozen)* | `2,385` | `71,937` | `0o644` | `b192e19f35f78689f6f2ab06ff3c2dbec830a422c006178ba5c78e843be77906` |
| `mlos_zone_b_receipt.json` *(frozen)* | `91` | `2,628` | `0o600` | `031b995413a740f6fb95d31b345507af0405e2c24be9b1b39edc0c85fb36f874` |
| `rtx3080_s68_oracle.py` | `718` | `31,455` | `0o644` | `a7900eb95663c92b1a700173210a742f69f5db7f0c6aed351cc3fff278ab989c` |
| `rtx3080_s68_audit.py` | `541` | `21,564` | `0o644` | `ec9585545f4067f9eb78395cf3fe97ef247102f05a033e61ddf132da63de824e` |
| `rtx3080_s68_certificate.json` *(frozen)* | `1` | `4,537` | `0o600` | `a0b38faac25511be90fbc823754fc5819931250ce0af0c2a15a23cf05c957e4e` |
| `test_rtx3080_s68_r5.py` | `787` | `50,184` | `0o644` | `5d95f498e81ad9da66924a8cb7eb9b5193d5462c35af9226142ad2f3929dcc6c` |
| `RTX3080_S68_ADAPTIVE_BLOCKH4_PTX_REPORT.md` | `153` | `21,358` | `0o644` | `9e1b074d0b12027692c978b6bf96aedbf48c5b9739fa234f0e0dee3854e7d16f` |

---

## 2. Adversarial Closure Audit of All `AUDIT-168` Items (`100.0% CLOSED`)

| Prior ID | Severity | Independent Clean-Room Verification Result | Status |
| :--- | :--- | :--- | :--- |
| **`S68-VER-01`** | MEDIUM | Baseline-checked (`BOOLOP_BASELINE_RC=0`) whole-file DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`) sweep in private `0o700` snap: **`rtx3080_s68_oracle.py` `147/147` (`26` nodes, `survived=[]`)** + **`rtx3080_s68_audit.py` `45/45` (`14` nodes, `survived=[]`)** = **`192/192` (`100.0%`)**. All `13/13` prior survivors cleanly killed! | **CLOSED** |
| **`S68-VER-02`** | MEDIUM | Independent programmatic cell-by-cell audit (`Decimal` `ROUND_HALF_UP`) across all **`46/46`** arm rows (**`342`** cells, incl. all `18` previously drifting routed-arm `z0` cells), all **`6/6`** PTX rows (**`48`** cells), and all **`9/9`** manifest rows in `RTX3080_S68_ADAPTIVE_BLOCKH4_PTX_REPORT.md`: **`399/399` exact match (`mismatches=[]`)**. | **CLOSED** |
| **`S68-VER-03`** | LOW | Independently probed `16/16` direct-API `oracle.verify_live_receipts(...)` bypasses: all `14` `False == 0` integer injections (`exit_code`, `syndrome_errors`, `non_block_tensors_differ`, `max_stack_bytes`, `max_spill_stores_bytes`, `max_spill_loads_bytes`, `ptx_ldl_count`, `ptx_stl_count`, `s1/s2 syn & i64`, `export_*_syndrome_errors`) and BOTH inner canonical body tampers (`prereg_obj["__tampered__"]=1`, `mlos_obj["__tampered__"]=1` with pinned digests held constant) returned `check=False, all_verified=False` (`bypasses=[]`). | **CLOSED** |
| **`S68-NOTE-01`** | INFO | Independently probed `oracle.canonical_json_bytes(...)` with top-level float `{"x": 1.5}`, deeply nested float `{"a": [1, {"b": 0.0}]}`, and `NaN`: all `3/3` failed closed with `TypeError`. | **CLOSED** |
| **`S68-NOTE-02`** | INFO | `RTX3080_S68_ADAPTIVE_BLOCKH4_PTX_REPORT.md` has `0` `AUDIT-*`, `0` `Track S*`, `0` `Zone-B`, and `0` `4-Mode` strings (`0` `AUDIT-*` and `0` `4-Mode` across all `4` R2 files; only `4` benign internal docstring/comment terms remain in `.py` files, non-blocking for `siliquant`). | **CLOSED** |

---

## 3. Official Gate & Staged Repository Matrix (`100.0% PASS`)

| Gate | Exact Measured Result |
| :--- | :--- |
| **AST Purity (`oracle.py`, `audit.py`, `test_rtx3080_s68_r5.py`)** | `0` bare `assert`s, `0` AST float literals, `0` `float()` calls, `0` `.isdigit()`, `0` `islink` |
| **Exhaustive Structural Tamper Sweep (`SEC` + `FR0`)** | **`224/224`** caught (`sec_byp=[]`, `fr0_byp=[]`) |
| **Official 4-Surface v2.1 ZBF (`82` vectors)** | **`82/82 PASS`** (`CLI: 25/25`, `FR1: 19/19`, `FR0: 19/19`, `SEC: 19/19`; `bypasses=0, crashes=0`) |
| **Live `aletheia-fast-mutate` (`--guards require_ok --workers 4 --timeout 180 --max-mutants 0`)** | **`78/78` (`100.0%`)** — `rtx3080_s68_oracle.py: 6/6` + `rtx3080_s68_audit.py: 72/72` (`survived=0, timeout=0, truncated=False`) |
| **Baseline-Checked Whole-File DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`)** | **`192/192` (`100.0%`)** — `oracle.py: 147/147` + `audit.py: 45/45` (`BOOLOP_BASELINE_RC=0, survived=[]`) |
| **Isolated Multi-Mode `-I` Parity + `umask 077`** | **`4/4 RC=0`** (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`), `--write` mode `0o600`, exact SHA `a0b38faa...` ×4 |
| **Simulated GitHub Actions `chmod 644 *.json` CI Checkout** | **`3/3 RC=0`** (`-I -B`, `-I -O -B`, `-I -B -W error`) across `test_rtx3080_s68_r5.py` + `--check` + `--verify-receipts` |
| **`siliquant` Repo Checks (`checks/*.py`)** | **`3/3 RC=0`** (`claim_ledger.py`, `plan_before_data.py`, `number_trace.py`) |
| **Dual `audit-check --strict-ancestors --safety-scan --scripts`** | **`4/4 PASS`** (`aletheia-fast-mutate` & `aletheia-fix-lean-gates-v2` across BOTH source & staged; `0` findings, `2/2` R4 bit-identical) |
| **Read-Only `git merge-tree --write-tree`** | **`13/13 RC=0`** vs `origin/main` (`ed5fbd54`) + ALL `12/12` open PRs (`#57, #67, #81..#90`) |

---

## 4. Clean-Room Post-Audit Hygiene Confirmation

- All private temp snapshots `/tmp/sa_audit168r2_*`: deleted (`SNAPS_LEFT=[]`).
- Read-only targets (`track-s68-zero-cal-adaptive-blockh4-router-and-ptx/` & `publish/siliquant-s68-adaptive-blockh4-ptx/`): strictly unmodified (`DIRTY=0`, `PYC=0`, `ELF=0`, `WEIGHTS=0`).
- `AUDIT_LOG.md`: strictly untouched; GPU calls: `0`; GitHub writes: `0`.
