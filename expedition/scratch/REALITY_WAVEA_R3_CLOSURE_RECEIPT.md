# Wave-A Reality Operators (`RP-1..RP-7`) R3 Surgical Audit Closure Receipt

- **Date (UTC):** `2026-12-05`
- **Source Audit:** `$HOME/Projects/expedition/verification/reports/AUDIT_REALITY_WAVEA_R2_DEC05.md` (`REVISE_STAGE1`, `P0: 0 | P1: 1 | P2: 7`)
- **Execution Mode:** `$0.00` CPU-only (`CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, pure Python 3 stdlib)
- **Read-Only Invariants Preserved (`sha256` verified):**
  - `cartography/operator_cards.json`: `9700b8eead7ba978ca597fb88a5f563f8551cf0de1fa775f56c56036510d4b43` (untouched RO)
  - `cartography/frontier_portals.md`: `8fba85d91c3e657f08f4d8a2f7e1d97bfa935459f3ebc24dd9f4bb995c2468c9` (untouched RO)
  - `cartography/REALITY_SPELUNKING_ATLAS.md`: `8920ee98770396e2f2e34d2d2827b4430c95020d3e710dfda3060c8ce246d678` (untouched RO)
  - `tools/braid_matcher.py`: `387ac8d80af706c5a46bf9ebbd11036ba1530e7b0467cf97becd2a30e8b6bd14` (untouched RO)
  - `scratch/REALITY_PATTERNS_INTERPOSE.json`: `3281a4d2de7f90d237e7ec18c7462820538ad77e1a86e08e7b1413cea6c30573` (untouched RO)

---

## 1. Exact Defect Closures (`1 P1 + 7 P2 -> CLOSED`)

| ID | Scope | Exact R3 Fix & Verification |
|---|---|---|
| **`P1-1`** | `RP-5` cyclic `[[15, 1, 5]]` exact distance $d = 5$ | Added exhaustive `C(15, 5) = 3,003` 5-qubit erasure check in `run_probe_rp5()`: **`2,982 / 3,003 = 142 : 143`** recovered, **`21`** failures, explicit unrecoverable fail witness **`(1, 2, 5, 8, 9)`** (bulk rank increase `0` -> $d \le 5$), paired with `1,365 / 1,365` 4-erasures ($d \ge 5$) and `4,795 / 5,005 = 137 : 143` 6-erasures. Updated `REALITY_PATTERNS_FRONTIER_DEC05.md`, `CARDS_REALITY_FRONTIER_CANDIDATES.json`, and `STAGE1_REALITY_PATTERNS_VERDICT.json`. |
| **`P2-1`** | `RP-3` `DOC:74` `10x` exponent typo | Corrected `-3.124e-3` -> **`-3.124e-2`** in `REALITY_PATTERNS_FRONTIER_DEC05.md` and `CARDS_REALITY_FRONTIER_CANDIDATES.json`, and asserted `(-3125/100000, -3124/100000]` rational parity in `run_probe_rp3()`. |
| **`P2-2`** | `braid_matcher.py` / `PREVIEW` `STAGE1_EXACT_Q` parity | Documented explicitly in `REALITY_PATTERNS_FRONTIER_DEC05.md`, `CARDS_REALITY_FRONTIER_CANDIDATES.json`, and `REALITY_PATTERNS_BRAID_PREVIEW.json` that `PREVIEW` ran read-only with an in-memory `STAGE1_EXACT_Q: 1/1` extension and RO target `kill:qsa_zero_shot_cataglyphis` priors (`ev=84/1, cost=4/1, deadline_priority=82`), while `tools/braid_matcher.py` and `cartography/*` stay RO. |
| **`P2-3`** | `RP-2` Minkowski `conj()` tautology | Computed `z_perp` independently from `(x_vec, y_vec)` via conjugate internal 4-plane projector `(c_x.conj(), c_y.conj())`, asserted `z_perp == z_par.conj()`, and labeled `q_mink == 2` as an algebraic projector-consistency identity while `[120, 120]` shell bijection against `h4_120` is the non-tautological test. |
| **`P2-4`** | `N0` vs `N1` novelty scope wording | Scoped `RP-1` strictly to `N0` + upstream `GAP.md` `G1..G8` formalization-gap audit note, and `RP-2` to `N0` classical theorems + verification-artifact `N1` (first exact $\mathbb{Q}(\sqrt{5})$ `1,364`-monomial & `SL(4,Z)` certificate). |
| **`P2-5`** | `3` comment/narrative slips | Fixed `-49:40000` -> `+49:40000` (`D4` off-axis comment), `R_+ = [1 - alpha, -eta]^T` sign comment (`RP-6`), and `CARDS` `r1_audit_closure_table` `cancels_locks=[]` -> `["NO_FORCED_BRIDGE"]`. |
| **`P2-6`** | `TWO_BPW` on `TMP_RP2` & `12x12` rank-nullity wording | Removed target-side `TWO_BPW_SERIAL_LOOP_NOISE` from `TMP_RP2` `interference_hazards`, regenerated `REALITY_PATTERNS_BRAID_PREVIEW.json` (`ev_q=534/5`, `cost_q=25/4`, Smith **`2136/125 = 17.0880`**, `rank=293, 294`, `ANACHRONISM_BRIDGE_HAZARD` only, `0` resurrections, `328->330` pairwise, `484->502` triplewise, `49->57` unresolved), and clarified `12x12` square ring rank-nullity (`dim ker R^T == dim ker R = 1`) vs nontrivial opposite-wall localization (`4,096:1` vs `1,024:1`). |
| **`P2-7`** | `RP-3` `alg_ub` in-script linkage | Verified exact complex-balance velocity identity and asserted **`dv_ub <= alg_ub < 0`** across all `180/180` (`5` rates $\times$ `36` grid) points in `verify_deficiency_zero_bimolecular_lyapunov()` (`alg_ub_bounds_dv_ub_all_grid: true`). |

---

## 2. Verification Gates & Updated Artifact SHA-256 Manifest

- **`5x -I -B` Bit-Exact (`verify_reality_patterns_dec05.py --json`):**
  - `3x python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` all exited `rc=0` with identical output SHA-256 **`4006d35df216336880fae4815be0d1a3b0316f46b23667aecee179ba3eed5577`** (byte-for-byte match to `scratch/STAGE1_REALITY_PATTERNS_VERDICT.json`, canonical inner payload `sha256: 0263d7ba5d1f9dc2b41af24ad2ed93d3ba6ee1154048447ceeed2d320e3ebef2`).
- **`--selftest` (`-I -B` & `-I -O -B`) & Default Mode:**
  - `--selftest` under `-I -B` and `-I -O -B` emitted identical `STAGE1_REALITY_PATTERNS_PASS probes=7 r5=10 selftest=PASS sha256=0263d7ba5d1f9dc2b41af24ad2ed93d3ba6ee1154048447ceeed2d320e3ebef2` (`rc=0`).
  - `10/10` domain-valid `R5` negative controls `PASS`, `7/7` probes `kill_gate_pass=true`.
- **AST Purity & Hygiene:**
  - `asserts=[]`, `divs=[]`, `pows=[]`, `floats=[]`, `pow_or_float_calls=[]`, `math_calls=[(2013, 'gcd')]`.
  - `PYCACHE=0` (`0` `__pycache__` / `*.pyc` in `scratch/`).
- **`aletheia audit-check --safety-scan --include-host-hygiene`:**
  - `scratch/verify_reality_patterns_dec05.py`: **`PASS`** (`bare_assert=0, safety_findings=0, leak_count=0, pycache=0`)
  - `scratch/REALITY_PATTERNS_FRONTIER_DEC05.md` (`--scripts scratch/verify_reality_patterns_dec05.py --strict-unseeded`): **`PASS`** (`r4_scripts_checked=1, r4_scripts_passed=1, unseeded_rng_warning=0`)
  - `scratch/CARDS_REALITY_FRONTIER_CANDIDATES.json`: **`PASS`** (`json_error=0, safety_findings=0, leak_count=0`)
  - `scratch/REALITY_PATTERNS_BRAID_PREVIEW.json`: **`PASS`** (`json_error=0, safety_findings=0, leak_count=0`)
  - `scratch/STAGE1_REALITY_PATTERNS_VERDICT.json`: **`PASS`** (`json_error=0, safety_findings=0, leak_count=0`)
  - `scratch/REALITY_WAVEA_R3_CLOSURE_RECEIPT.md`: **`PASS`** (`safety_findings=0, leak_count=0`)

| File (`$HOME/Projects/expedition/...`) | SHA-256 |
|---|---|
| `scratch/verify_reality_patterns_dec05.py` | `891c159a85691702fd4464f006faef8e498f689ece0a4737a2b9cf4be12a1d2e` |
| `scratch/STAGE1_REALITY_PATTERNS_VERDICT.json` | `4006d35df216336880fae4815be0d1a3b0316f46b23667aecee179ba3eed5577` |
| *(inner canonical payload)* | `0263d7ba5d1f9dc2b41af24ad2ed93d3ba6ee1154048447ceeed2d320e3ebef2` |
| `scratch/CARDS_REALITY_FRONTIER_CANDIDATES.json` | `1529475c94588fc4092cb2007a7ed1f55c5d1889273ab3dd66ffe44d1ed5a8b5` |
| `scratch/REALITY_PATTERNS_BRAID_PREVIEW.json` | `91a8649aeb65ea96d41ac8e7b2b04ac973f25c1de38589130b1f588595505fb4` |
| `scratch/REALITY_PATTERNS_FRONTIER_DEC05.md` | `b0cd23fcc8921046c4f3ee0ab19199dbfbd56e8bd789a9dfb34609b1bd2bc072` |
