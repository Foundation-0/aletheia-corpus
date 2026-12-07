# Wave-A Reality Operators (`RP-1..RP-7`) R3 Blinded Adversarial Audit Report

- **Audit ID:** `AUDIT-REALITY-WAVEA-R3`
- **Date (UTC):** `2026-12-05T17:00Z`
- **Auditor:** `council-reality-a-r3` (`#6773`, `SOP-11` / `SOP-17` / `H4` STRICT 0-Claude, Pareto Tier-P1, `$0.00` CPU-only, read-only on targets & `cartography/*`)
- **Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 0`** — **UNANIMOUS `PASS` (`0|0|0`) across Panel A `hermes` (`deepseek/deepseek-v4.1-flash-1017`), Panel B `vibe` (`mistral-large-4-0`), and Host Council Verification; ALL `1/1 P1 + 7/7 P2` R2 defects verified CLOSED** with `0` regressions across `2/2 P0 + 9/9 P1 + 7/7 P2` R1 closures, `5x -I -B` bit-exactness, AST `Q`/`Z`/`F_2` purity, `10/10` domain-valid `R5` controls, and `Law-5` anti-smuggling)
- **Target Artifacts Under Audit (`$0.00`, Untouched Read-Only):**
  - `$HOME/Projects/expedition/scratch/verify_reality_patterns_dec05.py` (`2,393` lines, `sha256:891c159a85691702fd4464f006faef8e498f689ece0a4737a2b9cf4be12a1d2e`)
  - `$HOME/Projects/expedition/scratch/STAGE1_REALITY_PATTERNS_VERDICT.json` (`220` lines, `sha256:4006d35df216336880fae4815be0d1a3b0316f46b23667aecee179ba3eed5577`, canonical inner payload `sha256:0263d7ba5d1f9dc2b41af24ad2ed93d3ba6ee1154048447ceeed2d320e3ebef2`)
  - `$HOME/Projects/expedition/scratch/CARDS_REALITY_FRONTIER_CANDIDATES.json` (`489` lines, `sha256:1529475c94588fc4092cb2007a7ed1f55c5d1889273ab3dd66ffe44d1ed5a8b5`)
  - `$HOME/Projects/expedition/scratch/REALITY_PATTERNS_BRAID_PREVIEW.json` (`129` lines, `sha256:91a8649aeb65ea96d41ac8e7b2b04ac973f25c1de38589130b1f588595505fb4`)
  - `$HOME/Projects/expedition/scratch/REALITY_PATTERNS_FRONTIER_DEC05.md` (`174` lines, `sha256:b0cd23fcc8921046c4f3ee0ab19199dbfbd56e8bd789a9dfb34609b1bd2bc072`)
  - `$HOME/Projects/expedition/scratch/REALITY_WAVEA_R3_CLOSURE_RECEIPT.md` (`55` lines, `sha256:2b24a415e178fc331abe5766757ab467b0155f389092499a8496133881e367b3`)
  - Companion baseline & RO store verified untouched: `AUDIT_REALITY_WAVEA_R2_DEC05.md`, `REALITY_PATTERNS_INTERPOSE.json` (`3281a4d2de7f90d237e7ec18c7462820538ad77e1a86e08e7b1413cea6c30573`), `cartography/operator_cards.json` (`9700b8eead7ba978ca597fb88a5f563f8551cf0de1fa775f56c56036510d4b43`), `cartography/frontier_portals.md` (`8fba85d91c3e657f08f4d8a2f7e1d97bfa935459f3ebc24dd9f4bb995c2468c9`), `cartography/REALITY_SPELUNKING_ATLAS.md` (`8920ee98770396e2f2e34d2d2827b4430c95020d3e710dfda3060c8ce246d678`), `tools/braid_matcher.py` (`387ac8d80af706c5a46bf9ebbd11036ba1530e7b0467cf97becd2a30e8b6bd14`).
- **Snapshot Isolation:** Clean read-only snapshot staged at `$HOME/.cache/aletheia-snaps/reality_a_r3_audit/snap/` (`7` files `0444`, dir `0555`, `BLINDNESS_SCAN_CLEAN=1` with zero model/vendor/tier/CLI/host-path tokens in snapshot or prompts), deleted + `rmdir`'d post-verdict (**`SNAP_GONE=1`**).

---

## 1. Host Independent Verification (`$0.00`, CPU-Only, `PYTHONDONTWRITEBYTECODE=1`)

- **`5x -I -B` Bit-Exact Execution (`verify_reality_patterns_dec05.py --json`):**
  - `3x python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` all exited `rc=0` with **identical SHA-256 `4006d35df216336880fae4815be0d1a3b0316f46b23667aecee179ba3eed5577`** (byte-for-byte identical to `STAGE1_REALITY_PATTERNS_VERDICT.json`), reporting `probe_count=7`, `r5_control_count=10`, `overall_pass=true`, `10/10` `R5` `PASS`, and canonical inner payload `sha256=0263d7ba5d1f9dc2b41af24ad2ed93d3ba6ee1154048447ceeed2d320e3ebef2`.
  - `--selftest` under `-I -B` and `-I -O -B` emitted identical `STAGE1_REALITY_PATTERNS_PASS probes=7 r5=10 selftest=PASS sha256=0263d7ba5d1f9dc2b41af24ad2ed93d3ba6ee1154048447ceeed2d320e3ebef2` (`rc=0`); default `-I -B` emitted `STAGE1_REALITY_PATTERNS_PASS probes=7 r5=10 sha256=0263d7ba5d1f9dc2b41af24ad2ed93d3ba6ee1154048447ceeed2d320e3ebef2` (`rc=0`).
- **AST Purity & Hygiene Scan (`verify_reality_patterns_dec05.py`):**
  - `asserts=[]`, `divs=[]`, `pows=[]`, `floats=[]`, `pow_or_float_calls=[]`, `math_calls=[(2013, 'gcd')]`; `Wait:`/`TODO`/`FIXME`/`XXX` grep count in `verify_reality_patterns_dec05.py` = `0`; `PYCACHE=0` (`0` `__pycache__` / `*.pyc` in `scratch/`).
- **Single-Path `aletheia audit-check --safety-scan --include-host-hygiene`:**
  - `verify_reality_patterns_dec05.py`: **`PASS`** (`py_files=1, bare_assert=0, safety_findings=0, leak_count=0, pycache=0`)
  - `REALITY_PATTERNS_FRONTIER_DEC05.md` (`--scripts scratch/verify_reality_patterns_dec05.py --strict-unseeded`): **`PASS`** (`r4_scripts_checked=1, r4_scripts_passed=1, unseeded_rng_warning=0`)
  - `STAGE1_REALITY_PATTERNS_VERDICT.json`, `CARDS_REALITY_FRONTIER_CANDIDATES.json`, `REALITY_PATTERNS_BRAID_PREVIEW.json`, `REALITY_WAVEA_R3_CLOSURE_RECEIPT.md`, `BLIND_AUDIT_REALITY_WAVEA_R3_CRITIQUES.md`, and this report: **`PASS`** (`0` CRLF, `0` leaks, `0` bare asserts, `0` JSON/safety/path findings).
- **Clean-Room Mathematical & Tool Cross-Checks (`python3 -I -B`):**
  1. **`RP-5` (`P1-1`) Cyclic `[[15, 1, 5]]` Exact Distance $d = 5$:** Independent `F_2` erasure sweep confirmed `1,365/1,365` 4-erasures ($d \ge 5$), `2,982/3,003` (`142/143`, `21` failures, lexicographically first fail `(1, 2, 5, 8, 9)` with rank increase `0`) 5-erasures ($d \le 5$), and `4,795/5,005` 6-erasures. Additionally, Panel A independently brute-forced all `123,840` Pauli operators of weight $\le 4$ on the `15` code qubits (`0` logicals) and verified `3` valid logical Paulis on support `(1, 2, 5, 8, 9)` (proving exact $d = 5$ both combinatorially and by direct Pauli weight).
  2. **`RP-3` (`P2-1`, `P2-7`) Exact Margin & `180/180` Dissipation Bound:** Confirmed primary `max dV/dt` upper bound equals `-0.031240097183989367` inside `(-3125e-5, -3124e-5]` (`-3.124e-2` in `DOC:74`), and verified `max(dv_ub - alg_ub) = -0.0020679621735534277 <= 0` across all `5 x 36 = 180` `(k, x)` grid points (`alg_ub < 0` everywhere).
  3. **`tools/braid_matcher.py` (`P2-2`, `P2-6`) Exact Field-for-Field Preview Parity:** Confirmed unmodified `tools/braid_matcher.py` (`sha256:387ac8d8...`) still rejects `STAGE1_EXACT_Q` fail-closed (`BraidMatcherError: [ERR_INVALID_EVIDENCE_TAG]`). Running `BraidIndex` read-only with in-memory `STAGE1_EXACT_Q = Fraction(1, 1)` reproduced `REALITY_PATTERNS_BRAID_PREVIEW.json` **field-for-field** (`summary_before_89 == true`, `summary_after_96 == true`, `0` candidate resurrections in `resurrect_kills()`, `2` new pairwise matches `LOW_BIT_CUBIC_BIAS_D3` rank `293` & `SINGLE_SHELL_D4_ANGULAR_VARIANCE_WALL` rank `294`, `ev_q=534/5`, `cost_q=25/4`, `smith_ev_over_cost_q=2136/125 = 17.0880`, `di_hazards=["ANACHRONISM_BRIDGE_HAZARD"]`).
  4. **`RP-2` (`P2-3`) & `RP-6` (`P2-5`) & `RP-4` (`P2-6`) Delta Checks:** Re-executed `run_probe_rp2()` (`[120,120]`, `1364` monomials, `1:64` vs `49:40000`, *Girih* `3289:500000`), `run_probe_rp4()` (`12x12` ring `dim_ker_r=1, dim_ker_rt=1`, `4096:1` vs `1024:1`), and directly verified `R_+ = [1-alpha, -eta]^T` solves `(J - lambda_+ I) R_+ == 0` at `alpha=143/145` (`K_eig = 21025:576`).

---

## 2. Blinded Multi-Arch External Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Invocation & Telemetry | Raw Verdict | Host Disposition |
|---|---|---|---|---|
| `hermes` **(Panel A)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540` (`route=PASS h4=PASS`), `345.6s`, `rc=0`, `34,491 B` (`673` lines), `homing=CONVERGING p_fail=0.10 score=+0.80` | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 0`) | **Confirmed (`0` defects):** Independent `F_2` rebuild + `123,840` weight `<=4` Pauli sweep + `3` logicals on `(1,2,5,8,9)`; 60-digit `Decimal` check across `180/180` `RP-3` pts; `5x -I -B` bit-exact; AST `0/0/0/0/gcd`. Out-of-snapshot scope notes (`tools/braid_matcher.py`, `cartography/*`, `resurrect_kills()`) resolved directly on host. |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, `--max-turns 48`, `route=PASS h4=PASS`), `109.1s`, `rc=0`, `3` turns, `11` RO `file_system.read_file` effects (`0` bash/write), `265,846 B` JSON | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 0`) | **Confirmed (`0` defects):** Full line-anchored audit of all `7` snapshot files verifying `P1-1` (`d=5`), `P2-1..7`, `RP-1..7`, `10/10` `R5`, `Law-5`, purity, and SHA/fraction parity. |
| **Host Council** | CPU + Python `3.14` | `5x -I -B`, `--selftest` (`-I -B`/`-O`), AST scan, single-path `audit-check --safety-scan`, `RP-2..6` & `braid_matcher` live parity (`SNAP_GONE=1`) | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 0`) | **Certified ALL `1/1 P1 + 7/7 P2` R2 defects CLOSED with `0` P0/P1/P2 findings remaining.** |

Verbatim panel critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_REALITY_WAVEA_R3_CRITIQUES.md` (`15,772 B`, `158` lines, `sha256:50dcd68b68d0430d052edb8f5a8aecc15c55526e2c6b80e9601192ac100fc387`).

---

## 3. R2 -> R3 Closure Verification Matrix (`1 P1 + 7 P2 -> 100% CLOSED`)

| R2 ID | Scope | R3 Status | Line-Level Host & Panel Proof |
|---|---|---|---|
| **`P1-1`** | `RP-5` cyclic `[[15,1,5]]` exact distance $d = 5$ | **CLOSED** | `verify:1784-1834` checks `1,365/1,365` 4-erasures ($d \ge 5$) AND all `C(15,5)=3,003` 5-erasures (`2,982/3,003 = 142:143`, `21` fails, witness `(1,2,5,8,9)` `w5_inc=0` -> $d \le 5$), plus `137:143` 6-erasures; matched in `VERDICT:155-167`, `CARDS:240,441`, `DOC:89,138,167`; confirmed by independent host sweep and Panel A's `123,840`-operator Pauli enumeration. |
| **`P2-1`** | `RP-3` `DOC:74` `-3.124e-3` `10x` exponent typo | **CLOSED** | `DOC:74,136,168` & `CARDS:133,446` updated to `-3.124e-2`; `verify:1215-1220` asserts `Fraction(-3125, 100000) < primary_worst <= Fraction(-3124, 100000)` (`-0.031240097...` verified on host & Panel A). |
| **`P2-2`** | `braid_matcher.py` / `PREVIEW` `STAGE1_EXACT_Q` parity | **CLOSED** | `PREVIEW:2`, `DOC:9,111,169`, `CARDS:377,451` disclose in-memory `STAGE1_EXACT_Q=1/1` extension and RO `kill:qsa_zero_shot_cataglyphis` priors (`84/1, 4/1, prio=82`); host verified unmodified `tools/braid_matcher.py` (`387ac8d8`) & `cartography/*` RO and exact `PREVIEW` parity. |
| **`P2-3`** | `RP-2` `z_perp` independent projector & `q_mink` scope | **CLOSED** | `verify:731-751` evaluates `z_perp` independently from `(x_vec, y_vec)` via `(c_x.conj(), c_y.conj())`, asserts `z_perp == z_par.conj()`, labels `q_mink == 2` as projector-consistency identity (`DOC:66,170`), and uses `[120, 120]` shell bijection (`verify:766`) as the non-tautological test. |
| **`P2-4`** | `N0` vs verification-artifact `N1` novelty scope | **CLOSED** | `DOC:27-28,65,171` & `CARDS:381-382,460` scope `RP-1` to `N0` + `GAP.md` `G1..G8` audit note and `RP-2` to `N0` classical theorems + verification-artifact `N1` exact `Q(sqrt(5))` `1,364`-monomial & `SL(4,Z)` certificate. |
| **`P2-5`** | `3` comment/narrative slips (`+49:40000`, `R_+`, `CARDS`) | **CLOSED** | `verify:951` (`+49:40000`), `verify:1889` (`R_+ = [1 - alpha, -eta]^T`, residual verified `== 0`), `CARDS:399,465-466` (`["NO_FORCED_BRIDGE"]`, `0` empty `cancels_locks`). |
| **`P2-6`** | `TWO_BPW` on `TMP_RP2` & `12x12` rank-nullity wording | **CLOSED** | Target-side `TWO_BPW_SERIAL_LOOP_NOISE` removed (`CARDS:88-90`, `PREVIEW:15-21,51-57`); `PREVIEW` regenerated cleanly (`cost_q=25/4`, `smith=2136/125=17.0880`, `rank=293,294`, `ANACHRONISM_BRIDGE_HAZARD` only, `0` resurrections); `DOC:80`, `CARDS:183`, `verify:1362-1365` clarify square rank-nullity vs opposite-wall localization (`4096:1` vs `1024:1`). |
| **`P2-7`** | `RP-3` `dv_ub <= alg_ub < 0` in-script linkage | **CLOSED** | `verify:1145-1162,1212` asserts exact complex-balance velocity identity and `dv_ub <= alg_ub < 0` across all `5 x 36 = 180` `(k, x)` grid points (`VERDICT:78`, `DOC:74,136,174`; verified independently on host `max = -0.00206796 <= 0` and by Panel A). |

---

## 4. Summary Verdict

**`PASS` (`P0: 0 | P1: 0 | P2: 0`)** — Wave-A Reality (`RP-1..RP-7`) R3 closure is unanimously certified across both blinded non-Claude Tier-P1 architectures and deterministic host cross-checks (`verify 891c159a`, `VERDICT 4006d35d` [`payload:0263d7ba`], `CARDS 1529475c`, `PREVIEW 91a8649a`, `DOC b0cd23fc`, `RECEIPT 2b24a415`, `SNAP_GONE=1`, `PYCACHE=0`).
