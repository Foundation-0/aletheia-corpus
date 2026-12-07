# Wave-A Reality Operators (`RP-1..RP-7`) R2 Blinded Adversarial Audit Report

- **Audit ID:** `AUDIT-REALITY-WAVEA-R2`
- **Date (UTC):** `2026-12-05T16:41Z`
- **Auditor:** `council-reality-a-r2` (`#6757`, `SOP-11` / `SOP-17` / `H4` STRICT 0-Claude, Pareto Tier-P1, `$0.00` CPU-only, read-only on targets & `cartography/*`)
- **Verdict:** **`REVISE_STAGE1`** (**`P0: 0 | P1: 1 | P2: 7`** — **ALL `2/2 P0 + 9/9 P1 + 7/7 P2` R1 defects are CLOSED** with `0` regressions on `5x -I -B`, AST `Q`/`Z`/`F_2` purity, `10/10` domain-valid `R5` controls, or `Law-5` anti-smuggling, **held solely** on **`1` new surgical R2 `P1` proof-scope overclaim in `RP-5`** [`DOC:89` & `PY:1750-1751` assert `"proving exact distance d = 5"` from `C(15,4) = 1,365` 4-erasures without executing a 5-erasure failure or weight-5 logical-operator witness] + `7` non-blocking `P2` doc/schema/comment items)
- **Target Artifacts Under Audit (`$0`, Untouched Read-Only):**
  - `$HOME/Projects/expedition/scratch/REALITY_PATTERNS_FRONTIER_DEC05.md` (`158` lines, `sha256:0434704dacd4db9c821627598e423b251d3b9f8a7d326c3b7a0edc75c1e9c8ad`)
  - `$HOME/Projects/expedition/scratch/verify_reality_patterns_dec05.py` (`2,335` lines, `sha256:f95fb2e86ea257c97bd323a8683d8db9e1f5a36b76d72505d72b74a92f6eec9b`)
  - `$HOME/Projects/expedition/scratch/CARDS_REALITY_FRONTIER_CANDIDATES.json` (`448` lines, `sha256:dff204db628098854e711de663099d53e37c43527aa50fe6ca9ec444bf9f07f1`)
  - `$HOME/Projects/expedition/scratch/REALITY_PATTERNS_BRAID_PREVIEW.json` (`141` lines, `sha256:3a22058a269939bca39647b5a757890a2c5685e236d8e626405dd9dff10829d6`)
  - Companion receipts verified: `STAGE1_REALITY_PATTERNS_VERDICT.json` (`207` lines, `sha256:eec5c628ddec98d58b278ef4613f55f97c0ea3503856a49caa1079614b1a55db`, inner payload `2a82902eed87ac2d043de98dc200341f3792ce30b4041cb8969febb4b1b1102f`), `REALITY_PATTERNS_INTERPOSE.json` (`sha256:3281a4d2de7f90d237e7ec18c7462820538ad77e1a86e08e7b1413cea6c30573`)
  - Shared `cartography/*` untouched (`operator_cards.json` `9700b8ee...`, `frontier_portals.md` `8fba85d9...`, `REALITY_SPELUNKING_ATLAS.md` `8920ee98...`).
- **Snapshot Isolation:** Clean read-only snapshot staged at `$HOME/.cache/aletheia-snaps/reality_a_r2_audit/snap/` (`5` files `0444`, dir `0555`, zero model/vendor/tier/CLI/prior-verdict strings in snapshot or prompts), deleted post-verdict (**`SNAP_GONE=1`**).

---

## 1. Host Independent Verification (`$0.00`, CPU-Only, `PYTHONDONTWRITEBYTECODE=1`)

- **`5x -I -B` Bit-Exact Execution (`verify_reality_patterns_dec05.py --json`):**
  - `3x python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` all exited `rc=0` with **identical SHA-256 `eec5c628ddec98d58b278ef4613f55f97c0ea3503856a49caa1079614b1a55db`** (exact byte-for-byte match to `STAGE1_REALITY_PATTERNS_VERDICT.json`), reporting `probe_count=7`, `r5_control_count=10`, `overall_pass=true`, inner canonical payload `sha256=2a82902eed87ac2d043de98dc200341f3792ce30b4041cb8969febb4b1b1102f`.
  - `--selftest` under `-I -B` and `-I -O -B` returned identical stdout `STAGE1_REALITY_PATTERNS_PASS probes=7 r5=10 selftest=PASS sha256=2a82902eed87ac2d043de98dc200341f3792ce30b4041cb8969febb4b1b1102f` (`rc=0`); default mode returned `STAGE1_REALITY_PATTERNS_PASS probes=7 r5=10 sha256=2a82902eed87ac2d043de98dc200341f3792ce30b4041cb8969febb4b1b1102f`.
- **AST Purity Scan (`verify_reality_patterns_dec05.py`):** `asserts=[]`, `divs=[]`, `pows=[]`, `floats=[]`, `calls=[(1955, 'gcd')]` (`int`-returning only); `Wait:`/`TODO`/`FIXME`/`XXX` scratch-comment grep count = `0`.
- **`aletheia audit-check --safety-scan --include-host-hygiene`:**
  - `verify_reality_patterns_dec05.py`: **`PASS`** (`py_files=1, bare_assert=0, safety_findings=0, leak_count=0, pycache=0`)
  - `REALITY_PATTERNS_FRONTIER_DEC05.md`: **`PASS`** (standalone and `--scripts verify_reality_patterns_dec05.py --safety-scan --strict-unseeded` -> `r4_scripts_checked=1, r4_scripts_passed=1, unseeded_rng_warning=0`)
  - `CARDS_REALITY_FRONTIER_CANDIDATES.json`, `REALITY_PATTERNS_BRAID_PREVIEW.json`, `STAGE1_REALITY_PATTERNS_VERDICT.json`: **`PASS`** (`json_error=0, leak_count=0, safety_findings=0`)
  - `scratch/` `__pycache__` / `*.pyc` count: **`0`**.
- **Independent Clean-Room Mathematical & Tool Cross-Checks (`python3 -I -B`):**
  1. **`RP-1` Kirchhoff Linear System Cross-Check:** Solved `W^T pi = 0, sum(pi) = 1` independently for `([7,11,13],[2,3,5])`, `([3,3,3],[1,1,1])`, and `([5,2,7/2],[1/2,1,3/4])`; steady current `J = pi_0 p_0 - pi_1 q_0` matched `tur_3state_ring_exact` (`971:444`, `2:3`, etc.) identically.
  2. **`RP-2` $E_8$ Inner Products & *Girih* `M_tau` Verification:** Checked all $240 \times 240$ pairwise inner products of the constructed `112 + 128` $E_8$ roots equal `{-2, -1, 0, 1, 2}`; re-derived multiplication by $\tau = -\zeta_5^2 - \zeta_5^3$ on the $\{\zeta_5, \zeta_5^2, \zeta_5^3, \zeta_5^4\}$ basis (`1 = -(z+z^2+z^3+z^4)`), matching `m_tau` (`PY:865-870`) column-by-column.
  3. **`RP-3` `rational_ln_interval` & `alg_ub` Verification:** Tested `rational_ln_interval` across `81` rationals (`num/den` from `1..1000`): `0` bound inversions (`ln_lb <= ln(r) <= ln_ub` everywhere). Verified exact `dV/dt` against `VERDICT:84` (`-37938639.../1214421287... = -0.031240097... = -3.124e-2`, exposing `10x` typo in `DOC:74` `-3.124e-3`) and verified `dV/dt <= alg_ub < 0` across **all `180/180` (`5` rates $\times$ `36` grid points)** (`max(dV/dt - alg_ub) = -0.00206796 < 0`), **refuting** `hermes P2-4`.
  4. **`RP-4` Extreme-Ratio Bloch Winding Sweep & 2D Truss Check:** Swept `kane_lubensky_bloch_winding` across `|t1/t2| in {0.90, 0.93, 0.95, 0.96, 0.97, 0.98, 0.99, 0.999, 1.001, 1.01, 1.05}` for both signs of `t1, t2` (`KL_FAILURES: []`), **refuting** `hermes P2-5`. Independently verified `12`-site ring `4096:1` / `1024:1` and `7`-bar nullspace vector `u2=(s,0), u3=(s,s), u4=(0,0), u5=(3s,-3s)` giving `||u5||^2 / ||u2||^2 = 18:1` (`9`-bar adds `dim ker R^T = 1`).
  5. **`RP-5` Cyclic `[[15, 1, 5]]` 5-Erasure Check:** Ran all `C(15, 5) = 3,003` 5-qubit erasures against `cyc_masks`: **`2,982 / 3,003`** recovered (`21` failures, first failure witness `(1, 2, 5, 8, 9)`). This confirms the constructed code *does* have exact distance $d = 5$, while also confirming `verify_reality_patterns_dec05.py` omits this 5-erasure upper-bound witness (`hermes P1`).
  6. **`tools/braid_matcher.py` Compatibility & Exact Score Cross-Check:**
     - Running unmodified `tools/braid_matcher.py` (`validate_operator_card_v2` / `BraidIndex.match_all()`) fails on `CARDS_REALITY_FRONTIER_CANDIDATES.json` (`BraidMatcherError [ERR_INVALID_EVIDENCE_TAG]` / `KeyError: 'STAGE1_EXACT_Q'`) because `tools/braid_matcher.py:99-105,128-133` does not yet define `STAGE1_EXACT_Q`.
     - With `STAGE1_EXACT_Q: Fraction(1, 1)` added in-memory only, `BraidIndex(89 + 7)` reproduces `REALITY_PATTERNS_BRAID_PREVIEW.json` **field-for-field** (`0` resurrections in `resurrect_kills()`, `328->330` pairwise, `484->502` triplewise, `689->689`, `1319->1319`, `49->57` unresolved locks, `1` newly keyed existing lock `kill:qsa_zero_shot_cataglyphis:SINGLE_SHELL_D4_ANGULAR_VARIANCE_WALL`, `ev_q=534/5`, `cost_q=13/2`, `smith=1068/65 = 16.4308`, `deadline_priority=82`), **explaining/refuting** `hermes P2-2`.

---

## 2. Blinded Multi-Arch External Panel Provenance & Adjudication (`H4` Zero-Claude)

- **Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`):** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --timeout 480`, `rc=0`, `526.5s`, `14,935 B` log -> **`REVISE_STAGE1`** (`P0: 0 | P1: 1 | P2: 8`).
- **Panel B — `vibe` (`mistral-large-4-0`):** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `rc=0`, `81.1s`, `2` turns, `9` parallel RO `read_file` tool calls (`0` shell/write), `235,381 B` JSON log -> **`PASS`** (`P0: 0 | P1: 0 | P2: 0`).
- **Full Raw Transcripts:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_REALITY_WAVEA_R2_CRITIQUES.md` (`sha256:bf8cd8513d9eb7f4d7cdfd0a4c7a6426f44636cabd3c662839ab2ea6bb6a5091`).
- **Adjudication Summary:**
  - **Upheld `hermes P1` (`RP-5` distance equality overclaim):** Confirmed against `DOC:89` and `PY:1750-1758` (`4`-erasures prove $d \ge 5$, `6`-erasures prove $d \le 6$, `5`-erasures are never checked in-script).
  - **Upheld `hermes P2-1, P2-3, P2-6, P2-7, P2-8` + Host `P2-2, P2-7`:** Confirmed `-3.124e-3` vs `-3.124e-2` `10x` typo (`DOC:74`), Minkowski `conj()` tautology note (`PY:737-746`), `N1` attribution precision (`DOC:27-28`, `CARDS:382-383`), 3 comment/narrative parity slips (`PY:946`, `PY:1831`, `CARDS:400`), `TWO_BPW_SERIAL_LOOP_NOISE` card placement + `12x12` rank-nullity wording (`CARDS:90`, `PY:1335-1346`), plus host-discovered `tools/braid_matcher.py` `STAGE1_EXACT_Q` schema gap (`P2-2`) and `alg_ub` in-script linkage note (`P2-7`).
  - **Refuted `hermes` False Positives (`3` items):**
    1. **`hermes P2-2` (`PREVIEW` `534/5`, `13/2`, `82` underivable/stale):** Refuted by running `tools/braid_matcher.py:2410-2449` against `kill:qsa_zero_shot_cataglyphis` (`ev=84, cost=4, prio=82`), which yields `534/5`, `13/2`, `1068/65`, `82` identically (`kill:qsa_zero_shot_cataglyphis` was simply outside the 5-file blinded snapshot).
    2. **`hermes P2-4` (`RP-3` `alg_ub` "vacuous / does not come from a proved inequality"):** Refuted mathematically via Taylor remainder `g(t) = t - 1 - ln(t) >= (t-1)^2 / (2 max(1,t)^2)` + cycle flux balance `sum(z_i - z_j) = 0`, and confirmed across `180/180` `(k, x)` grid points (`max(dV/dt - alg_ub) = -0.00206796 < 0`).
    3. **`hermes P2-5` (`RP-4` 16-pt Bloch winding fails for `0.949 < |t1/t2| < 1`):** Refuted mathematically & live (`KL_FAILURES: []` across `|t1/t2| in {0.90..0.999, 1.001..1.05}` for both signs); `kane_lubensky_bloch_winding` (`PY:1269-1295`) computes signed **quadrant** winding anchored at `(±1, 0)` and `(0, ±1)`, not chord intersections.

---

## 3. R1 Closure Verification Matrix (`2/2 P0 + 9/9 P1 + 7/7 P2 -> CLOSED`)

| R1 ID | Scope | R2 Status | Line-Level Host Proof |
|---|---|---|---|
| **`P0-1`** | Fabricated `PROVED_LEAN` / `BLIND_15_SEED` / `VERIFIED` / `sm_86` tags | **CLOSED** | `CARDS:11,60,70,114,124,173,231,281,332,373` (`CONDITIONAL` + `STAGE1_EXACT_Q` + `ORACLE=exact`); `PREVIEW:2,93` (`0` resurrections); `0` fabricated tag matches |
| **`P0-2`** | `Law 5` cross-domain keyword smuggling in `cancels_locks` | **CLOSED** | `RP-1,3..7` `cancels_locks=["NO_FORCED_BRIDGE"]`; `CAUSAL_DAG` in `forbidden_spaces` on `RP-1` (`CARDS:24`) & `RP-6` (`CARDS:293`); only typed `RP-2 -> kill:qsa_zero_shot_cataglyphis` (`CARDS:73-93`) |
| **`P1-1`** | `RP-1` spanning-tree sum `t0..t2` mis-indexing | **CLOSED** | `PY:433-447` exact in-trees == Kirchhoff cofactors (`([7,11,13],[2,3,5]) -> 444:1`, `TUR >= 2` across 6 rings; `PY:507-530`) |
| **`P1-2`** | `RP-2` tautological `E8 -> H4` shell split | **CLOSED** | `PY:662-767` builds 240 $\mathbb{Q}^8$ $E_8$ roots ($\det\mathrm{Gram}=1$), explicit $O_8 \in O(8,\mathbb{Q})$, `Q(sqrt(5))` projectors `P_par, P_perp`, disjoint `[120, 120]` shell bijection |
| **`P1-3`** | `RP-2` 1-direction 11-design & directional `D4` | **CLOSED** | `PY:785-858,935-969` checks all `1,364` deg `1..11` monomials in `QSqrt5` (`.b==0`, `0` fails, sharp `1:4096` deg 12) + `D4` `1:64` vs `49:40000` |
| **`P1-4`** | `RP-3` omitted `dV/dt`, hardcoded `c*`, Euler conflation | **CLOSED** | `PY:1068-1232` solves $c^*(k)$ across `5` $k>0$ vectors, certifies $dV/dt < 0$ on `36/36` grid points via `rational_ln_interval` + algebraic bound + `(x-c*).f(x)<0`, labels `5`-step Euler `dt=1/6` |
| **`P1-5`** | `RP-4` Bloch $R(k)$, `dim ker R^T`, $B^\top B$ Laplacian | **CLOSED** | `PY:1239-1487` `16`-pt Bloch `R_T in {0,1}`, `12`-site ring (`dim ker R=1` `4096:1`, `dim ker R^T=1` `1024:1`), `9x9` `L=B^T B` (`1:1`), `9->8->7` truss (`[0,1]->[0,0]->[1,0]`, `18:1`) |
| **`P1-6`** | `RP-5` tree majority disconnected from $\mathbb{F}_2$ | **CLOSED** *(1 new R2 `P1`)* | `PY:1494-1776` contracts 6 `[[5,1,3]]` (`d=4`, `20:20` cuts) over $\mathbb{F}_2$ into `[[20,6]]` (`305:323`) and cyclic `[[15,1,5]]` (`1365:1365`, `137:143`); **new R2 `P1-1` below on `d=5` proof claim** |
| **`P1-7`** | `RP-7` silent 2-module misdecode & 3-offset sample | **CLOSED** | `PY:1931-2104` `modinv_egcd` + sorted/coprime/range guards; `2,120:2,120` exhaustive; sharp `0->2431` in `(6,4)`; fail-closed `(7,4)`; recovery `(8,4)`; `143`-bit `(12,9)` |
| **`P1-8`** | `R5-2`/`R5-7` self-throws & missing `RP-4`/`RP-6` controls | **CLOSED** | `PY:2111-2257` `10/10` domain-valid `R5` controls routed through real verifiers covering all 7 patterns (`0` self-throws, `0` pre-masks) |
| **`P1-9`** | *Girih* / Petermann shortcuts & 1-pt `RP-1` | **CLOSED** | `PY:861-923` `SL(4,Z)` *Girih*; `PY:1816-1853` `Q(i*sqrt(1-alpha^2))` eigenvectors; `PY:485-504` `9` Hopfield tuples |
| **`P2-1..7`** | Propagator/disp/bitwidth/`--selftest`/`Wait:`/priors/braid diff | **CLOSED** | Cayley `54.3145x` vs `t=10` `[54.269,54.270]` (`PY:1886-1901`), `disp_sq` (`VERDICT:120`), `143`-bit (`PY:2070`), `--selftest` (`PY:2260-2319`), `0` `Wait:`, `10/2` priors, `89->96` diff synced |

---

## 4. Detailed R2 Findings (`P0: 0 | P1: 1 | P2: 7`)

### `P1` — Blocking Stage-1 Defect

1. **`P1-1` (`RP-5`) — `"proving exact distance d = 5"` Claimed Without Checking 5-Erasures or Weight-5 Logical Operator (`REALITY_PATTERNS_FRONTIER_DEC05.md:89`, `verify_reality_patterns_dec05.py:1750-1766`):**
   - **Mechanism:** Both `DOC:89` (`"Achieves 1,365 / 1,365 (100%) exact F_2 recovery across all 4-qubit erasures (proving exact distance d = 5) and 4,795 / 5,005 = 137 : 143 (95.80%) across 6-qubit erasures"`) and `PY:1750-1751` state that recovering all `C(15, 4) = 1,365` 4-erasures proves exact distance $d = 5$. Mathematically, 100% 4-erasure recovery proves only **$d \ge 5$** (no nontrivial logical operator of weight $\le 4$), and 6-erasure failures prove only **$d \le 6$**; a hypothetical `[[15, 1, 6]]` code would satisfy both checks in `verify_reality_patterns_dec05.py`.
   - **Host Verification:** Independently sweeping all `C(15, 5) = 3,003` 5-qubit erasures on `cyc_masks` yields **`2,982 / 3,003`** recovered (`21` failures, first failure witness `(1, 2, 5, 8, 9)`). Thus the constructed cyclic code genuinely has exact distance $d = 5$, **but** the Stage-1 script itself never executes or asserts the upper-bound witness (`d <= 5`).
   - **Fix (`~3` lines):** In `verify_reality_patterns_dec05.py` (`run_probe_rp5`), assert that at least one 5-erasure witness `(1, 2, 5, 8, 9)` fails recovery (or check all `3,003` 5-erasures yield `2,982 < 3,003`), proving $d \le 5$ alongside $d \ge 5$; record `cyclic_5_4_15_1_5_5erasure_witness_fail` or update prose if omitted.

---

### `P2` — Non-Blocking Parity, Schema & Documentation Precision

1. **`P2-1` (`RP-3`, `DOC:74` vs `VERDICT:84` / `PY:1154`):** `DOC:74` prints `max dV/dt <= -3.124e-3`, whereas the exact rational in `VERDICT:84` (`-3793863903371236185781691788046881867971365481400492691 : 121442128717691751748637690308255684922126379897993865500`) equals **`-0.031240097... = -3.124e-2`** (`10x` exponent typo).
2. **`P2-2` (`tools/braid_matcher.py:99-105,128-133,2427` vs `CARDS` / `DOC:9`):** Unmodified `tools/braid_matcher.py` does not yet include `"STAGE1_EXACT_Q"` in `VALID_EVIDENCE_TAGS` or `EVIDENCE_MULTIPLIER_Q` (`validate_operator_card_v2` raises `ERR_INVALID_EVIDENCE_TAG`; `BraidIndex.match_all()` raises `KeyError: 'STAGE1_EXACT_Q'`). `DOC:9` should explicitly note that `REALITY_PATTERNS_BRAID_PREVIEW.json` ran with an in-memory `STAGE1_EXACT_Q: 1/1` extension while ingestion remains held in `scratch/`.
3. **`P2-3` (`RP-2`, `PY:737-746`):** Because `z_perp` is defined directly as `z_par.conj()`, `q_mink == 2` holds as an algebraic identity for any orthogonal `(x_vec, y_vec)` with `||r||^2 = 2`; clarify `q_mink` is a projector consistency identity while `PY:747-761` (`[120, 120]` shell bijection) is the non-tautological check.
4. **`P2-4` (`DOC:27-28`, `CARDS:382-383`):** `600`-cell `11`-design and $SL(4,\mathbb{Z})$ *Girih* are classical `N0` mathematics (the `N1` novelty is the first exact rational `Q(sqrt(5))` `1,364`-monomial verification artifact), and `RP-1` `N1` is an upstream `GAP.md` audit catch rather than a new mathematical theorem.
5. **`P2-5` (`PY:946, 1831`, `CARDS:400`):** Comment/narrative sign and sentinel slips: `PY:946` comment says `-49:40000` (`PY:965` asserts `+49:40000`); `PY:1831` comment says `R_+ = [alpha-1, eta]^T` (`PY:1832-1833` uses `[1-alpha, -eta]^T = -R_+`); `CARDS:400` writes `cancels_locks=[]` while all 6 non-bridged cards actually contain `["NO_FORCED_BRIDGE"]`.
6. **`P2-6` (`CARDS:90`, `PREVIEW:40`, `PY:1335-1346` / `DOC:80`):** `CARDS:90` attaches target-side quantization hazard `TWO_BPW_SERIAL_LOOP_NOISE` directly onto the `RP-2` geometry card; and for the `12 x 12` square ring matrix, `dim ker R == dim ker R^T == 1` is forced by square rank-nullity (the nontrivial verified finding is opposite-wall localization `4096:1` vs `1024:1`).
7. **`P2-7` (`RP-3`, `PY:1145`):** While `dV/dt <= alg_ub < 0` is mathematically valid and verified across all `180/180` `(k, x)` grid points on host (`max(dV/dt - alg_ub) = -0.00206796 < 0`), `PY:1145` evaluates `alg_ub < 0` directly without proving the inequality in-script (relying on `dv_ub < 0` at `PY:1130` for the rigorous interval check).

---

## 5. Summary Verdict

**`REVISE_STAGE1` (`P0: 0 | P1: 1 | P2: 7`)** — All `18` R1 defects (`2/2 P0 + 9/9 P1 + 7/7 P2`) are cleanly closed (`P0 = 0`, `5x -I -B` bit-exact `eec5c628`, `0` float/`Div`/`Pow`/bare-`assert` leaks, `10/10` domain-valid `R5` controls, `0` Law-5 smuggling), held solely for the 3-line `RP-5` 5-erasure upper-bound witness (`d <= 5`) + optional `P2` doc/comment polish before R3 `PASS`.
