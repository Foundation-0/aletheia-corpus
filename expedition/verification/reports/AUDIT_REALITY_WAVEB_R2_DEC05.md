# Wave-B Reality Spelunking (`R8..R13`) + Master Atlas R2 Blinded Adversarial Audit Report

- **Audit ID:** `AUDIT-REALITY-WAVEB-R2`
- **Date (UTC):** `2026-12-05T17:25Z`
- **Auditor:** `council-reality-b-r2` (`#6781`, `SOP-11` / `SOP-17` / `H4` STRICT 0-Claude, Pareto Tier-P1, `$0.00` CPU-only, targets & `cartography/*` read-only)
- **Verdict:** **`REVISE_STAGE1`** (**`P0: 1 | P1: 1 | P2: 9`** — **`3/4` R1 `P0`s (`P0-1` `T7`, `P0-3` `T6`, `P0-4` `15`-seed + `CARDS`/`ATLAS` sync) and `10/10` R1 `P1`s (`P1-1..10`) are verified `CLOSED`**, `5x -I -B/-O/-W error` determinism (`a13a475b`), `4x` `9/9` unittest `OK`, `21/21` `R5`, `BraidIndex` verbatim parity (`328->328`, `20->20`, `58->58`), and `14/14` `audit-check --safety-scan` pass cleanly; **however**, live host verification + Panel A proved **`P0-2` (`T8` / `R10`) remains `OPEN`/`PARTIAL`**: across all `256` genotypes of `eval_antagonistic_bcr_q`, `max_g min_m a_m(g) == 3`, forcing `es2_breadth_min` & `es2_weighted_sum` (`N=1`, graded `min >= 8`) to `0/15` by clone-count impossibility and terminating `"36-generation"` `strict_cocktail_survival_rate_q` (`min >= 4`) at **generation `1`** across `15/15` seeds (`P0-1`), while a fair `N=6` non-consumable greedy coverage-max selector at the matched `648`-eval budget wins **`12/15`** without FDC antigen depletion (`P1-1`).)
- **Target Artifacts Under Audit (`$0.00`, Untouched Read-Only):**
  - `$HOME/Projects/expedition/cartography/REALITY_SPELUNKING_ATLAS.md` (`57` lines, `sha256:78f6e89201b21e0786f7aca31181858b4095a8840e7de439c0d7aa782a844fe4`)
  - `$HOME/Projects/expedition/scratch/REALITY_SPELUNKING_WAVEB_DEC05.md` (`117` lines, `sha256:fb6648636626f2361a7d3390ec23cf75e78a519c255b4ad872dc7d7281af319c`)
  - `$HOME/Projects/expedition/scratch/REALITY_WAVEB_DAG.json` (`877` lines, `sha256:3ad98396b149654d4b9aa9cb7f9b32c8ef3f7e4195008485e0eb52991b5c82cc`)
  - `$HOME/Projects/expedition/scratch/REALITY_WAVEB_INTERPOSE.json` (`1,629` lines, `sha256:d1f554ff48896ee6e799f9bc7b7af54f553b590cb76c55c7326204bb6cb19a82`)
  - `$HOME/Projects/expedition/scratch/CARDS_REALITY_WAVEB_CANDIDATES.json` (`343` lines, `sha256:4cea925b0c1ba7c67425f37feb0ad912708ab9f94110ff540ed796c431fb8823`)
  - `$HOME/Projects/expedition/scratch/REALITY_WAVEB_R2_CLOSURE_RECEIPT.md` (`73` lines, `sha256:1e2364c21644a74f16d99937103e49dd2fb1d233b5acd06e7482c62751dda1a2`)
  - `$HOME/Projects/expedition/scratch/reality_waveb_probe/verify_waveb_operator.py` (`3,227` lines, `sha256:38395b3d50d447d7b3dc31b078be5b0b9e59dbdff4d4a86b3c6605a767a73f8a`)
  - `$HOME/Projects/expedition/scratch/reality_waveb_probe/test_waveb_operator.py` (`148` lines, `sha256:dc5494a3615c71aa7551418741e35ad87d66591d012de9c3c9a58ff55c7cff1a`)
  - `$HOME/Projects/expedition/scratch/reality_waveb_probe/PREREG.json` (`132` lines, `sha256:2bcc118b8ef3edfaf35594db186285adf9486fb7a261800a919daeb4f6f9f177`)
  - `$HOME/Projects/expedition/scratch/reality_waveb_probe/STAGE1_VERDICT.json` (`164` lines, `sha256:aba0ff36587a21977cef9afbbef644b702b3d9a7d72ec930749fa6cdf15b61c8`, `payload_sha256:cdd86b52f8500ccaa85f1552e488082f300eb28ede79e1c63e1f259a0487fe46`)
  - `$HOME/Projects/expedition/scratch/reality_waveb_probe/STAGE1_RECEIPT.md` (`18` lines, `sha256:544f14a1cca8b30ca2f7f2912c59b4cc666df244ffe5bbb73c4e5fc702ae7b3b`)
  - Companion baselines verified RO/untouched: `PREREG_R3_PRE_R1_AUDIT.json` (`4eaabadd...`), `cartography/operator_cards.json` (`9700b8ee...`, `89` base cards), `tools/braid_matcher.py` (`387ac8d8...`), `AUDIT_REALITY_WAVEB_R1_DEC05.md` (`3106525a...`).
- **Snapshot Isolation:** Clean read-only snapshot staged at `$HOME/.cache/aletheia-snaps/reality_b_r2_audit/snap/` (`15` files `0444`, dirs `0555`, `7,115` lines, blinded `R1_BLINDED_FINDINGS.md`, `0` model/vendor/CLI/host-path tokens in prompt), deleted + `rmdir`'d post-verdict (**`SNAP_GONE=1`**).

---

## 1. Host Independent Verification (`$0.00`, CPU-Only, `PYTHONDONTWRITEBYTECODE=1`)

- **`5x -I` Bit-Exact Execution (`verify_waveb_operator.py --check`):**
  - `3x python3 -I -B`, `1x python3 -I -O -B`, and `1x python3 -I -B -W error` all exited `rc=0` with `stderr=0` and **identical raw stdout SHA-256 `a13a475b7340f3de8b71164520dbb0c605de7dd43bc64bc10cff71912c5da4f6`** (`691` bytes) and **`payload_sha256: cdd86b52f8500ccaa85f1552e488082f300eb28ede79e1c63e1f259a0487fe46`** (`10/10` `kill_gates=true`, `r5_pass_count=21`, `overall_pass=true`, `seed_count=15` across `T1..T9`).
- **`4x` Unit Tests (`test_waveb_operator.py -v`):**
  - `3x python3 -I -B` (`41.028s`, `38.921s`, `38.038s`) and `1x python3 -I -O -B` (`38.157s`) all passed **`9/9` tests `OK`**, `PYCACHE=0`.
- **Single-Path `aletheia audit-check --safety-scan`:**
  - All `12/12` target files passed individual `python3 -B -m aletheia audit-check <PATH> --safety-scan` (`passed: True`), plus `--scripts verify_waveb_operator.py --safety-scan --strict-unseeded` passed cleanly on both `REALITY_SPELUNKING_WAVEB_DEC05.md` and `STAGE1_RECEIPT.md` (`r4_scripts_checked=1, r4_scripts_passed=1, unseeded_rng_warning_count=0, safety_findings=0`).
- **Live Host Reproducers & Ablations (`python3 -I -B`):**
  1. **`T8` (`R10` Germinal Center) Exhaustive `2^8` Genotype Check & Gen-1 Cocktail Abort:** Enumerating all `256` genotypes under `eval_antagonistic_bcr_q` (`verify_waveb_operator.py:2397-2418`) confirms `max_g min_m a_m(g) == 3` (`(1,1,-1,-1,-1,-1,-1,-1) -> (3,3,3)`) and `max_sum == 9`. Consequently, `strict_cocktail_survival_rate_q` (`:2500-2517`, `viable = [c for c in cands_ck if min(eval(c)) >= 4]`) **breaks at generation `1`** (`{1}`) on all `15/15` seeds (never executing 36 generations), and `es2_breadth_min` / `es2_weighted_sum` (`N=1`, graded at `:2498` via `min >= 8`) are algebraically forced `0/15`.
  2. **`T8` Non-Consumable `N=6` Greedy Coverage-Max Control & Paired-Stream Check:** Running a centralized `N=6` non-consumable greedy coverage-max selector at the exact matched `648`-eval budget (stream `4200`) wins **`12/15` seeds** (`0` FDC antigen depletion!). Re-running `dz1_fdc`, `noncons_sum`, and `noncons_max` on the **exact paired stream `4200`** yields `0/15, 0/15, 0/15` (while `GC+FDC` wins `13/15, 13/15, 14/15, 13/15, 11/15` across streams `4200..8200`, refuting Panel A `P2-14` on outcome).
  3. **`T4` Disjoint-Cycle Trace (`9 -> 7 -> 26.33`, NOT `9 -> 15/2`):** Re-running `disj_edges` (`:1833-1847`) yields exact **`mass_0 = 9`, `mass_1 = 7` (`4 * 9/8 + 5 * 1/2`), `mass_16 = 26.333077 > 20`**, `cycA_prod_16 = 1878.28`. Additionally `min(cur_d_sub)` across all `15` `T4` subcritical seeds is `7.63021e-07 > 1e-9 >> 1e-12` (`hi_radix = 10^12`).
  4. **`T3` Katifori Convergence Trajectory:** `seed 1` delta drops from `0.9488` (`iter 10`, matching `VERDICT:76`) to `0.002246` (`iter 25`); `seed 0` drops from `0.4986` (`iter 10`) to `0.128917` (`iter 25`).
  5. **`T7`, `T9`, `T1`, `T5`, `DAG`, `BraidIndex` Cross-Checks:** Confirmed `H_odd[B,A] == R_odd` (`True`), `T7` `min k2/k1 = 5/4` (`4/3` vs `5/3`), `T1` `5+5+5 = 15` across `3` families, `T4` `8` (`3x3`) + `7` (`K_{3,3}`), `T5` `8` (`4`-node) + `7` (`5`-node), `DAG` = `18` repos (`11` permissive + `1` `CC-BY-4.0` + `6` quarantined) + `20` papers + `9` datasets = `47` nodes. `tools/braid_matcher.py` (`89 -> 95`): `6/6` `validate_operator_card_v2` PASS, `pairwise: 328->328`, `triplewise: 484->484`, `2hop: 689->689`, `3hop: 1319->1319`, `firewall: 20->20`, `unresolved_locks: 49->54` (`+5` uncancelled P1 walls), `resurrectable: 58->58`, `unresolved_open_walls: 44->56` (`+12` Wave-B `OPEN` locks).

---

## 2. Blinded Multi-Arch External Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Invocation & Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| `hermes` **(Panel A)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540` (`route=PASS h4=PASS`), `318.9s`, `rc=0`, `22,766 B`, `homing=ORBITING p_fail=0.29 score=+0.42` | **`REVISE_STAGE1`** (`P0: 1 \| P1: 1 \| P2: 12`) | **Core `T8` catches confirmed (`P0-1`, `P1-1`)**, `8` `P2`s confirmed (`P2-1..7, P2-9, P2-11` merged), `P2-12` explained via live `braid_matcher`, **`P2-8a`, `P2-10a`, `P2-14` refuted on host**. |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, `--max-turns 48`, `route=PASS h4=PASS`), `156.5s`, `rc=0`, `8` turns, `25` RO `read_file` + `1` denied `bash` (`0` exec/write), `525,211 B` JSON, `homing=CONVERGING p_fail=0.15 score=+0.70` | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 4`) | **Confirmed all `4` `P2`s** (`432/24/64`, `>20` unemitted, `12+1+6=19` repo split, AST residual); missed `T8` `N=1`/gen-1 `max_min=3` algebraic forcing & `N=6` coverage baseline. |
| **Host Council** | CPU + Python `3.14` | `5x -I`, `4x` `9/9` unittest, `audit-check --safety-scan`, `BraidIndex`, `2^8` & `N=6` `T8` repros (`SNAP_GONE=1`) | **`REVISE_STAGE1`** (`P0: 1 \| P1: 1 \| P2: 9`) | **Certified `3/4` R1 `P0`s + `10/10` R1 `P1`s CLOSED; reopened `T8` (`P0-1`, `P1-1`) + tracked `9` `P2`s.** |

Verbatim panel critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_REALITY_WAVEB_R2_CRITIQUES.md` (`37,147 B`, `329` lines).

---

## 3. R1 Closure Verification Matrix (`4 P0 | 10 P1 | 10 P2`)

- **`P0-1` (`T7` / `R9` Wave & SSH) — `CLOSED`:** Deleted `16/25 < 1`; genuine damped Cayley `M_damp = A - gamma P_v` (`:2285-2303`, `15/15` decay vs `0/1` `S^T S = I_6`); explicit `4x5` `R_odd`, `5x4` `R_odd^T`, `9x9` `H_odd`, `8`-site `R_triv` (`:2218-2240`) via exact RREF (`:516-557`, `dim ker R_odd=1, R^T=0, R_triv=0`); general `k2 > k1` (`min k2/k1 = 5/4`, `:2264-2265`), `15/15` decay vs `0/15` swapped.
- **`P0-2` (`T8` / `R10` Immune `DZ+LZ`) — `PARTIAL / OPEN (`1 P0 + 1 P1`)`:** Antagonistic landscape (`:2397-2418`), randomized `init_pop`, matched `648`-eval budget (`:2428-2429`), and `DZ(k<=2)+FDC_LZ` (`13/15`) vs `DZ(k=1)` (`0/15`), `noncons_sum/max/min` (`0/15`) are genuine; **however**, `(1+17)-ES` `N=1` (`min >= 8`) and `"36-gen"` cocktail (`min >= 4` breaking at gen 1) remain algebraically preordained `0/15` (`P0-1`), and no `N=6` non-consumable coverage control is tested (`P1-1`).
- **`P0-3` (`T6` / `R8` Morphogenesis) — `CLOSED`:** Independent 3-DOF ODE equilibrium solver (`:2041-2061`, `0` calls to `step_bioelectric_ring_q`, residual `7.78e-9`); `15/15` `[-1/2,+1/2]` core repair (`max err 6.273e-6`) vs `0/15` ungated `r=1` and `0/15` linear; full ectopic `-1` (`~1.9155`, `15/15`), sub-border `4/15`, and border shift (`~1.9378`) honestly disclosed as `OPEN` `P1` sharpness walls.
- **`P0-4` (`15`-Seed Provenance, Cards & Atlas Sync) — `CLOSED`:** All `9/9` suites execute `seed_count = 15` (`T4`: `8` `3x3` + `7` `K_{3,3}`; `T5`: `8` `4`-node + `7` `5`-node; asserted in `test_waveb_operator.py:143-144`); stale `BraidIndex` scores/firewall tags/`S102` purged and synced to live `328->328 / 20->20 / 58->58 / 49->54`.
- **`P1-1..10` — `10/10 CLOSED`:**
  - `P1-1` (`DEC05:99-101`, `:1831-1850`, `N0` log-sum proof + live disjoint-cycle transient contraction); `P1-2` (`PREREG:30`, `N0/N2`, `0` `N1`); `P1-3` (`:1614-1655` DFS `rho*`, `3x3 b=4` `0.9957`); `P1-4` (`PREREG:109`, `:2979` `<= 1/500`, observed `1.117e-6`, `10^1` `15/15`); `P1-5` (`:2554-2669` true signed Burgers CET `Pi_w > 0` `15/15`, 5-Holder sweep `[0.9658, 1.0677]`, internal `tau >= 0` only); `P1-6` (`PREREG:2-29` `r1->r4` ledger + `PREREG_R3_PRE_R1_AUDIT.json`, `T1` `45/80/120` excesses); `P1-7` (`ATLAS:26`, `DEC05:7,83` Stage-2 only); `P1-8` (`DAG:869-876` `6/6` quarantined, `QUARANTINED_REPOS` `6`); `P1-9` (`CARDS` own-domain `P1` locks cancelled, `ev_num=12..14`, sharpness walls `OPEN`); `P1-10` (`T1` `3` graph families, both raw BMV & normalized `mu=2` `0/15`).
- **`P2-1..10` — `7 CLOSED, 3 PARTIAL` (tracked in Section 4):** `P2-1..7` closed (with convergence wording `P2-6` and `PREREG` ledger note `P2-8`); `P2-8` (`audit_source_ast` omits `Import`/`getattr`/`isinstance`), `P2-9` (`128` vs `101` bit slack), and `P2-10` (non-SPDX portal labels / unhashed URLs) remain partial/minor (`P2-7, P2-9`).

---

## 4. R2 Findings (`P0: 1 | P1: 1 | P2: 9`)

### `P0` — Blocking Defect (`1`)

1. **`P0-1` (`T8` / `R10`) — Algebraically Impossible `N=1` ES Grading & Generation-1 Cocktail Abort (`verify_waveb_operator.py:2480-2517`, `DEC05.md:59-60`, `CARDS:132,152`, `CLOSURE_RECEIPT:5,35`):**
   - Exhaustive host enumeration of all `2^8 = 256` genotypes under `eval_antagonistic_bcr_q` (`:2397-2418`) confirms `max_g min_m a_m(g) == 3` (`(1,1,-1,-1,-1,-1,-1,-1) -> (3,3,3)`).
   - Therefore: (a) `run_es_arm` (`:2480-2498`) runs a **single-clone `N=1`** `(1+17)-ES` and grades `best` at `:2498` on `min(eval_antagonistic_bcr_q(best)) >= 8` — algebraically impossible (`3 < 8`) regardless of objective or budget, contradicting `"ZERO crippled baselines"` / `"breadth-aligned (1+17)-ES"`; and (b) `strict_cocktail_survival_rate_q` (`:2500-2517`) requires `min(eval(c)) >= 4`, causing `viable == []` and **`break` at generation `1` on `15/15` seeds** (`{1}` verified on host) — contradicting `"Simulated 36-generation Strict Simultaneous Cocktail GC"`.
   - **Fix:** Replace the `N=1` ES arms with an `N=6` repertoire-size `(6+12)`-ES (or evaluate single-clone ES strictly on its own achievable `(3,3,3)` generalist ceiling), and for the simultaneous cocktail wall either run a multi-generation diminishing-fitness / moderate-threshold landscape that genuinely evolves before extinction or label the `min >= 4` bound explicitly as an algebraic `max_min = 3 < 4` single-clone impossibility rather than a 36-generation simulation.

### `P1` — High-Severity Defect (`1`)

1. **`P1-1` (`T8` / `R10`) — Missing `N=6` Non-Consumable Greedy Coverage Control (`verify_waveb_operator.py:2461-2478`, `CARDS:139`):**
   - `T8` compares `select_light_zone_fdc_depletion_q` (`13/15`, which selects `6` clones sequentially via depleting `rem[m]`) only against *per-clone* scalar top-`6` selectors (`noncons_sum/min/max`).
   - **Live host ablation** at the identical `648`-eval budget (`N=6`, `36` gens, stream `4200`) shows a **non-consumable greedy coverage-max selector** (picking `6` survivors maximizing repertoire breadth without antigen depletion) achieves **`12/15`**. Thus `T8` isolates *sequential diminishing-returns selection* vs *per-clone scalar selection*, NOT consumable FDC physics vs centralized multi-clone coverage.
   - **Fix:** Add an `N=6` non-consumable coverage-greedy control arm directly in `T8` and scope `R10` / `KEY_CYCLIC_DZ_LZ_ANTIGEN_DEPLETION_NICHE_SELECTION` accurately as local physical realization of repertoire niche selection without cross-clone global coverage bookkeeping.

### `P2` — Non-Blocking Accuracy, Framing & Hardening Defects (`9`)

1. **`P2-1` (`T4` Disjoint-Cycle `9 -> 15/2 -> >20` Error & Unemitted `mass_16`; `verify:1832,1842-1847`, `DEC05:101`, `ATLAS:26`, `CARDS:260`, `CLOSURE_RECEIPT:45`):** Exact step-1 mass on `disj_edges` (`h=1/2`) is **`mass_1 = 7`** (`4*(9/8) + 5*(1/2)`), NOT `15/2`; also `mass_16 > 20` (`26.333` on host) is not emitted/asserted numerically (`mass_16 > mass_0 = 9` only).
2. **`P2-2` (Stale Module Docstring & Comment Constants; `verify:27,39-41,2500`):** Docstring still states `<= 64 bits` (`PREREG:107-108` is `32`/`128`), `432-Eval Budget`, and `24-Generation` (`:2500` also `24-generation`) while code enforces `648` / `36`.
3. **`P2-3` (`DAG` Repo vs Portal Split Off-by-One; `ATLAS:52`, `DEC05:6`, `DAG:118`, `CLOSURE_RECEIPT:52`):** Prose counts `12 permissive + 1 CC-BY-4.0 + 6 quarantined` (`19`) and `28` portals; actual `REALITY_WAVEB_DAG.json` has `18` repos (`11` permissive + `1` `CC-BY-4.0` + `6` quarantined) and `29` non-repo portals (`20` papers + `9` datasets) = `47` nodes.
4. **`P2-4` (`PREREG.json:30` `"20/20"` Typo & `STAGE1_RECEIPT.md:14` `"on 1 seeds"`):** `PREREG:30` says `20/20` R5 controls (`21` in `:57-79` & `VERDICT:49`); `STAGE1_RECEIPT.md:14` formats `"1"` rate as `"on 1 seeds"` instead of `"15/15"`.
5. **`P2-5` (`KG4`/`KG9` `require_true` Pre-Empts `evaluate_kill_gates`; `verify:1849-1850,2655`):** `require_true` raises `ProbeError` before returning `t4`/`t9`, making `KG4` (`:2969,2973`) and `KG9` (`:3008`) boolean checks unreachable on failure.
6. **`P2-6` (`T3` Unconverged Katifori Loop Described as `"Murray-Optimized"`; `VERDICT:76`, `DEC05:88`):** `katifori_max_final_step_linf_delta_q = 0.9488` at step 10 (`seed 1` reaches `0.0022` at iter 25; conservative direction); `DEC05:88` should state `"10-step Murray update"` rather than `"Murray-optimized"`.
7. **`P2-7` (Residual `audit_source_ast` Coverage & Side-Effect Call; `verify:2887-2919,2380`):** `audit_source_ast` omits `ast.Import`/`ImportFrom` module allowlisting, `getattr`, and `isinstance` (`0` violations in tree); `:2380` discards `score_light_zone_consumable_epitopes_q` return value (used for pool validation only).
8. **`P2-8` (`PREREG` / `CLOSURE_RECEIPT` Citation & Pre-Rebuild Ledger Labeling; `CLOSURE_RECEIPT:46,50`, `verify:417-430`):** `:46` cites `PREREG:27` instead of `:30`; `:50` conflates rebuilt `T1` (`0.0370/0.0055/0.000437`) with pre-rebuild `PREREG:6` (`0.049542/0.012029/0.001605`); `validate_prereg_structure` checks `len(ledger) >= 4` without verifying SHA-256 chain hashes.
9. **`P2-9` (Non-SPDX Portal Labels / Unhashed URLs & `BraidIndex` Counter Clarity; `DAG`, `DEC05:116-117`):** Portal nodes retain non-SPDX labels without per-URL content digests; `DEC05:116-117` should clarify `match_all` `unresolved_locks_total` (`49->54`, `+5` uncancelled P1 walls) vs `resurrect_kills` `unresolved_open_walls_total` (`44->56`, `+12` total Wave-B `OPEN` locks).

---

## 5. Refuted External Claims & Confirmed Strengths

- **Refuted Panel A Claims (`3`):**
  1. *Panel A `P2-10a` (`"CANCELLED_BY_KEY"` in `CARDS`):* `tools/braid_matcher.py` (`VALID_LOCK_HIST_STATUSES = {'OPEN', 'PARTIAL', 'KILLED', 'CONDITIONAL'}`) would reject `"CANCELLED_BY_KEY"`, and `match_all()` automatically nets `cancels_locks` (`49->54`).
  2. *Panel A `P2-8a` (`T4` floor `> 1e-9` looser than `1e-12`):* Host verified `min(cur_d_sub) = 7.63021e-07` (`763x` above `1e-9`, `763,021x` above `1e-12`); asserting `> 1e-9` is stronger.
  3. *Panel A `P2-14` (Unpaired `T8` RNG streams):* Host re-ran `dz1_fdc`, `noncons_sum`, and `noncons_max` on paired stream `4200` (`0/15, 0/15, 0/15`) vs `GC+FDC` (`11..14/15` across streams `4200..8200`).
- **Confirmed Engineering Strengths:** `solve_kirchhoff_exact_q`, Bellman-Ford strong-duality transshipment oracle, `T1` 3-family raw+normalized `mu=2`, `T2` Ramanujan/Plato/Euler, `T4` dynamic DFS `rho*`, `T5` `30/101`-bit Cramer cap (`<= 1.12e-6`), `T6` 3-DOF ODE + ectopic wall honesty, `T7` damped Cayley + explicit RREF SSH `R`, `T9` signed Burgers CET flux + 5-point Onsager `[0.9658, 1.0677]`, `21/21` `R5`, strict ASCII rational / `O_NOFOLLOW` / `O_EXCL` I/O, and `0` `BraidIndex` cross-card smuggled locks (`328->328`, `20->20`, `58->58`).
