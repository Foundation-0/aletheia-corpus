# Wave-B Reality Spelunking (`R8..R13`) + Master Atlas R3 Surgical Closure Receipt

- **Closure ID:** `CLOSURE-REALITY-WAVEB-R3` (`#6789`, closing `AUDIT-REALITY-WAVEB-R2` `#6788` / `verification/reports/AUDIT_REALITY_WAVEB_R2_DEC05.md`)
- **Date (UTC):** `2026-12-05T17:53Z`
- **Scope Closed:** **`1/1 P0 CLOSED | 1/1 P1 CLOSED | 9/9 P2 CLOSED`** (preserving all `3/4` R1 `P0`s + `10/10` R1 `P1`s already certified `CLOSED` in R2; `$0.00` CPU-only pure stdlib `Fraction`/`int`, `0` impossible thresholds, `0` gen-1 aborts, `0` crippled baselines, `cartography/operator_cards.json` strictly untouched)

---

## 1. Updated & Verified Artifact Digests (`SHA-256`)

| Artifact | Lines | SHA-256 | Gate Status |
|---|---:|---|---|
| `$HOME/Projects/expedition/cartography/REALITY_SPELUNKING_ATLAS.md` | `57` | `c021ef7c96a5746ed85954cf2d1e635a2222517ec0e61bae724841993eb18709` | `audit-check --safety-scan PASS` |
| `$HOME/Projects/expedition/scratch/REALITY_SPELUNKING_WAVEB_DEC05.md` | `117` | `d04ff98aa0b1c64e42b724b8be678b045d71c8527afb5f0f377c55f008c54a85` | `audit-check --scripts --strict-unseeded PASS` |
| `$HOME/Projects/expedition/scratch/REALITY_WAVEB_DAG.json` | `1,025` | `66b89f8e60135a897194c347b04052092ea87b60aa7730c9dee9c7daa0e7872f` | `47` nodes (`18` repos + `29` portals), `audit-check PASS` |
| `$HOME/Projects/expedition/scratch/REALITY_WAVEB_INTERPOSE.json` | `1,629` | `d1f554ff48896ee6e799f9bc7b7af54f553b590cb76c55c7326204bb6cb19a82` | Untouched Turn-0 lexical intake, `audit-check PASS` |
| `$HOME/Projects/expedition/scratch/CARDS_REALITY_WAVEB_CANDIDATES.json` | `343` | `4269e9f6c466298fe0c141928a2b899d666e50a03d970346ebe3903dfb277837` | `6/6 validate_operator_card_v2 PASS`, `audit-check PASS` |
| `$HOME/Projects/expedition/scratch/reality_waveb_probe/verify_waveb_operator.py` | `3,374` | `ca5d6b70fc742d27c4f8a1f00e2d95213adcfd19b5b34e1841e7d3361cf60f95` | `5x -I -B/-O/-W error` bit-exact (`1f90bdb8`), `audit-check PASS` |
| `$HOME/Projects/expedition/scratch/reality_waveb_probe/test_waveb_operator.py` | `234` | `b06e2e5f982e488808ee98a8803521fbbeac1f77f5dc04bdf125276941c5492c` | `5x -I -B/-O/-W error` `11/11 OK`, `audit-check PASS` |
| `$HOME/Projects/expedition/scratch/reality_waveb_probe/PREREG.json` | `145` | `77c40d8eefc734eebf47680f882d13a00b888a329cc7617e6109a74c65fc1baa` | `r5` chained (`r1..r4` SHA-256 verified), `audit-check PASS` |
| `$HOME/Projects/expedition/scratch/reality_waveb_probe/PREREG_R3_PRE_R1_AUDIT.json` | `80` | `4eaabadd770f2cda15496c46cd9a492fc526efbe0e9a022e1dba38290f6e3e3b` | Immutable archive of R3 `PREREG.json`, `audit-check PASS` |
| `$HOME/Projects/expedition/scratch/reality_waveb_probe/PREREG_R4_PRE_R2_AUDIT.json` | `132` | `2bcc118b8ef3edfaf35594db186285adf9486fb7a261800a919daeb4f6f9f177` | Immutable archive of R4 `PREREG.json`, `audit-check PASS` |
| `$HOME/Projects/expedition/scratch/reality_waveb_probe/STAGE1_VERDICT.json` | `176` | `ed6526459709ba3fa5964800500e707ae2385ac0f3eea5f503e4661ebdaa2249` | `payload_sha256: 504a9d4d9f83b1502e1669dca809ba85f1b198dff3e7d68d8ce9e7e7a120082b` |
| `$HOME/Projects/expedition/scratch/reality_waveb_probe/STAGE1_RECEIPT.md` | `18` | `f14a75977107c46034612d98281b6cc2be4995d4f55037e8674dfd4d7707d388` | `audit-check --scripts --strict-unseeded PASS` |
| `$HOME/Projects/expedition/cartography/operator_cards.json` (Shared Store) | `4,413` | `9700b8eead7ba978ca597fb88a5f563f8551cf0de1fa775f56c56036510d4b43` | **UNTOUCHED (`89` base cards)** |

---

## 2. Exact `T8` (`R10`) Matched-`N=6` / `36g` / `648`-Eval Baseline Table (`P0-1` & `P1-1` Closed)

All `7` arms execute on the **identical `15` seeds (`seed_start = 200`), identical founder repertoires (`N = 6`), paired mutation streams (`4200 + offset`), `36` full generations (`min_generations_executed = 36`, `0` early aborts), `648` evaluations (`36 x 18`)**, and the **satisfiable `N=6` polyclonal repertoire predicate** $\min_{m\in\{0,1,2\}}\max_{c\in\mathcal{P}} a_m(c) \ge 8$ with mature conserved stem (`max = 9` across `(9,0,0), (0,9,0), (0,0,9)`):

| `T8` Arm (`verify_waveb_operator.py:2530-2664`) | Selection Class | `N` | Mut | Gens | Evals | Breadth `>= 8` Wins | Mean Breadth (`Q`) | Regime / Mechanism Verified |
|---|---|---:|---|---:|---:|---:|---:|---|
| **`gc_fdc_consumable`** (`DZ + consumable FDC_LZ`) | **Decentralized local ($O(1)$ per cell, `0` global oracle)** | `6` | `k in {1,2}` | `36` | `648` | **`13/15`** | `131/15` (`~8.73`) | Local FDC antigen depletion shifts pressure to uncovered niches |
| **`noncons_global_oracle_coverage_max`** | **Centralized global-oracle ceiling (cross-clone matrix)** | `6` | `k in {1,2}` | `36` | `648` | **`12/15` (`4/5`)** | `43/5` (`8.60`) | Greedy global repertoire-breadth maximizer (`0` FDC depletion) |
| **`dz1_single_mut_fdc`** (`DZ(k=1) + consumable FDC_LZ`) | Decentralized local ($O(1)$ per cell, `k=1` DZ ablation) | `6` | `k = 1` | `36` | `648` | **`0/15` (`0`)** | `7` (`7.00`) | Stalls behind 2-locus conserved stem valley (`max = 7 < 8`) |
| **`dz2_noncons_local_sum`** | Decentralized local non-consumable (`14:10:10` linear sum) | `6` | `k in {1,2}` | `36` | `648` | **`0/15` (`0`)** | `12/5` (`2.40`) | Competitive exclusion (`ep0 mean = 9` vs `subdom mean = 12/5`) |
| **`dz2_noncons_local_max`** | Decentralized local non-consumable (`14:10:10` cognate max) | `6` | `k in {1,2}` | `36` | `648` | **`0/15` (`0`)** | `0` (`0.00`) | Complete monoculture sweep (`6/6` slots on Epitope 0) |
| **`es2_pop_n6_local`** (`(6+12)`-ES local) | Decentralized local `(6+12)`-ES truncation (`N=6`) | `6` | `k in {1,2}` | `36` | `648` | **`0/15` (`0`)** | `9/5` (`1.80`) | Competitive exclusion sweep onto immunodominant Epitope 0 |
| **`cocktail_full_36g`** (unpartitioned `14:10:10` cocktail) | Decentralized local stochastic cocktail (`0` early aborts) | `6` | `k in {1,2}` | `36` | `648` | **`0/15` (`0`)** | `8/3` (`~2.67`) | `~70.6%` non-cognate encounter frustration over all `36` gens |

- **`P0-1` Closed:** Removed single-clone `N=1` `(1+17)`-ES `min >= 8` grading (`max_g min_m a_m(g) == 3`), removed `noncons_min`, and removed the gen-1 `min >= 4` cocktail abort; `KG8` (`verify_waveb_operator.py:3136-3147`) machine-verifies `population_size == 6`, `min_generations_executed == 36`, and `matched_eval_budget == 648` (`test_waveb_operator.py:139-176`).
- **`P1-1` Closed (Law-4 Local-vs-Global-Oracle Separation Theorem):** Added `select_nonconsumable_global_oracle_coverage_max_q` (`verify_waveb_operator.py:2463-2487`) directly into `T8`, proving and scoping (`CARDS:132,145`, `DEC05:53-60`, `ATLAS:24,42`) that consumable FDC antigen depletion (`13/15`) matches/rivals centralized global-coverage optimization (`12/15`) using strictly local, decentralized antigen-consumption dynamics without global population state, whereas every decentralized local non-consumable baseline (`local_sum`, `local_max`, `es2_pop_n6_local`, `cocktail_full_36g`) collapses to `0/15`.

---

## 3. All `9/9` R2 `P2` Defect Closures

1. **`P2-1` (`T4` Disjoint-Cycle `9 -> 15/2` Error & Unemitted `mass_16`) — `CLOSED`:** Corrected step-1 mass to exact `7` (`4*(9/8) + 5*(1/2)`), emitted `disjoint_cycle_mass_step0_q = "9"`, `disjoint_cycle_mass_step1_q = "7"`, and `disjoint_cycle_mass_step16_q = "26333076979/1000000000"` (`≈ 26.33 > 20`) in `T4` (`verify_waveb_operator.py:1915-1938`, gated in `KG4` `:3111-3113`, tested in `test_waveb_operator.py:178-186`), and synced `ATLAS:26`, `DEC05:101`, and `CARDS:260`.
2. **`P2-2` (Stale Module Docstring & Comment Constants) — `CLOSED`:** Synced `verify_waveb_operator.py:3-46` and `:2616` to R3, `<= 32` conductance bits / `<= 112` Cramer flow bits (`PREREG:120-121`), and `N=6` / `36`-generation / `648`-eval `T8`.
3. **`P2-3` (`DAG` Repo vs Portal Split Off-by-One) — `CLOSED`:** Synced `REALITY_WAVEB_DAG.json` (`repo_count=18` = `11` permissive code + `1` `CC-BY-4.0` spec + `6` quarantined; `portal_non_repo_count=29` = `20` papers + `9` datasets = `47` nodes), `ATLAS:7,52`, and `DEC05:6`.
4. **`P2-4` (`PREREG` `"20/20"` Typo & `STAGE1_RECEIPT` `"on 1 seeds"`) — `CLOSED`:** Updated `PREREG.json:37` to `"22/22"` matching `len(required_r5_controls) == 22` (`:67-90`) and fixed `render_stage1_receipt` (`verify_waveb_operator.py:3285`, `STAGE1_RECEIPT.md:14`) to `"at win rate = 1 across all 15 seeds"` (plus escaped `K_{{3,3}}` at `:3277`).
5. **`P2-5` (`KG4`/`KG9` `require_true` Pre-Empting `evaluate_kill_gates`) — `CLOSED`:** Removed pre-return `require_true` calls on `lyapunov_all_seeds_ok`, `transient_drop_then_growth`, and `monotone_holder_order` (`verify_waveb_operator.py:1920-1939, 2766-2773`) and added negative reachability unit tests proving `KG4` and `KG9` flip to `False` (`test_waveb_operator.py:188-228`).
6. **`P2-6` (`T3` Unconverged Katifori Loop Wording) — `CLOSED`:** Updated `DEC05:88`, `ATLAS:27`, `CARDS:297`, `PREREG:37`, and `STAGE1_RECEIPT.md:12` to distinguish the `10-step Murray fixed-point loop update` (`max final step delta ≈ 0.9488`, conservative against the loop) from the cycle-free `exact Murray-optimal spanning tree`.
7. **`P2-7` (`audit_source_ast` Coverage & `:2380` Discarded Return) — `CLOSED`:** Replaced the discarded `score_light_zone_consumable_epitopes_q` call with `validate_antigen_pools_q` (`verify_waveb_operator.py:2431-2445`) and hardened `audit_source_ast` (`:97-134, 3009-3056`) using `type(node) is ...` (`0` `isinstance` calls in repo) to enforce `ALLOWED_STDLIB_IMPORTS` (`bad_imports == 0`), forbid `getattr` & `isinstance`, and restrict `math.*`, `os.*`, and `sys.*` attributes.
8. **`P2-8` (`PREREG` Citation, Pre-Rebuild `r1` Labeling & Ledger SHA-256 Verification) — `CLOSED`:** Archived R4 `PREREG.json` (`2bcc118b...`) to `PREREG_R4_PRE_R2_AUDIT.json`, labeled `PREREG.json:5-10` explicitly (`pre_rebuild_single_topology_r1_outcomes` vs `post_r2_3family_multi_topology_outcomes_dec`), scoped `N0/N2` at `PREREG.json:37`, and enforced on-disk + ledger SHA-256 chain verification across `r1..r4` inside `validate_prereg_structure` (`verify_waveb_operator.py:478-490`, tested by `R5_PREREG_LEDGER_SHA256_MISMATCH`).
9. **`P2-9` (Non-SPDX Portal Labels / URL Anchors & `BraidIndex` Counter Clarity) — `CLOSED`:** Tagged every `REALITY_WAVEB_DAG.json` node with explicit `spdx_id` (`NONE_PORTAL_TERMS` + `license_basis = "portal_terms_not_spdx"` on non-SPDX portals vs `github_spdx_api` / `spdx_identifier`), `canonical_url_sha256`, and `immutable_anchor`, and documented exact `tools/braid_matcher.py` accounting (`match_all:2664` `49->54` = `12` locks minus `7` same-card self-cancelled locks vs `resurrect_kills:2926-2994` `44->56` = all `12` `CONDITIONAL` locks lacking cross-card pairwise keys; `sha256: eeef9618->478b7a92` & `10a5028a->050a4105`) in `DEC05:116-117`, `ATLAS:53`, and `CARDS:339`.

---

## 4. Independent Determinism, Unit-Test & Safety-Scan Evidence (`PYCACHE = 0`)

- **`5x -I` Bit-Exact Determinism (`verify_waveb_operator.py --check`):** `3x python3 -I -B`, `1x python3 -I -O -B`, and `1x python3 -I -B -W error` all exited `rc=0` (`0` stderr) with **identical stdout SHA-256 `1f90bdb84a7efada176aa3ff0b3c080355f2522235817d4c3f5f76d234ae6120`** and **`payload_sha256: 504a9d4d9f83b1502e1669dca809ba85f1b198dff3e7d68d8ce9e7e7a120082b`** (`10/10` kill gates `true`, `22/22` `R5` controls, `asserts=floats=divs=pows=bad_calls=bad_imports=0`).
- **`5x` Unit Tests (`test_waveb_operator.py -v`):** `3x python3 -I -B`, `1x python3 -I -O -B`, and `1x python3 -I -B -W error` all passed **`11/11` tests `OK`**.
- **Single-Path `aletheia audit-check --safety-scan`:** Passed **`15/15`** individual files (all `14` Wave-B artifacts + this R3 closure receipt, plus `--scripts verify_waveb_operator.py --safety-scan --strict-unseeded` on `STAGE1_RECEIPT.md` and `REALITY_SPELUNKING_WAVEB_DEC05.md`), `PYCACHE=0`, `0` host-path leaks.
