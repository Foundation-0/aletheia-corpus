# Wave-B Reality Spelunking (`R8..R13`) + Master Atlas R3 Blinded Delta Sign-Off Report

- **Audit ID:** `AUDIT-REALITY-WAVEB-R3`
- **Date (UTC):** `2026-12-05T18:07Z`
- **Auditor:** `council-reality-b-r3` (`#6799`, `SOP-11` / `SOP-17` / `H4` STRICT 0-Claude, Pareto Tier-P1, `$0.00` CPU-only, targets & `cartography/operator_cards.json` strictly read-only)
- **Verdict:** **`PASS`** (**`P0: 0 | P1: 0 | P2: 9`** — **ALL R2 blocking defects (`1/1 P0-1`, `1/1 P1-1`) and `9/9` R2 `P2` polishes (`P2-1..9`) are verified `CLOSED` with `0` regressions** across all `R1..R13` suites; `5x -I -B/-O/-W error` bit-exact `1f90bdb8` (`payload:504a9d4d`, `10/10` kill gates, `22/22` `R5`), `5x` `11/11` unittest `OK`, `BraidIndex` read-only `89 -> 95` parity (`328->328`, `20->20`, `58->58`, `49->54`, `44->56`), `15/15` `audit-check --safety-scan PASS`, `PYCACHE=0`, and `SNAP_GONE=1`. Remaining `9 P2` items are minor framing, telemetry completeness, and validation-hardening polishes — non-blocking for Stage-1 certification; `cartography/operator_cards.json` remains untouched read-only pending coordinator merge.)
- **Target Artifacts Verified (`$0.00`, Untouched Read-Only):**
  - `$HOME/Projects/expedition/cartography/REALITY_SPELUNKING_ATLAS.md` (`57` lines, `sha256:c021ef7c96a5746ed85954cf2d1e635a2222517ec0e61bae724841993eb18709`)
  - `$HOME/Projects/expedition/scratch/REALITY_SPELUNKING_WAVEB_DEC05.md` (`117` lines, `sha256:d04ff98aa0b1c64e42b724b8be678b045d71c8527afb5f0f377c55f008c54a85`)
  - `$HOME/Projects/expedition/scratch/REALITY_WAVEB_DAG.json` (`1,025` lines, `sha256:66b89f8e60135a897194c347b04052092ea87b60aa7730c9dee9c7daa0e7872f`)
  - `$HOME/Projects/expedition/scratch/REALITY_WAVEB_INTERPOSE.json` (`1,629` lines, `sha256:d1f554ff48896ee6e799f9bc7b7af54f553b590cb76c55c7326204bb6cb19a82`)
  - `$HOME/Projects/expedition/scratch/CARDS_REALITY_WAVEB_CANDIDATES.json` (`343` lines, `sha256:4269e9f6c466298fe0c141928a2b899d666e50a03d970346ebe3903dfb277837`)
  - `$HOME/Projects/expedition/scratch/REALITY_WAVEB_R3_CLOSURE_RECEIPT.md` (`66` lines, `sha256:046c6b02c5bbebcd29a66e6223ec4af7f5acdaa0c0de14ae7852b5c8b3352fbf`)
  - `$HOME/Projects/expedition/scratch/reality_waveb_probe/verify_waveb_operator.py` (`3,374` lines, `sha256:ca5d6b70fc742d27c4f8a1f00e2d95213adcfd19b5b34e1841e7d3361cf60f95`)
  - `$HOME/Projects/expedition/scratch/reality_waveb_probe/test_waveb_operator.py` (`234` lines, `sha256:b06e2e5f982e488808ee98a8803521fbbeac1f77f5dc04bdf125276941c5492c`)
  - `$HOME/Projects/expedition/scratch/reality_waveb_probe/PREREG.json` (`145` lines, `sha256:77c40d8eefc734eebf47680f882d13a00b888a329cc7617e6109a74c65fc1baa`)
  - `$HOME/Projects/expedition/scratch/reality_waveb_probe/PREREG_R1_INITIAL.json` (`b98b11446817f9dbf3eb8baf24e2851d6faa4dae4d565d4ae004197e65e8e9c9`), `PREREG_R2_PRE_SELF_AUDIT.json` (`1860f804fbe535181b16ec2dfcf15977758ee423fee7e7938542840128e1cca9`), `PREREG_R3_PRE_R1_AUDIT.json` (`4eaabadd770f2cda15496c46cd9a492fc526efbe0e9a022e1dba38290f6e3e3b`), `PREREG_R4_PRE_R2_AUDIT.json` (`2bcc118b8ef3edfaf35594db186285adf9486fb7a261800a919daeb4f6f9f177`)
  - `$HOME/Projects/expedition/scratch/reality_waveb_probe/STAGE1_VERDICT.json` (`176` lines, `sha256:ed6526459709ba3fa5964800500e707ae2385ac0f3eea5f503e4661ebdaa2249`, `payload_sha256:504a9d4d9f83b1502e1669dca809ba85f1b198dff3e7d68d8ce9e7e7a120082b`)
  - `$HOME/Projects/expedition/scratch/reality_waveb_probe/STAGE1_RECEIPT.md` (`18` lines, `sha256:f14a75977107c46034612d98281b6cc2be4995d4f55037e8674dfd4d7707d388`)
  - Shared Store Untouched: `$HOME/Projects/expedition/cartography/operator_cards.json` (`4,413` lines, `89` base cards, `sha256:9700b8eead7ba978ca597fb88a5f563f8551cf0de1fa775f56c56036510d4b43`)
- **Snapshot Isolation:** Clean read-only snapshot staged at `$HOME/.cache/aletheia-snaps/reality_b_r3_audit/snap/` (`16` files `0444`, dirs `0555`, including blinded `R2_BLINDED_FINDINGS.md`; `0` model/vendor/CLI/host-path tokens in prompt), deleted + `rmdir`'d post-panel (**`SNAP_GONE=1`**).

---

## 1. Host Independent Verification (`$0.00`, CPU-Only, `PYTHONDONTWRITEBYTECODE=1`)

- **`5x -I` Bit-Exact Execution (`verify_waveb_operator.py --check`):**
  - `3x python3 -I -B`, `1x python3 -I -O -B`, and `1x python3 -I -B -W error` all exited `rc=0` with `0` stderr and **identical stdout SHA-256 `1f90bdb84a7efada176aa3ff0b3c080355f2522235817d4c3f5f76d234ae6120`** and **`payload_sha256: 504a9d4d9f83b1502e1669dca809ba85f1b198dff3e7d68d8ce9e7e7a120082b`** (`10/10` `kill_gates=true`, `r5_pass_count=22`, `overall_pass=true`).
- **`5x` Unit Tests (`test_waveb_operator.py -v`):**
  - `3x python3 -I -B` (`60.658s`, `60.641s`, `61.118s`), `1x python3 -I -O -B` (`60.803s`), and `1x python3 -I -B -W error` (`60.108s`) all passed **`11/11` tests `OK`**, `PYCACHE=0`.
- **Single-Path `aletheia audit-check --safety-scan`:**
  - All `15/15` target files passed individual `python3 -B -m aletheia audit-check <PATH> --safety-scan --json` (`passed: True`, `safety_findings_count: 0`, `leak_count: 0`, `pycache_count: 0`), plus `--scripts scratch/reality_waveb_probe/verify_waveb_operator.py --safety-scan --strict-unseeded --json` passed cleanly on both `REALITY_SPELUNKING_WAVEB_DEC05.md` and `STAGE1_RECEIPT.md` (`r4=1/1`, `unseeded=0`, `safety=0`).
- **Live Host Reproducers, Paired Sensitivity & Negative Controls (`python3 -B`):**
  1. **`T8` (`R10`) Exact `15`-Seed Audit + Refutation of Panel A `P2-1` Jensen Suspicions:**
     - Verified `2^8 = 256` `eval_antagonistic_bcr_q` ceiling `max_g min_m a_m(g) == 3` and specialists `(9,0,0)/(0,9,0)/(0,0,9)`.
     - Executed all `7` arms across seeds `200..214` (`N=6`, `36` full gens, `0` aborts, `648` evals): `gc_fdc_consumable` **`13/15`** (`131/15 = 8.7333`, `[1,1,1,1,1,1,0,1,1,1,1,0,1,1,1]`) vs `noncons_global_oracle_coverage_max` **`12/15`** (`43/5 = 8.6000`, `[1,0,1,1,1,1,0,1,1,0,1,1,1,1,1]`, paired concordance `both=11, gc_only=2, ora_only=1`) vs `dz1_single_mut_fdc` **`0/15`** (`mean_breadth = 7`), `dz2_noncons_local_sum` **`0/15`** (`mean_breadth = 12/5 = 2.4000`, every seed had `ep1 == ep2`: `12x (9,3,3)`, `3x (9,0,0)` — **refuting Panel A `P2-1`'s Jensen inequality suspicion on `12/5`**), `dz2_noncons_local_max` **`0/15`** (`mean_breadth = 0`), `es2_pop_n6_local` **`0/15`** (`mean_breadth = 9/5 = 1.8000`), and `cocktail_full_36g` **`0/15`** (`mean_breadth = 8/3 = 2.6667`).
  2. **`T8` `60`-Seed Out-of-Sample (`1000..1059`), Uniform-Pool (`10:10:10`) & Decoupled-RNG Ablations:**
     - **Out-of-sample `60` seeds (`1000..1059`):** `gc_fdc_consumable` **`54/60` (`90.0%`, mean `8.800`)** vs `noncons_global_oracle_coverage_max` **`50/60` (`83.3%`, mean `8.667`; `both=47, gc_only=7, ora_only=3`)** vs `dz1` `0/60` (`7.000`), `dz2_local_sum` `0/60` (`2.350`), `dz2_local_max` `2/60` (`0.417`), `es2_pop_n6` `1/60` (`2.450`), `cocktail_full_36g` `0/60` (`2.600`).
     - **Uniform `[10,10,10]` pools (`15` seeds):** `fdc=12/15`, `oracle=11/15`, `local_sum=2/15`.
     - **Decoupled parent RNG (`es2_pop_n6_local` with `r_parent=7700+offset`, `r_mut=4200+offset`):** `1/15` wins (`<= 1/5`, confirming zero dependence on `r_mut` desync).
  3. **`T4`, `DAG`, `PREREG`, `AST`, and `BraidIndex` Cross-Checks:**
     - `T4` disjoint-cycle trace verified directly from `physarum_solve_exact_q`: `mass_0 = 9`, `mass_1 = 7`, `mass_16 = 26333076979/1000000000` (`26.333076979 > 20`).
     - `DAG` verified programmatically: `47` nodes (`18` repos = `11` permissive + `1` `CC-BY-4.0` + `6` quarantined; `29` non-repo portals = `20` papers + `9` datasets), `0` missing `canonical_url_sha256` / `immutable_anchor` / `license_basis` (`bad_url_sha=[]`, `bad_basis=[]`, `missing_anchor=[]`).
     - `PREREG` `r1..r4` archive SHA-256 chain (`b98b11446817`, `1860f804fbe5`, `4eaabadd770f`, `2bcc118b8ef3`) matches both top-level keys and `amendment_ledger[0..3]`.
     - `audit_source_ast` negative probes rejected all `5/5` violations (`import numpy`, `from subprocess import run`, `getattr`, `isinstance`, `math.sin`) with `ERR_AST_PURITY_VIOLATION`.
     - `tools/braid_matcher.py` read-only (`89 -> 95`): `6/6` `validate_operator_card_v2` PASS, `pairwise: 328->328`, `triplewise: 484->484`, `2hop: 689->689`, `3hop: 1319->1319`, `firewall: 20->20`, `unresolved_locks: 49->54`, `resurrectable: 58->58`, `permanently_blocked: 5->5`, `unresolved_open_walls: 44->56`.

---

## 2. Blinded Multi-Arch External Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Invocation & Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| `hermes` **(Panel A)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480` (`route=PASS h4=PASS`), `331.1s`, `rc=0`, `16,660 B`, `homing=ORBITING p_fail=0.16 score=+0.68` | **`REVISE_STAGE1`** (`P0: 0 \| P1: 1 \| P2: 7`) | **Confirmed `11/11` R2 closures (`P0-1`, `P1-1`, `P2-1..9`) & `0` regressions.** Downgraded `P1-1` -> **`P2-1`** (docs scope `"matches/rivals"`, both prereg floors pass, OOS `54/60` vs `50/60`); confirmed `P2-2..P2-7` (`P2-3..P2-8`); **refuted `P2-1` Jensen worry on `12/5`** (`ep1==ep2` exact, keeping unemitted-JSON `P2-2`); scoped `INTERPOSE` `gate_status` (`P2-9`). |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, `--max-turns 48`, `route=PASS h4=PASS`), `93.7s`, `rc=0`, `4` assistant turns, `19` RO `file_system.read_file` / `1` denied `file_system.bash` (`0` exec/write), `264,562 B` JSON, `homing=ORBITING p_fail=0.16 score=+0.68` | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 0`) | **Confirmed `11/11` R2 closures (`P0-1`, `P1-1`, `P2-1..9`) & `0` regressions;** flagged 2 informational notes on `es2`/`dz2` shared selector & `cocktail` `r_env` (`P2-4, P2-9`). |
| **Host Council** | CPU + Python `3.14` | `5x -I`, `5x` `11/11` unittest, `15/15` `audit-check --safety-scan`, `BraidIndex`, `60`-seed OOS `T8`, `AST` negative tests (`SNAP_GONE=1`) | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 9`) | **Certified ALL R2 `P0-1`, `P1-1`, and `9/9 P2` closures `CLOSED` (`0` blocking defects).** |

Verbatim panel critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_REALITY_WAVEB_R3_CRITIQUES.md` (`339` lines, `23,846 B`, `sha256:9185919253995d62db349e544944647076893ac7538a50b86fa87e2cf04cc369`).

---

## 3. R2 Closure Verification Matrix (`1 P0 + 1 P1 + 9 P2`) — `11/11 CLOSED`

- **`P0-1` (`T8` / `R10` Fair Matched-Budget Separation) — `CLOSED`:** Hard guard (`verify:2538-2542`) enforces `N=6`, `36` gens, `648` evals; all `7` arms run `36` full gens (`min_generations_executed=36`, `0` early aborts) and `648` measured evals (`:2602, 2640`); `N=1` ES (`max_min=3 < 8`) and gen-1 cocktail (`min >= 4`) eliminated; `KG8` (`:3136-3147`) and `test_waveb_operator.py:164-175` verify `13/15` vs `4/5` (`12/15`) vs `0/15` (`dz1`, `local_sum`, `local_max`, `es2`, `cocktail`).
- **`P1-1` (`T8` / `R10` Non-Consumable Global-Oracle Comparator & Leakage Check) — `CLOSED`:** `select_nonconsumable_global_oracle_coverage_max_q` (`:2463-2487`) wired directly into `T8` (`:2606-2607`); `select_light_zone_fdc_depletion_q` (`:2438-2460`) maintains zero cross-clone coverage `cov[]` state, only local remaining pools `rem[m]`; `CARDS:132,145`, `DEC05:55-60`, `ATLAS:24,42`, and `PREREG:37` accurately scope local consumable FDC as matching/rivaling centralized global coverage without cross-clone coverage bookkeeping.
- **`P2-1..P2-9` — `9/9 CLOSED`:**
  - `P2-1`: `T4` emits `9` / `7` / `26333076979/1000000000` (`:1918-1938`, gated in `KG4 :3111-3114`, tested `test:183-185`, synced `ATLAS:26`/`DEC05:101`/`CARDS:260`).
  - `P2-2`: Module docstring `:3-46` and `:2616` synced to `<= 32` / `<= 112` bits, `36` gens, `648` evals.
  - `P2-3`: `DAG` (`18` repos [`11+1+6`] + `29` portals [`20+9`] = `47`) synced across `DAG`, `ATLAS:7,52`, `DEC05:6`.
  - `P2-4`: `PREREG:37` `"22/22"` matches `22` `required_r5_controls`; `STAGE1_RECEIPT.md:14` (`verify:3285`) prints `"across all 15 seeds"`.
  - `P2-5`: `T4`/`T9` return raw booleans to `KG4`/`KG9`; negative failure-reachability unit tests pass (`test:187-221`).
  - `P2-6`: `DEC05:88`, `ATLAS:27`, `CARDS:297`, `PREREG:37`, `STAGE1_RECEIPT.md:12` distinguish `10-step Murray fixed-point loop update` (`0.9488`) from spanning tree.
  - `P2-7`: `validate_antigen_pools_q` (`:2431-2435`) replaces discarded call; `audit_source_ast` (`:91-145, 3009-3057`) enforces `ALLOWED_STDLIB_IMPORTS`, forbids `getattr`/`isinstance`, restricts `math`/`os`/`sys` attrs, and uses `type(node) is ...` (`0` violations).
  - `P2-8`: `PREREG_R4_PRE_R2_AUDIT.json` archived; `PREREG:5-10` distinguishes pre-rebuild `r1` vs post-R2 3-family outcomes; `validate_prereg_structure` (`:484-496`) verifies `r1..r4` SHA-256 chain (`R5_PREREG_LEDGER_SHA256_MISMATCH`).
  - `P2-9`: `REALITY_WAVEB_DAG.json` carries `47/47` `license_basis`, `spdx_id` (`NONE_PORTAL_TERMS`), `canonical_url_sha256`, `immutable_anchor`; `DEC05:116-117`, `ATLAS:53`, `CARDS:339` clarify `match_all` (`49->54`) vs `resurrect_kills` (`44->56`).

---

## 4. Non-Blocking `P2` Observations (`P0: 0 | P1: 0 | P2: 9`)

1. **`P2-1` (Downgraded from Panel A `P1-1` — Differential Gate & Comparator Wording):** `PREREG.json:135-136` floors (`12/15` local vs `10/15` oracle) do not enforce an explicit `gc - oracle` differential key in `KG8`, `PREREG.json:32` embeds observed `13/15` vs `12/15` in the `r5` ledger note, and `RECEIPT:36,44` / `DEC05:57` call the greedy comparator `"Ceiling"` / `"Separation Theorem ... proving"`. Future Stage-2 preregistrations should emit paired win vectors, enforce a differential bound, and refer to `noncons_global_oracle_coverage_max` as `"greedy global coverage comparator"`.
2. **`P2-2` (`STAGE1_VERDICT.json` Arm Mean Breadths):** `VERDICT:139-157` emits `mean_breadth_q` for `3/7` arms (`gc`, `oracle`, `cocktail`) while `RECEIPT:37-40` prints `7`, `12/5`, `0`, `9/5` for the other `4` arms (all confirmed exact on host, refuting Panel A's Jensen-gap concern on `12/5`).
3. **`P2-3` (`select_light_zone_fdc_depletion_q` Shared Vector Wording):** `verify:2447-2459` uses one shared `O(1)` `3`-element `rem[m]` vector and sequential `max(avail, ...)` over `18` candidates (zero cross-clone coverage `cov[]` state, more exact than `"per-clone O(1)"`).
4. **`P2-4` (`T8` RNG Schedule Scope Across `7` Arms):** `5/7` `k in {1,2}` 2-offspring arms share identical `r_mut` draws (`dz1` skips `choice`, `es2` adds `r_mut.randrange(6)`, `cocktail` uses `r_env`); host confirmed decoupled `r_parent` still yields `1/15 <= 1/5` on `es2`.
5. **`P2-5` (`KG8` Echoed Anchor Fields):** `t8["population_size"]` and `t8["matched_eval_budget"]` echo `anc` (`KG8 :3137, 3139`), while `:2640` checks `evals_done != eval_budget` via `require_true` before returning.
6. **`P2-6` (`validate_prereg_structure` Archive Missing Guard & Hex Check):** `:487, 493` uses `if arch_path.exists():` and checks `len(top_sha) != 64` rather than failing closed on missing archives or checking `^[0-9a-f]{64}$`.
7. **`P2-7` (`T3` Rational Approximation & Unemitted Margins):** `q_cbrt_halley(..., iterations=3)` (`:1550`) gives a `10^-9`-bracketed Murray tree, per-seed dissipation margins aren't emitted, and `0/15` vs `15/15` single-cut outage is topological (`2`-edge-connected vs tree).
8. **`P2-8` (`T6` Naming):** `solve_r8_analytical_compartment_equilibrium_q` (`:2117-2137`) is a 220-step 3-DOF symmetry-reduced numerical fixed-point solve (`7.8e-9 <= 1e-7`), not closed-form analytical.
9. **`P2-9` (`INTERPOSE.json` Archive Tags & Shared `es2`/`dz2` Selector):** `INTERPOSE.json` preserves verbatim `"gate_status": "EXACT_OPERATOR_VERIFIED"` on `36` retrieved `track:track-s*` archive nodes (historical RAG metadata, not Wave-B Stage-1 status), and `es2_pop_n6_local`/`dz2_noncons_local_sum` share the same local-sum fitness function (differing in parent sampling).
