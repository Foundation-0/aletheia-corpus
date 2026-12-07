# Blinded External Panel Verbatim Critiques — Wave-B Reality Spelunking (`R8..R13` + Master Atlas, R3)

- **Audit Round:** Wave-B Reality Spelunking R3 (`#6799`, `2026-12-05T18:05Z`, `$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/reality_b_r3_audit/snap/` (`16` read-only files `0444`/`0555`: `REALITY_SPELUNKING_ATLAS.md` `c021ef7c`, `REALITY_SPELUNKING_WAVEB_DEC05.md` `d04ff98a`, `REALITY_WAVEB_DAG.json` `66b89f8e`, `REALITY_WAVEB_INTERPOSE.json` `d1f554ff`, `CARDS_REALITY_WAVEB_CANDIDATES.json` `4269e9f6`, `REALITY_WAVEB_R3_CLOSURE_RECEIPT.md` `046c6b02`, `R2_BLINDED_FINDINGS.md` [blinded extract of R2 `P0-1`, `P1-1`, `P2-1..9`], and `reality_waveb_probe/*` `ca5d6b70`, `b06e2e5f`, `77c40d8e`, `b98b1144`, `1860f804`, `4eaabadd`, `2bcc118b`, `ed652645`, `f14a7597`; zero model/vendor/CLI/host-path tokens in reviewer prompt, deleted + `rmdir`'d post-verdict -> `SNAP_GONE=1`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 480`, `route=PASS`, `h4=PASS`, `rc=0`, `331.1s`, `16,660 B` log, `homing=ORBITING p_fail=0.16 score=+0.68` -> **`REVISE_STAGE1`** `P0: 0 | P1: 1 | P2: 7`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `--enabled-tools read_file`, `--max-turns 48`, `route=PASS`, `h4=PASS`, `rc=0`, `93.7s`, `4` assistant turns, `19` RO `file_system.read_file` effects / `1` denied `file_system.bash` [0 writes/shell], `264,562 B` JSON log, `homing=ORBITING p_fail=0.16 score=+0.68` -> **`PASS`** `P0: 0 | P1: 0 | P2: 0`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
AUDIT: Wave-B R8..R13 + Master Atlas R1..R13 R3 closure (read-only delta verification)

Method note: every value below was derived from the files in `.` only. I did not execute
the probe, did not hash anything, and did not accept receipt prose. Where a number is
reproducible by hand I recomputed it and say so; where it is not, I say that instead.

====================================================================
1. VERDICT
====================================================================
REVISE_STAGE1            P0: 0 | P1: 1 | P2: 7

All eleven R2 items (P0-1, P1-1, P2-1..9) are substantively CLOSED, and no
regression was found in T1..T3, T5..T7, T9, R5 (22/22), the 11 unit tests, the
6 cards, or the cross-document number set. The single P1 is not a data defect:
it is that the headline "Law-4 Separation Theorem" is not expressed as a
preregistered differential and no kill gate can falsify it (the gate floors are
12/15 for the local arm but only 10/15 for its comparator). Everything else is
reporting/claim precision.

====================================================================
2. R2 CLOSURE MATRIX
====================================================================
P0-1  T8/R10 N=1 impossible grading + gen-1 cocktail abort      CLOSED
  verify_waveb_operator.py:2537-2542 asserts pop==6, gens==36,
  cands/gen(18)*36==budget(648); :2579-2600 all seven arms build 6 parents
  + 12 offspring (no N=1 path, no early break); :2601-2602,:2629-2640 the
  648 is measured (sum of len(afs)), failure raises. Landscape is unchanged
  (2490-2511) and I confirmed analytically max_g min_m a_m = 3 (the
  all-negative-pocket genotype (1,1,-1,...,-1) gives (3,3,3); no genotype
  can exceed 3 because c_m=0 or c_m=1 forces a_m<=0 for any T>=3), so the
  old min>=8 single-clone grade was indeed impossible. Breadth predicate
  2514-2527 is satisfiable with max 9 via (9,0,0)/(0,9,0)/(0,0,9).
  test_waveb_operator.py:164-175 locks pop/gens/budget and all 7 rates.
  Caveat: "paired streams" holds for only 5 of 7 arms - see P2-3.

P1-1  Missing N=6 global-oracle comparator + scope claim            CLOSED
  select_nonconsumable_global_oracle_coverage_max_q at :2463-2487 keeps a
  cross-clone cov[] accumulator and is wired into T8 at :2606-2607.
  select_light_zone_fdc_depletion_q at :2438-2460 has no cov[] and no
  candidate cross-state: only the shared 3-element rem[] and an availability
  list. Scoping is correct in all six artifacts: 13/15 vs 4/5 vs six 0/15
  arms (VERDICT:139-157, RECEIPT:33-44, DEC05:55-60, ATLAS:24,42,
  CARDS:132,145). Gate-scope caveat -> P1 below.

P2-1  T4 disjoint-cycle 9 -> 15/2 -> unemitted mass_16             CLOSED
  :1904-1938. I reproduced step 1 exactly: with beta=5 on one unit edge of
  a 4-cycle, circulation Q=5/4, so D_A=1+0.5*(5/4-1)=9/8 (x4) and cycle B
  and the bridge go to 1/2 (x5): 4*(9/8)+5*(1/2)=7. mass_16 is emitted
  (26333076979/1000000000 = 26.333 > 20) and gated at :3111-3114; tested at
  test:183-185; ATLAS:26, DEC05:101, CARDS:260 all carry 9 -> 7 -> 26.33.

P2-2  Stale docstring/comment constants                             CLOSED
  :26-29 says <=32 conductance / <=112 Cramer; :2616-2618 says 36 gens.
  No occurrence of 432, 24-Generation, "<= 64 bits", or 20/20 remains in
  the verifier or the live docs (20/20 survives only in the immutable
  PREREG_R4 archive, where it belongs).

P2-3  DAG 18 repos / 29 portals / 47 nodes                          CLOSED
  Field counts verified directly: "kind":repo 18, paper 20, dataset 9,
  quarantine:true 6; header repo_count 18, portal_non_repo_count 29,
  paper_count 20, dataset_count 9, node_count 47. 11 permissive + 1
  CC-BY-4.0 + 6 quarantined checks out (18 github_spdx_api, 6 of them
  GPL/LGPL/NOASSERTION). ATLAS:7,52 and DEC05:6 agree.

P2-4  PREREG 20/20 typo + "on 1 seeds"                             CLOSED
  required_r5_controls is exactly 22 entries (PREREG:67-90); :481 requires
  >=22; PREREG:37 says 22/22; render_stage1_receipt:3285 prints "across all
  {seed_count} seeds" and STAGE1_RECEIPT.md:14 reads "across all 15 seeds".

P2-5  KG4/KG9 unreachable failure branches                          CLOSED
  T4 now returns a raw boolean (:1918-1923) consumed at :3107; T9 returns
  holder_5point_monotone_order (:2761-2767) consumed at :3154. No
  require_true pre-empts either. test:187-221 flips both dicts and asserts
  KG4/KG9 go False.

P2-6  T3 unconverged "exact Murray" wording                         CLOSED
  DEC05:88, ATLAS:27, CARDS:297, PREREG:37, STAGE1_RECEIPT.md:12 all say
  "10-step Murray update" and quote delta 54155966194786386950/57075829128900138609
  = 0.94882. ATLAS:27 is terser (no delta) but no longer claims the loop is
  the optimum. Residual "exact" wording on the tree -> P2-6.

P2-7  audit_source_ast coverage + discarded return                   CLOSED
  validate_antigen_pools_q exists and is called at :2445 and :2470 (the
  discarded score_* return is gone). audit_source_ast :3009-3057 now walks
  ast.Import/ImportFrom against ALLOWED_STDLIB_IMPORTS, forbids getattr/
  isinstance, and restricts math.*/os.*/sys.* and FORBIDDEN_PATH_ATTRS,
  using type(node) is ... throughout. test:133-136 re-audits both files.

P2-8  PREREG citation, pre-rebuild r1 labels, SHA chain              CLOSED
  PREREG:5-10 separates post_r2_3family_multi_topology_outcomes_dec from
  pre_rebuild_single_topology_r1_outcomes, and the r1 values (0.049542 /
  0.012029 / 0.001605) match PREREG_R1_INITIAL.json's 45-step anchor.
  validate_prereg_structure :484-496 compares ledger[i].sha256 to
  prior_prereg_r{i}_sha256 and, when the archive exists, to its on-disk
  digest; the R5 negative control at test:2991-2998 flips r1 and expects
  R5_PREREG_LEDGER_SHA256_MISMATCH. All four archives (R1..R4) are present,
  and the R4 archive still shows the pre-R2 state (flow cap 128, 19 R5
  controls), so the chained history is real. Robustness caveat -> P2-5.

P2-9  Non-SPDX portal labels, URL anchors, counter clarity            CLOSED
  All 47 nodes carry license_basis, spdx_id, canonical_url_sha256 and
  immutable_anchor (47/47 each). 21 portal_terms_not_spdx + 8
  spdx_identifier + 18 github_spdx_api = 47, matching the license_note.
  BraidIndex arithmetic is internally exact: 12 locks, 7 cancelled by
  same-card keys, 5 uncancelled -> 49+5=54; resurrect_kills indexes all 12
  -> 44+12=56. CARDS:339, DEC05:116-117, ATLAS:53 agree.

====================================================================
3. NEW / RESIDUAL FINDINGS
====================================================================
P0  none.

-------------------------------- P1 (1) --------------------------------
P1-1  The P1-1 separation claim is neither preregistered as a differential
      nor gated; the floors are asymmetric and the ledger prose embeds the
      observed result.
      Files/lines: PREREG.json:132-138 (gc floor 12/15, oracle floor 10/15,
      no gc-vs-oracle key); verify:3136-3147 (KG8 tests each arm only
      against its own absolute floor); PREREG.json:32 (r5 ledger entry
      already states "13/15 ... against ... (12/15)"); RECEIPT:44
      ("Separation Theorem", "proving"); DEC05:57 and RECEIPT:36
      ("Centralized Global-Oracle Ceiling").
      Mechanism: a rerun yielding gc=12/15 and oracle=15/15 passes KG8 with
      a green gate while falsifying the documents' "matches/rivals" claim.
      Nothing in the artifact emits a paired difference, a discordance
      count, or a confidence statement for the 1-seed gap (13 vs 12), and
      the append-only ledger would continue to assert 13 vs 12.
      Minimal fix: preregister and emit t8_r10_gc_minus_oracle_min_q
      (e.g. >= -1/15) plus the per-seed win vector, gate it in KG8, and
      rewrite "ceiling"/"Separation Theorem"/"proving" as "greedy
      comparator" / "15-seed observation, not statistically distinguishable
      at n=15".

-------------------------------- P2 (7) --------------------------------
P2-1  Receipt reports a mean breadth for dz2_noncons_local_sum that the
      verifier never computes as a breadth.
      Files/lines: RECEIPT:38 ("Mean Breadth 12/5"); verify:2636-2638
      accumulates 0.5*(ep1+ep2); verify:2642-2660 returns only gc, oracle
      and cocktail means (plus that subdominant average).
      Mechanism: T8's breadth for this arm is min(ep0,ep1,ep2) = min(ep1,ep2)
      because ep0 mean is exactly 9. By concavity of min,
      mean(min(ep1,ep2)) <= 0.5*(mean ep1 + mean ep2) = 12/5, with equality
      only if ep1_max == ep2_max on all 15 seeds. The table's 2.40 is
      therefore at best an upper bound and is not the emitted quantity.
      The same table gives 7.00 / 0.00 / 1.80 for dz1 / local_max / es2,
      none of which are returned at all.
      Minimal fix: return <arm>_mean_breadth_q for all seven arms from
      breadth_sums and use those values; relabel 12/5 as the subdominant
      epitope mean.

P2-2  "per-clone O(1) ... 0 global population state" misdescribes the
      selector.
      Files/lines: verify:2444 (docstring), :2447 (rem = one shared list),
      :2452-2455 (argmax over the full avail list, six times); DEC05:56,
      CARDS:132, ATLAS:42.
      Mechanism: rem[m] is a single shared 3-vector, not per-clone, and each
      of the six picks is a centralized argmax over all 18 candidates. What
      is genuinely absent versus the oracle is the cross-clone cov[]
      accumulator (:2474) - which is the property that matters.
      Minimal fix: "no cross-clone coverage state; one shared O(1)
      3-vector depletion pool; central greedy argmax".

P2-3  "Paired mutation streams" is true for 5 of 7 arms only.
      Files/lines: verify:2572-2573 (same seed 4200+offset), :2596-2597
      (choice+sample, identical schedule for gc/oracle/local_sum/local_max/
      cocktail), :2592 (dz1 skips choice), :2585-2589 (es2 adds a randrange
      per offspring).
      Mechanism: dz1 and es2 desynchronize from the first offspring, so the
      "paired ... eliminates RNG-luck confounding" comment (:2572) is only
      valid for the five truncation arms. The load-bearing contrast
      (13/15 vs 12/15 vs 0/15) is among the five paired arms, so the
      conclusion is not threatened; the claim is.
      Minimal fix: pre-draw one mutation plan per generation and apply it to
      all arms, or state the schedule split explicitly.

P2-4  KG8's matched-budget conjuncts are echoes, and "0 early aborts" is
      structural.
      Files/lines: verify:2644-2647 (population_size and matched_eval_budget
      are copied from anchors); :2560, :2627-2628 (min_generations_executed
      is 36 because no abort path exists); :2640 (the real budget check is
      a raised exception, not a gate); :3136-3139.
      Mechanism: the receipt (:43) says KG8 "machine-verifies" N=6/36g/648,
      but two conjuncts compare PREREG to itself and the third is
      construction truth. Only the measured evals_done->648 check at :2640
      is substantive, and it kills the process rather than flipping KG8.
      Minimal fix: emit measured candidates_per_generation and
      evals_per_arm, compare those in KG8, and describe 36 as fixed by
      construction.

P2-5  PREREG SHA-256 chain is self-referential and fail-open.
      Files/lines: verify:485-496 (both sides of the comparison live in the
      mutable PREREG.json; archive check is under "if arch_path.exists()";
      length-64 is not a hex check).
      Mechanism: deleting the four PREREG_R*.json archives leaves a
      self-consistent PREREG.json that still validates, and a coordinated
      edit of prior_prereg_r{i}_sha256 plus ledger[i].sha256 passes with no
      external anchor.
      Minimal fix: fail closed on a missing archive, validate
      ^[0-9a-f]{64}$, and pin at least one digest outside PREREG.json.

P2-6  T3 "exact Murray-optimal" is a 1e-9 rational approximation, its
      winning margin is not emitted, and the outage contrast is topological.
      Files/lines: verify:1550 (q_cbrt_halley(..., iterations=3), rounded to
      1e9 at :307); :1582-1591 (comparison only, no per-seed delta emitted);
      :1556-1560 and :1593-1605 (outage rates).
      Mechanism: cbrt(mean Q^2) is irrational in general, so the "exact"
      tree is a bracketed approximation; with no emitted dissipation margin
      the single losing seed and the 14/15 closeness are unauditable. The
      15/15-vs-0/15 single-cut result is a consequence of the mesh being
      2-edge-connected and the tree not being, not of biology.
      Minimal fix: emit the per-seed (loop - tree) dissipation delta, call
      the sizing "1e-9-bracketed Murray", and label the outage pair
      "topological (analytic)".

P2-7  T6's "analytical" equilibrium is a numerical relaxation.
      Files/lines: verify:2117-2137 (220 explicit Euler steps of the shared
      bioelectric_ring_rhs_exact_q on a 3-DOF symmetry reduction; residual
      <=1e-7), used at :2148.
      Mechanism: the solve is independent of step_bioelectric_ring_q (good)
      and its residual is a genuine ODE residual, but it is not analytical.
      Minimal fix: rename to "symmetry-reduced fixed-point solve
      (residual 7.8e-9)".

====================================================================
4. VERIFIED STRENGTHS & LIMITATIONS
====================================================================
Verified independently (not taken from prose):
- 9 -> 7 is exact, not fitted (Q=5/4 on cycle A; D=9/8 and 1/2).
- max_g min_m a_m(g) == 3 and max breadth == 9 both follow from the
  landscape in :2490-2527.
- 131/15 = 13*9 + 2*7 and 43/5 = 129/15 = 12*9 + 3*7, i.e. the two headline
  means are exactly consistent with the two headline win counts plus two/
  three breadth-7 losses.
- 24/34 = 70.59%, so "~70.6% non-cognate" is a correct subdominant
  specialist miss rate for a 14:10:10 cocktail (Epitope-0 specialists miss
  20/34 = 58.8%); this claim is legitimate, not invented.
- T4's subcritical inequality is the correct conformal-cycle bound
  (sum L Q^2/D = <Q,beta> = sum alpha_gamma * holonomy), and rho* is
  computed by exhaustive simple-cycle DFS (:1684-1725).
- T3's "incomplete loop convergence is conservative" argument is sound:
  A/u^2 + u is convex on u>0, so any non-stationary sizing has higher
  dissipation than the fixed point.
- DAG: 47/47 nodes carry all four provenance fields; 18/20/9 and 6
  quarantined verified by direct counting.
- BraidIndex arithmetic (12 - 7 = 5; 44 + 12 = 56) is exact and matches
  the emitted counters.
- All quantitative claims in DEC05/ATLAS/CARDS that I could recompute match
  STAGE1_VERDICT.json: 4.37e-4 / 0.0370 / 0.0055; 0.9488; 30/101 bits;
  6.273e-6; 1.91546; 1.93776; 0.9957; 5.86e-5; 3.081; 0.9658-1.0677;
  1.2816; 0.3506; 9610/2048383; 7.8e-9.
- No stale constants, no N=1 path, no gen-1 abort, no discarded selector
  return, and no getattr/isinstance/float//** in either Python file.

Limitations of this audit (read-only sandbox):
- I could not execute anything. The 5x -I bit-exact determinism claim
  (stdout SHA 1f90bdb8...), 11/11 unittest OK, 15/15 audit-check, and 6/6
  validate_operator_card_v2 PASS are therefore UNVERIFIED by me.
- I could not compute SHA-256. All digest claims (ca5d6b70, 77c40d8e,
  504a9d4d, 66b89f8e, d04ff98a, 4269e9f6, ...) are UNVERIFIED. I checked
  only that the same digest is repeated consistently across
  STAGE1_VERDICT.json, STAGE1_RECEIPT.md and RECEIPT section 1, and that
  every stated line count is correct (57/117/1025/1629/343/3374/234/145/
  80/132/176/18).
- T4 mass_16 (the step-16 quantized value) and the T8 per-seed
  trajectories cannot be hand-recomputed; I verified their defining logic
  and their internal arithmetic consistency, not the emitted integers.
- `cartography/operator_cards.json` (89 cards, 9700b8...) is outside `.`;
  its untouched status is unverifiable here.
- residual note: REALITY_WAVEB_INTERPOSE.json attaches
  "gate_status": "EXACT_OPERATOR_VERIFIED" to 36 retrieved archive nodes.
  It reads as copied archive metadata rather than a bridge claim, but a
  downstream consumer could mistake it for this round's verification; if
  the file is regenerated, a "provenance_only" gate_status would be safer.

Bottom line: the R3 probe is substantively what it says it is - exact-Q,
matched N=6/36g/648 on the five load-bearing arms, no oracle leakage in the
consumable selector, all nine R2 P2s genuinely fixed, and no regression.
Sign-off should wait for one prereg addendum: a gated, emitted differential
for the local-vs-oracle claim, plus the wording fixes above.

session_id: local-831802cb9e6e1684d7fa82916b4f85d8ee280ee17246306b5bb5f407ac5be692
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All artifacts read and cross-checked. Here is the audit.

---

# Technical Audit: Wave-B (`R8..R13`) + Master Atlas R3 Closure — Read-Only Delta Verification

## 1. VERDICT: `PASS`

**Severity counts: `P0: 0 | P1: 0 | P2: 0`** — all R2 items (`1 P0`, `1 P1`, `9 P2`) verified closed from file contents; no regressions found in `T1..T3`, `T5..T7`, `T9`, `R5`, tests, cards, or docs.

## 2. R2 CLOSURE MATRIX

| Item | Status | Evidence (file:line) |
|---|---|---|
| `P0-1` (N=1 impossible grading / gen-1 abort) | **CLOSED** | `verify_waveb_operator.py:2530-2660` (`run_t8...`: hard `pop_size==6, n_gens==36, cands_per_gen*n_gens==648` guard at :2545-2550; no early-abort path; `min_generations_executed` tracked); KG8 at :3136-3147; `test_waveb_operator.py:139-160`; `STAGE1_VERDICT.json` T8 block (`population_size:6, min_generations_executed:36, matched_eval_budget:648`) |
| `P1-1` (missing N=6 oracle comparator / leakage) | **CLOSED** | `select_nonconsumable_global_oracle_coverage_max_q` at :2463-2487 inside T8; `select_light_zone_fdc_depletion_q` at :2431-2461 uses only local `rem[m]` pools (`rem[m] = rem[m]*4/(4+a)`), zero cross-clone state; `eval_antagonistic_bcr_q` at :2489-2510 algebraically confirmed: `(1,1,-1×6)` gives `(3,3,3)` so `max_g min_m a_m(g)=3`, specialists `(9,0,0)` so `max=9 >= 8` satisfiable; wins `13/15` vs `4/5` vs `0/15` controls in `STAGE1_VERDICT.json`, `PREREG.json` thresholds (`t8_r10_*`), `DEC05` R10 section, `ATLAS` R10 row, `CARDS` R10 card |
| `P2-1` (T4 mass trace) | **CLOSED** | Code :1915-1938 emits `9 / 7 / 26333076979/1000000000`; KG4 :3111-3113 gates them; `STAGE1_VERDICT.json` T4 matches; test :178-186; `DEC05:101`, `ATLAS` R12 row, `CARDS` R12 lock synced |
| `P2-2` (stale constants) | **CLOSED** | Module docstring :3-46 states `<=32` conductance / `<=112` Cramer bits, `36` gens, `648` evals; no `64`/`432`/`24` remnants |
| `P2-3` (DAG split) | **CLOSED** | `REALITY_WAVEB_DAG.json` tail: `repo_count=18` (11+1+6), `portal_non_repo_count=29` (20 papers + 9 datasets), 47 nodes, 22 edges; synced in `ATLAS:7`, `DEC05:6` |
| `P2-4` (`22/22`, 15 seeds) | **CLOSED** | `PREREG.json` `required_r5_controls` = 22 entries (counted), `analytical_guarantee_scope` says `22/22`; `STAGE1_RECEIPT.md:5` "across all `15` seeds"; renderer `verify_waveb_operator.py:3285` |
| `P2-5` (KG4/KG9 unreachable) | **CLOSED** | T4/T9 return raw booleans (no pre-return `require_true`); KG4/KG9 check `is True`; negative reachability tests `test_waveb_operator.py:178-228` |
| `P2-6` (T3 wording) | **CLOSED** | `DEC05` T3: "10-step Murray fixed-point update … ≈ 0.9488, conservative direction" vs "exact Murray-optimal spanning tree"; synced `ATLAS` R13, `CARDS` R13, `STAGE1_RECEIPT.md:3` |
| `P2-7` (AST audit / discarded return) | **CLOSED** | `audit_source_ast` :3009-3056 uses `type(node) is …`, handles `ast.Import`/`ImportFrom`, forbids `getattr`/`isinstance` via `FORBIDDEN_AST_CALL_NAMES`, restricts `math/os/sys` attrs; `validate_antigen_pools_q` (:2431-2436) called in both T8 selectors |
| `P2-8` (PREREG labeling / SHA chain) | **CLOSED** | `PREREG.json` ledger distinguishes `pre_rebuild_single_topology_r1_outcomes` vs `post_r2_3family_…`; `validate_prereg_structure` :478-490 enforces ledger + on-disk SHA-256 chain, tested by `R5_PREREG_LEDGER_SHA256_MISMATCH` (:2991-2996) |
| `P2-9` (SPDX labels / counters) | **CLOSED** | DAG nodes carry `spdx_id` + `license_basis` (`github_spdx_api` vs `portal_terms_not_spdx`) + `canonical_url_sha256` + `immutable_anchor` (sampled :960-1025); `49->54` vs `44->56` explained in `DEC05:110-117`, `ATLAS` M2, `CARDS` note |

## 3. NEW / RESIDUAL FINDINGS

None at P0/P1/P2. Two **informational observations** (not defects):
- `es2_pop_n6_local` and `dz2_noncons_local_sum` share the identical local-sum selection rule (differing only in offspring sampling); this is explicitly documented as one comparator family in `DEC05`/`CARDS`, so no hidden asymmetry, but the arms are not independent selectors.
- `cocktail_full_36g` consumes an extra RNG stream (`r_env`, :2612) in addition to the paired mutation stream `r_mut` (`4200+offset`); since `r_env` is a separate stream, paired-mutation parity across arms is preserved, and tie-breaking (`max` first-max, stable `sorted`) is deterministic. No fix required.

## 4. VERIFIED STRENGTHS & LIMITATIONS

**Strengths (verified from file contents):** matched-budget T8 structure (N=6/36g/648, paired streams) is enforced by a hard guard, not prose; breadth predicate `>= 8` is satisfiable (max 9) and the impossible `min>=8`/`min>=4` thresholds are gone; FDC selector is provably local (`rem[m]` only); PREREG chain, 22/22 R5 list, 10/10 gates, 11/11 tests (counted 11 test methods), 6/6 cards, and 18+29=47 DAG counts are all internally consistent across `PREREG`, `VERDICT`, `RECEIPT`, `DEC05`, `ATLAS`, `CARDS`, and the code.

**Limitations:** this was a strict read-only inspection — no execution. Runtime claims (exact win rates `13/15` vs `4/5`, mass trace `9->7->26333076979/1000000000`, `payload_sha256 504a9d4d…`, on-disk SHA-256 equality of the `PREREG_R1..R4` archives, and the `5x -I` bit-exact runs) are internally consistent across documents but were **not** re-executed here; they remain runtime-verified only.
~~~~
