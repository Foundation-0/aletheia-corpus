# Blinded External Panel Verbatim Critiques — Wave-B Reality Spelunking (`R8..R13` + Master Atlas, R2)

- **Audit Round:** Wave-B Reality Spelunking R2 (`#6781`, `2026-12-05T17:23Z`, `$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/reality_b_r2_audit/snap/` (`15` read-only files `0444`/`0555`, `7,115` lines: `REALITY_SPELUNKING_ATLAS.md` `78f6e892`, `REALITY_SPELUNKING_WAVEB_DEC05.md` `fb664863`, `REALITY_WAVEB_DAG.json` `3ad98396`, `REALITY_WAVEB_INTERPOSE.json` `d1f554ff`, `CARDS_REALITY_WAVEB_CANDIDATES.json` `4cea925b`, `REALITY_WAVEB_R2_CLOSURE_RECEIPT.md` `1e2364c2`, `R1_BLINDED_FINDINGS.md` [blinded extract of `AUDIT_REALITY_WAVEB_R1_DEC05.md`], and `reality_waveb_probe/*` `38395b3d`, `dc5494a3`, `2bcc118b`, `4eaabadd`, `b98b1144`, `1860f804`, `aba0ff36`, `544f14a1`; zero model/vendor/CLI/host-path tokens in reviewer prompt, deleted + `rmdir`'d post-verdict -> `SNAP_GONE=1`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540`, `route=PASS`, `h4=PASS`, `rc=0`, `318.9s`, `22,766 B` log, `homing=ORBITING p_fail=0.29 score=+0.42` -> **`REVISE_STAGE1`** `P0: 1 | P1: 1 | P2: 12`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `--enabled-tools read_file`, `--max-turns 48`, `route=PASS`, `h4=PASS`, `rc=0`, `156.5s`, `8` assistant turns, `25` RO `file_system.read_file` effects / `1` denied `file_system.bash` [0 writes/shell], `525,211 B` JSON log, `homing=CONVERGING p_fail=0.15 score=+0.70` -> **`PASS`** `P0: 0 | P1: 0 | P2: 4`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
Read-only audit complete. I read all 16 snapshot files, including the full 3,227-line verifier, the 1,629-line interpose bundle, the 877-line DAG, all cards, both prereg archives, the emitted verdict/receipt, and the test suite. Nothing was executed; all runtime claims below are author-reported, checked for internal consistency and re-derived by hand.

====================================================================
1. VERDICT
====================================================================

Verdict: REVISE_STAGE1

Severity Counts: P0: 1 | P1: 1 | P2: 12

Basis: P0-1/P0-3/P0-4 are genuinely closed and P1-1..P1-10 are substantively closed. But P0-2 (T8/R10 germinal center) was not closed — it was re-opened with a *different* algebraic tautology. Four of the eight T8 arms cannot win by construction, and the headline "36-generation strict cocktail frustration wall" terminates at generation 1 because its survival predicate is unsatisfiable on the landscape's own range. The R2 receipt's claim of "0 constant tautologies" is therefore false, and the T8 evidence table is 50% vacuous.

====================================================================
2. R1 CLOSURE VERIFICATION MATRIX
====================================================================

P0-1  T7/R9 16/25 constant, missing R, forced k2/k1     CLOSED
  Deleted: full-file search finds "16/25" only in R1/receipt, nowhere in verify_waveb_operator.py.
  Real damped Cayley: verify:2175-2204 (_solve_cayley_resolvent_q), 2285-2303 (M=A-gamma*P_v, 15/15 e_damp<e_init).
  Lossless S^T S=I_6: 2207-2215, 2276-2283 (exact Q residual 0).
  Explicit R_odd 4x5, R_odd^T 5x4, H_odd 9x9: 2218-2240; kernel via RREF 516-557; asserted 2312-2316.
  General k2>k1: 2264-2265 (k2=k1+r/3, min ratio 5/4); no 25/4 or 5/2 dependence.
  8-site trivial R: 2333-2337; dim ker 0. Tests: test:68-83.
  Thresholds: PREREG:116-120.

P0-2  T8/R10 cocktail constant, max/min ES, LZ isolation  OPEN
  Founder constant removed: 2440-2446 randomizes founders; 2397-2418 antagonistic landscape.
  Matched budget: 2429 (18*36==648). FDC selection: 2373-2394.
  BUT: cocktail viability `min(af)>=4` (2513) is unsatisfiable — max genotype min is 3 (proof in Finding P0-1). ES arms return `min>=8` (2498) — impossible for one clone. noncons_min selects per-clone min (2467) — capped at 3.
  Claims: ATLAS:24, DEC05:55-60, CARDS:145-157, receipt:35.

P0-3  T6/R8 saddle-only lesions                          CLOSED
  Independent 3-DOF solver: verify:2041-2061, calls bioelectric_ring_rhs_exact_q, never step_bioelectric_ring_q; residual gate 1e-7.
  [-1/2,+1/2] core repair vs controls: 2084-2109; deterministic core inversion 2111-2119; sub-border 2121-2129; ectopic 2131-2143; border 2145-2154.
  Emitted: VERDICT:113-125 (1, 1, 0, 0, 4/15, 1.9155, 1.9378).

P0-4  15-seed provenance, cards, atlas sync               CLOSED (with P2 caveats)
  T4 15 multi-topology seeds: verify:1683-1810; T5 15 seeds: 1902-1985; test:143-144 asserts seed_count==15 for all suites.
  VERDICT:62,72,90,102,122,129,143,157 all seed_count 15.
  Stale 35.83/35.7176/31.81/30.84: only in R1/receipt; absent from ATLAS/DEC05.
  "directly unlocks": absent outside R1/receipt; ATLAS:26 says "requires Stage-2 reduction, 0 direct unlock claimed".
  False S102: DEC05:89 "bio_connectome is false"; INTERPOSE R13 block hit=false (INTERPOSE:967-975).

P1-1  T4 log-sum proof + transient contraction           CLOSED
  Proof: DEC05:99-101 (correct: sum_{gamma*} L Q/D = oint beta; |.|<=sum L|Q|/D; d/dt sum L ln D >= (rho*-1)L > 0).
  Live network: verify:1831-1850; gate 1850.
  Caveat: the quoted step-1 value is wrong (Finding P2-1).

P1-2  N1 overstatement                                    CLOSED
  PREREG:30 "zero N1 inflation"; DEC05:93 header; ATLAS:26-27 N0/N2; CARDS:251,305,339.
  Receipt cites PREREG:27 (a revision string), not :30 — citation drift only.

P1-3  hardcoded b/4, 3x3 b=4 leakage                      CLOSED
  Exact DFS: verify:1614-1655. 3x3 b=4: 1811-1829; VERDICT:84 = 0.995656.

P1-4  KG5 accuracy threshold                              CLOSED
  Threshold: PREREG:109; gate verify:2979. Oracle: 1939-1940. Coarse 10^1: 1966-1972.
  Emitted: 1.117e-6 <= 1/500; 15/15 coarse worse (VERDICT:98-99).

P1-5  T9 unsigned proxy, Jensen, alpha bracket            CLOSED
  Signed flux: verify:2554-2573 (Pi=-1/4 tau*Delta u_bar; tau>=0 is a require_true sanity, not an empirical claim).
  Shocks: 2581-2598 (15/15). Five exponents: 2600-2669; PREREG:126-130.
  Caveat: this is estimator calibration on imposed spectra (Finding P2-10 note).

P1-6  PREREG chain + 45->120 rescue                        CLOSED
  Ledger: PREREG:2-29. Horizon trace: verify:1093-1100 (45/80/120 snapshots).
  r1 archive: PREREG_R1_INITIAL.json:14 (physarum_steps 45), :41 (t4 floor 1/20).
  r3 archive: PREREG_R3_PRE_R1_AUDIT.json:17 (120).
  Caveat: validate_prereg_structure (417-430) checks len>=4 only; hashes are not machine-verified.

P1-7  "directly unlocks"                                  CLOSED
  ATLAS:26 reframed; DEC05:7,83; search finds no occurrence.

P1-8  quarantine 2 vs 6                                   CLOSED
  QUARANTINED_REPOS 6 entries: verify:79-86. DAG quarantine true = 6; sop9 list DAG:869-876.
  Count prose is off by one (Finding P2-3).

P1-9  cards cancel only P2 locks                          CLOSED (bookkeeping P2)
  cancels_locks now name P1 mechanism locks: CARDS:14-16,69-71,125-127,180-182,234-236,288-291.
  ev_num formula: CARDS:338 (10+2*n_cancelled); values 12,12,12,12,12,14 consistent.
  Caveat: cancelled locks still emitted with historical_status OPEN (Finding P2-9).

P1-10 T1 one topology / normalized mu only                CLOSED
  3 families: verify:941-1036 (seed%3; topology_family_count 3 at VERDICT:64).
  Both mu=2 arms: 1132-1142; thresholds 1135,1141.

P2-1  T3 10x penalty / uniform tree / fixed loop          CLOSED
  PREREG:44-45; verify:1400-1401, 1470-1484 (Murray tree), 1495-1510 (10 iters + delta).
  New caveat: final delta 0.9488 (Finding P2-6).

P2-2  T6 self-u_eq, missing ungated control               CLOSED
  2041-2061; 2096-2097 (reaction_gain=1 arm).

P2-3  du^2 vs du^6 drift                                  CLOSED
  DEC05:33-34 ^6 and g(2)=3/65; ATLAS:22; verify:2017 q_int_pow(du,6).

P2-4  stale step45 key, ungoverned bounds                 CLOSED
  VERDICT:96-97 new keys; 48 threshold keys validated at 452-509 (parse + int type).

P2-5  seed_count, ev_num, 0/960                           CLOSED
  seed_count in all 9 suites; CARDS:338; "0/960" absent.

P2-6  hardcoded 3/1, vol==vol                             CLOSED
  T5 oracle: 1939; T2 independent volumes 231/512: 1243-1257; verify_matched RHS is a literal.

P2-7  q_from_str / strict JSON errors                     CLOSED
  173-205, 366-383; negative tests test:120-125; R5 control 2861-2865.

P2-8  AST coverage + test scope                           PARTIAL
  R5 16->21: 2689-2884. Negative tests added. But getattr/isinstance/ast.Import still unaudited (2887-2919).

P2-9  T4 floor, T5 256-bit slack                          PARTIAL
  10^12 radix: 1755. But floor assertion is 1e-9 (1767) vs 1e-12 floor; Cramer cap 128 vs observed 101 remains slack (PREREG:108).

P2-10 license strings, snapshot provenance                PARTIAL
  checked_at_utc added to every node; license_basis added. Non-SPDX labels remain (DAG:126,216,335,553,672); no per-URL digest.

====================================================================
3. PER-DOMAIN / PER-SUITE MATRIX
====================================================================

T1 / KG1  PASS   Exact transshipment oracle, 3 families, 45/80/120 trace, both mu=2 arms.
                 120-step dependence is preregistered (PREREG:46) but 45/80 both fail 1/250.
T2 / KG2  PASS   Volumes 231 and 512 re-derive exactly; Young residual 0 (8e^3=27L^3Q^2 at u=Q^(2/3)).
T3 / KG3  PASS   Loop delta 0.9488 ungated; 14/15 vs 13/15 threshold = one-seed margin.
T4 / KG4  PASS   rho* DFS genuine; but d1d0 metric is construction-enforced; two KG4 clauses vacuous.
T5 / KG5  PASS   Bits 30/101, excess 1.117e-6; floor assertion loose.
T6 / KG6  PASS   Basin and walls honest; "analytical" equilibrium shares the simulation RHS.
T7 / KG7  PASS   Clean: exact orthogonality, explicit R/R^T/H, 5/4 ratios, trivial nullity 0.
T8 / KG8  FAIL   KG8 reports true, but 4/8 arms algebraically incapable; cocktail dies at gen 1.
T9 / KG9  PASS   Signed flux correct; sweep is imposed-spectrum calibration; monotone clause vacuous.
PREREG    PASS*  *"20/20" typo; semantic bounds not validated; ledger hashes not checked.
DAG       PASS*  47 nodes, 22 edges, 18 repos, 6 quarantined all verified; prose split off by one.
Interpose PASS   Untouched (sha unchanged); R13 bio_connectome hit=false.
Cards     PASS*  6/6 CONDITIONAL, ev_num consistent with formula; cancelled locks still OPEN.
Atlas     PASS*  Numbers synced to VERDICT; carries the 15/2 error and the repo-count error.
R5        PASS   21/21 controls, codes and order match required_r5_controls exactly.
AST       PARTIAL asserts/floats/div/pow/bad_calls all 0; getattr/isinstance/Import unaudited.
JSON      PASS   O_NOFOLLOW ancestor walk, O_EXCL temp+replace, dup-key/float/NaN rejection, wrapped decode.
Tests     PASS*  9 test methods by inspection; runtime 9/9 is author-reported (not run here).

====================================================================
4. FINDINGS
====================================================================

P0-1  T8/R10: the 36-generation "strict cocktail frustration wall" is unsatisfiable at generation 1; four of eight arms are algebraically preordained to 0/15.

Proof. On eval_antagonistic_bcr_q (verify:2397-2418) let total = p0+p1+p2 positive pocket bits, stem in {3,1,-2}, pocket in {6,5/2,0}. For any genotype:
  - total = 0: a_m = stem <= 3.
  - total >= 1 and some p_m = 0: a_m = stem - 3*total <= 3 - 3 = 0.
  - all p_m >= 1: enumerate p in {1,2}^3 — (1,1,1)->0, (2,1,1)->0, (2,2,1)->0, (2,2,2)->0.
Hence max_g min_m a_m(g) = 3, attained only by the stem-only (3,3,3) clone.
Therefore:
  - verify:2513 `viable = [c for c in cands_ck if min(eval(c)) >= 4]` is empty on the first pass for every seed -> `survived=False`, `break` at gen 1. The reported `strict_cocktail_survival_rate_q = 0` (VERDICT:144) is a constant, not a 36-generation dynamical result.
  - verify:2498 `min(eval_antagonistic_bcr_q(best)) >= 8` is impossible for a single clone (min<=3) -> es2_min and es2_sum are guaranteed 0/15 regardless of the GC mechanism.
  - verify:2467 `noncons_min` selects by per-clone min (<=3) -> breadth<=3<8 -> guaranteed 0/15.
So 4 of 8 arms carry no information, and the "Wang-Kardak-Chakraborty frustration extinction wall" narrative (DEC05:60, ATLAS:24, CARDS:152) is false: extinction is immediate by algebra, not emergent over 36 generations.
Minimal fix: make the cocktail gate a satisfiable population-coverage predicate (e.g. min_m max_{c in pop} a_m(c) >= 4, or per-clone min >= 3), actually run the generations, and delete the three vacuous arms or replace them with coverage-achieving single-clone/population controls. Re-emit VERDICT/ATLAS/DEC05/CARDS.

P1-1  T8: no non-consumable coverage-greedy control; the surviving baselines measure per-clone objectives, not repertoire coverage.

Even after P0-1 is fixed, `noncons_sum` (2464-2465) and `noncons_max` (2469) score each clone independently under 14:10:10 pools. An epitope-0 specialist scores 14*9=126, a generalist (3,3,3) scores 102, an epitope-1 specialist 90; top-6 is therefore forced to epitope-0 specialists and breadth is structurally <=3. The three non-consumable arms are per-clone scalar rules, while the success metric (2473-2478) is population coverage. A non-consumable greedy max-coverage selector (pick the clone that most improves the least-covered epitope) would reach (9,9,9) with no antigen depletion, which would falsify the necessity claim for KEY_CYCLIC_DZ_LZ_ANTIGEN_DEPLETION_NICHE_SELECTION. That control is absent, so P0-2's "isolate the LZ mechanism" requirement remains unmet.
Minimal fix: add a non-consumable greedy max-coverage population arm at the same 648-eval budget, and re-state the claim as "consumable depletion attains breadth" rather than "is required".

P2-1  T4 total-mass trace is numerically wrong: "9 -> 15/2" should be "9 -> 7".

On the 9-edge disjoint network (verify:1833-1847, beta=5 on edge 0, D=1, h=1/2), div-free flow forces q_A=5/4 on the four cycle-A edges and 0 on cycle B and the bridge (node-0 balance gives Q_bridge=0). Step 1: d_A = 1/2 + (1/2)(5/4) = 9/8, others 1/2; mass_1 = 4*(9/8) + 5*(1/2) = 7, not 7.5. The gate `mass_1 < mass_0` still holds, so this is narrative-only, but it is repeated in verify:1832, DEC05:101, ATLAS:26, CARDS:260, receipt:45.
Fix: replace 15/2 with 7 (and preferably assert the exact value 7 so prose cannot drift again).

P2-2  Verifier header contradicts the receipt's "honest sync".
  verify:39-41 "Matched 432-Eval Budget ... 24-Generation"; verify:27 "Capping ... <= 64 bits"; verify:2500 comment "24-generation". Code is 648/36 (2425-2429) and 32/101 (PREREG:107-108). This is the primary artifact's own docstring, so it is more than cosmetic.
  Fix: update the module docstring and 2500 comment to 648/36 and <=32/<=128.

P2-3  DAG repository/portal split is off by one on both sides.
  Actual: 18 repo nodes (R8 2, R9 3, R10 5, R11 3, R12 4, R13 1), of which 6 quarantined, leaving 11 permissive code repos + 1 CC-BY-4.0 spec (airr). Non-repo nodes: 47-18 = 29.
  Claimed: "12 permissive + 1 CC-BY + 6 quarantined" (=19 repos) and "28 portals" (ATLAS:52, DEC05:6, receipt:52, DAG:118). The two errors cancel to 47, which is why the total looks right.
  Fix: 11 permissive + 1 spec + 6 quarantined + 29 portals.

P2-4  "20/20 R5 controls" typo.
  PREREG:30 says "plus 20/20 domain-valid R5 negative controls"; required_r5_controls has 21 (PREREG:57-79) and VERDICT:49/56 says 21. Fix the prose.

P2-5  Three kill-gate clauses are structurally tautological.
  `require_true(lyapunov_all_seeds_ok ...)` at 1849 and `require_true(transient_drop_then_growth ...)` at 1850 execute before the return, so t4["subcritical_lyapunov_lhs_le_rhs"] and t4["disjoint_cycle_transient_mass_drop_then_amp"] are always True in any returned payload; KG4 clauses 2969 and 2973 are therefore vacuous. Same for `require_true(monotone_holder_order)` at 2655 -> KG9 clause 3008.
  Fix: return the raw booleans and let evaluate_kill_gates decide; raise only after the verdict is recorded (or emit a KILL_FALSIFIED payload).

P2-6  T3 Katifori loop is not converged, but is described as "optimized".
  `katifori_max_final_step_linf_delta_q` = 54155966194786386950/57075829128900138609 ~ 0.949 (VERDICT:76) after the preregistered 10 iterations. It is logged but not gated; DEC05:88 says "Optimizing both ... via Murray's Q^(2/3) law". With areas O(1-30), a 0.95 L-inf step is ~14% of the mean area. The direction is conservative (an unconverged loop has higher dissipation, so convergence would only strengthen a 14/15 win), but the word "optimized" is unproved and the 13/15 threshold leaves one seed of margin.
  Fix: iterate to a residual bound (or raise katifori_iterations and preregister it) and gate `delta <= e.g. 1/100`; otherwise say "10-step Murray update", not "optimized".

P2-7  P2-8 remains partial: AST audit gaps.
  audit_source_ast (2887-2919) checks ast.Assert, float/complex constants, Div, Pow, forbidden call names, Path attrs, and math.* attrs not in {isqrt,gcd}. It still does not visit getattr, isinstance, ast.Import/ImportFrom module lists, os.*, subprocess, or sys.modules. The R1 ask named getattr/isinstance/Import explicitly.
  Fix: add explicit checks/counts for those node classes and require 0.

P2-8  P2-9 remains partial: floor assertion and flow-bit slack.
  verify:1767 asserts `min(cur_d_sub) > 1e-9` while the message and prose claim the 1e-12 floor is unhit; the assertion is 1000x looser than the floor it advertises. T5 flow cap is 128 bits vs observed 101 (PREREG:108) — better than 256 but still 27 bits of slack.
  Fix: assert > 1/10^12 and tighten the Cramer cap to e.g. 112.

P2-9  P2-10 remains partial: license labels and provenance.
  Non-SPDX labels remain (arXiv-OA, PMC-OA, Open-Access, Public-Domain-NIST; DAG:126,216,335,553,672) now annotated by license_basis. checked_at_utc exists, but there is no content digest or snapshot id per URL, so `http_status: 200` is still not independently reproducible.
  Fix: add a sha256 or archive URL per node, or mark these as "portal terms, not SPDX".

P2-10 Cards: cancelled P1 locks are still emitted as OPEN.
  Every cancelled lock id also appears in the card's `locks` array with `"historical_status": "OPEN"` (e.g. CARDS:33-46 for INTERIOR_DEPOLARIZATION_DIFFUSION_WASHOUT). Only `cancels_locks` distinguishes cancelled from live; a consumer reading `locks[]` re-inflates the count. Also `score_light_zone_consumable_epitopes_q` is called and its result discarded (verify:2380).
  Fix: set historical_status to "CANCELLED_BY_KEY" for cancelled locks, and drop the dead call.

P2-11 Ledger/prose drift.
  PREREG:6 records r1 outcomes 0.049542 / 0.012029 / 0.001605, but the rebuilt probe emits 0.0370 / 0.0055 / 0.000437 (VERDICT:57-58) because the T1 topologies changed. Receipt:50 presents the latter as "recorded live ... directly in T1" without flagging that the ledger numbers are from the pre-rebuild topology. Receipt:46 also cites PREREG:27 for the N1->N0 demotion, but :27 is the revision string; the scope statement is :30.
  Fix: label the ledger entries "pre-rebuild verifier", and correct the citation.

P2-12 BraidIndex secondary metrics are unverifiable and internally drifting.
  DEC05:116-117 reports unresolved_locks 49->54 (+5) and unresolved_open_walls 44->56 (+12). Five new wall locks cannot produce +12 open walls under any obvious counting rule; R1 recorded 44->55 (+11). tools/braid_matcher.py is not in the snapshot, so this cannot be re-run read-only.
  Fix: attach the raw BraidIndex JSON diff (or its digest) to the receipt and reconcile the two counters.

P2-13 T4 d1(d0 p) residual is a construction invariant.
  build_dec_2complex raises if any face boundary has nonzero 0-boundary (1595-1599), i.e. it enforces d1d0=0 before 1707-1709 "measures" it. The metric is therefore guaranteed 0. This is a legitimate construction check but should not be presented as an independent numerical verification.

P2-14 T8 arms are not seed-paired.
  Each arm uses a different mutation RNG stream (4200/5200/6200/7200/7700/8200/8700 + offset, 2448-2531). A paired design (same mutation stream per offset) would remove RNG-luck as an explanation for 13/15 vs 0/15. Minor given the effect size.

====================================================================
5. CONFIRMED STRENGTHS / VERIFIED NON-ISSUES
====================================================================

- Exact-Q core is real. solve_kirchhoff_exact_q (572-663) does full Gauss elimination and returns max node imbalance; the oracle (779-880) is Bellman-Ford + 2x2 corner enumeration with a strong-duality equality gate (867-872). T1 imbalance is exactly 0.
- T2 algebra is exact and correct. V=231 (2*36+3*9+2*16+4*25) and V=512 (3*81+5*1+2*36+3*64) re-derive; the Young/AM-GM residual 8e^3-27L^3Q^2 is identically 0 at u=Q^(2/3); 0 binary and 7 ternary witnesses for bound 40.
- T7 is clean. S=(I-hA)^-1(I+hA) for skew A satisfies S^T S=I exactly (verified algebraically and numerically, residual 0); R_odd is 4x5 with rank 4 -> ker 1, R^T rank 4 -> ker 0; the recurrence psi_{2m+2}=-(k1/k2)psi_{2m} gives the claimed strict monotone decay for k2>k1 and none for the swap; 8-site even chain is block-diagonal into strong dimers -> nullity 0.
- T4 rho* is genuinely computed. compute_rho_star_exact_q (1614-1655) enumerates simple cycles by DFS with a min-vertex root; rho scales linearly with beta, so the 1/4 and 5/4 calibrations are exact, not hardcoded. The DEC gauge invariance (1711-1717) and sourceless gradient flow (1719-1727) are exact zeros.
- The rho*<=1 proof chain in DEC05:97 is correct: <Q,d0p>=0, sum L Q^2/D = <Q,beta> <= rho* sum L|Q|, then Cauchy-Schwarz gives sum L|Q| <= rho* sum L D, hence d/dt sum L D <= (rho*-1) sum L D.
- T6's ectopic wall is honestly disclosed, not hidden: full -1 islands trap 15/15 at min 1.9155, sub-border falls to 4/15, border shift 1.9378; the cards and atlas carry these as OPEN P1 walls rather than claims.
- T9 signed flux is now correct: Pi = -(1/4) sum tau*Delta(u_bar) = -(1/(2n)) sum tau*D_x u_bar, positive on all 15 entropy shocks (min 9610/2048383) and sign-flipping on random phase. tau>=0 is a require_true identity, not sold as an experiment.
- Governance hardening is solid: O_NOFOLLOW ancestor walk (262-310), O_EXCL temp + fsync + replace (313-342), strict JSON with duplicate-key/float/NaN rejection and wrapped UTF-8/JSON errors (366-383), CR-byte rejection, host-path needle set.
- Q rational parser is genuinely strict: "-1", "²/2", "+3/4", "1/0", "1/-2", "" all raise ProbeError (177-205, test:120-125).
- R5 is 21/21 and the codes/order match required_r5_controls exactly (2878-2883); KG10 checks both the list and the AST counts (3010-3013).
- T8's landscape is *not* additive any more: specialists score (9,0,0) and the stem-only generalist (3,3,3), so the old es_2bit_sum 15/15 tautology is genuinely gone; the remaining defect is the unsatisfiable thresholds, not the landscape.
- Emitted artifacts are internally consistent: PREREG sha 2bcc118b, verifier sha 38395b3d, payload cdd86b52, VERDICT/receipt/atlas/dossier all agree on 648/36, 13/15, 14/15, 15/15, 30/101, 0.9658-1.0677.

====================================================================
6. BOTTOM LINE
====================================================================

The R2 rebuild is a real improvement: the 16/25 constant, the phantom SSH matrix, the saddle-only lesion mask, the missing 15-seed sweeps, and the stale BraidIndex claims are all genuinely fixed, and the exact-Q engineering is sound. But T8 was rebuilt around a new unsatisfiable predicate: max genotype min is exactly 3, so `min>=4` and `min>=8` cannot fire, and four of eight arms (including the headline 36-generation cocktail) are algebraically forced to 0/15. That is the same class of defect R1 raised as P0-2, and the closure receipt's "0 constant tautologies" is incorrect.

Fix the two T8 thresholds, add a non-consumable coverage-greedy control, correct the 15/2 trace and the 432/24/64-bit header, and reconcile the repo/portal counts; the rest of the suite can ship as CONDITIONAL.

session_id: local-6b0c2a5094c000cddcde29e733d3599d6437707c9d427e732f484b9313d701cd
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All 13 artifacts fully read. I've re-derived the key rational claims by hand (SSH kernel dims, T8 landscape scores `(9,0,0)`/`(0,0,0)`/`(3,3,3)` cap, T2 volumes `231`/`512`, T9 bracket `[0.9658, 1.0677]`, T6 `478864191/250000000 ≈ 1.9155`, DAG node arithmetic `20 papers + 9 datasets + 18 repos = 47`). Here is the audit report.

---

# Independent Adversarial R2 Verification Audit — Wave-B (`R8..R13`) + Master Atlas

**Verdict:** `PASS`
**Severity Counts:** `P0: 0 | P1: 0 | P2: 4`

## 1. R1 Closure Verification Matrix

| R1 Finding | Status | Evidence (file:line) |
|---|---|---|
| **P0-1** T7/R9 constant `16/25<1`, uncomputed SSH `R`, forced `k2/k1>=5/2` | **CLOSED** | `verify_waveb_operator.py:2206-2293` builds genuine damped propagator `M_damp = A - γP_v` (`gen_damp[v][v] -= gamma`, v∈0..2) vs exact `S^T S == I_6` (`:2266-2273`, residual `0` in `STAGE1_VERDICT.json` T7); `build_ssh_compatibility_and_chiral_q` (`:2218-2240`) yields 4x5 `R_odd`, 5x4 `R_odd^T`, 9x9 `H_odd`, 8-site `R_triv`; `rref_nullspace_exact_q` (`:516-557`) exact RREF; `require_true(len(ker_r_odd)==1 and len(ker_rt_odd)==0 ...)` (`:2290-2294`); `k1=randint(1,4)/3, k2=k1+randint(1,5)/3` (`:2253-2254`) → min ratio `5/4`, decoupled from `25/4`; monotone decay `15/15` vs swapped `0/15` (`STAGE1_VERDICT.json` T7) |
| **P0-2** T8/R10 cocktail constant, mismatched ES, non-isolated LZ | **CLOSED** | `eval_antagonistic_bcr_q` (`:2397-2418`): stem `3/1/-2`, pocket `6 / 5/2 / 0`, clash `-3·foreign_bits` — hand-derived `[1,1,1,1,-1,-1,-1,-1]→(9,0,0)`, `[1]*8→(0,0,0)`, generalist cap `(3,3,3)` (matches `test_waveb_operator.py:106-110`); matched budget enforced `require_true(18*n_gens == eval_budget)` with `n_gens=36`, `648` (`:2432-2434`); all 8 arms run full 36 gens × 18 cands (`:2437-2522`); `13/15` vs `0/15` on every baseline (`STAGE1_VERDICT.json` T8) |
| **P0-3** T6/R8 saddle-only lesions masking ectopic `-1` failure | **CLOSED** | `solve_r8_analytical_compartment_equilibrium_q` (`:2041-2061`) — 3-DOF antisymmetric iteration calling only `bioelectric_ring_rhs_exact_q`, **0 calls** to `step_bioelectric_ring_q`, residual `≤1e-7` enforced, observed `~7.8e-9`; `[-1/2,+1/2]` core lesions `15/15` (`max err 6273/1000000000 ≤ 1/25`) vs ungated `reaction_gain=1` `0/15` and linear `0/15` (`:2070-2110`); ectopic `-1` trapped `15/15` (`min 478864191/250000000 ≈ 1.9155`), sub-border `4/15`, border shift `1937761273/1000000000` all logged (`STAGE1_VERDICT.json` T6; `CARDS` R8 lock; `ATLAS` R8 row) |
| **P0-4** False `BLIND_15_SEED` on T4/T5; stale BraidIndex/S102 claims | **CLOSED** | Every suite loops `range(seed_count)` with `seed_count=15` from PREREG and returns `"seed_count": 15` (e.g. `:1064`, `:1332`, `:1531`, `:1658`, `:1905`, `:2069`, `:2248`, `:2428`, `:2585`); T4 alternates 3x3/K_{3,3} (`:1700-1710`), T5 alternates 4/5-node (`:1913-1940`); `test_waveb_operator.py:142-143` asserts `seed_count==15` on all 9 suites; ATLAS/DEC05 cite only live `328->328 / 20->20 / 58->58 / 49->54`; `INTERPOSE.json` R13 `bio_connectome hit=false` confirmed, no S102 claim remains |
| **P1-1** T4 log-sum proof + transient contraction | **CLOSED** | `DEC05.md:101-106` log-sum inequality `d/dt Σ L_e ln D_e ≥ (ρ*-1)L(γ*) > 0`; live disjoint-cycle trace in code (`:1832-1848`), boolean in verdict |
| **P1-2** N1 overstatement T4/T5 | **CLOSED** | `PREREG.json` `analytical_guarantee_scope` scopes all N0/N2, zero N1; cards/atlas/dossier/receipt consistent |
| **P1-3** Hardcoded `b/4`, omitted 3x3 b=4 | **CLOSED** | `compute_rho_star_exact_q` exact DFS (`:1614-1655`); `rho_sub==1/4`, `rho_sup==5/4` enforced by `require_true` (`:1752`, `:1793`); 3x3 b=4 leakage `495665882715472997/497828224750000000 ≈ 0.9957` (`:1816-1830`, verdict T4) |
| **P1-4** KG5 missing accuracy gate | **CLOSED** | `t5_al_kashi_rel_cost_excess_max_q = "1/500"` in `PREREG.json:99` gated in KG5 (`:2969-2976`), observed `392733051657200/351499747692500136369 ≈ 1.117e-6`; `10^1` coarse radix contrast `15/15` (`:1959-1965`); conservation framed as exact elimination over quantized `D` (`DEC05.md:105-106`) |
| **P1-5** T9 unsigned flux, Jensen tautology, unbracketed 1/3 | **CLOSED** | `compute_reynolds_cet_flux_q` (`:2554-2573`) true signed `Π_w = -(1/4n)Σ τ_w Δū` with `τ_w ≥ 0` as internal `require_true` only; `Π>0` on `15/15` shocks (`min Pi_4 = 9610/2048383`), random-phase sign flip `true`; 5-exponent sweep `{1/6,1/4,1/3,1/2,1}` (`:2588-2598`) strictly monotone, `α=1/3` in `[0.9658, 1.0677]` vs thresholds `9/10..6/5` |
| **P1-6** PREREG chain mismatch / unrecorded 45→120 | **CLOSED** | `PREREG.json:2-26` `amendment_ledger` r1→r4 with sha256 anchors `b98b1144/1860f804/4eaabadd`; R3 archived to `PREREG_R3_PRE_R1_AUDIT.json`; live 45/80/120 excesses logged in T1 (`STAGE1_VERDICT.json`: `0.0370/0.0055/0.000437`) |
| **P1-7** "directly unlocks" keyword claim | **CLOSED** | `ATLAS` R12 row: "requires Stage-2 reduction, `0` direct unlock claimed"; `DEC05.md` R12: "Stage-2 hypotheses (`0` Stage-1 bridge claimed)" |
| **P1-8** Quarantine 2 vs 6 | **CLOSED** | `REALITY_WAVEB_DAG.json` `sop9_quarantined_nodes` = 6 nodes (torcwa, gcdyn, partis, OLGA, spectralDNS `LGPL-3.0`, matscipy `LGPL-2.1`); `QUARANTINED_REPOS` frozenset 6 (`verify_waveb_operator.py:64-71`) |
| **P1-9** Cards cancelling only P2 locks | **CLOSED** | Each card cancels its own-domain Stage-1-verified P1 lock (e.g. R10 cancels `EPISTATIC_VALLEY_AND_IMMUNODOMINANT_SWEEP_COLLAPSE`); sharpness walls remain `OPEN` P1 contributing 0 to `ev_num`; `ev_num = 10 + 2·count` → `12`/`14`, `cost_num=2` (`CARDS...json` `ev_calibration_formula`) |
| **P1-10** T1 single topology, normalized-only mu=2 | **CLOSED** | 3 families `fam = seed % 3` (7/8/9-node, `:941-1036`), `topology_family_count=3`; both `normalize_mu2=True` and `False` arms, both `0/15` escape (`:1138-1146`, verdict T1) |
| **P2-1** T3 unpreregistered penalty/uniform tree | **CLOSED** | `katifori_iterations=10`, `katifori_outage_penalty_mult=10` in `PREREG.json:38-39`, used at `:1419-1420`; Murray `Q^{2/3}`-optimized tree (`:1464-1478`); `katifori_max_final_step_linf_delta_q` tracked (`:1499`) |
| **P2-2/3** T6 self-`u_eq`, missing ungated arm, `du^2` drift | **CLOSED** | Independent solver (`:2041-2061`); ungated arm present (`:2103`); `q_int_pow(du, 6)` Hill-6 (`:2022`); `DEC05.md:36-38`/`ATLAS` R8 use `du^6` + `g(2)=3/65` |
| **P2-4/9** Stale `step45` key, floor, 256-bit slack | **CLOSED** | Keys renamed `al_kashi_conductance_max_den_bits=32`, `al_kashi_flow_cramer_max_den_bits=128` (`PREREG.json:96-97`); all 48 threshold keys validated in `validate_prereg_structure` (`:417-509`); T4 uses `10^12` radix with unhit-floor `require_true` (`:1756-1762`) |
| **P2-5/6** Missing `seed_count`, `0/960`, hardcoded `3/1`, `vol==vol` | **CLOSED** | `seed_count:15` on all 9 suites in `STAGE1_VERDICT.json`; no `0/960` string anywhere; T5 calls `exact_transshipment_oracle_with_dual_q` (`:1945`); T2 volumes independently checked `231`/`512` (hand-verified `2·36+3·9+2·16+4·25=231`, `3·81+5·1+2·36+3·64=512`) |
| **P2-7/8** Bare exceptions, AST gaps, R5/test coverage | **CLOSED** (minor residual, see F4) | `_parse_strict_signed_ascii_int` rejects `"--1"`,`"²/2"`,`"+3/4"` as `ProbeError` (`:173-205`); `loads_strict_exact_json` wraps UTF-8/syntax errors (`:366-383`); `math.*` restricted to `{isqrt, gcd}` (`:109`, `:2915`); 21/21 R5 controls (`:2689-2884`); 9/9 tests incl. negative paths (`test_waveb_operator.py:112-128`) |
| **P2-10** DAG license basis / timestamps | **CLOSED** | All 47 nodes carry `checked_at_utc`, `license_basis`, `http_status`; repos carry `head_ref`/`head_sha10`/`sop9_non_default_branches`/`sop9_open_prs` (`REALITY_WAVEB_DAG.json`) |

## 2. Per-Domain & Per-Suite Matrix

| Suite / Artifact | Result | Key verified values |
|---|---|---|
| T1 (R13 Physarum) | PASS | 3 families; `120`-step excess `4.37e-4 ≤ 1/250`; support `1`; both mu=2 arms `0`; imbalance `0` |
| T2 (R13 Murray/Euler) | PASS | gap `3700/68607 ≥ 1/50`; Young residual `0`; `0` binary / `7` ternary witnesses; win `1` |
| T3 (R13 Katifori) | PASS | stationary `1`; undamaged `14/15 ≥ 13/15`; damaged `1`; outages `1` tree / `0` loop |
| T4 (R12 DEC) | PASS | `d1d0=0`, drift `0`; subcritical quench `5.86e-5 ≤ 1/100` unfloored; critical residual `0`; 3x3 b=4 `0.9957`; supercritical floor `3.08 ≥ 2`; disjoint-cycle drop `true` |
| T5 (Bayt Al-Kashi) | PASS | bits `[1,7,22,61,178,529,1579]`, min `1579 ≥ 500`; cond `30 ≤ 32`; Cramer `101 ≤ 128`; excess `1.12e-6 ≤ 1/500`; coarse radix worse `15/15`; leak `13/1125 ≥ 1/100` |
| T6 (R8) | PASS | ODE residual `~7.8e-9`; regen `15/15`; ungated/linear `0/15`; ectopic trapped `15/15` |
| T7 (R9) | PASS | `S^T S - I_6 = 0`; damped loss `15/15`; SSH edge `15/15` vs swapped `0/15`; trivial nullity `0` |
| T8 (R10) | PASS | `648` matched budget; GC `13/15 ≥ 12/15`; all 7 baselines `0/15` |
| T9 (R11) | PASS | signed `Π>0` `15/15` (`min 9610/2048383`); 5-point monotone; `α=1/3 ∈ [0.9658, 1.0677]` |
| PREREG / DAG / INTERPOSE / Cards / Atlas | PASS | r1→r4 ledger chained; 47 nodes / 22 edges / 6 quarantined; R13 `bio_connectome=false`; 6 cards `CONDITIONAL`, `ev_num 12..14`; sha256 chain `2bcc118b`/`38395b3d`/`cdd86b52` consistent across verdict/receipt/closure |
| R5 / AST / JSON / Tests | PASS | 21/21 controls in exact PREREG order; `asserts=floats=divs=pows=bad_calls=0`; strict ASCII rational + wrapped JSON errors; 9/9 tests |

## 3. Findings (New)

1. **P2 — Stale module docstring contradicts executed constants** — `verify_waveb_operator.py:32` says "Matched `432`-Eval Budget" and `:34` "Simulated `24`-Generation Strict Cocktail", while the code enforces `648 = 18×36` (`:2432-2434`), and PREREG/verdict/cards/atlas all say `648`/`36` gens. Also `:22` says bit cap "<= `64` bits" vs PREREG's `32`-bit conductance threshold. Fix: update docstring to `648`/`36`/`32`.
2. **P2 — Dossier/Atlas overstate the disjoint-cycle trace** — `REALITY_SPELUNKING_WAVEB_DEC05.md:104` and `REALITY_SPELUNKING_ATLAS.md` (R12 row) claim mass grows "past `> 20` at step 16"; the code only asserts `mass_16 > mass_0` (= 9) and records a boolean (`:1843-1846`, verdict T4), so the `> 20` figure is unverifiable from any artifact. Fix: soften to "> 9 (mass_0)" or emit `mass_16` numerically.
3. **P2 — Repo/portal count arithmetic off by one in prose** — `REALITY_SPELUNKING_ATLAS.md` M1 and `REALITY_SPELUNKING_WAVEB_DEC05.md` header (and closure receipt P1-8) say "`12` permissive code repos + `1` CC-BY-4.0 spec repo + `6/6` quarantined" (= 19) and "`28` paper/dataset portals"; actual DAG content is 18 repos = **11** permissive + 1 spec + 6 quarantined, and **29** portals (20 papers + 9 datasets); `node_count: 47` itself is correct. Fix: correct the prose counts.
4. **P2 — Residual AST-audit gap** — `audit_source_ast` (`:2895-2925`) still does not check `ast.Import` module names, `getattr`, or `isinstance` calls (noted in R1 P2-8); `math.*` restriction is fixed. Low risk (top-of-file stdlib imports only), but the audit is not import-complete. Fix: add an import allowlist.

## 4. Confirmed Strengths / Verified Non-Issues

- All 4 P0 closures verified directly in code with exact-arithmetic enforcement (`require_true` gates, not prose): damped Cayley `M_damp = A - γP_v`, explicit 4x5/5x4/9x9/8-site SSH matrices via exact RREF, general `k2>k1` down to ratio `5/4`, antagonistic T8 landscape hand-rederived (`(9,0,0)` specialists vs `(3,3,3)` generalist cap, `-3/bit` steric clash), matched `648`-eval budget machine-enforced, independent 3-DOF ODE equilibrium with zero calls to the stepped integrator, honest ectopic/border sharpness walls.
- All 9 suites genuinely run `seed_count = 15` (unit-test enforced), including multi-topology T4 (3x3 + K_{3,3}) and T5 (4/5-node).
- Cross-document sha256 chain and all headline rationals (T1 horizon trace, T9 Onsager bracket `[0.9658, 1.0677]`, T6 `1.9155`, T4 `0.9957`/`3.08`, T2 `231`/`512`) are mutually consistent between `STAGE1_VERDICT.json`, `STAGE1_RECEIPT.md`, atlas, dossier, cards, and PREREG.
- DAG: 47 nodes / 22 edges / 6-of-6 quarantined verified by direct count; INTERPOSE R13 `bio_connectome: hit=false` confirmed; no stale BraidIndex scores, firewall strings, or `S102` claims remain; all cards `CONDITIONAL` with `ev_num = 12..14` per the documented formula and zero cross-domain `cancels_locks`.
~~~~
