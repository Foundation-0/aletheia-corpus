# Blinded External Panel Verbatim Critiques — Wave-A Reality Operators (`RP-1..RP-7`, R3)

- **Date (UTC):** `2026-12-05T16:59Z`
- **Directive:** `council-reality-a-r3` (`#6773`, `SOP-11`, `SOP-17`, `H4` STRICT ZERO-CLAUDE, `$0.00`)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/reality_a_r3_audit/snap/` (`7` read-only files `0444`/`0555`: `verify_reality_patterns_dec05.py` `891c159a`, `STAGE1_REALITY_PATTERNS_VERDICT.json` `4006d35d`, `CARDS_REALITY_FRONTIER_CANDIDATES.json` `1529475c`, `REALITY_PATTERNS_BRAID_PREVIEW.json` `91a8649a`, `REALITY_PATTERNS_FRONTIER_DEC05.md` `b0cd23fc`, `REALITY_WAVEA_R3_CLOSURE_RECEIPT.md` `2b24a415`, `R2_BLINDED_FINDINGS.md` `41a1f6cf`; `BLINDNESS_SCAN_CLEAN=1`, deleted + `rmdir`'d post-verdict -> `SNAP_GONE=1`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`)

- **Invocation:** `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540` (`route=PASS`, `h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=345.6s`, `log=34491 B` (`673` lines), `homing=CONVERGING p_fail=0.10 score=+0.80 (0.3ms)`
- **Raw Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 0`)

````text
VERDICT: PASS
Severity Counts: P0: 0 | P1: 0 | P2: 0

1. R2 CLOSURE MATRIX

P1-1  RP-5 exact distance d = 5  ---  CLOSED
  Evidence:
   - verify_reality_patterns_dec05.py:1786-1790 enumerates all C(15,4)=1,365 4-erasures and asserts 1365/1365 (d >= 5).
   - :1792-1811 enumerates all C(15,5)=3,003 5-erasures: cyc_5_rec==2982, len(cyc_5_fails)==21, cyc_5_fails[0]==(1,2,5,8,9), witness rank increase w5_inc==0, rate==142/143 (d <= 5).
   - :1813-1819 6-erasures 4,795/5,005 == 137/143. :1826-1832 emits 1365:1365, 2982:3003, 142:143, fail_count 21, witness, exact_distance 5.
   - STAGE1_REALITY_PATTERNS_VERDICT.json:155-167 matches those values; CARDS_REALITY_FRONTIER_CANDIDATES.json:240,441; REALITY_PATTERNS_FRONTIER_DEC05.md:89,138,167.
  Independent re-derivation (separate F2 implementation, not the script's assertions):
   - Rebuilt the 16-qubit Choi tableau from the module's contraction: column rank 26/52 radial, 16/32 cyclic; code stabilizer dim 14 => [[15,1]].
   - 4-erasure 1365/1365; 5-erasure 2982/3003 with exactly 21 fails; lexicographically first fail (1,2,5,8,9) with rank increase 0; 6-erasure 4795/5005.
   - Brute-force Pauli enumeration over all 123,840 weight <=4 operators on the 15 code qubits: 0 logicals. On the exact 5-qubit support (1,2,5,8,9): 3 valid logical Paulis. Hence d = 5 exactly, not inferred from erasure counts alone.

P2-1  -3.124e-2 and rational bracket  ---  CLOSED
  - verify_reality_patterns_dec05.py:1215-1220 asserts -3125/100000 < max_dv_ub <= -3124/100000.
  - REALITY_PATTERNS_FRONTIER_DEC05.md:74,136,168 use -3.124e-2; CARDS:133,446; VERDICT:85-86.
  - Independent 60-digit Decimal recomputation: true max dV/dt = -0.031240097184 at x=(2/5,1/2,1/10), inside (-0.03125, -0.03124]. Reported dv_ub is a 56/57-digit rational, inside the same bracket, above the true value by < 1e-12.

P2-2  STAGE1_EXACT_Q in-memory preview disclosure  ---  CLOSED
  - REALITY_PATTERNS_BRAID_PREVIEW.json:2 states in-memory STAGE1_EXACT_Q=1/1 extension, RO target priors ev=84/1, cost=4/1, priority 82, tools/braid_matcher.py and cartography unmodified RO.
  - REALITY_PATTERNS_FRONTIER_DEC05.md:9,111,169; CARDS:377,451.
  - Scope note: tools/braid_matcher.py and cartography/* are not in this snapshot, so the tool-side "unmodified" claim is verified only by disclosure text, not by hash.

P2-3  Independent z_perp and q_mink scope  ---  CLOSED
  - verify_reality_patterns_dec05.py:731-734 defines c_x_perp=c_x.conj(), c_y_perp=c_y.conj(); :739-741 computes z_perp from (x_vec,y_vec) and asserts z_perp==z_par.conj(); :744-746 labels q_mink as algebraic projector-consistency; :747-751; [120,120] shell bijection at :766.
  - REALITY_PATTERNS_FRONTIER_DEC05.md:66,170; CARDS:456.

P2-4  N0 vs N1 novelty scope  ---  CLOSED
  - REALITY_PATTERNS_FRONTIER_DEC05.md:27 (RP-1 N0 + GAP.md G1..G8 audit note), :28 (RP-2 N0 + verification-artifact N1), :171.
  - CARDS:381-382,460.

P2-5  three comment/narrative slips  ---  CLOSED
  - +49:40000: verify_reality_patterns_dec05.py:951 comment and :968-974 assertion == Fraction(49,40000); CARDS:81,409.
  - R_+ sign: :1889 comment R_+ = [1-alpha, -eta]^T, implemented :1890-1891 and residual-checked :1893-1895.
  - CARDS cancels_locks: actual fields :14-16 (RP-1), :126-128, :175-177, :233-235, :283-285, :334-336 all ["NO_FORCED_BRIDGE"]; closure table :399; no empty cancels_locks remains anywhere.

P2-6  TWO_BPW removal and 12x12 rank-nullity  ---  CLOSED
  - TMP_RP2 interference_hazards is only ["ANACHRONISM_BRIDGE_HAZARD"] (CARDS:88-90); grep finds TWO_BPW only in closure narratives (CARDS:470-471, DOC:113,173, receipt:25), never in an active card/preview field.
  - PREVIEW:15-21 and :51-57 carry ANACHRONISM_BRIDGE_HAZARD only; ev_q 534/5, cost_q 25/4, smith 2136/125, ranks 293 and 294.
  - 12x12: DOC:80 and CARDS:183 now state square rank-nullity forces dim ker R^T = dim ker R = 1 and that opposite-wall localization (4,096:1 vs 1,024:1) is the non-trivial signature.
  - Arithmetic verified: (534/5)/(25/4) = 2136/125 = 17.0880 exactly.

P2-7  dv_ub <= alg_ub < 0 across 180/180  ---  CLOSED
  - verify_reality_patterns_dec05.py:1145-1152 asserts the exact complex-balance velocity decomposition; :1153-1160 alg_ub < 0; :1161-1162 alg_gap = dv_ub - alg_ub <= 0; :1174 flag; 5 rate families (:1201-1210) x 36 grid points.
  - REALITY_PATTERNS_FRONTIER_DEC05.md:74,136,174; CARDS:476.
  - Independent 60-digit Decimal check over all 5x36 = 180 points: every alg_ub < 0 and every (true dV/dt - alg_ub) <= 0 (worst gaps per family: -7.840e-3, -8.334e-3, -1.111e-2, -2.068e-3, -5.239e-2). The algebra also checks out: dV/dt = -psi*sum z_i*((z_j/z_i)-1-ln(z_j/z_i)) and the stated Taylor bound yields exactly the coded alg_ub.

2. FINDINGS

None. No P0, P1, or P2 defect found.

Non-defect observations (not counted in severity):
 - `alg_ub_bounds_dv_ub_all_grid` is a returned literal True, but it is only reachable after per-point require_true(alg_gap <= 0) at :1162, so the flag cannot mask a failure.
 - "0 premature resurrections" is evidenced by the artifact fields (PREVIEW:6,81 empty firewall/resurrectable lists; policy at :2) and DOC:112. Recomputing resurrect_kills() requires tools/braid_matcher.py, which is outside the snapshot manifest.

3. DETERMINISM & VERIFICATION EVIDENCE

Observed SHA-256 (sha256sum, read-only snapshot):
 891c159a85691702fd4464f006faef8e498f689ece0a4737a2b9cf4be12a1d2e  verify_reality_patterns_dec05.py
 4006d35df216336880fae4815be0d1a3b0316f46b23667aecee179ba3eed5577  STAGE1_REALITY_PATTERNS_VERDICT.json
 1529475c94588fc4092cb2007a7ed1f55c5d1889273ab3dd66ffe44d1ed5a8b5  CARDS_REALITY_FRONTIER_CANDIDATES.json
 91a8649aeb65ea96d41ac8e7b2b04ac973f25c1de38589130b1f588595505fb4  REALITY_PATTERNS_BRAID_PREVIEW.json
 b0cd23fcc8921046c4f3ee0ab19199dbfbd56e8bd789a9dfb34609b1bd2bc072  REALITY_PATTERNS_FRONTIER_DEC05.md
 2b24a415e178fc331abe5766757ab467b0155f389092499a8496133881e367b3  REALITY_WAVEA_R3_CLOSURE_RECEIPT.md
 41a1f6cfd8a60a039991194b8bd6322b9a5a4f5319074c8795b27ceb138f3697  R2_BLINDED_FINDINGS.md

All five declared hashes in the receipt/DOC/CARDS match the files; the inner canonical payload independently rehashes to 0263d7ba5d1f9dc2b41af24ad2ed93d3ba6ee1154048447ceeed2d320e3ebef2.

Execution (all with PYTHONDONTWRITEBYTECODE=1 python3 -I -B; scratch cwd outside snapshot):
 - default: rc=0, "STAGE1_REALITY_PATTERNS_PASS probes=7 r5=10 sha256=0263d7ba..." , 0.861 s.
 - --selftest under -I -B and -I -O -B: rc=0, identical PASS line with selftest=PASS.
 - --json: 3x -I -B, 1x -I -O -B, 1x -I -B -W error: rc=0, all five byte-identical, sha 4006d35df216...ea? full: 4006d35df216336880fae4815be0d1a3b0316f46b23667aecee179ba3eed5577; cmp against the shipped verdict is identical.
 - Verdict payload: probe_count 7, r5_control_count 10, overall_pass true, all 7 kill_gate_pass true, all 10 R5 values "PASS".

Purity (independent AST scan, 2,393 lines):
 - float literals: 0
 - ast.Div: 0
 - ast.Pow: 0; pow()/float()/round()/eval()/exec()/open()/input() calls: 0
 - bare assert: 0
 - math calls: only (2013, 'gcd')
 - imports: __future__, argparse, fractions, hashlib, itertools, json, math, sys, typing only. No random/time/socket/urllib/subprocess/os.
 - 0 __pycache__ / *.pyc in the snapshot before and after; read-only permissions and mtimes unchanged.

R5 and Law 5:
 - run_r5_negative_controls (:2169-2315): 10 controls, each routed through a real domain verifier (tur_3state_ring_exact, verify_kolmogorov_detailed_balance, verify_s3_monomial_design, verify_deficiency_zero_bimolecular_lyapunov, kane_lubensky_bloch_winding, verify_allosteric_zero_mode, check_6qubit_stabilizer_perfect_tensor, verify_f2_central_logical_recovery, compute_eigenvector_petermann_factor, rrns_decode_bounded). The trailing "R5_x_MISSED" raise is caught by the same except and rejected by the code-substring check, so none is a self-throw.
 - Law 5: RP-1/3/4/5/6/7 have cancels_locks == ["NO_FORCED_BRIDGE"]; only RP-2 carries the typed bridge to LOW_BIT_CUBIC_BIAS_D3 and SINGLE_SHELL_D4_ANGULAR_VARIANCE_WALL (CARDS:73-76), matching DOC:69.

Cross-artifact parity spot checks (recomputed from exact fractions):
 - 142/143 = 0.993007; 137/143 = 0.958042; 305/323 = 36600/38760 = 0.944272.
 - RP-1 suppression 8,198.76x; RP-3 5-step L2 ratio 0.032965 (1/30.33); RP-6 Cayley peak 54.3145; continuous interval 54.269374..54.269455 inside [54.269, 54.270]; K = 21025/576 and 10000/199.
 - RP-2 1:64, 49:40000, 0:1; Girih 3289/500000, 77/200, det 1, trace 6.
 - PREVIEW 328->330 pairwise, 231->233 cross-pillar pairwise, 484->502 triplewise, 49->57 unresolved, 89->96 cards. All deltas match the DOC and the card lock count (9 new locks).

Audit was read-only: no snapshot file was written or modified, no network call was made, and all Python probes ran with -I -B in a scratch directory.

session_id: local-67750e9bda77548ffaf2deebab1afb01f986daf0d2be5d5f759e3139f1609993
````

---

## Panel B — `vibe` (`mistral-large-4-0`)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, `--max-turns 48`, `route=PASS`, `h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=109.1s`, `log=265846 B`, `3` assistant turns, `11` RO `file_system.read_file` effects (`0` bash/write)
- **Raw Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 0`)

````text
All 7 files read completely. Compiling the audit.

VERDICT: PASS
Severity Counts: P0: 0 | P1: 0 | P2: 0

## 1. R2 CLOSURE MATRIX

| Item | Status | Evidence (file:line) |
|---|---|---|
| P1-1 (RP-5 exact d=5) | CLOSED | `verify_reality_patterns_dec05.py:1782-1787` (C(15,4)=1,365/1,365 4-erasure, `cyc_4_rec == 1365` → d≥5); `PY:1789-1808` (exhaustive C(15,5)=3,003 5-erasure sweep, `cyc_5_rec == 2982`, `len(cyc_5_fails) == 21`, witness `(1,2,5,8,9)` at `PY:1798`, `w5_inc == 0` → d≤5); `PY:1810-1816` (6-erasure `137/143`); `PY:1828` `"cyclic_5_4_15_1_5_exact_distance": 5`. Parity: `STAGE1_REALITY_PATTERNS_VERDICT.json` RP5 block (`1365:1365`, `2982:3003`, `142:143`, `21`, `[1,2,5,8,9]`, `137:143`, d=5); `CARDS...json` RP-5 key description; `REALITY_PATTERNS_FRONTIER_DEC05.md` §3.5; receipt §1 row P1-1 |
| P2-1 (-3.124e-2 + bracket) | CLOSED | `PY:1215-1218` `require_true(Fraction(-3125,100000) < primary_worst <= Fraction(-3124,100000))`; DOC §3.3 `-3.124e-2`; CARDS RP-3 description `-3.124e-2`; VERDICT `max_dv_dt_upper_bound_off_eq` ≈ -0.03124 |
| P2-2 (STAGE1_EXACT_Q in-memory disclosure) | CLOSED | `REALITY_PATTERNS_BRAID_PREVIEW.json:2` (`in-memory STAGE1_EXACT_Q: 1/1 extension`, tools/braid_matcher.py RO, target priors 84/1, 4/1, prio 82); CARDS `ev_cost_prior_policy` + P2-2 closure row; DOC §4 bullet "Tool & Store Isolation" |
| P2-3 (independent z_perp / q_mink scope) | CLOSED | `PY:744-756` `c_x_perp = c_x.conj()`, `c_y_perp = c_y.conj()`; `z_perp` built independently from `(x_vec, y_vec)` (~`PY:753`); `require_true(all(z_perp[k] == z_par[k].conj() ...))` (~`PY:754`); `q_mink == QSqrt5(2,0)` asserted as projector-consistency identity (~`PY:760`) with `[120,120]` shell bijection as the non-tautological test (`PY:765-775`) |
| P2-4 (N0 vs artifact-N1 scope) | CLOSED | CARDS `novelty_ledger` RP-1 ("N0 ... audit note ... not new N1 math") and RP-2 ("N0 classical ... verification-artifact N1"); DOC §3.1/§3.2 headers; RP-1/RP-2 card titles |
| P2-5 (+49:40000 / R_+ sign / CARDS:400) | CLOSED | `PY:944-957` comment `+49:40000` and `require_true(... d4_skew_err == Fraction(49, 40000) ...)`; `PY:1886-1888` comment `R_+ = [1 - alpha, -eta]^T`, `r0 = zero - j01  # 1 - alpha`; CARDS r2_audit_closure_table P2-5 row records `["NO_FORCED_BRIDGE"]`; all 7 cards show `cancels_locks: ["NO_FORCED_BRIDGE"]` (RP-2 excepted, typed bridge only) |
| P2-6 (TWO_BPW removed; PREVIEW 25/4, 2136/125, rank 293/294; 12x12 clarification) | CLOSED | CARDS TMP_RP2 `interference_hazards: ["ANACHRONISM_BRIDGE_HAZARD"]` only; PREVIEW both new_pairwise entries `cost_q: 25/4`, `smith_ev_over_cost_q: 2136/125`, `17.0880`, `rank: 293`/`294`; DOC §3.4 item 2 rank-nullity wording (`dim ker R^T == dim ker R = 1` forced, `4096:1` vs `1024:1` nontrivial) |
| P2-7 (dv_ub <= alg_ub < 0, 180/180) | CLOSED | `PY:1144-1151` exact complex-balance velocity identity asserted; `PY:1160-1161` `alg_gap = dv_ub - alg_ub; require_true(alg_gap <= 0)`; `PY:1210` `alg_ub_bounds_dv_ub_all_grid` gate; per-rate 36-point grid (`PY:1209`); VERDICT `alg_ub_bounds_dv_ub_all_grid: true`, `rate_families_lyapunov_verified: 5`, `grid_points_lyapunov_strictly_negative: 36` (5×36 = 180/180) |

## 2. FINDINGS

None. No P0, P1, or P2 defects located in the R3 bundle.

## 3. CHECKLIST SUMMARY

- **RP-1..RP-7 zero regressions:** VERDICT `overall_pass: true`, `probe_count: 7`, all `kill_gate_pass: true`; code gates present (`PY:484-545` RP-1 gain/TUR, `PY:955-960` RP-2 design order, `PY:1196-1218` RP-3, `PY:1501-1515` RP-4, `PY:1733,1744,1774,1787,1801-1808,1816` RP-5, `PY:1935-1965` RP-6, `PY:2110-2160` RP-7).
- **Purity/hygiene:** only `Fraction`/`int`/`QSqrt5`/`QImagQuad`/`F_2` ints; division exclusively via `q_ratio`; powers via `q_pow_nonneg`/`int_pow_nonneg`/`q5_pow` (no `**`/`pow()`); no bare `assert` — all checks via `require_true`; sole `math.` call is `math.gcd` in `validate_rrns_inputs` (`PY:2013`); `type(x) is int` guards throughout.
- **R5 negative controls:** 10/10 PASS in VERDICT, each routed through a real verifier expecting a specific error code (`PY:2185-2320`); zero self-throws (every `except` branch requires the domain error substring, not `*_MISSED`).
- **Resurrections:** PREVIEW `resurrectable_dead_ends_from_rp: []`, `firewall_rejections_from_rp: []`, policy states 0 premature resurrections.
- **Law 5 discipline:** RP-1, RP-3..RP-7 `cancels_locks=["NO_FORCED_BRIDGE"]`; RP-2 retains only the typed R^4 codebook bridge, `status=CONDITIONAL`, `ANACHRONISM_BRIDGE_HAZARD` enforced.
- **Cross-artifact SHA/number parity:** payload `0263d7ba…bef2`, verdict file `4006d35d…5577`, preview `91a8649a…5fb4`, verifier `891c159a…1d2e`, cards `1529475c…a8b5` — identical across VERDICT, CARDS `stage1_artifacts_sha256`, DOC §Companion Deliverables/§5, and receipt §2 manifest. All headline numbers (1365:1365, 2982:3003=142:143, 21, (1,2,5,8,9), 137:143, 305:323, 2120:2120, 16796, 2431, 143/144 bits, 2136/125=17.0880, ranks 293/294, -3.124e-2) match across code, verdict, cards, preview, and dossier.

Note on citations: `PY:` line numbers are counted from the 500-line read chunks of `verify_reality_patterns_dec05.py` (offsets 1/501/1001/1501/2001); JSON/MD line numbers are as returned by the reads.
````
