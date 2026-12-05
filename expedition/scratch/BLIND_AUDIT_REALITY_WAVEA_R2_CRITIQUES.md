# Blinded External Audit Critiques: Wave-A Reality Operators (`RP-1..RP-7`, R2)

- **Audit Round:** Wave-A Reality Operators R2 (`#6757`, `2026-12-05T16:38Z`, `$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/reality_a_r2_audit/snap/` (`5` read-only files `0444`/`0555`: `REALITY_PATTERNS_FRONTIER_DEC05.md` `0434704d`, `verify_reality_patterns_dec05.py` `f95fb2e8`, `CARDS_REALITY_FRONTIER_CANDIDATES.json` `dff204db`, `REALITY_PATTERNS_BRAID_PREVIEW.json` `3a22058a`, `STAGE1_REALITY_PATTERNS_VERDICT.json` `eec5c628`; clean-prompt isolated, deleted post-verdict `SNAP_GONE=1`)
- **Panel Selection (`SOP-11` / `H4`, Pareto Tier-P1):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`--timeout 480`, `rc=0`, `526.5s`, `14,935 B` log -> `REVISE_STAGE1` `P0=0 | P1=1 | P2=8`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`--read-only --thinking low --enabled-tools read_file --timeout 360`, `rc=0`, `81.1s`, `2` turns, `9` parallel RO `file_system.read_file` tool calls, `0` shell/write, `235,381 B` JSON log -> `PASS` `P0=0 | P1=0 | P2=0`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Raw Critique

~~~~text
READ-ONLY AUDIT COMPLETE — all 5 manifest files read in full; no file was created, modified, or written; no network call was made. I also exercised the verifier (read-only execution, `-B`) and reconciled the receipt against the script byte-for-byte.

============================================================
VERDICT
============================================================
REVISE_STAGE1

Severity Counts: P0: 0 | P1: 1 | P2: 8

Basis: the Stage-1 computations themselves are sound and the receipt is genuinely bit-exact (details below), but one headline mathematical claim — "proving exact distance d = 5" — is not established by the 4-erasure sweep, and there are eight documentation/metric/scope residuals. The P1 is narrow and fixable without touching the arithmetic.

Bit-exactness evidence (not a finding):
- sha256 of the five files matches the manifest exactly, including verdict `eec5c628…`.
- `python3 -I -B verify_reality_patterns_dec05.py --selftest` → PASS in 1.61 s, digest `2a82902e…` (the claimed payload hash).
- `--json | sha256sum` → `eec5c628…` (the claimed stream hash); `-I -B`, `-I -O -B`, `-I -B -W error` all emit the identical digest.
- The `***` visible in some receipt fields is a display redaction only: `grep -c '\*\*\*'` = 0, and the on-disk denominators are full 57-digit integers. Do not treat that as file corruption.

============================================================
R1 CLOSURE CHECKLIST
============================================================
| ID | Status | Exact citation |
|---|---|---|
| P0-1 fabricated tags | CLOSED | CARDS:11,60,70,114,124,173,231,281,332,373 (all `CONDITIONAL`/`STAGE1_EXACT_Q`); PREVIEW:2; grep of PROVED_LEAN / BLIND_15_SEED / sm_86 / VERIFIED / RESURRECT in CARDS+PREVIEW = 0 each |
| P0-2 Law-5 smuggling | CLOSED | CARDS:14-16,73-76,127-129,176-178,234-236,284-286,335-337; `CAUSAL_DAG` forbidden CARDS:24 (RP-1), CARDS:83 (RP-2), CARDS:293 (RP-6) |
| P1-1 RP-1 in-trees | CLOSED | PY:410-441 (t0,t1,t2), PY:506-515 (444 witness); VERDICT:15-32 |
| P1-2 RP-2 tautological split | CLOSED | PY:662-767; VERDICT:44-49 |
| P1-3 RP-2 one-direction design | CLOSED | PY:785-858 (all monomials), PY:935-944; VERDICT:56-62 |
| P1-4 RP-3 Lyapunov | CLOSED | PY:1084-1155, PY:1180-1191; VERDICT:65-86 (see P2 on doc number and algebraic bound) |
| P1-5 RP-4 winding/self-stress/Laplacian | CLOSED | PY:1239-1301, PY:1331-1363, PY:1392-1463; VERDICT:106-150 (see P2 on domain) |
| P1-6 RP-5 hardcoded tree rule | CLOSED (original defect) | PY:1494-1776; VERDICT:152-159 — but new P1 below on the d=5 claim |
| P1-7 RP-7 misdecode | CLOSED | PY:1971-2062; VERDICT:174-184 |
| P1-8 R5 self-throws | CLOSED | PY:2111-2257; VERDICT:186-198 |
| P1-9 closed-form shortcuts | CLOSED | PY:861-923 (Girih), PY:1816-1853 (Petermann), PY:486-504 (9 tuples) |
| P2-1 54.31 vs 54.27 | CLOSED | PY:1886-1901; VERDICT:165-169 (54.269374, 54.269455) |
| P2-2 "energy gain" wording | CLOSED | VERDICT:120 `disp_sq`; DOC:81 |
| P2-3 143 vs 144 bit | CLOSED | PY:2070, PY:2100; VERDICT:182-183 |
| P2-4 --selftest / empty guards / j1==j2 | CLOSED | PY:2260-2273, PY:2317-2319; all pass at runtime |
| P2-5 "Wait:" comments | CLOSED | grep count 0; TODO/FIXME 0 |
| P2-6 uncalibrated ev/cost | PARTIAL | CARDS:9-10 (`10/1`,`2/1`) vs PREVIEW:12-14,27-28,54-57,69-70 (`534/5`,`13/2`) |
| P2-7 BraidIndex/snapshot scope | CLOSED | PREVIEW:95-140 internally consistent (2029→2049 = +2+18; 328→330; 484→502; 689/1319; 49→57) |

============================================================
PER-PATTERN MATRIX
============================================================
| Unit | Status | Note |
|---|---|---|
| RP-1 | PASS | 444 = 175+127+142 in-tree/Kirchhoff match; TUR conservative; 9 tuples × 6 rings |
| RP-2 | PASS* | genuine 240→[120,120] fold; 1,364 monomials 0-fail; 1:4096 at deg 12; D4 1:64 / 49:40000; Girih det 1, tr 6, 3289/500000 — P2s only |
| RP-3 | PASS* | δ=0/WR, algebraic c*, 36/36 interval-certified, 1/30.33 Euler — P2s only |
| RP-4 | PASS* | R_T∈{0,1}, 65536:1 / 1:65536, 4096:1 / 1024:1, 18:1 — P2s only |
| RP-5 | REVISE | 20/20 cuts, 305:323, 1365/1365, 137:143 all exact; d=5 proof claim unsupported |
| RP-6 | PASS* | K = 1, 21025/576, 10000/199; Cayley 54.3145; interval [54.2694,54.2695] — P2s only |
| RP-7 | PASS | 2120/2120, 0→2431 alias, (7,4) fail-closed, (8,4) recover, 143/144 bits, 24 perms |
| R5_1..R5_10 | PASS | all 10 route genuine invalid/boundary inputs through real functions; no self-throws, no pre-masks |
| Cards/Preview | P2 | status/evidence tags honest; metric (ev/cost, deadline, rank) not reproducible from card priors |

============================================================
FINDINGS
============================================================

P1 — "proving exact distance d = 5" is not proved (RP-5)
Where: REALITY_PATTERNS_FRONTIER_DEC05.md:89; card text CARDS:241; code PY:1758-1766; receipt VERDICT:153-154.
Mechanism: the verifier exhaustively recovers all C(15,4)=1,365 4-erasures and counts C(15,6)=5,005 6-erasures (137/143). All-4-erasure recovery proves only d ≥ 5 (no logical operator of weight ≤4). It does not witness d ≤ 5: a hypothetical [[15,1,6]] code would also pass all 4-erasures, and the 6-erasure failures do not bound d. The text therefore asserts a proved equality that the computation does not establish.
Fix: either add an explicit weight-5 logical operator / 5-erasure failure witness, or restate as "d ≥ 5, consistent with the known [[15,1,5]] construction"; drop "proving exact distance d = 5" until the upper bound is computed.

P2-1 — 10× numeric mismatch in the Lyapunov margin
Where: DOC:74 says "max dV/dt <= -3.124e-3"; receipt VERDICT:84 (and PY:1154) is the exact fraction whose value is -3.1240097184e-02.
Mechanism: the reported worst-case interval upper bound is -3.124e-2, not -3.124e-3. The sign and strict negativity claim remain true; the magnitude is misreported by a factor of 10. This is a direct code-vs-dossier parity failure.
Fix: change DOC:74 to "-3.124e-2"; add a doc-parity assertion/test that compares the printed decimal to the payload fraction.

P2-2 — preview ev_q/cost_q are not derivable from the card priors
Where: CARDS:9-10,68-69 (every card ev=10/1, cost=2/1, ratio 5); PREVIEW:12-14,27-28,54-57,69-70 (ev_q=534/5, cost_q=13/2, ratio 1068/65=16.4308); DOC:112.
Mechanism: the policy says STAGE1_EXACT_Q has 1/1 weight and neutral 10/2 priors, yet the braid score is 3.29× the card ratio. Either the matcher aggregates the target card's ev/cost (undocumented; target card is not in the inventory) or the preview is stale. As shipped, the preview cannot be regenerated from the seven candidate cards.
Fix: document the braid aggregation formula and include the target card's ev,cost, or emit the key card's own 10/1,2/1 at 1/1 weight. Same for deadline_priority 82 (PREVIEW:14,57) vs 80 (CARDS:8) and rank 306/307, which are likewise unattested.

P2-3 — the Minkowski-form check is an identity, not an independent test
Where: PY:737-746 (`z_perp = tuple(z_par[k].conj() ...)`), PY:742-746.
Mechanism: because z_perp is defined as the Galois conjugate of z_par, for any rational X,Y the coefficients (1±1/√5) satisfy (1+1/√5)||z_par||² + (1−1/√5)||z_perp||² = ||X||²+||Y||² = ||r||² identically. The cross terms cancel algebraically; the check cannot fail unless the projector coefficients are mis-coded. It does not validate the cut-and-project. The load-bearing non-tautological check is the shell membership at PY:747-761.
Fix: compute P_perp from an independently constructed orthogonal complement (or from the second 4-plane) and compare, or relabel this as a consistency identity rather than a verification of the projection.

P2-4 — the RP-3 "log-free algebraic bound" is vacuous
Where: PY:1132-1145.
Mechanism: alg_ub = −ψ* Σ z_i (z_j−z_i)²/(2 max(z_i,z_j)²). Every term is ≤0, and for x ≠ c* at least one z_i ≠ z_j, so alg_ub < 0 automatically. It is not an upper bound on dV/dt (the constants/extra z_i/max factor do not come from a proved inequality), so it cannot corroborate the interval certificate. It is a manifestly negative quadratic form.
Fix: derive and assert the correct dissipation inequality (with the right constant and direction), or label this a heuristic positivity sanity check and remove "certifies … via … log-free … bounds" from DOC:74.

P2-5 — the 16-point Bloch winding is not exact for all gapped (t1,t2)
Where: PY:1239-1301.
Mechanism: the 16 Pythagorean points are not equally spaced (largest gap ≈36.87°), so the inscribed 16-gon encloses the origin only while |t1/t2| is below its support radius (≈0.949), not for all |t1|≠|t2|. For 0.949<|t1/t2|<1 the polygon winding is 0 while the true circle winding is ±1, and the function raises `ERR_CAUCHY_WINDING_MISMATCH` because `cauchy_expected` (PY:1299) pins the analytic answer. It is fail-closed (no wrong return), but the docstring/claim of exactness "around 16 ordered Pythagorean points" is broader than the method supports, and the accepted value is effectively oracle-pinned by the closed form.
Fix: document the domain |t1/t2| < cos(max angular gap/2), or evaluate the argument principle exactly (e.g., rational Cauchy index / zero count) instead of a 16-gon.

P2-6 — N1 novelty labels overstate classical results
Where: CARDS:382-383; DOC:27-28.
Mechanism: the 600-cell spherical 11-design, the E8→H4 (Elser–Sloane) fold, the D4 5-design, and the Girih Z[ζ5] inflation are classical N0 mathematics. The new contribution is the exact rational certificate/implementation, not a new theorem. RP-1's "N1" is an upstream Lean GAP.md audit observation, not a mathematical novelty. The ledger presents these as N1 alongside N0.
Fix: reclassify as N0 with an explicit "N1 = first exact rational certification" scope, or move the N1 claim to a verification-artifact column.

P2-7 — comment/narrative sign and sentinel drift
Where: PY:1831 comment says "R_+ = [α−1, η]" but the code (PY:1832-1833) uses [1−α, −η] and verifies the residual; PY:946 comment says "−49:40000" while PY:963-965 requires +49/40000; CARDS:400 says "cancels_locks=[]" while the cards actually carry `["NO_FORCED_BRIDGE"]` (CARDS:14-15 etc.; DOC:148 states the sentinel correctly).
Mechanism: none affect results (the residual and the +49/40000 assertions pass), but they are exactly the "scratch/parity" hygiene the dossier claims is zero.
Fix: correct the two sign comments and the CARDS:400 wording to `["NO_FORCED_BRIDGE"]`.

P2-8 — residual cross-domain scope and a square-matrix tautology
Where: CARDS:90 (`TWO_BPW_SERIAL_LOOP_NOISE` on the RP-2 geometry card) and PREVIEW:40 (`GATE_K2_HARD_TOKENS_AT_GE_4P125_BPW`); PY:1344-1351.
Mechanism: the 2 bpw/K2 serial-loop hazard is a target-side quantization term, not a hazard of the E8→H4 operator; the P0-2 closure claims cross-domain terms were purged, but this hazard remains on the card. Separately, for the 12×12 square ring compatibility matrix, dim ker R = dim ker R^T is automatic by rank–nullity; "simultaneously hosts dim ker R=1 AND dim ker R^T=1" is one fact, not two. The nontrivial, independently checked content is the 4096:1 / 1024:1 localization, which is correct.
Fix: scope the K2/2-bpw hazard to the braid/target side (or remove it from the card), and reword the ring claim as "isostatic ring with a floppy mode, hence a self-stress; both localize at opposite walls" rather than presenting the two kernel dimensions as independent witnesses.

============================================================
CONFIRMED STRENGTHS / NON-ISSUES
============================================================
1. Provenance is real: all five SHA-256 values match; `--json` stream hashes to `eec5c628…`; payload hashes to `2a82902e…`; three `-I` modes are bit-identical; runtime 1.61 s.
2. Purity claims hold: no `**`, no `pow(`, no bare `assert`, no `/` outside comments/docstrings; the only float-looking tokens are in prose. `Fraction`/`int` throughout, `allow_nan=False`, `math.gcd` only.
3. Guards are present and exercised: `q_ratio` zero-denominator, `det_q`/`rank_q`/`nullspace_q` empty and singular paths, `solve_linear_q` singularity, `--selftest` determinism. `--selftest` genuinely runs (not dead).
4. RP-1 is correct: the rooted in-trees t0=175, t1=127, t2=142 sum to 444 and equal the Kirchhoff cofactors; J=971/444; TUR lower bound 7.6708 gives (2D/J²)σ_lb≈2.31≥2. The homogeneous ring's 2D=J²=4/9 (so the TUR reduces to σ≥2) is consistent, and the irreversible limit reproduces renewal theory (2D=1/9).
5. RP-2 is a genuine cut-and-project: 240 E8 roots (112 D8 + 128 even spinor), Gram det 1, explicit rational orthogonal O8, bijective 120/120 disjoint shells, and all 1,364 monomials of degree 1..11 exact with a sharp 1:4096 failure at degree 12; D4 defects 1:64 (axis) and 49:40000 (skew) are exactly as stated. Girih M_τ is verified column-by-column; det 1, trace 6; 5-step perp bound 3289/500000.
6. RP-3 is correct on the load-bearing path: δ=0, WR, mass conservation, c* solves k01c0²=k12c1c2=k20c1², 36/36 grid points have a rigorous negative interval upper bound for all five rate families; the 10× is a prose error only.
7. RP-4's exact results are right: R_T=1 ↔ 65536:1 left, R_T=0 ↔ 1:65536 right, 12-site ring 4096:1/1024:1, 9×9 symmetric Laplacian 1:1, 9→8→7 truss 18:1 at zero strain. (The winding method's generality is the only caveat.)
8. RP-5's linear algebra is right where it counts: [[6,0,4]] min weight 4 and 20/20 cuts vs GHZ 0/20; radial 36,600/38,760=305/323 matches the combinatorial count exactly (C(20,6)−2,160)/C(20,6); cyclic 4-erasures 1,365/1,365 and 6-erasures 4,795/5,005=137/143. The exhaustive `f2_ok == tree_ok` assertion is a meaningful independent cross-check.
9. RP-6's exact arithmetic is right: K=1, 21025/576, 10000/199 from direct left/right eigenvectors in Q(i√(1−α²)); the Cayley 40-step peak is 54.3145; the continuous t=10 bracket is [54.269374, 54.269455], inside [54.269,54.270]; the reciprocal null is exactly 1:1.
10. RP-7 is right: 2,120/2,120 single-fault recoveries (20 positions × 106 offsets), the 0→2431 t+1 alias is a correct Law-4 witness, (7,4) fails closed, (8,4) recovers, M_9 bit_length 144 covers the 143-bit unsigned range, and the 24 permutations agree.
11. All 10 R5 controls are genuine: each feeds an invalid/boundary input into the real verifier and asserts the specific real error code; none self-throws before the invariant, and R5_6/R5_7 combine two real checks without masking.
12. The `***` in the displayed receipt is not a defect: `grep -c` is 0 and the on-disk denominators are full integers; the sha proves the file is intact. This should not be reported as a provenance failure.

session_id: local-9b036b23af8b6d7ac804d68c92fb01e7fa496fb5d204972b11d3569ffc9f17f6
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Raw Critique

~~~~text
All 5 files read completely (9 parallel batches, 2,335 + 448 + 207 + 141 + 158 lines). Audit complete — no defects found; every cross-check between dossier, cards, preview, verdict, and code is internally consistent.

## Verdict: `PASS`

**Severity Counts:** `P0: 0 | P1: 0 | P2: 0`

## R1 Closure Checklist

| ID | Status | Evidence (anchored to read slices) |
|---|---|---|
| P0-1 | CLOSED | `CARDS_REALITY_FRONTIER_CANDIDATES.json:1-448` — all 7 cards `status=CONDITIONAL`, `evidence_tag=STAGE1_EXACT_Q`, `oracle_mode=ORACLE=exact`; `REALITY_PATTERNS_BRAID_PREVIEW.json:1-141` — `resurrectable_dead_ends_from_rp: []`, 0 resurrections; no `PROVED_LEAN`/`BLIND_15_SEED`/`VERIFIED`/`sm_86` strings present |
| P0-2 | CLOSED | Cards: RP-1,3,4,5,6,7 `cancels_locks=["NO_FORCED_BRIDGE"]`; `CAUSAL_DAG` in `forbidden_spaces` of RP-1 and RP-6 cards; only RP-2 retains typed bridge to `kill:qsa_zero_shot_cataglyphis` (`LOW_BIT_CUBIC_BIAS_D3`, `SINGLE_SHELL_D4_ANGULAR_VARIANCE_WALL`), preview marks `target_status=HONEST_KILLED`, `novelty_status=NEW_UNEXPLORED` |
| P1-1 | CLOSED | `verify_reality_patterns_dec05.py` slice 1-500, `tur_3state_ring_exact` (~L430-460): in-trees `t0=p1p2+q0p2+q0q1`, `t1=p2p0+p0q1+q1q2`, `t2=p0p1+q2p1+q2q0` verified component-wise equal to Kirchhoff cofactors; `([7,11,13],[2,3,5])→S=444:1` asserted in `run_probe_rp1` (~L497) and matches verdict JSON |
| P1-2 | CLOSED | Slice 501-1000, `build_standard_e8_roots_and_fold_h4` (~L700-800): 112 D8 + 128 spinor = 240 roots, Gram det=1, O_8 orthogonality asserted, bijective `[120,120]` shell split, Minkowski form `=2` asserted per root |
| P1-3 | CLOSED | `verify_s3_monomial_design` (~L830-900): all 1,364 deg 1..11 monomials in QSqrt5 (both `.a`/`.b`), sharp deg-12 `1:4096`, directional D4 deg-6 `1:64` vs `49:40000` asserted in `run_probe_rp2` (~L905) |
| P1-4 | CLOSED | Slice 1001-1500, `verify_deficiency_zero_bimolecular_lyapunov` (~L1060-1150): algebraic `c*(k)` over 5 rate families, 36/36 grid points, dual interval + log-free quadratic `dV/dt<0`, `(x-c*)·f(x)<0`, labeled 5-step Euler `dt=1/6` in `run_probe_rp3` (~L1240) |
| P1-5 | CLOSED | Slice 1001-1500/slice 1501-2000: `kane_lubensky_bloch_winding` (16-pt S¹(Q), Cauchy cross-check), 12-site ring `dim ker R=dim ker R^T=1` (`4096:1`/`1024:1`), 9×9 symmetric `L=B^TB` `1:1`, 9→8→7 truss `18:1` at 0 strain — all match verdict JSON |
| P1-6 | CLOSED | Slice 1501-2000, `contract_bell_pair_f2` + `verify_f2_central_logical_recovery` (~L1560-1700): symplectic Bell update mathematically sound (anticommuting-pivot replacement + span elimination `za==zb`, `xa==xb` guaranteed by commutation); `305:323`, `1365:1365`, `137:143` asserted and match verdict |
| P1-7 | CLOSED | Slice 2001-2335, `run_probe_rp7` (~L2010-2110): `modinv_egcd`, sorted/coprime/range guards, exhaustive `2120:2120`, sharp `0→2431` alias, `(7,4)` fail-closed, `(8,4)` recovery, `(12,9)` `bit_length==144`/143-bit — all match verdict |
| P1-8 | CLOSED | Slice 2001-2335, `run_r5_negative_controls` (~L2125-2285): 10 controls, each feeding genuine invalid input into the real domain function (zero self-throws), covering RP-1..RP-7; all `PASS` in verdict |
| P1-9 | CLOSED | Girih `SL(4,Z)` matrix + 5-step contraction `<77/200` (slice 501-1000 ~L940-980); Petermann from exact `QImagQuad` eigenvectors (slice 1501-2000 ~L1830-1900); 9-tuple Hopfield sweep + 6 TUR rings (slice 1-500 ~L470-500) |
| P2-1..P2-7 | CLOSED | Cayley `54.3145x` + continuous `[54.269,54.270]`=`401e⁻²` both certified (slice 1501-2000 ~L1910-1935); `disp_sq` naming; 143-bit scoping; `--selftest` wired in `main` (slice 2001-2335 ~L2315-2335); uniform `10/2` priors; preview `328→330`/`484→502`/`49→57` consistent with dossier Section 4 |

## Per-Pattern Matrix

| Pattern | Verdict | Key confirmations |
|---|---|---|
| RP-1 | PASS | Equilibrium locked `1:100` across 9 tuples; driven suppression `≈8198.76x`; in-trees == Kirchhoff (`444:1`); TUR `(2D/J²)σ_lb ≥ 2` on all 6 rings |
| RP-2 | PASS | 240 E8 roots → `[120,120]` shells, Minkowski `=2`; `0/1364` fails deg 1..11; D4 5-design with directional deg-6 defects; Girih det=1, tr=6, perp `<77/200` |
| RP-3 | PASS | δ=0/WR/mass-conservation gates; Schlogl δ=1; unilateral fails WR; `dV/dt<0` 36/36 × 5 rates via both bounds; Euler labeled |
| RP-4 | PASS | Winding `R_T∈{0,1}` with Cauchy check; `65536:1`/`1:65536`; ring self-stress `1024:1`; truss `[0,1]→[0,0]→[1,0]`, `18:1` @ 0 strain |
| RP-5 | PASS | `[[6,0,4]]` d=4, `20:20` vs GHZ `0:20`; Bell contraction exact over F₂; `305:323`, `1365:1365`, `137:143` |
| RP-6 | PASS | `K_eig` `1:1`/`21025:576`/`10000:199`; Cayley `54.3145x`; continuous `[54.269,54.270]`; reciprocal null `1:1` |
| RP-7 | PASS | `2120:2120` exhaustive; sharp `0→2431`; `(7,4)` fail-closed; `(8,4)` recovers; 143-bit range `bit_length=144`; 24-perm invariance |
| R5 | PASS | 10/10 domain-valid negative controls, zero self-throws |
| Cards/Preview | PASS | Honest CONDITIONAL/STAGE1_EXACT_Q/ORACLE=exact tags; 0 resurrections; Law-5 discipline held; ev/cost and summary counts internally consistent (`1068/65 = 16.4308 = (534/5)/(13/2)`) |

## Findings

None. `P0: 0 | P1: 0 | P2: 0`.

## Confirmed Strengths / Non-Issues

- **Exact-Q purity**: only `Fraction`/`int` arithmetic; division solely via `q_ratio`; exponentiation via `q_pow_nonneg`/`int_pow_nonneg`/`q5_pow`; `//` only inside `modinv_egcd`; `require_true` everywhere, no bare asserts; `math.gcd` is the sole math call; empty-matrix guards in `det_q`/`rank_q`/`nullspace_q`/`rank_f2` exercised by `--selftest`.
- **`rational_ln_interval`**: r=1, r<1 (negation swap), r>1, and k<0 shift branches all keep bound direction correct; selftest pins ln(1)=[0,0].
- **RP-4 winding**: discrete quadrant method is cross-asserted against the exact Cauchy/argument-principle value, so sampling can't silently mis-wind; gap-closed `|t1|=|t2|` rejected (R5_6).
- **RP-5 decoder**: rank-increase-of-2 on erased∪bulk vs outer-bulk columns is the genuine F₂ correctability condition; contraction elimination is exact given mutual commutation.
- **RP-7 decoder**: fail-closed unique-candidate logic correctly exhibits the sharp t+1 alias rather than hiding it.

Note on citations: line numbers are anchored to the exact 500-line read slices (1-500, 501-1000, 1001-1500, 1501-2000, 2001-2335); per constraint, no shell/grep was used to refine them further.
~~~~
