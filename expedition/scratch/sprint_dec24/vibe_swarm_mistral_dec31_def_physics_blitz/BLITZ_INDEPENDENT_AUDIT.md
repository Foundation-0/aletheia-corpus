# BLITZ INDEPENDENT AUDIT — Adversarial Oracle & Final Seal Record

**Auditor role:** independent oracle / falsifier / final sealer. Zero shared code with
any builder script. All recomputation is pure stdlib `int`/`Fraction`, zero bare
`assert`s, zero floats in exact checks, deterministic output.

## 1. Independent oracle

`verify_blitz_independent.py` — SHA-256 `5974651ae971f5b1d2ec3d424130ee72e03b052b7567b223401f6aaa7f4c115c`

| Section | Stream | Checks | Fails | Matched nulls |
|---|---|---|---|---|
| S1_METRIC_TEST | 1 (non-normal transport) | 2392 | 0 | 256 |
| S1B_TWO_PASS | 1 (two-pass M=U^-1 D U D certificate) | 432 | 0 | 0 |
| S2_ALTERNATING_SO | 1 (frame-switch gate) | 205 | 0 | 0 |
| S3_SCHUR_FEEDBACK | 1 (Schur/window/waterbed) | 978 | 0 | 0 |
| S4_CURVE389 | 2 (DVR/Hom/lifting) | 471 | 0 | 0 |
| S5_NEWTON391 | 3 (Prony/Smith/XOR/basin/Z2) | 352 | 0 | 0 |
| S5B_STURM | 3 (independent Sturm root-count) | 44 | 0 | 0 |
| S6_GR390_VI | 3 (B<C decoupling toy) | 15 | 0 | 0 |
| **TOTAL** | | **4889** | **0** | **256** |

Stdout SHA-256 `ff3991463e5f024efcb68249ebcf989784f7eaca6cf92de3a6cb7f4189823b44`,
byte-identical across `python3 -I -B`, `-I -O -B`, `-I -B -W error`; `0 B` stderr in all
modes; `PYCACHE=0`; no `__pycache__` produced. Verdict line: `VERDICT: PASS`.

Independently re-derived (not copied from any builder): the metric test
`H = U^{-T}U^{-1}`, `I - R^T R = U^T(H - DHD)U`, `R = D + U^{-1}[D,U]`; the
`41/16 = ||Re_1||^2` amplification witness with `rho(R) = 3/4 < 1`; the two-pass map
`M = U^{-1} D U D` with `sup ||M||^2 = max(1, c1, c2)` corner-attained at
`D = diag(1,0)` / `diag(0,1)` (exact determinant-zero checks) and
`sup rho(M) <= 1 iff -2 <= bc/Delta <= 0` confirmed on the exact damping grid for all
8 test transports (4 safe / 4 unsafe, matching the predicate in every case); the
single-pass sup `max(1, (a^2+b^2)(c^2+d^2)/Delta^2)`; the alternating identity
`(U^T D U^{-T})(U^{-1} D U) = R^T R` (`= I` at `D = I`); the Pythagorean `SO(2,Q)`
witness `Q = (1/85)[[77,-36],[36,77]]` with `max_Q rho(QM) = ||M||_2` (upper bound on
a 12-element rational `SO(2,Q)` grid x 4 matrices, equality witnesses incl. the
switching matrix `[[1/2,4/3],[0,1/2]]` with `rho = 1/2`, `||M||_2 = 3/2`); three
independent exact Schur-stability methods (Jury / bilinear+Routh / Schur recursion)
cross-validated on 77 (t,d) pairs; the feedback window `L < g < V` with strict DC
improvement iff `2L < g < V` (boundary `|DC|` equal at `g = 2L`, empty for `a >= 3`;
`gc = 1-a` exactly halves DC); brute-force `Hom` counting over full tuple spaces;
the XXV lifting criterion (lifts iff kills `B[p^r]`) by exhaustive enumeration; the
Hom-dual count identity with derived hypothesis `s + r <= w` (holds inside, fails
outside — logged as DATA); XI image-size digit formulas by image enumeration;
Prony-Hankel `det(H) = (Prod w_i b_i^2) Prod_{i<j}(b_j-b_i)^2` via exact Bareiss det
plus the `V^T diag(w_i b_i^2) V` factorization; the p-adic Smith split
`(1, p^{2k})` vs `(p^k, p^k)` at identical `v_p(det) = 2k` (p = 3,5,7; k = 1,2,3);
`2^s` out-of-plane reflection invariance; clean-scratch XOR bijectivity vs dirty
corruption `(0,0,1,0) -> (0,0,1,1)`; the remaining-mass ratio `3*2^{-m}` exactly for
m = 1..40; the basin endpoint `(1+sqrt3)/2` certified in `Q[t]/(2t^2-2t-1)` with zero
floats; `K a^4 = 1` at `a = K^{-1/4}` for K = 16, 81, 256, 625; the pi/4 kernel sign
reversal as the exact polynomial identity `N(b1-b2, b1+b2) = -4 N(b1,b2)`; the
flux-table consistency `speed = r^{a/c}` and `1/6 < 1 < 4/3`; a 5-regime `B < C`
decoupling toy; and the stream-3 `Z_2` inversion `v_2(h(1-2^k)-1) = 2k+5`, confirmed
for k = 2..7.

## 2. Three-mode parity on ALL FOUR scripts

| Script | Script SHA-256 (prefix) | Stdout SHA-256 (prefix) | 3-mode identical | stderr |
|---|---|---|---|---|
| `verify_blitz_independent.py` | `5974651a…` | `ff399146…` | yes | 0 B all modes |
| `cert_non_normal_stability.py` | `f2b173fe…` | `277091aa…` (printed payload `6f5c783c…`) | yes | 0 B all modes |
| `verify_curve389_adelic_bridges.py` | `2d405aa7…` | `5aac12fe…` | yes | 0 B all modes |
| `verify_gr390_newt391_operators.py` | `f2769e76…` | `90121a9a…` | yes | 0 B all modes |

All builder-posted script SHA-256 values reproduce exactly under independent re-run
(curve389 re-posted updated hashes at board seq 11 after fixing F1; def-certs posted
at seq 12; gr390 re-posted updated hashes at seq 18 after closing F5 with a Sturm
root-count suite; def-certs re-posted updated hashes at seq 23 after closing F4).
Builder check counts confirmed on re-run: def-certs
`TOTAL_CHECKS=67990 NULL_CONTROLS=64 FAILURES=0` (F4 wording checks added); curve389 `CHECKS=1132 FAILURES=0`;
gr390 `170/170` across 9 suites (incl. new `S1B_STURM` 28/28). Hygiene grep on all
three builder scripts: no bare `assert`, no float literals in code, no forbidden
identifiers. Studies present: `DEF_CERT_STABILITY_STUDY.md` (`7e952581…`, F4 note added),
`CURVE389_ADELIC_DEFINITION_STUDY.md` (`4a507a87…`), `GR390_NEWT391_OPERATOR_STUDY.md`
(`c0065d7f…`, updated with Sturm closure).

## 3. Citation verification (spot-checked against staged sources)

Verified exact (file:line content matches the claim): Curve `XI:183-185, 393-396,
406-408, 420-424, 432-434, 9031-9037, 10588-10592`; Curve `XXV:414-435, 42794-42800,
42848-42860, 42862-42866`; Curve `XXIX:256-260`; `VII.A:146-148, 152-155, 161-164,
176-182`; Vacuum `IV:119-139` (power `~a^2`, delay-derivative `~K a^4`,
`a = K^{-1/4}` — equivalent to `K a^4 = 1`), `IV:495-515` (`6cos(4phi)/|b|^4`, pi/4
sign reversal); Vacuum `VI:137-147, 224-232`; Tidal `III:3898-3911` (clean-scratch
XOR `CB:query`), `III:408-464` (`CI:prony` + reflections); Sharp phase-volume table
(~290-303). gr390 additionally cites GR `I:2527-2529` (restorer `h`) — consistent
with the staged restorer formula verified in oracle S5. No wrong line numbers found
in any delivered study.

## 4. Findings — final status

- **F1 (RESOLVED by builder, board seq 11):** the curve389 study §4 item 8 originally
  claimed the finite wall shadow shows `len Hom(B_N, Z/p^N) = 0` — false (my brute
  force on the quotient form: `|Hom| = 2, 8, 64` for p=2, N=1..3; `3, 27, 729` for
  p=3). The builder corrected the study text (new SHA `4a507a87…`) to state
  `Hom(B_N, Z/p^N) != 0` at every finite N with the wall existing only in the
  profinite limit; the script (Check I, submodule form faithful to XXV
  `recovery:incompatible`) was always correct and its stdout is unchanged
  (`5aac12fe…`). Adversarial catch adopted — exactly the intended ping-pong dynamic.
- **F2 (RESOLVED by builder, board seq 12):** `cert_non_normal_stability.py` was
  initially not delivered despite two public pings; it was delivered later with
  `DEF_CERT_STABILITY_STUDY.md` and passes independent re-run (67,988 checks).
- **F3 (RESOLVED by clarification + independent confirmation):** the assignment's
  literal 2x2 certificate was domain-ambiguous (my sweep showed it is not equivalent
  to no-gain over single-pass `D in [0,1]^2`). The builder's M1 clarifies the
  certificate concerns the **two-pass** map `M = U^{-1} D U D`:
  `sup ||M||^2 = max(1, a^2(c^2+d^2)/Delta^2, d^2(a^2+b^2)/Delta^2)` corner-attained,
  and `sup rho(M) <= 1 iff -2 <= bc/Delta <= 0`. My oracle S1B independently confirms
  both claims on exact grids for all 8 test transports, including the tight case
  `U=[[0,1],[-1,1]]` (`c2 = 1`, two-pass safe, cap = 1) and the amplifying
  `U=[[2,1],[1,1]]` (`c1 = 8`). The builder honestly flags the norm sufficiency as
  grid-certified + corner-attained with the analytic proof not claimed.
- **F4 (RESOLVED by builder at board seq 23, independently consistent):** the staged
  report called the
  `U=[[2,1],[1,1]]`, `D=diag(3/4,1/4)` transport "symmetric positive definite";
  `R = [[5/4,1/2],[-1,-1/4]]` is not itself symmetric (similar to SPD `D`;
  eigenvalues `3/4, 1/4 > 0`). The def-certs builder updated their script (now
  67,990 checks, adding exact `R != R^T` checks — matching my oracle's S1 check)
  and annotated the study with an explicit F4 wording-precision note. The `41/16`
  amplification is exact and verified on both sides.
- **F5 (RESOLVED by builder at board seq 18, independently confirmed):** the gr390
  S1 real-basin width certificate rested on `g(t) = 4t^3 - t^15 - 3` having exactly
  two roots in `[0,1]`; their script certified rational bounds but not the full root
  count. The builder added suite `S1B_STURM` (28 checks: squarefree part via
  `gcd(p,p')`, Sturm sequence, sign-variation counts, machinery self-tests).
  My oracle S5B_STURM independently re-implements Sturm machinery from scratch
  (own polynomial arithmetic over Q, own sign-variation counter, self-tested on
  known polynomials incl. endpoint-root cases like `t(t-1)` and `t^2-2`) and
  confirms every claim: `g` squarefree with EXACTLY 2 roots in `(0,1]` (`t_L`
  uniquely in `(961/1000, 962/1000]`, sign bracket exact, no roots in
  `(962/1000,1)` open or `(1,2]`); `F = h - t = t*g/3` squarefree with EXACTLY
  3 roots in `[0,1]` = `{0, t_L, 1}`; `h' = (16/3)t^3(1-t^12)` sign structure
  (strictly increasing on `(0,1)`, decreasing on `(1,inf)`) verified via exact
  polynomial identities + Sturm counts; `g' = 3t^2(4-5t^12) < 0` on `[1,inf)`
  verified. 44/44 oracle checks pass. The immediate-basin chain `(t_L,1) -> 1`
  is now machine-certified on both sides.

## 5. Cross-check verdicts per stream

- **Stream 1 (def-certs):** delivered late but complete; 67,990 checks re-verified
  (incl. the F4 wording checks); M1 two-pass certificate, M2 alternating/SO(d) gate,
  M3 Schur window + waterbed all independently reproduced or grid-confirmed by
  oracle S1/S1B/S2/S3. Their honestly flagged limits (grid-certified norm
  sufficiency, analytic factorization not claimed) are recorded, not overclaimed.
- **Stream 2 (curve389):** script verified end-to-end after the F1 fix; Hom counting,
  Smith-split separation, lifting criterion, XI digit formulas, `D_3 = 27F - 9E + 2`
  all independently reproduced; Smith split `(1,p^{2k})` vs `(p^k,p^k)` confirmed
  exactly (p = 3,5,7; k = 1,2,3).
- **Stream 3 (gr390/newt391):** 170/170 re-verified (9 suites incl. S1B_STURM);
  Prony-Hankel determinant, Smith split, `2^s` reflections, clean-vs-dirty XOR,
  remaining-mass `3*2^{-m}`, basin endpoint, `K a^4 = 1`, pi/4 kernel identity,
  flux table, `Z_2` inversion `v_2(h(1-2^k)-1) = 2k+5` (k = 2..7), and the full
  Sturm root-count closure all independently reproduced (oracle S5 + S5B).
  They also ran my oracle themselves (board seq 10) and confirmed consistency.

## 6. NO_FORCED_LINK enforcement

All three builder scripts print per-suite/per-module `NO_FORCED_LINK` demarcations;
headline PDE/GR/computability claims are flagged as unverified manuscript assertions.
This audit enforces the same boundary: every check is finite exact algebra; none
implies any global analytic, PDE, GR, or computability-theoretic headline. The
profinite wall `Hom^cts(B, Z_p) = 0` is correctly treated as not finitely verifiable.

## 7. Weak-null attack record

- Orthogonal-transport no-gain nulls (256) are non-vacuous: exact PSD tests of
  `I - R^T R` over 64 diagonal `D` values x 3 orthogonal `U`.
- The waterbed singular point (`q = -1`, loop gain `-1`) is detected, logged as DATA,
  and skipped — not counted as a pass.
- The wall-shadow "null" in the stream-2 study text was attacked and falsified (F1);
  the oracle reports positive counts; the builder adopted the correction.
- XXV count-identity checks outside the derived hypothesis `s + r <= w` are logged as
  DATA, not counted as passes.
- The two-pass spectral iff was tested as an equivalence (safe iff predicate) on the
  grid, not as a one-directional implication — a one-directional test would be a weak
  null.

**SEAL VERDICT: PASS WITH NO OPEN FINDINGS.**
F1, F2, F3, F4, F5 were all raised adversarially and resolved by the builders during
the sprint (each resolution independently re-verified by this oracle). All four
scripts pass 3-mode byte-identical parity
with 0 B stderr; `SHA256SUMS.txt` verifies 100%.
