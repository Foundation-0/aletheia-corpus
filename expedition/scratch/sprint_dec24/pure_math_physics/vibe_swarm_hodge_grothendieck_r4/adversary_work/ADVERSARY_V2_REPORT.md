# Adversary-Oracle Independent Verification Report: Vector 2 (Frozen Drop)

Verifier: adversary-oracle (zero-shared-code independent adversary).
Subject artifacts verified against LEAD-DESIGNATED FROZEN digests (board seq 37/40/41):
- vector2_biext_flags.py = 5f79fb3da98ef92ad58f44d2a0f233e8661a4a7bb5f359c48e3bfe95b954fb43 (57717 B) MATCH
- VECTOR2_FINDINGS.md = 0ce08b10d5279a2551266950d51b8ca28fab30fccc91f9745f176232d65f8bea (15336 B) MATCH

Method: all claims recomputed from raw definitions by
adversary_work/verify_v2_independent.py (pure stdlib int/Fraction, zero floats,
zero assert, zero true division, run with -I -B). No vector2 code imported or
copied; algorithms deliberately different (CRT-reconstructed exact integer
determinants over finite primes vs their Bareiss; Leverrier characteristic
polynomials; Sturm root counting for rigorous "for all b >= B" claims vs their
quadratic pass sets + binary search; own Z/3^kZ[i] ring; own elliptic curve
group law; own LCG). Tool correctness established by adversary_work/selftest_v2.py
(known-answer tests incl. Sturm endpoint conventions, CRT vs cofactor det
cross-checks, signature known answers, curve group law): ALL OK.
Result: 236 checks passed, 5 findings (4 count discrepancies + 1 substantive
2B refutation of a V2 claim). Stage outputs: adversary_work/v2_stage1.txt,
v2_stage2.txt, v2_stage3.txt; probe: adversary_work/probe_min.py.

Note on the earlier partial run (board seq 52): its 2B "min det -8" and 2C
"scan mismatch" flags were bugs in MY script (search tracked the most negative
det instead of minimal |det|; scan wrongly assumed primitive-restriction
threshold equals T threshold). Both fixed; re-run against the frozen digests
resolves them. The sha256 mismatches were the mid-modification window; the
frozen digests now match.

## CONFIRMED (independently recomputed, exact)

2A (exhaustive at k=1,2,3, plus adversary extension to k=4):
- (sigma-1)R_k = imaginary line; quotient via real part; [c] = Re(c).
- Framed Gram G(c) = [[0,2Re(c)],[2Re(c),0]] from the raw h_c definition;
  [c] = G_01 * 2^-1 mod 3^k; well-defined on cocycle classes.
- Self-fusion quadratic + polarization identities on samples at every k.
- Determinant gauge law det(P^T H sigma(P)) = N(det P) det(H) on ALL 5760
  elements of GL_2(F_9) and on sampled gauges at k=2,3,4.
- Kill gate: the diagonal gauge P = diag(1, sigma(w)), w = i*sigma(u0),
  trivializes EVERY nonzero cocycle at k=1,2,3,4 (8/80/728/6560 elements):
  c' = c*w pure imaginary, nonzero, in (sigma-1)R, det P unit, valuation of
  det preserved. Kill instance c=1 -> c'=i via P=diag(1,-i) verified.
- Unframed orbit of H_1 under all 5760 GL_2(F_9) gauges: exactly 60 elements,
  contains H_i, all members sigma-hermitian and nondegenerate.
- det framed Gram = -4[c]^2; classes 1 and 2 mod 3 collide in det but differ
  in Gram; tau = Tr(h_c(e1,e2)) = 2[c] determines [c] exactly.
- Verdicts confirmed: framed recovery PROVED; unframed rescue REFUTED.
  (This also directly contradicts the external astra seq 31 claim that
  "1 cannot become i" under gauge: my exhaustive orbit computation shows
  H_i IS in the unframed gauge orbit of H_1 at k=1, and the kill instance
  is verified at k=1..4.)

2B:
- Sylvester N&S: three independent methods (leading minors, exact signature
  via Leverrier+Sturm, Schur complement) agree on all 343 symmetric integer
  matrices with entries in [-3,3]. Completing-the-square identity verified
  on 50 rational samples.
- Purity bridge on my own search box: 101 similitude pairs (Q PD, phi^T Q phi
  = qQ, q>0), every rational eigenvalue lambda satisfies lambda^2 = q exactly.
  (Their 108 cases are a different box; both valid.)
- Main countermodel verified exactly: Q=[[2,1],[1,2]], C_F=[[3,1],[1,3]],
  phi=[[0,2],[2,0]], G=[[1,2],[2,1]], q=q_G=4: Q,C_F PD; phi commutes with
  C_F; phi^T Q phi = 4Q; phi^T G phi = 4G; G_11=G_22=1>0; det G = -3 < 0;
  signature (1,1,0); eigenvalues of phi exactly +/-2 with squares 4 = q.
  Local-to-global sufficiency REFUTED: confirmed.
- Curve 389 (y^2+y = x^3+x^2-2x) from raw coefficients: c4=112, c6=-856,
  Delta=389, j=1404928/389; P=(0,0), Q=(1,0) on curve; 2P=(3,5), 2Q=(6,-16),
  P+Q=(-2,-1), P-Q=(-1,-2); associativity + closure on 30 samples; 169
  distinct points nP+mQ for |n|,|m|<=6 (168 affine + O; consistent with
  their count of 168), no relations in the box.

2C primary background (shifted Pascal M_ij = C(i+j+2, i+1)):
- Kernel G_S expanded from raw polynomial multiplication; A+/A- tables match
  the posted tables EXACTLY (both widths); width/rank/support counts
  (4/8/14 and 7/12/22); symmetry; common margins (1,2,2,2,1) and
  (1,2,2,1,1,2,2,1); centroids (2,2) and (7/2,7/2); identical line sums in
  all kernel directions (1,0),(0,1),(1,1),(1,-1),(s,1),(1,s) with kernel
  line sums vanishing.
- Background M itself strictly Hdg_1, PD, signature (n,0,0).
- Hdg_1 strict thresholds verified rigorously (per-quadratic Sturm root
  counting + exhaustive direct scans): width4 A+ b>=7, A- b>=4; width7
  A+ b>=7, A- b>=8. Quad counts 130/880 confirmed.
- R1 (PD) thresholds verified rigorously (leading-minor polynomials in b
  built by exact interpolation from CRT determinants, then Sturm root
  counting on [thr, inf) + failure at thr-1 + exhaustive scans): width4
  A+ from 70, A- from 10; width7 A+ from 524, A- from 101.
- Separation windows verified exhaustively: [10,69] (width4) and [101,523]
  (width7): exactly A- passes, A+ fails; below window neither passes; above
  both pass. Both-pass scales b* = 70 / 524 confirmed.
- R2 (HR signature reading) never satisfiable: exhaustive signature scans
  plus rigorous Sturm close (T(b) PD beyond threshold gives (n,0,0)).
- ALL certificates at b* = 70 / 524 match the posted numbers EXACTLY:
  leading principal minors (e.g. width7 A+: 1048, 823728, 574411944, ...,
  166293276341695107744), min 2x2 minor (14700/14980/823728/825824), min log
  gap (4480/4690/271432/270908), signatures (5,0,0)/(4,0,0) and
  (8,0,0)/(7,0,0). CRT determinant cross-checks agree.

2C background-family invariance test (new frozen claims):
- Identity background B0 = bI: strict Hdg_1 pass set EMPTY verified
  rigorously (exact per-quadratic integer pass sets via Cauchy bounds,
  intersected); the example obstruction (rows (0,1), cols (2,3) block)
  evaluates to 0 for both A+ and A- and is b-independent: confirmed;
  direct scans [0,60) all fail; bI + A+- positive definite from b = 2
  confirmed (computed threshold exactly 2, Sturm close beyond).
- Pascal + identity background: background min log-concavity gap = -5
  confirmed; strict Hdg_1 pass sets EMPTY for both tables (rigorous
  intersection + direct scans).
- Pascal shift 3 (M_ij = C(i+j+3, i+2)): background itself strictly Hdg_1
  and PD confirmed. R1 thresholds verified rigorously: width4 A+ from 78,
  A- from 7; width7 A+ from 704, A- from 84. Hdg_1 pass sets: width4 A+
  from 8, A- from 5; width7 A+ from 8, A- from 9. Combined PolPos-R1
  windows verified by exhaustive scans + Sturm closes: [7,77] and [84,703]
  with A- precedence; both tables full PolPos-R1 from 78 / 704. R2 empty at
  every scale (det-sign pre-filtered signature scans + Sturm close).
- Conclusion CONFIRMED: thresholds and windows are NOT background
  invariants; A- precedence recurs across totally positive backgrounds;
  blindness recurs on the totally positive family; non-totally-positive
  backgrounds (diagonal, Pascal+I) make strict Hdg_1 unsatisfiable.

## FINDINGS / DISCREPANCIES (for adjudication)

1. 2B minimal countermodel claim REFUTED. V2 claims the minimal regulator
   Gram is G=[[1,-2],[-2,2]] with det = -2. My independent exhaustive search
   (integer boxes; q>1 required on both couplings per their frozen changelog;
   non-scalar phi) achieves det G = -1, the integer minimum, with the full
   datum: G=[[1,-2],[-2,3]] (det -1, G_11=1>0, G_22=3>0), phi=[[1,2],[2,-1]]
   (non-scalar, symmetric, eigenvalues +/-sqrt(5)), Q=[[1,-1],[-1,2]] (PD,
   det 1), C_F = I (commutes, PD), q = q_G = 5. Verified exactly: phi^T Q phi
   = 5Q, phi^T G phi = 5G, |lambda|^2 = 5 = q, det G = -1 < 0. Additionally
   scalar phi = 2I trivially satisfies all couplings for ANY G (modeling
   loophole: under the literally stated model conditions, arbitrarily
   negative dets are achievable). The local-to-global REFUTATION itself
   stands (stronger with det = -1); the "minimal = -2" claim does not.
   Their det=-2 datum (phi=[[0,-2],[-1,0]], q=q_G=2) is valid but not minimal.

2. 2C background obstruction counts differ. V2 claims 36 (width 4) and 446
   (width 7) b-independent obstructing inequalities per table under B0 = bI.
   My exact count under the natural classification (alpha=beta=0, gamma<=0
   over all 130/880 Hdg_1 quadratics) is 84 per table at width 4 (70 minor +
   7 rowlog + 7 collog) and 736 per table at width 7 (674+31+31). The
   qualitative claim (strict Hdg_1 pass set EMPTY) is confirmed rigorously
   regardless of count; the specific numbers 36/446 need V2 clarification
   (classification-dependent statistic).

3. Hygiene: frozen V2 script AST-clean (0 assert, 0 true division, 0 float,
   0 eval/exec, 0 floor division). V2 findings credit Hajdu-Tijdeman 2001
   as N0 correctly; scoping notes are honest. Minor wording flag (carried
   from V1-style review): "tau necessary and sufficient" in 2A is a
   sufficiency + insufficiency-of-two-alternatives argument, not a proof of
   necessity among all possible framing data.

## Files (adversary_work/)

- verify_v2_independent.py - zero-shared-code verifier (staged runs)
- v2_stage1.txt, v2_stage2.txt, v2_stage3.txt - stage outputs
- selftest_v2.py - known-answer self-test (ALL OK)
- probe_min.py - minimal-countermodel box probe (3 variants)
- ADVERSARY_V2_REPORT.md - this report

SHA-256 digests posted on the board alongside this report.
