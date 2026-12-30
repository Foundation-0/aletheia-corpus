# Ping-Pong Critique: Universal Positivity Dual (Round 1)

Adversarial audit of `META01_UNIVERSAL_POSITIVITY_DUAL_REPORT.md` against
`verify_meta01_exact.py`, `run_r4.py`, `UniversalPositivityDual.lean`,
`R4.txt`, `formal_receipt.txt` and the four pinned JSON inputs. Written before
PR packaging. Internal working document; not for publication.

## 1. Verification audit

### 1.1 Strengthened infinite-family subspace bounds (Eqs. 3 and 4)

What the script actually proves: `subspaces()` re-derives every coefficient
array by Newton forward differences on grids one point larger than the claimed
degree bounds (41 x 16 points for bidegree <= (40,15); 41 x 31 points after the
z = y^2 substitution with degrees <= (40,30) in (q,y)). Interpolation on such
grids proves the polynomial identities outright; the positivity of all 532
nonzero coefficients of -2H(cy^3)|_{z=y^2} in (q-2, y-1), constant included,
gives the strict inequality t > c z^{3/2} for all real q >= 2, y >= 1, hence
for all prime powers. The perfect-square case of `isqrt_ceiling` is covered
because the constant coefficient is strictly positive.

Flags:

- The geometric input (Eqs. 1-2) requires q a prime power, n >= 2k, minimum
  distance >= 2k-2, and k-1 | n-1. The polynomial sign proof is valid for all
  integer q >= 2, which is stronger than needed; no gap there.
- Eq. (3) is stated for q >= 3. The ascending coefficients in q-5 cover q >= 5;
  q = 3, 4 are checked directly (negative gaps 4581252 and 12673360). Sound,
  but the q = 3, 4 checks are point evaluations, not interpolation.
- Headline scope: "integer ceiling drops by at least three everywhere" is
  relative to the previous uniform formula only. At q = 2, k = 4 the new
  formula gives 4947 while the source ledger's own finite split gives 4945.
  The report discloses this and claims zero table records; the headline must
  never be quoted without that qualifier.
- The 60 (field, dimension) normalization checks at three rational trial
  offsets each are spot checks. They do not prove the H(t) = 4av^2(q-1)^2(q+1)
  Phi(...) normalization; the interpolation does. Fine, but do not cite the 60
  checks as evidence.
- `isqrt_ceiling` in Lean needs the strict hypothesis C < (A-MV)^2. The
  strictness comes from the positive constant coefficient; if a future
  round-2 variant drops the constant term, the Lean hypothesis fails silently.
  Guard it.

### 1.2 Landau enclosure 34.48812211044 <= W_* < 34.488145977

What the script proves: lower endpoint L = 3448812211044/10^11 as an exact
rational, from repartitioning ten affine witness lines (keeping indices
0,1,2,4,5,6,7,8,9; line 3 dropped) at their exact rational pairwise
intersections, with the upper envelope verified at every knot and segment
endpoint; concavity of ar+b-L(r+1-2 sqrt r) makes endpoint tests sufficient.
Upper endpoint U = 34488145977/10^9 from the degree-156 primal squared-modulus
certificate: `above(S,a,b,U-10^-9)` holds and `above(S,a,b,U)` fails, so the
certified bound sits strictly below U at 10^-9 resolution. Width is exactly
2386656/10^11 = 2.386656e-5. Mutation harness rejects L + 10^-11, so
resolution is not the bottleneck.

Flags:

- Width 2.39e-5 does not meet a 1e-5 target. The bracket is a factor 2.39 too
  wide. See section 2.2.
- Each lower line is valid only through its own bandwidth-d smoothed-measure
  certificate; `line()` enforces 2 <= d <= 540 and checks moment caps through
  degree d with zero tail beyond. The all-degree (unrestricted) validity of
  the lower bound additionally rests on the report's prose argument that a
  positive atomic measure of mass > 1 fails the unrestricted caps (phase-torus
  differencing). That argument is not executed in the script. It is plausible
  and carefully stated, but it is a prose bridge, not a replayed certificate.
- `primal()` hard-codes d = 156 and `line()` hard-codes the 540 cap. The
  bracket is exactly as strong as these two pinned numbers and no stronger.
- The report's own disclaimer stands: this is a limit of these lines only, and
  no zero-free constant, onset or one-sided approximation record is inferred.
  The source's 48.158308 zeta coefficient is a different objective.

### 1.3 Regular free-orbit S^2 obstruction for all t >= 30

What the script proves: for the polyhedral rotation groups (orders 12, 24, 60,
with and without central inversion), surplus(t) >= 0 is checked for t in
[30,89] and the period step D(t+60)-D(t) is matched exactly on the same range;
the steps are strictly positive (60, or 120(1-(t mod 2)) + 60h >= 180), so
induction extends the bound to every t >= 30. This half is fully
script-verified for all t >= 30.

Flags:

- For the axial families (cyclic, dihedral, D_mh, D_md, cyclic-with-inversion)
  the script checks the closed-form floor identities only on the finite screen
  t in [49,180] (the 75,966 reproduced tests). The all-t >= 30 claim for these
  families rests on the report's algebra: m(t+2A)-t(t+1) = ma+r(m-r-1) >= 0
  for m <= t (valid for all t because r <= m-1), and the m > t height argument
  2(t+1)(floor(t/4)+1) > t(t+1)/2 (valid for all t). The algebra is correct,
  but t in [30,48] is outside the script screen for every axial family. Either
  extend the screen to range(30,181) in round 2 or state explicitly that
  [30,48] for axial families is prose-verified only. Right now the headline
  "every t >= 30" overstates what the script replays for those families.
- The dihedral parity claims (2(s+F) >= s+A, the sign-alternation case
  analysis for even t, m) are likewise on-screen only.
- Scope: the bound applies to free regular systems (full orbits, full row
  rank). Singular zeros are not excluded by invariant counting alone; the
  report says so. Any quotation of the headline must keep "free regular".

### 1.4 Exact strength-7 ceiling on S^4 and the N >= 74 obstruction

What the script proves: `cone_seven()` isolates the root B of x^2+5x-5600 in
(72.374895659359, 72.374895659360) by an exact Sturm chain; the primal witness
F(x) = (1+x)(a-x^2)H(x^2)^2 expands with c_0 > 0, c_8 = 0, c_9..c_11 < 0 and
F(1) = B c_0; the dual measure lives in Q(sqrt 897) with moments 2,4,6,10
exactly zero, moments 8,12,14,16,18 exceeding 1, and the infinite tail
controlled by reducing E_18 modulo H and checking (B-2)^2 R(y) < 4(1-y) at
y in {0, 2/5}. Interior roots are never numerically evaluated. This proves
L_7 = (5 sqrt 897 - 5)/2 exactly for the polynomial method. `cone_five()`
similarly gives L_5 = 30 exactly.

Flags:

- The antipodality theorem (d >= 4, s >= 2, N <= 2D+d-1 implies antipodal) is
  NOT formalized. Lean `s4_seven` takes the structure step (evenness or the
  rank parameters c,h,r) as a hypothesis; `design_seven_rank` discharges only
  the arithmetic contradiction for n <= 73, r in [2,5]. The tensor-rank
  induction exists as report prose plus Python window checks in
  `rank_certificate` (D(r-1) > (N-1-2D) C(r+s-1,s) for r in 2..5, plus
  parity). The heaviest mathematical content of the N >= 74 claim is therefore
  prose + spot checks, not a replayed proof. The report's own boundary table
  says this; keep it attached to any quotation.
- Prior work already excludes 73 (earlier odd-cardinality bounds) and already
  gives the rounded polynomial bound 73 (Boyvalenkov-Nikova Table 2). So
  N >= 74 as a bare cardinality statement likely follows from prior work plus
  the LP round-up; the genuinely new content is the exact value of L_7 and the
  extended antipodality range (d-1 where the stated criterion was s+1). The
  report assigns no record, which is correct; do not let the PR title imply
  one.
- `s4_five` assumes hypotheses `tight` (n = 30 implies exists i with i^2 = 7)
  and `excess` (n = 32 implies 15 i^2 = 28). The Seidel/Gram derivations
  behind them are verified in Python only as numeric window checks
  (lo^2 < square < (lo+1)^2 for the two sign-matrix classes), not as full
  derivations. Same prose-bridge caveat as above.
- L_7 is the supremum of the method, not of configurations; no attainment is
  claimed for 73 or 74. The smooth() construction (mass 73, bandwidth 80,
  u = 1/125) shows the rounded answer 73 cannot be certified by any polynomial
  in the cone, which is the real content of "ceiling".

### 1.5 Cross-cutting

- `run_r4.py` rejects any `assert` statement or float literal in the .py
  files, pins the Lean imports to exactly `import Init`, and greps for
  sorry/axiom/unsafe/native_decide/admit. The three modes (-I -B, -I -O -B,
  -I -B -W error) produced byte-identical stdout (sha256 12997b63...).
- The manifest check in `run_r4.py` requires SHA256SUMS to cover exactly the
  set of .md/.lean/.py/.json/.sh/.txt files present. Any staging that adds or
  removes such a file (e.g. adding lakefile.lean, lean-toolchain, README.md)
  must regenerate SHA256SUMS and R4.txt, and any edit to a pinned JSON
  invalidates the PINS digests inside `verify_meta01_exact.py` plus the wire
  rejection count printed to stdout. Plan the scrub accordingly (see PR
  notes): sources.json carries ../door* sibling paths and prepare_inputs.py
  globs door{n}_*; both are internal identifiers.
- `provenance()` (run only under --sources) pins sibling files by relative
  path; those paths will not exist in the target repository. Do not run
  --sources in the PR workspace, and do not commit sources.json paths that
  reference siblings.

## 2. Surgical round-2 amplification targets

### 2.1 Porting the integral cardinality obstruction

The trick has three ingredients: an exact cone optimum L_t whose ceiling is M;
an antipodality theorem (ambient d >= 4, s >= 2, N <= 2D+d-1 with
D = C(d+s-1, s) forces antipodality); and a parity or Seidel adjacent-integer
row excluding M. It ports wherever all three ingredients exist.

- S^2 (d = 3): NOT portable. The antipodality theorem requires d >= 4. Do not
  spend round-2 cycles here.
- S^3 (d = 4): portable. Exact targets:
  - Strength 5 (s = 2): D = C(5,2) = 10, antipodality range N <= 23. Compute
    the exact L_5 on S^3 with the ambient-dimension-4 Gegenbauer recurrence
    (k+2)P_{k+1} = (2k+2)xP_k - kP_{k-1}, using the same Sturm +
    rational-pair machinery as cone_seven. If ceil(L_5) is odd and <= 23,
    parity excludes it: +1 cardinality.
  - Strength 7 (s = 3): D = C(6,3) = 20, antipodality range N <= 43. Same
    plan; if ceil(L_7) is odd and <= 43, exclude it.
- S^5 (d = 6): portable. Exact targets:
  - Strength 5 (s = 2): D = C(7,2) = 21, range N <= 47.
  - Strength 7 (s = 3): D = C(8,3) = 56, range N <= 117.
  Recurrence (k+4)P_{k+1} = (2k+4)xP_k - kP_{k-1}. The Seidel
  adjacent-integer row ports too: traceless symmetric matrices in dimension 6
  have dimension 20, so the tight-line Gram analysis (the m = 15, 16 classes
  on S^4) re-derives with new window constants; recompute lo, hi per class
  rather than reusing 2 < z < 3 and 1 < z < 2.
- Ternary covering and subspace LP duals: the portable ingredient there is
  the adjacent-integer lattice row on integral bin counts, not antipodality.
  Exact targets:
  - Ternary shell family n = 9t, j = 8t: round 1 did t = 1 (n = 9, j = 8,
    continuous allows 4, residue charge 18 forces <= 3). Round 2: t = 2
    (n = 18, j = 16, charge 36) and t = 3 (n = 27, j = 24, charge 54).
    Re-verify per t that the real distance program still permits 4 (the
    K_l(0) + 3K_l(8t) > 0 estimate must be redone; the round-1 bound used
    3(5/9)^2 < 1 at t = 1 and does not automatically scale).
  - K_3(n,R) covering duals with mod-3 residue rows: the current witness set
    has only q = 2 (n = 27, R = 2, floor 380750) and q = 4 (n = 8, R = 1,
    floor 2737; n = 10, R = 1, floor 35031) covering rows. Round-2 targets:
    q = 3, n = 11, R = 2 and q = 3, n = 13, R = 2, appending lattice rows
    p * sum z_i^2 - L^2 >= r(p-r) on the integral distance-class bins
    (M y_i integral) to the existing Krawtchouk character rows. The row is
    valid whenever the bin totals are integral, which they are for any code.
  - Subspace duals: the mod-q^(k-1) congruence row (kernel mass H == D mod
    q^(k-1), centered variance >= u(q^k - u) for residue u in [0, q^k)) is
    stated in the report but not wired into family (4). Round-2 target:
    instances (q,k) = (3,4) with n = 10 and (2,7) with n = 19 of Eq. (4),
    adding the congruence row on top of the support cap (2). This is the
    CLOUD-U16-style mod-3 residue row ported to the subspace setting.

### 2.2 Closing the Landau bracket below 1e-5

Current width 2.386656e-5; required reduction factor >= 2.39. Three exact
increments, all inside the existing verifier machinery:

1. Primal degree 156 -> 312 (upper side). `primal()` hard-codes d = 156;
   parameterize it, regenerate the squared-modulus SOS with the same window
   u_j = ((j+1)(d+1-j))^2 at d = 312, recompute U. If 312 is insufficient,
   go to 624. No theoretical guarantee of the gain; it must be recomputed.
2. Dual bandwidth cap 540 -> 1080 plus new witness lines (lower side).
   `line()` enforces 2 <= d <= 540; raise the cap and add atomic witnesses
   targeted at the eight current switch knots, above all the limiting switch
   between lines 6 and 7 at x with floor(10^16 x) = 17376976136195545
   (x ~ 1.7376976136195545). Also restore dropped line 3 and re-derive the
   switch set; keeping nine of ten lines was a choice, not a optimum.
3. Kernel basis increment: change the window from u_j = ((j+1)(d+1-j))^2 to
   u_j = ((j+1)(d+1-j))^4. Squaring the window again narrows the kernel
   mainlobe at fixed bandwidth and tightens the moment caps m_k <= 1 without
   raising the degree. This is the cheapest increment because it reuses the
   existing atoms.

The mutation harness already rejects L + 10^-11, so verifier resolution is
not the bottleneck; certificate strength is. Apply increments 1 and 3 first
(both are single-parameter changes), measure the new width, then decide
whether increment 2 is needed.
