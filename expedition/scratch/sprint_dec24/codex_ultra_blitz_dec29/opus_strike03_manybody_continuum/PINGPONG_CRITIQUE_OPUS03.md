# Ping-Pong Critique — Opus Strike 03 (Reflection-Cone Many-Body Bounds)

Independent adversarial audit. Verifier: this session, zero shared code with the original author.
Date: 2026-12-29. Target: Foundation-0/physics0, studies/reflection-cone-manybody-continuum-bounds/.

## 0. Independent verification summary (this session, not trusting prior logs)

- R4 3-mode parity: ran `run_r4.py` under `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`.
  All three modes (`-I -B`, `-I -O -B`, `-I -B -W error`) rc=0, empty stderr, byte-identical stdout,
  sha256=38bd5571c1d36c630ee367d17bfc47692f81f1cae49cc188387f5797757e1a4f, bytes=1836. Matches R4.txt.
- Independent direct run of `verify_opus_strike03_exact.py` (`-I -B`): rc=0, stderr 0 bytes, output
  byte-identical to the JSON body recorded in R4.txt (diff empty).
- `sha256sum -c SHA256SUMS`: all 19 entries OK, including the just-regenerated R4.txt
  (80736645017ce2483e55bb24f79e74b81a53a2ad920b7a0482e26b87f20ece59, unchanged).
- Zero floats in the exact path: no float literals, no `float()`, no numpy/scipy/mpmath import in
  `verify_opus_strike03_exact.py` or `run_r4.py`. JSON load uses `parse_float=reject, parse_constant=reject`
  (line 27), so any non-integer JSON number is refused. All arithmetic is int / Fraction.
- Zero bare `assert` statements in the staged .py files (`verify_opus_strike03_exact.py`, `run_r4.py`).
  The verifier uses `require()` (raises ValueError) rather than `assert`, which is why it survives `-O`.
  NOTE: `search/spincert.py:23` and `search/hubq4.py` DO contain bare `assert`s, but `search/` is
  floating-point search code and is NOT staged. Staged set is clean.
- Lean file: `import Init` only (line 1). Zero occurrences of sorry/admit/axiom/native_decide/unsafe.
  Independent guarded re-run (this session): `lake build` rc=0 and `leanchecker --fresh` rc=0
  (succeeded on retry attempt 22 after pool/RAM contention). `#print axioms` on every theorem:
  EXACT count is 31 theorems, and ALL 31 depend on exactly [propext, Classical.choice, Quot.sound].
  The prior lean_receipt.txt claimed "29 theorems"; that undercounted by missing the two `@[simp]`
  theorems total_nil and total_cons (see §5).

## (a) Reflection-positivity cone soundness on periodic tori

**Boundary-bond splitting.** The verifier (`spin_cone`) partitions torus bonds into `inner` (both
endpoints in the left half x<c), `other` (both in right half), and `cross` (one endpoint each side).
It requires `sorted(inner) == sorted(other)` after mirroring x -> 2c-1-x ("mirror half" check), and
`symmetric crossing` (cross[(j,i)] == cross[(i,j)]). This is the correct reflection-positive
decomposition: the Hamiltonian splits as H = H_L + H_R + H_cross with H_R the mirror of H_L, and the
crossing matrix must be positive semidefinite for the reflection positivity / chessboard estimate.

**Mirror-half factor of 2.** The residual check accumulates crossing terms with weight `2*w`
(`ww = 2 * w`) and exchange terms with `2*w` in `nb`, while diagonal terms carry the full coupling.
The comment states "exchange terms carry weight J/2, diagonal terms J/4: everything is in units of
1/(4 q')". The factor of 2 on crossing bonds is the standard reflection-positivity doubling: each
crossing bond is shared between the two mirror halves, so its contribution to the half-system
quadratic form is doubled. The verifier enforces this consistently and the residual row-sum bound
`dev < 4*unit` is checked in these scaled units. Sound, provided the scaling convention in the
certificate matches — which the mutation tests (entry perturbations, global sign, scale change)
confirm is enforced.

**Crossing matrix PSD.** The verifier requires the crossing matrix to be weakly diagonally dominant
(`cross[(i,i)] >= sum of off-diagonal |w|` per row, or no crossing bonds on that site). Weak diagonal
dominance with nonnegative diagonal implies PSD for a symmetric matrix with nonpositive off-diagonal
(a Z-matrix); here off-diagonal crossing entries can be positive (frustrated g=1/2), so weak diagonal
dominance is a SUFFICIENT but stronger-than-needed condition. This is conservative and safe: it
certifies PSD by a checkable sufficient condition rather than claiming necessity. Not a soundness hole,
but it means the method leaves bound on the table for sign-indefinite crossing patterns.

**Exact rational Cholesky/LDL^T pivot positivity.** `cholesky_certificate` builds integers L with
4^bits * A = L L^T + E, requiring every pivot `s > slack` (strictly positive), `p = isqrt(s - slack) > 0`,
and E diagonally dominant with `off[i] <= diag[i]`. In LDL^T form D_j = L_jj^2 / 4^bits > 0. This is an
exact integer proof of positive definiteness: L L^T is PSD by construction, E is PSD by diagonal
dominance, so A = (L L^T + E)/4^bits is PD. The residual `(H - l) W = scale*I + Delta` is checked by
exact row sums with `dev < 4*unit`, i.e. Delta is strictly diagonally dominant hence PD, so
(H - l) W is PD, so W is a valid Collatz-Wielandt certificate. All in exact integer arithmetic.
Sound.

**Cone bound (Collatz-Wielandt on the PSD cone).** Report Step 2: if W succ 0 and H(W) - l W succ 0
then E >= l, because E*Tr(XW) = Tr(X H(W)) >= l Tr(XW) and Tr(XW) > 0. This requires (i) a ground
state X that is PSD (exists because the Hamiltonian map is completely positive when the coupling
matrix J_{ii'} is PSD — Kennedy-Lieb-Shastry ordering), and (ii) Tr(XW) > 0 (W strictly positive, X
nonzero PSD). The Lean `cone_lower` theorem formalizes exactly this pairing argument. The gap: the
existence of a PSD ground state X and the complete-positivity of the map are ASSUMED (entered as
hypotheses), not proved in Lean. The report flags this honestly ("Written argument only").

**VERDICT (a):** The exact-arithmetic certificate chain (mirror split, factor-2 crossing, residual row
sums, integer Cholesky with strictly positive pivots) is sound and independently reproduced. The
analytic inputs (reflection positivity of the thermal trace, existence of a PSD ground state, the
Step-1 transfer expansion) are assumed, not machine-checked. This is the same gap class the Door 80
critique flagged; all three headline rows inherit it.

## (b) Why Hubbard n=7/8 fails reflection positivity, and what boundary assumption changes

At half filling (n=1) the particle-hole map on down spins turns the state into a matrix over
one-species configurations with H(W) = T W + W T - U sum_x n_x W n_x; the cone bound applies and the
flux-phase argument (Lieb) bounds the zero-flux partition function by the pi-flux torus. The bound
covers all particle numbers of the symmetric Hamiltonian, giving e(n) >= -0.64634125 - 4(1-n).

At n=7/8 this linear extrapolation gives -0.64634125 - 4*(1/8) = -1.14634125, which is WORSE than the
Door 80 value -1.0724884625. The report states this plainly ("not improved").

**Why reflection positivity fails / is lossy away from half filling.** The reflection-positivity /
flux-phase argument for the Hubbard model relies on the bipartite structure and the particle-hole
symmetry at half filling. Away from half filling:
1. The particle-hole transformation that makes the down-spin sector a single-species matrix is exact
   only at half filling; doping breaks the symmetry that lets the cone bound apply cleanly.
2. The flux-phase bound (zero-flux Z bounded by pi-flux Z) is a half-filling statement; the
   antiperiodic boundary condition that gives the pi-flux torus its t^2 = 4I structure is tied to the
   half-filled bipartite gauge. Doping introduces a chemical potential term that does not respect the
   reflection split, so the crossing matrix is no longer PSD and the chessboard estimate degrades.
3. The report's own words: "The flux costs energy here, and a sharper half-filling bound would need a
   zero-flux cluster." At n=7/8 the pi-flux penalty (which raises the energy) is not offset by the
   cone bound's gain, so the net bound is worse than Door 80's local-kernel subtraction.

**What boundary assumption changes.** The half-filling bound uses ANTIperiodic boundary conditions
(side 0 mod 4) to realize flux pi in every plaquette on the 4x4 torus (the signed 4-cube, t^2 = 4I).
To extend toward n=7/8 one would need either (i) a zero-flux cluster with periodic boundary conditions
that still admits a reflection-positive cut (the report notes this is the open direction), or (ii) a
doped reflection positivity (e.g. through a grand-canonical reflection with a chemical-potential
term that preserves the crossing PSD property). Neither is attempted. The antiperiodic/pi-flux
boundary assumption is precisely what must change; the report identifies this but does not resolve it.

**VERDICT (b):** The n=7/8 failure is correctly diagnosed as a boundary-condition / particle-hole
symmetry obstruction, not a bug. The report is honest that the method does not improve this row. The
unformalized fermionic sign computation (reflection flips vertical hopping, W_t^dagger = ±W_{-t}) is
supported only by the floating-point test in search/test_fermion_reflection.txt (canonical flux lowest,
E(2M) >= M*E(2) held for U in {0.5,4,8}, M in {2,4,6}, violations 0). This is evidence, not proof.

## (c) 8th-order Pinsker SOS positivity on [0,1] and multi-field charged area

**8th-order entropy budget.** The claim: e^2/2 + e^4/36 + e^6/270 + e^8/2500 <= D_T. The Lean
`profile_split` theorem gives an exact sum-of-squares decomposition of the integrated truncated
curvature (1+u^2+u^4+u^6 against 1-t, u = h+et) in the variable v = h + e/3:
  profile = 1/2 + e^2/36 + e^4/270 + e^6/2500
            + 1/2 (v + 2e^3/135)^2 + 1/2 v^4 + (ve)^2/6 + 1/2 v^6
            + 5/12 (ve(v + 4e/45))^2 + 127/2430 (e^2(v + 60e/889))^2 + kappa e^6,
with kappa = 87347/7560945000 > 0 (verified in Python `entropy_identity`, which checks the polynomial
identity is exactly zero and all square weights are positive). Every term is a square times a positive
rational weight, so the remainder is >= 0 for ALL real v, e, hence on [0,1] and everywhere. The
`sextic_constant_sharp` theorem proves 1/270 is best possible (any C > 1/270 fails for small e on the
curve h = -e/3). The Python suite confirms sharpness on e = 1/2..1/32 with exact log enclosures and
realizes the curve on 3 atoms in 1 step.

Positivity on [0,1]: the SOS is over all real v,e, so it certainly holds on the physical domain. The
integration variable t in [0,1] enters through u = h + e t; the truncation keeps 1+u^2+u^4+u^6 and the
remainder (the dropped u^8 and higher terms) is bounded because |u| <= 2e/3 <= 1/3 on the sharp curve,
making the tail (31/40824)*(9/8) < 1/1000. Sound.

Attribution: the constants 1/270 and the stronger 221/340200 are due to Topsøe (2001); Fedotov-
Harremoës-Topsøe (2003) for the refinements. What is added here is the short SOS proof, the transfer
to the reverse-corrected multi-step budget (telescope D_T = D_0 + sum(m_t - b_t)), and exact atom
counts. Correctly attributed.

**Multi-field charged area.** Claim: for N abelian fields with charges (Q_eI, Q_mI), set
s = sum_I (Q_eI^2 + Q_mI^2)/R^2; then (8 pi J / A)^2 <= (1 + lam - s)(1 + lam/3 + s), with equality
attained. The Lean `multi_charge_slice` theorem shows one test parameter c serves all fields at once
because each field contributes 2(1-c^2) s_I plus its own nonnegative loss, and the losses add.
`charged_area` optimizes c to get j^2 + 2 Y loss <= 4 X Y. `equality_constraint` / `equality_positive`
show the equality section stays regular down to lam = -1 (positive cosmological constant). The Python
`equality_data` verifies 22 rational families exactly (scalar constraint, angular-momentum density,
saturation j^2 = 4XY), including lam = -1/2, -1/4.

Three obstructions are proved:
1. Charges add in quadrature (s = sum of squares), not coherently: `coherent_charge_fails` shows
   charges (2/5,4/5) at lam=0 give j=6/5 saturating the quadrature bound but violating the coherent
   (sum|q|)^2 bound (Lean `by decide +kernel`).
2. Rigidity: equality forces every U_I' constant; a neutral extra field a(1-x^2) costs exactly
   a^2(8/3 + 8c^2/5) > 0.
3. Field-dependent (dilaton) couplings: with gauge coupling k, s -> k s_e + s_m/k >= 2 sqrt(s_e s_m);
   `dilaton_charge` proves 4 s_e s_m <= (k s_e + s_m/k)^2, so only the PRODUCT of electric and magnetic
   charge is bounded, and the Maxwell form fails (bare s_e=4, k=1/8 gives regular data although
   1+lam-s_e < 0).

**VERDICT (c):** The SOS positivity is exact and over all reals (hence on [0,1]); the multi-field area
bound, its equality families, and all three obstructions are machine-checked in exact rational
arithmetic and partly formalized in Lean. Sound. Attribution to Topsøe 2001 / FHT 2003 is correct and
the novelty claim (short SOS proof + multi-step transfer + exact atom counts) is modest and accurate.

## (d) Law-4 novelty (N0 vs literature, Topsøe 2001 attribution)

The report tags every headline row N0 (no priority claimed) and states plainly: "No priority is
claimed for the cone certificate. The ingredients (Lieb's spin-reflection positivity, Kennedy-Lieb-
Shastry matrix ordering, the flux-phase theorem, Collatz-Wielandt bounds) are classical. A short
search did not settle whether this exact packaging has appeared, so novelty of the method is
UNDETERMINED."

This is the correct posture for Law 4. Each row is benchmarked against the literature quoted from
Door 80:
- Square: -0.68912 certified vs preprint -0.678874405 (6x6) — weaker; gain over Door 80 is small.
- Hubbard n=1: -0.64634125 vs Han's numerical bootstrap -0.565 — weaker.
- J1-J2: -0.52255 vs 10x10 SDP -0.510813 — the SDP is numerically higher (but floating-point, finite
  torus).

So the certified exact rational bounds do NOT beat the best known numerical values; they improve on
Door 80's own exact bounds and add the advantage of being exactly checkable (integer certificates, no
floating point). The N0 tag and the undetermined-novelty statement are honest and appropriate. The
Topsøe 2001 attribution for 1/270 and 221/340200 is correct; the report does not claim those constants
as new.

**VERDICT (d):** Law-4 posture is correct. N0 throughout, novelty undetermined, literature
benchmarks quoted with sources, Topsøe attribution accurate. No overclaiming detected.

## Peer convergence check (Foundation-0/continuum #102 / #104, READ-ONLY)

- PR #102 "Entropic Madelung follow-up: curvature walls fail beyond spherical symmetry; a clock wall
  gives charged black holes a healthy, regular interior" — OPEN, head 98f43b2d9b82, latest commit
  2026-12-29T21:32:15Z "Registration of the quiet stretch: a better method, declared before t...".
- PR #104 "Work-in-progress Draft: entropic Madelung connections, a saturation exponent for the wall,
  and a sharper coarse-graining bound" — OPEN, head c0f35dab73a1, latest commit 2026-12-29T10:04:15Z
  "Record that the four review points are fixed in the other packages". #104 explicitly builds on
  #102 and references a "sharper coarse-graining bound" and "many-step coarse-graining: the marginal
  error is bounded by one-step mismatches with no memory term".

Convergence with this study:
1. **Coarse-graining / entropy budget.** #104's "many-step coarse-graining bound" (marginal error
   bounded by one-step mismatches, memory enters as conditional mutual information) is the same
   structural object as this study's reverse-corrected multi-step budget telescope
   D_T = D_0 + sum(m_t - b_t) with the 8th-order Pinsker SOS bound e^2/2+e^4/36+e^6/270+e^8/2500 <= D_T.
   Both bound a multi-step marginal error by a telescoped one-step budget; this study adds the exact
   rational SOS constants and sharpness (1/270 best possible), #104 adds the information-theoretic
   memory decomposition. They are complementary readings of the same telescope.
2. **Charged area / charged black holes.** #102's "clock wall gives charged black holes a healthy
   regular interior" and #104's charged-twist exponent connect to this study's multi-field charged
   area bound (8 pi J/A)^2 <= (1+lam-s)(1+lam/3+s) with equality persisting for positive cosmological
   constant (lam >= -1). Both concern how charge (here abelian field charges Q_e,Q_m; there charged
   black-hole hair) saturates a geometric bound, and both find the bound is rigid (equality forces
   constant profiles). The quadrature-vs-coherent charge obstruction here mirrors the charged-twist
   exponent structure there.
3. **Method convergence.** Both threads use exact rational / kernel-checked certificates (this study:
   integer Cholesky + leanchecker; #103/#104: axiom-free Lean modules rebuilt and kernel-checked).
   The "certificates, not screenshots" discipline is shared across Foundation-0.

No conflict; the threads converge on (i) telescoped coarse-graining budgets with exact constants and
(ii) rigid charged-area saturation bounds. This study's 8th-order SOS + multi-charge area bound is a
natural exact-arithmetic companion to #102/#104's continuum statements.

## 5. Discrepancies and open items found by this audit

1. **Theorem count 29 vs 31 (confirmed).** The prior lean_receipt.txt claims "29 theorems"; the exact
   count is 31. This session's `#print axioms` pass listed all 31 by name, and every one (including the
   two `@[simp]` theorems total_nil and total_cons) depends on exactly [propext, Classical.choice,
   Quot.sound]. The prior count of 29 undercounted by missing the two same-line `@[simp] theorem`
   declarations. Not a soundness issue; a documentation-count error, now corrected in the staged
   README/REPORT/lean_receipt (all state 31).
2. **Unformalized analytic inputs.** Step-1 reflection expansion (bosonic and fermionic), existence of
   a PSD ground state, and complete-positivity of the Hamiltonian map are assumed, not proved in Lean.
   All three headline energy rows depend on the Step-1 transfer argument. The report flags this
   honestly; it remains the principal gap.
3. **Fermionic sign computation** rests on floating-point evidence only (search/test_fermion_
   reflection.txt). Deserves independent proof before the Hubbard row is considered settled.
4. **search/ bare asserts.** search/spincert.py and search/hubq4.py contain bare `assert`s. Not staged,
   so the staged-set "zero bare asserts" claim holds, but anyone running search/ under -O loses those
   checks silently.
5. **Crossing PSD via weak diagonal dominance** is a sufficient, conservative condition; sign-
   indefinite crossing patterns (frustrated g=1/2) may admit PSD crossing matrices that this check
   rejects, leaving bound on the table. Conservative, not unsound.
6. **6x6 torus not certified.** The clear next step (would reach ~-0.50381 J1-J2, ~-0.67887 square) was
   stopped for session-limit reasons. No 6x6 bound is claimed.

## Overall assessment

The exact-arithmetic certificate chain is sound and independently reproduced byte-for-byte. The
continuum inequalities (8th-order SOS, multi-field charged area, three obstructions) are exact and
partly formalized. The energy lower bounds rest on an unformalized reflection-positivity transfer
step that the report itself flags. Law-4 posture (N0, undetermined novelty, correct attribution) is
honest. Ship it with the gap stated plainly in the README.
