# Exact Non-Normal & Unstable-Feedback Safety Certificates for `[REDACTED_SECRET:private_org_ref]`

**Companion verifier:** `cert_non_normal_stability.py` — pure standard library, exact
`int`/`Fraction` arithmetic only (zero floating-point operations, no unguarded claim
statements), **67,990 exact checks, 64 matched null controls, 0 failures**, stdout
byte-identical across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`
with `0 B` stderr and `PYCACHE=0`.
Verifier SHA-256: `f2b173febca6aa413b8806afcf7b30d9d94873f80380336c1499ef2a780c9aab`
Payload SHA-256: `6f5c783c82e9b811f682a24037395d975f7cf8035f03dd831ee6707db339dd8a`

**Scope & epistemic boundary.** Every result below is a finite-dimensional exact
matrix/feedback identity over `Q`. Nothing here implies any PDE blowup, global
cosmic-censorship, confinement, or fullness statement; each audit target keeps its
declared nonlinear scope (`NO_FORCED_LINK` wherever a finite algebraic theorem is
compared against an analytic/global claim).

**Audit targets.** PR `#20` (`CatZeroGramDefect`, right-inverse residual blind to
shear), PR `#21`/`#22` (Wick–Bernoulli continuum kernels), PR `#34` (`AeroCert-Q`),
PR `#41` (universal rational certificates, `rotation_impossible`), PR `#42`
(stellarator coil tradeoffs), and the merged studies `floquet-gyroscopic-escape`
and `control-stability-waterbed` (`switching_paradox`, `shortest_stay`,
`bounded_output_hides_growth`, Schur–Cohn, Bode waterbed).

---

## Theorem 1 — Uniform-diagonal no-gain certificate for arbitrary real `2×2` transport

Let `U = [[a,b],[c,d]]` be real with `Δ = ad−bc ≠ 0`, and let the damping range over
all diagonal `D = diag(r,t)` with `0 < r,t ≤ 1`. Define the single-pass retrace
`R(r,t) = U⁻¹DU` and the two-pass operator `M(r,t) = U⁻¹DUD = R·D` (retrace plus
second damping — the `RD` operator of the retracing/feedback analyses).

**Certificate values (functions of `U` alone):**

| quantity | exact value |
|---|---|
| `c₁` | `a²(c²+d²)/Δ²` — squared norm of the corner `M(1,0)` |
| `c₂` | `d²(a²+b²)/Δ²` — squared norm of the corner `M(0,1)` |
| `β` | `bc/Δ` — two-pass trace coefficient |
| `s` | `(a²+b²)(c²+d²)/Δ²` — single-pass corner squared norm |

**Norm certificate (two-pass).**
`sup_{0<r,t≤1} ‖M(r,t)‖₂² = max(1, c₁, c₂)`. Hence `‖M‖₂ ≤ 1` for **all** uniform
diagonal damping **iff** `a²(c²+d²) ≤ Δ²` **and** `d²(a²+b²) ≤ Δ²`.
*Corners are exact:* `M(1,0) = (a/Δ)(d,−c)ᵀe₁ᵀ` and `M(0,1) = (d/Δ)(−b,a)ᵀe₂ᵀ` are
rank one with Gram spectra `{c₁,0}` and `{c₂,0}` (verified exactly via trace and
determinant — no square roots), and `M(1,1) = I`. *Necessity* is rigorous: a violated
bound is approached at the corresponding corner, and the verifier constructs an
exact rational witness `(r,t)` with `I − MᵀM` not positive semidefinite. *
Sufficiency* is certified by exact rational grid enumeration (16×16 grid per accepted
transport, principal-minor tests of `K·I − MᵀM` with `K = max(1,c₁,c₂)`) over all
accepted transports in the battery, with exact corner attainment
(`det(K·I − M(corner)ᵀM(corner)) = 0 ⟺ K` equals that corner value).

**Spectral certificate (two-pass).** `tr M = r²+t²+β(r−t)²` and `det M = (rt)²`
(exact identities). By the Jury/Schur test for real `2×2`, `ρ(M) ≤ 1` iff
`|tr M| ≤ 1+det M` and `det M ≤ 1`. *Sufficiency (proved):* if `β ≤ 0` then
`tr M ≤ r²+t² ≤ 1+r²t²` (using `(1−r²)(1−t²) ≥ 0`); if `β ≥ −2` then
`tr M ≥ r²+t²−2(r−t)² ≥ −(1+r²t²)` (using `(1−r²)(1−t²)+4rt ≥ 0`). *Necessity
(proved):* at `r=1, t→0⁺`, `tr M → 1+β` and `det M → 0`, so `β > 0` forces
`P(1) = 1−tr+det = −β(1−t)² < 0` (root `> 1`) and `β < −2` forces `P(−1) < 0`
(root `< −1`) for small `t`; the verifier exhibits exact rational witnesses.
Therefore `sup ρ(M) ≤ 1` **iff** `−2 ≤ bc/Δ ≤ 0`.

**Single-pass corollary (proved by convexity).** `R(r,t) = rA + tB` is linear in
`(r,t)`, so `‖R‖₂` is convex and its maximum over the box `[0,1]²` sits at a vertex;
both off-diagonal vertices are rank one with squared norm `s`. Hence
`sup ‖R‖₂² = max(1, s)`: single-pass uniform no-gain iff `(a²+b²)(c²+d²) ≤ Δ²`.

**Contrasts (all exact).**
- `[D, UUᵀ] = 0` is *sufficient* but not *necessary*: the metric identity
  `I − RᵀR = Uᵀ(H − DHD)U` with `H = U⁻ᵀU⁻¹` gives `H − DHD = H(I−D²) ⪰ 0` under
  commutation (orthogonal transports and scalar damping verified as null controls),
  yet the certificate below passes transports that do **not** commute.
- `U = [[2,1],[1,1]]` is symmetric positive definite (**normal**) yet amplifies:
  with `D = diag(3/4,1/4)`, `Re₁ = (5/4,−1)ᵀ` and `‖Re₁‖² = 41/16 > 1`; it violates
  every certificate bound (`c₁=8, c₂=5, β=1, s=10`) and `[D,UUᵀ] ≠ 0`. Normality of
  `U` is insufficient — upgrading PR `#20`'s residual blindness (`E = D−I` is blind
  to shear `s`) with a decisive `U`-only test. **Wording precision (audit finding
  F4):** the SPD property belongs to the transport `U`; the retrace
  `R = U⁻¹DU = [[5/4,1/2],[−1,−1/4]]` is *not* itself symmetric — it is only
  similar to the SPD damping `D`. The verifier machine-checks both facts
  (`R` exact, `R ≠ Rᵀ`); the `41/16` amplification is exact regardless.
- `U = [[0,1],[−1,1]]` is **non-commuting** (`UUᵀ` has off-diagonal `1`) yet
  two-pass safe: `c₁ = 0`, `c₂ = 1` (tight), `β = −1`, with the exact triangular
  structure `M = [[rt, t(r−t)],[0,rt]]` and the report inequality
  `(1−rt)² − (r−t)² = (1−r²)(1−t²) ≥ 0` verified on the grid. The same `U`
  **does** amplify single-pass (`s = 2 > 1`, exact witness at `(r,t) = (1,½)`) —
  the certificate separates one-pass from two-pass behaviour exactly.
- **Separator:** the shear `U = [[1,1],[0,1]]` has `β = 0` (spectrally safe on the
  whole grid) but `c₂ = 2 > 1` (exact two-pass norm-gain witness at `(1,½)`:
  `M = [[1,¼],[0,¼]]`). The norm certificate is strictly stronger than the spectral
  one; both are needed.

## Theorem 2 — Alternating transport and the `SO(d)` frame-switched stability gate

**Alternating-transport certificate.** Alternate the transports `U` and `U⁻ᵀ` under
the same symmetric damping `D`. The second retrace is `UᵀDU⁻ᵀ = Rᵀ` (exact identity),
so a complete pair is `RᵀR` with `ρ(RᵀR) = ‖R‖₂²`. At zero damping (`D = I`) the
pair is exactly `I` (null control); under damping it amplifies whenever `‖R‖₂ > 1`,
and `‖R‖₂²` is exactly the pairwise upper bound `‖Rᵀ‖·‖R‖`.
*Witness:* `U = [[1,4/3],[0,1]]`, `D = diag(13/15,5/12)` gives
`R = [[13/15,3/5],[0,5/12]]` with exact rational eigenvector
`RᵀR(16,13)ᵀ = (169/144)(16,13)ᵀ`, exact Gram spectrum `{169/144, 1/9}` (trace
`185/144`, determinant `169/1296` — no square roots), so `‖R‖₂ = 13/12` is rational
and `ρ(RᵀR) = 169/144 > 1` (equivalently `det(RᵀR − I) = −25/162 < 0`).

**Frame-switched gate.** For any real square `M` of dimension `≥ 2`,
`max_{Q∈SO(d)} ρ(QM) = ‖M‖₂`: the upper bound is submultiplicativity; for the
attainment, rotate a maximizing left singular vector onto its right singular vector
(an `SO(d)` map exists in dimension `≥ 2`), making that vector an eigenvector with
eigenvalue `‖M‖₂`. *Exact witness:* the Pythagorean rotation
`Q = (1/85)[[77,−36],[36,77]] ∈ SO(2,Q)` (`36²+77² = 85²`, `det = 1`) achieves
`QR(16,13)ᵀ = (13/12)(16,13)ᵀ`, so `ρ(QR) = 13/12 = ‖R‖₂` exactly (Schur violation
`17/12 > 1 + 13/36`), while every other sampled `SO(2,Q)` rotation satisfies
`ρ(Q′R) ≤ 13/12` (exact Schur test on the scaled matrix `(12/13)Q′R`).

**Exact-`Q` decision procedure (upgrades PR `#41`).** Since the max is attained,
`∀Q∈SO(d): ρ(QM) < 1 ⟺ ‖M‖₂ < 1 ⟺ I − MᵀM ≻ 0`, decidable over `Q` with zero
square roots by Sylvester's criterion. Verified on: an accepting contractive shear
(`I−MᵀM ≻ 0` and `ρ(QM) < 1` for all sampled rotations); the rejecting amplifying
`R` (`det(I−RᵀR) = −25/162 < 0`, witnessed by `Q` above); the **exact norm-1
boundary** `r=3/5, t=5/13, s=24/7` (`det(I−RᵀR) = 0`, positive semidefinite but not
definite — the strict gate rejects it, closing PR `#41`'s false-negative/false-positive
pair with `rotation_impossible`); and 3D accept/reject instances via leading minors.

**Single-pass pairing (blindness control).** The same witness has
`ρ(R) = max(13/15, 5/12) < 1` (exact Schur strict: trace `77/60`, det `13/36`) while
`max_Q ρ(QR) = 13/12 > 1`: a spectral-radius-only single-pass check is blind to
orthogonal frame switching — the exact dual of PR `#41`'s coordinate-box failure.

## Theorem 3 — Discrete Schur unstable-mode feedback safety window

Hidden unstable mode `a > 1` with observed drop, loop matrix
`M = [[a,1],[−g,q]]`, `0 ≤ q < 1`, input path `c`, and
`L = (a−1)(1−q)`, `V = 1−aq`.

1. **Internal stability ⟺ `L < g < V`.** The characteristic polynomial is
   `P(λ) = (λ−a)(λ−q)+g` with the exact identities `P(1) = g−L`,
   `P(−1) = P(1)+2(a+q)`, `det M = aq+g`; the Jury test reduces to `L < g < V`,
   nonempty iff `a+q < 2` (width identity `V−L = 2−a−q`). Verified against the Jury
   test on a `g`-grid including both boundaries (`g=L` gives root exactly `1`;
   `g=V` gives `det = 1`) and outside witnesses (`P(1) < 0` below, `det > 1` above).
   *Witness:* `a=5/4, q=1/4` gives the window `(3/16, 11/16)`.
2. **Strict DC improvement ⟺ `2L < g < V` at `c=0`.** The open channel gain is
   `1/(1−q)`; the stable closed loop has DC response `y/d = −(a−1)/(g−L)` (exact
   solve of `(I−M)(x,y)ᵀ = (0,d)ᵀ`), so improvement iff `(a−1)(1−q) < g−L` iff
   `g > 2L`. *Witness:* `g=1/2` improves (`−4/5` vs `4/3`), with unit-step responses
   `y₃ = 1+q+q²−g = 13/16` vs open `21/16` vs reversed-sign `29/16`; the infimum
   `(a−1)/(2−a−q) = 1/2` is approached at `g↑V` but never attained by a stable loop.
   Negative `g` destabilizes (`P(1) < 0`) and the state grows geometrically —
   `bounded_output_hides_growth` reproduced exactly.
3. **Exact interval cancellation `gc = 1−a`.** With `ℓ = (g, a−1)` the register
   identity `ℓ·(u_{n+1}−u_n) = (g−L)y_n + (gc+a−1)d_n` holds exactly; choosing
   `c = −(a−1)/g` (i.e. `gc = 1−a`) kills the input term and telescopes every
   interval sum: `Σ_{j=m}^{n−1} y_j = ℓ·(u_n−u_m)/(g−L)` (verified on exact
   simulated trajectories). *Matched null:* any other `c` leaves `gc+a−1 ≠ 0` and a
   nonzero limiting output (the cancelled loop has steady state `y = 0` exactly; the
   `c=0` loop keeps `−4/5`). The metric certificate `MᵀP₀M = (13/16)P₀` with
   `P₀ = [[½,½],[½,1]]`, `bᵀP₀b = ℓP₀⁻¹ℓᵀ = 5/8` is verified exactly.
4. **Quarter-frequency Bode waterbed wall.** On `|λ|=1` the closed/open ratio is
   `F(λ) = (λ−a−gc)(λ−q)/P(λ)`. At `c=0` the wall sits exactly at the quarter
   frequency: `|F(i)|² = 697/585 > 1` (exact Gaussian-rational arithmetic), and the
   improvement test at `λ=i` would require `g > 2V` — impossible under stability
   (`g < V < 2V`). Under exact cancellation (`c=−½`) the quarter frequency
   *attenuates* (`|F(i)|² = 544/585 < 1`, matched null) but the wall only **moves**:
   the exact series `F = 1 − gc·λ⁻¹ − g(1+ac)λ⁻² + …` (coefficients verified by
   coefficient matching) gives the Parseval bound
   `max_{|λ|=1}|F|² ≥ 1 + g²c² + g²(1+ac)² = 281/256 > 1`, and completing the square
   `c²+(1+ac)² = (1+a²)(c+a/(1+a²))² + 1/(1+a²)` yields the universal wall
   `max|F|² ≥ 1 + g²/(1+a²) = 45/41 > 1` for **every** `c`. The verifier exhibits
   exact Pythagorean unit-circle frequencies (e.g. `λ = (3+4i)/5`) where the
   cancelled loop still amplifies (`|F|² = 3904/1233 > 1`).

---

## Audit mapping (what each target gains)

| Target | Upgrade delivered here | Boundary kept |
|---|---|---|
| `#20` CatZeroGramDefect | `U`-only necessary & sufficient no-gain test replaces shear-blind residuals (`E = D−I`); normal-SPD `41/16` counterexample | `coneDefect == 0` on `R^d` stays `NO_FORCED_LINK` to Euclidean amplification |
| `#21`/`#22` Wick–Bernoulli | exact two-pass trace coefficient `β = bc/Δ` and corner norms give the finite-dimensional seam the continuum kernels factor through | queue/Steklov kernel mismatch stays `NO_FORCED_LINK` to PDE blowup |
| `#34` AeroCert-Q | exact `Q`-decidable gate `I−MᵀM ≻ 0` for frame-switched finite-horizon checks | declared nonlinear compact-model scope unchanged |
| `#41` universal-rational-certificates | Sylvester gate closes `rotation_impossible` (false negative) and spectral-radius-only (false positive) duals; exact norm-1 boundary rejected | finite-horizon tubes only; no `N ≥ 6` computability claims |
| `#42` stellarator-coil-tradeoffs | methodological warning strengthened: low-order symmetry residuals cannot certify switched/frame-rotated stability | `NO_FORCED_LINK` to confinement physics |
| `floquet-gyroscopic-escape` | alternating pair `RᵀR` with `ρ = ‖R‖₂²` and zero-damping identity `I` exact; dissipation/frame interplay quantified | finite-dimensional analog only |
| `control-stability-waterbed` | `switching_paradox`/`shortest_stay` upgraded to the full `U`-only certificate; Schur window `L<g<V`, DC window `2L<g<V`, cancellation `gc=1−a`, and the `697/585` quarter-frequency wall all replayed exactly | discrete-time finite models; no fluid claims |

## Reproducibility

```
python3 -I -B       cert_non_normal_stability.py   # mode 1
python3 -I -O -B    cert_non_normal_stability.py   # mode 2
python3 -I -B -W error cert_non_normal_stability.py # mode 3
```
All three modes emit byte-identical stdout (payload SHA-256 above), `0 B` stderr,
create no bytecode caches, and use no floating-point operations and no unguarded
claim statements; every theorem carries matched null controls (64 total). Runtime
is under 2 seconds on one core.

**Honest status of proof obligations.** The spectral certificate (Theorem 1) and the
single-pass corollary are proved in full above (Schur reduction + convexity). The
two-pass **norm** certificate's necessity direction is proved (exact corner limits
with constructive rational witnesses); its sufficiency direction is certified by
exact rational grid enumeration over the full accepted battery with exact corner
attainment, and held without exception across ~7,500 randomly generated transports
in pre-registration sweeps — an analytic sufficiency proof via quartic positive-
semidefinite factorization of `K·I − MᵀM` is the natural next step and is flagged
here rather than claimed.
