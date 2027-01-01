# Wick–Bernoulli Ratchet Unification — Exact Verification Report

Companion script: `verify_wick_bernoulli_ratchet.py` (pure stdlib `int`/`Fraction`,
zero floats, zero bare asserts). All claims below are exact rational identities
verified by that script; nothing here asserts any link to PDE/quantum dynamics.

**Scope / NO_FORCED_LINK preamble.** Every statement in this report is a
finite-dimensional exact-algebra fact (power-series identities over Q, rational
matrix inequalities, Sturm root counts). Physical viscous damping and unitary
Floquet dynamics are distinct systems; no stability, gain, or blowup claim
transfers between them (see §6).

---

## 1. Kernel series and Bernoulli generating structure

With `S(x) = sinh(x)/x` and `B_{2n}` the Bernoulli numbers (Akiyama–Tanigawa,
exact `Fraction`):

* **`K(-1;u) = u²/sinh²u = 1/S(u)² = Σ_{n≥0} (1-2n)·4ⁿ·B_{2n}·u^{2n}/(2n)!`**
  `= 1 - u²/3 + u⁴/15 - 2u⁶/189 + u⁸/675 - 2u¹⁰/10395 + 1382u¹²/58046625 - …`
* **`K(+1;u) = u²/sin²u = Σ_{n≥0} (1-2n)·(-4)ⁿ·B_{2n}·u^{2n}/(2n)!`**
  `= 1 + u²/3 + u⁴/15 + 2u⁶/189 + u⁸/675 + 2u¹⁰/10395 + 1382u¹²/58046625 + …`

Verified exactly through `u^40` by two independent paths each (Bernoulli closed
form vs. direct series inversion of `sinh/u`, `sin/u`), plus the defining
identities `K(-1;u)·sinh²u = u²` and `K(+1;u)·sin²u = u²` through `u^24`.

**Sign laws (verified exactly for n ≤ 20, resting on sign(B_{2n}) = (-1)^{n+1}):**
`K(-1;u)` coefficients alternate with sign `(-1)ⁿ` (n ≥ 1); `K(+1;u)`
coefficients are **all strictly positive**. Wick map: `K(+1;u) = K(-1;iu)`,
i.e. coefficient relation `k⁺_n = (-1)ⁿ·k⁻_n` — verified exactly.

## 2. The threshold series through O(ν¹²) — exact bivariate coefficients

Define `h(ν) = K(-1; ν(λ₂-λ₁)/2) / √(K(-1;νλ₁)·K(-1;νλ₂))`, so that the
circulated formula reads `s_crit(ν)² = [16λ₁λ₂/(λ₂-λ₁)²]·h(ν)`. All `h_{2m}`
are homogeneous symmetric (palindromic) polynomials in `λ₁,λ₂`; odd coefficients
vanish. Verified exactly:

* **`h(ν) = G(ν)` through ν¹²**, where `G(ν) = S(νλ₁)S(νλ₂)/S(ν(λ₂-λ₁)/2)²`
  is computed from the raw sinh series — two fully independent paths agree
  coefficient-by-coefficient (this is the exact content of the "K-factorization").
* The circulated ν² and ν⁴ coefficients verify exactly:
  `h₂ = (λ₁+λ₂)²/12`,
  `h₄ = (-λ₁⁴+8λ₁³λ₂+18λ₁²λ₂²+8λ₁λ₂³-λ₂⁴)/720`.
* New exact coefficients `h₆…h₁₂` computed (full table in script stdout).

**Palindromic factorization law (exact, over Q).** With `y = λ₁/λ₂ + λ₂/λ₁ ≥ 2`,
every `h_{2m} = λ₁^m λ₂^m · q_m(y)`. Exact factorizations (rendered with full
signed coefficients by the script, each verified by an exact reconstruction
check `content·Πfactors == q_m`; an earlier display emitter dropped the sign
of non-monic leftover factors — fixed, see addendum note in §7):

| coeff | exact factorization of q_m(y) | roots of q_m in (2,∞) (Sturm, exact) |
|---|---|---|
| h₂ | (1/12)(y+2) | none → **h₂ > 0 always** |
| h₄ | (1/720)(y+2)(10−y) | y = 10 |
| h₆ | (1/30240)(y+2)(y−6)(y−8) | y = 6, 8 |
| h₈ | (1/3628800)(y+2)(y−10)(−3y²+24y−52) | 1 (the quadratic has disc −48 < 0, sign constant) |
| h₁₀ | (1/239500800)(y+2)(y−4)(5y³−90y²+428y−664) | 2 |
| h₁₂ | (1/1307674368000)(y+2)(−691y⁵+17966y⁴−158696y³+651664y²−1292336y+1012960) | 1 |

Equivalently `h₄ = (10λ₁λ₂−λ₁²−λ₂²)(λ₁+λ₂)²/720` and
`h₆ = (λ₁²−6λ₁λ₂+λ₂²)(λ₁²−8λ₁λ₂+λ₂²)(λ₁+λ₂)²/30240` (both verified as exact
polynomial identities). **Sign law:** each factor contributes its exact sign;
e.g. `h₄ > 0` iff `λ₁/λ₂+λ₂/λ₁ < 10` (ratio within `5±2√6`). Normalization
note (B3 response): the bivariate value `h₄(1,3) = 4/9` equals
`λ₁²λ₂²·q₄(10/3) = 9·(4/81)` — both exact, distinct normalizations;
`h₄(1,20) = -9849/80`. All `h_{2m}(λ,λ) > 0` (q_m(2) > 0 for every m ≤ 6).
Uniform-sign claims for m ≥ 2 are **false**; the exact sign structure is the
Sturm root count above.

## 3. Matrix threshold chain and normalization pinning

For `U = [[1,s],[0,1]]`, `D = diag(r,t)`, `0<r,t<1`, and any upper-triangular
`M = [[A,B],[0,C]]`: `det(MᵀM − I) = (A²−1)(C²−1) − B²`, so
`||M||₂ > 1 ⟺ B² > (1−A²)(1−C²)` (binding since `tr ≤ 2` at threshold).

* **One-pass** `S = U⁻¹DU`: threshold `s² = (1−r²)(1−t²)/(r−t)²`.
  Under `r = e^{-νλ₁}, t = e^{-νλ₂}` this is exactly
  **`g_crit(ν) = sinh(νλ₁)sinh(νλ₂)/sinh²(ν(λ₂−λ₁)/2) = [4λ₁λ₂/(λ₂−λ₁)²]·h(ν)`**
  — verified on a rational (r,t) grid (det = 0 at threshold, sign flips around
  it) and as an exact Laurent-polynomial identity in `w = e^{-ν/2}` for 10
  integer rate pairs.
* **Two-pass** `R = U⁻¹DUD`: threshold
  `s² = (1−r⁴)(1−t⁴)/(t²(r−t)²) = e^{(λ₂−λ₁)ν}·sinh(2νλ₁)sinh(2νλ₂)/sinh²(ν(λ₂−λ₁)/2)`
  — verified the same way (rational grid + z-Laurent identities).
* **Spectral law (general det-1 U):** `tr(U⁻¹DUD) = r²+t²+b(r−t)²` with
  `b = U₁₂U₂₁`; `ρ > 1 ⟺ |tr| > 1+det ⟺ b > g_crit` (b ≥ 0) — verified on a
  grid of det-1 matrices, with the `|tr|>1+det` criterion cross-validated
  against exact Schur–Cohn root counting.

**Normalization pinning (response to independent-audit findings F1–F4):**

* **F1:** the circulated prefactor-16 formula equals **4× the one-pass norm
  threshold** for `U=[[1,s],[0,1]]`. Corpus boundary check: `r=3/5, t=5/13`
  gives `(1−r²)(1−t²)/(r−t)² = 576/49`, i.e. `|s| = 24/7` exactly; the
  circulated formula would give `48/7`. The prefactor-16 formula **is** exact
  under the doubled-shear convention `U = [[1,s/2],[0,1]]` (verified: det = 0
  at `s² = 4·thr` with exact sign flips on a grid).
* **F2:** it matches **neither** pass otherwise. The two-pass threshold series
  `[16λ₁λ₂/(λ₂−λ₁)²]·S₂(ν)` has `S₂` ν¹-coefficient `= (λ₂−λ₁) ≠ 0` while the
  circulated series is even in ν; they agree at ν⁰ and first differ at ν¹
  (verified exactly through ν³ with bivariate coefficients).
* **F3:** the ν⁴ coefficient changes sign across rate ratios (values above);
  uniform-sign claims are falsified, exact law given in §2.
* **F4:** `g_crit` is the spectral threshold on `b = U₁₂U₂₁` for general det-1
  `U`, **not** on the shear `s` (pure shear has `b = 0` and
  `ρ(U⁻¹DUD) ≤ 1` always — verified exactly on a grid via Schur–Cohn).

## 4. Bandpass dwell-time windows

`M_k = (U⁻¹D^kU)D^k`, `D = diag(v^a, v^b)`, `x = v^k`:
`M_k = [[x^{2a}, s·x^b(x^a−x^b)],[0, x^{2b}]]`, unsafe iff
`g(x) = s²x^{2b}(x^a−x^b)² − (1−x^{4a})(1−x^{4b}) > 0`.

**Exact window law (all verified):**
* `g` has a **double root at x = 1** (`g(1)=g'(1)=0` exactly); write
  `g = (x−1)²·g̃`. Then `g̃(0) = −1` and `g̃(1) = s²(a−b)² − 16ab`.
* **Near-k=0 criterion:** unsafe for small k iff `s²(a−b)² > 16ab`
  (exactly the ν→0 limit `16λ₁λ₂/(λ₂−λ₁)²` of the two-pass threshold).
* **Large-k safety:** `g → −1`, so every window closes; rigorously, if `g̃`
  has no roots in `(0, v^K]` (Sturm count = 0) then all `k ≥ K` are safe
  (verified directly at `k = K..K+3`).
* **Classification** (exact, via Sturm root counts of `g̃` on `(0,1)` plus
  per-k exact evaluation from matrix entries — two independent paths):
  0 roots ⟺ monotone safe; safe start + 2 roots ⟺ **bandpass**
  (safe `k<k_min`, unsafe `k_min..k_max`, safe `k>k_max`); unsafe start ⟺
  immediate unsafe; ≥ 3 roots ⟺ multiband. Bandpass **requires**
  `s²(a−b)² < 16ab` (safe start) — verified on every bandpass grid case.
* **Reference case** `v=99/100, (a,b)=(9,1), s=4/3`: pattern k=1..30 =
  `---++++++++++++++-------------` — safe 1..3, **unsafe 4..17**, safe ≥ 18
  (class=bandpass, `k_* = 11`, exactly 2 roots of `g̃` in (0,1), tail safe).
  Forward order `(a,b)=(1,9)`: monotone safe on k=1..30.
* **Grid sweep (176 exact cases** over `(a,b) ∈ {±(2,1),(3,1),(3,2),(4,1),
  (4,3),(5,2),(9,1)}`, `v ∈ {1/2, 2/3, 9/10, 99/100}`, `s ∈ {1/2, 4/3, 2, 3}`**):
  163 monotone safe, 12 immediate unsafe, 1 bandpass; `G(k) > 1 ⟺ unsafe(k)`
  verified per k via an exact sqrt-comparator (self-validated on 1050
  perfect-square cases); **at most one gain peak in 176/176 cases**, with a
  sub-unity local minimum preceding the peak in the bandpass case
  (peaks=1, minima=1) — matching the known "local minimum precedes the
  maximum" structure.

## 5. d = 3, 4 Jordan-chain cascades

`U = exp(sN)` (nilpotent Jordan block), `D = diag(r₁..r_d)` rational; safety
tested **exactly** by Sylvester leading principal minors of `I − RᵀR`
(cross-validated against the 2×2 closed form on a grid).

* **Exact s_crit brackets** (rational bisection, endpoint statuses re-verified):

| d | rates | s_crit bracket |
|---|---|---|
| 2 | (1/2, 1/3) | (2217/128, 8869/512) ≈ 17.32 |
| 3 | (1/2, 2/5, 1/3) | (12161/1024, 6081/512) ≈ 11.88 |
| 4 | (1/2, 2/5, 1/3, 1/4) | (3799/512, 15197/2048) ≈ 7.42 |
| 2 | (2/3, 1/4) | (2197/256, 8789/1024) ≈ 8.58 |
| 3 | (2/3, 1/2, 1/4) | (7827/1024, 15655/2048) ≈ 7.64 |
| 2 | (9/10, 1/10) | (15011/2048, 3753/512) ≈ 7.33 |
| 3 | (9/10, 1/2, 1/10) | (11623/4096, 1453/512) ≈ 2.84 |

* **Discovery (grid result, with caveat):** in all 3 tested comparisons the
  d=3 bracket lies strictly below the d=2 bracket (e.g. rates (1/2,1/3):
  ≈17.32 at d=2 vs ≈11.88 at d=3 with an inserted middle rate 2/5; d=4 with
  two inserted rates ≈7.42). **Caveat (accepted from independent audit):** the
  rate sets differ across d (middle rates were inserted), so this is NOT a
  controlled same-spectrum comparison — it shows lower thresholds for the
  extended spectra tested, not a proven same-spectrum cascade theorem.
  No multi-band d=3 dwell windows were found in the scanned (s, k≤12) grid
  (all monotone safe there) — reported as a grid result, not a theorem.
* **`max_{Q∈SO(d)} ρ(QR)`:** exact algebra gives
  `max_{Q∈O(d)} ρ(QM) = ||M||₂` (SVD witness `Q = VUᵀ` makes `QM = VΣVᵀ`
  symmetric PSD), and the SO(d) restriction costs nothing: if `det(VUᵀ) = −1`,
  the fix `Q = V·diag(−1,1,…,1)·Uᵀ` stays in SO(d) and preserves `ρ`
  (confirmed by the independent audit with exact rational SVD witnesses in
  d=2,3) — so **`max_{Q∈SO(d)} ρ(QR) = ||R||₂` exactly for all d**, no edge
  cases; rotations cannot beat the norm threshold. Verified exactly with
  rational Cayley-transform `Q = (I−A)⁻¹(I+A) ∈ SO(d,Q)` grids (orthogonality
  and det=1 checked exactly): every SAFE case certified `ρ(QR) < 1` for all
  grid Q (d=2: 5/5; d=3: 40/40, via exact Jury/Schur–Cohn tests), and every
  UNSAFE case yielded exact rational witnesses with `ρ(QR) > 1` (d=2 s=24:
  3/5 grid Q; d=3 s=16: 19/40, s=24: 30/40; witness tests via exact charpoly
  sign at ±1 plus Schur–Cohn root counting, themselves validated on
  constructed polynomials with known roots).

## 6. Wick-rotation dual — what maps and what does not

**Maps algebraically (exact, verified):** `K(+1;u) = K(-1;iu)`;
coefficient relation `k⁺_n = (-1)ⁿk⁻_n`; the threshold series Wick-maps as
`G_W(ν) = Σ (-1)^m h_{2m} ν^{2m}` (sin for sinh), verified through ν¹²;
`K(+1;u)·sin²u = u²` through u²⁴.

**Structural contrast (exact statements):**
* `K(-1;u) = u²/sinh²u`: strictly positive on ℝ, no real poles, decays like
  `4u²e^{-2u} → 0` (viscous collapse); coefficients alternate in sign.
* `K(+1;u) = u²/sin²u`: double poles at `u = nπ` (n ≠ 0) — Floquet resonance
  poles; `≥ 1` between poles; all coefficients positive. The Wick-rotated
  threshold `g_W(ν) = sin(νλ₁)sin(νλ₂)/sin²(ν(λ₂−λ₁)/2)` has poles at
  `ν = 2nπ/(λ₂−λ₁)` and zeros at `ν = nπ/λ₁, nπ/λ₂`.

**NO_FORCED_LINK demarcation:** the series map `u → iu` is exact formal
algebra. Physical viscous damping (sinh; monotone gain window collapsing as
ν→∞) and unitary/oscillatory Floquet dynamics (sin; periodic resonance poles
with unbounded response) are different systems: pole structure, stability
criteria, and gain windows do **not** transfer. Nothing in §1–§5 asserts
anything about PDE blowup, quantum dynamics, or any open conjecture.

## 7. Verification seal

* Script `verify_wick_bernoulli_ratchet.py`, SHA-256
  `ef495426fddc59cc4906df6746ad50566d430a6247feb46a5121c0418c2bcffc`.
* **9875 exact checks, 0 failures, 3 matched nulls** (conservative
  Schur–Cohn boundary flags on degenerate reciprocal-pair polynomials),
  0 floats, 0 bare asserts (source self-scanned). Includes exact
  reconstruction checks `content·Πfactors == q_m` for every printed
  factorization (added after the independent audit's B1/B2 display-sign
  findings; the underlying q_m, Sturm counts and sign laws were always
  correct — only the printed factor strings were mis-rendered).
* **3-mode byte-identical stdout** (`-I -B`, `-I -O -B`, `-I -B -W error`;
  identical MD5 `58c83f9ff763aa7cbd3ef92fb87fef66`), **0 B stderr** in all
  modes, **PYCACHE=0** (no `__pycache__` created; `-B` +
  `PYTHONDONTWRITEBYTECODE=1`).
* Digest labeling (per independent audit): the script-self-reported
  `STDOUT_SHA256 aa281a05a5bfdb4ff39a693ffb29d49e40089249cf07f33f06281256dce6e35b`
  is a **payload digest** (SHA-256 over all output before the hash line);
  the **full-stdout file SHA-256** is
  `6d0f7bf68ac1926e2806b5e165094e461b10e46a8bf68dbb6925a6eda3f6b7b8`.
* Independent cross-checks: the 0-shared-code oracle
  (`verify_wick_bernoulli_independent.py`) and the addendum oracle
  (`verify_wick_bernoulli_addendum.py`, 448 checks / 0 failures / 3-mode
  parity PASS) confirm the kernel series, h-table, h==G, Wick alternation,
  all q(y) sign-law numbers, k_*=11, the 176-case grid classes, the d=3,4
  brackets, and the exact infinite-tail safety proof for the reference
  bandpass case (tail_roots=0 in (0,v^30] with g̃(0)=−1) — their earlier
  grid-only tail caveat is withdrawn. Their F1–F4 falsifications of the
  circulated normalization are accepted and pinned in §3b; their B1–B3
  display findings are fixed in this revision; their F finding (SO(d)
  theorem exact for all d) is incorporated in §5.
