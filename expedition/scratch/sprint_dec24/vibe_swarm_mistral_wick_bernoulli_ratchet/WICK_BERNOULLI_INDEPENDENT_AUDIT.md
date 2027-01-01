# WICK_BERNOULLI_INDEPENDENT_AUDIT.md

Independent adversarial audit of every Wick–Bernoulli ratchet formula circulated on
the board. Performed by the independent exact oracle `verify_wick_bernoulli_independent.py`
(zero shared code with any other script; pure stdlib `int`/`Fraction`; zero floats in
exact claims; zero bare asserts; matched null controls).

## Oracle identity and parity record

- Script SHA-256: `d8872deab2bb139fc27bc38170afdc57c63cbac11faae8d36229d41254a7c310` (1021 lines)
- Checks: **1226** total, **1058** matched null controls, **0** failures, exit code 0
- 3-mode byte-identical stdout: `-I -B`, `-I -O -B`, `-I -B -W error` (all RC=0)
- stderr: **0 B** in all three modes; `__pycache__` count: **0** (`PYCACHE=0`)
- stdout SHA-256: `7bb514452c60dc25410253b7ece83a76848faf31b92803628f2c2a78d5d877f2`
- payload SHA-256 (printed by the script): `d55f11c93155a01d7470c7664495b32e1b8552fceae4f282a5c024c630d7c84d`

## Normalization under attack (standard, corpus-validated)

`U = [[1,s],[0,1]]`, `D = diag(r,t)` with `r = e^{-l1 nu}`, `t = e^{-l2 nu}`;
one-pass `R = U^-1 D U`; two-pass `M = U^-1 D U D = R D`; frame-dwell
`M_k = (U^-1 D^k U) D^k = R^k D^k`. This normalization is pinned by the corpus's own
exact boundary example: at `r = 3/5, t = 5/13` the one-pass norm boundary is
`|s| = 24/7` because `(1-r^2)(1-t^2)/(r-t)^2 = 576/49` exactly (re-verified here:
`p(1) = 0` exactly at `s = 24/7`, sign flips at `s = 24/7 +/- 1/100`).

## CONFIRMED exactly (independent re-derivation, two code routes each)

1. **Bernoulli numbers** `B_0..B_14` by recurrence AND by `x/(e^x-1)` series division;
   literals `B_2=1/6, B_4=-1/30, B_6=1/42, B_8=-1/30, B_10=5/66, B_12=-691/2730, B_14=7/6`.
2. **Kernel series through O(u^12)**: `K(-1;u) = u^2/sinh^2 u = 1 - u^2/3 + u^4/15 - 2u^6/189
   + u^8/675 - 2u^10/10395 + 1382 u^12/58046625` by direct division AND by the Bernoulli
   closed form `-(2n-1)4^n B_{2n}/(2n)!`; identities `(sinh u/u)^2 K(-1;u) = 1` and
   `(sin u/u)^2 K(+1;u) = 1` hold exactly through `u^12`.
3. **Wick alternation**: `K(+1;w) = K(-1;-w)` coefficient-wise (all-positive dual series).
4. **Ratio series** `S(nu) = K(-1;c)/sqrt(K(-1;a)K(-1;b))`, `a=l1 nu, b=l2 nu, c=(l2-l1)nu/2`:
   computed symbolically in `(l1,l2)` (polynomial-coefficient series) and cross-validated
   against an independent plain-`Fraction` numeric route on a 7-point grid; the sinh-route
   polynomial identity `Hc^2 * S = Ha * Hb` holds exactly.
5. **Claimed series coefficients are exact polynomial identities**:
   `S = 1 + (nu^2/12)(l1+l2)^2 + (nu^4/720)(-l1^4 + 8l1^3 l2 + 18 l1^2 l2^2 + 8 l1 l2^3 - l2^4) + ...`
   New exact higher coefficients (at `(l1,l2) = (1,2),(1,3),(2,5)`):
   `nu^6: 11/480, 8/135, 3689/1440`; `nu^8: 43/26880, 4/945, 379211/518400`;
   `nu^10: 19/268800, 8/42525, 80857/622080`; `nu^12: 683/319334400, 8/1403325, 10800259/684288000`.
6. **Exponential bridge identities** (exact formal series in `nu` through `nu^12`):
   `(1-r^2)(1-t^2)/(r-t)^2 = sinh(a)sinh(b)/sinh^2(c)` and
   `(1-r^4)(1-t^4)/((r-t)^2 t^2) = e^{(l2-l1)nu} sinh(2a)sinh(2b)/sinh^2(c)`.
7. **d=2 matrix ground truth**: one-pass gain `iff s^2(r-t)^2 > (1-r^2)(1-t^2)` and two-pass
   gain `iff s^2(r-t)^2 t^2 > (1-r^4)(1-t^4)`, each cross-checked three ways (closed-form
   `p(1)`, full Gram-matrix `p(1)`, Sturm root count) on a 6x6x6 rational grid.
8. **Bandpass dwell window CONFIRMED**: at `v=99/100, r=v^9, t=v, s=4/3`, `M_k` is exactly
   safe on `k=1..3`, expansive on `k=4..17` (`k_min=4, k_max=17` exact), safe on `k=18..40`
   (two independent routes). Forward order `r=v, t=v^9` never gains on `k=1..60` (nulls).
9. **Spectral law scope verified**: for general det-1 `U`, `tr(RD) = r^2+t^2+b(r-t)^2` with
   `b = U12*U21` (exact identity on grids), and `rho(RD) > 1 iff b > g_crit` for `b >= 0`,
   `g_crit = (1-r^2)(1-t^2)/(r-t)^2 = sinh(a)sinh(b)/sinh^2(c)`; boundary cases `b = g`,
   `b = g/2`, `b = 2g` verified exactly (Jury n=2 test validated on known cases first).
10. **d=3,4 Jordan machinery**: `exp(sN)` exact (verified `exp(sN)exp(-sN) = I`), norm tests
    by exact Sturm root location on Gram charpolys, cross-validated against the d=2 `p(1)`
    method; `s=0` nulls hold; grid attacks on monotonicity in `s` and multi-band dwell run.
11. **Wick unitary dual**: with Gaussian-rational unit-modulus eigenvalues
    `z1=(3+4i)/5, z2=(5+12i)/13`, `|z1-z2|^2 = 4/65` exactly and
    `||R e_2||^2 = 1 + 4s^2/65 > 1` for every `s != 0` while `rho(R) = 1`.

## FALSIFIED / discrepancy findings (headline)

- **F1 — prefactor 4x error in the circulated `s_crit(nu)^2`.** The circulated formula
  `[16 l1 l2/(l2-l1)^2] * K(-1;c)/sqrt(K(-1;a)K(-1;b))` equals `4*sinh(a)sinh(b)/sinh^2(c)`,
  which is **exactly 4x the true one-pass norm threshold** `sinh(a)sinh(b)/sinh^2(c) =
  [4 l1 l2/(l2-l1)^2] * S(nu)` (verified as exact series identities at multiple rate pairs).
  At `(l1,l2)=(1,3)`: claimed `nu->0` limit 12 vs true 3. At the corpus's own boundary
  `r=3/5, t=5/13`: true boundary `|s|=24/7` (`p(1)=0` exactly); the claimed formula puts it
  at `|s|=48/7`, where `p(1) = -6912/4225 < 0` (already expansive). The prefactor 16 is
  correct ONLY under a doubled-shear convention `U = [[1, s/2],[0,1]]`, which must be stated
  explicitly if intended.
- **F2 — the circulated formula matches NEITHER pass.** The exact two-pass threshold is
  `e^{(l2-l1)nu} sinh(2a) sinh(2b)/sinh^2(c)` (K-args `2a, 2b`, plus the exponential factor;
  odd `nu` powers present). First difference from the circulated formula at `nu^1`
  (at `(1,2)`: circulated 0 vs two-pass 32; both share the `nu^0` limit 32). The circulated
  formula is a hybrid: two-pass prefactor limit + one-pass K-args, no exponential factor.
- **F3 — the `nu^4` ratio coefficient is NOT uniformly signed**: `+4/9` at `(l1,l2)=(1,3)`
  but `-9849/80` at `(1,20)`. Any uniform-sign/positivity/monotonicity claim about all
  coefficients is falsified.
- **F4 — `g_crit` scope confusion**: `g_crit = sinh(a)sinh(b)/sinh^2(c)` is the exact
  SPECTRAL threshold on `b = U12*U21` for general det-1 `U`, NOT on the shear `s` (pure shear
  has `b = 0` and two-pass `rho <= 1` always — verified on grids). It equals the one-pass
  NORM threshold `T(nu)`, i.e. circulated `s_crit^2 / 4` — the two circulated formulas are
  mutually inconsistent by exactly 4x if both are read as thresholds on the same quantity.
- **F5 — infinite-tail claims are grid evidence only**: "safe for ALL `k >= 18`" verified
  exactly only to `k = 40` (forward null to `k = 60`); a unimodality proof is still required.
  No multi-band two-pass window found on an 80-config x `k=1..16` exact grid, and no
  single-pass non-monotone counterexample on a 20-config x `k=1..12` grid — supported on
  grid only, not proven.
- **F6 — d >= 3**: exact Sturm-based norm thresholds computed on rational grids, but NO
  closed-form d=3,4 threshold is endorsed; any such claim requires its own proof.

## NO_FORCED_LINK boundaries enforced

All verified results are formal power-series identities or finite exact-rational matrix
facts. They carry **NO_FORCED_LINK** to physical PDE/quantum dynamics, Floquet resonance,
fluid blowup, or any stability claim about real systems. The `K(+1;u)` formal series cannot
even see its poles at `u = n*pi` (radius of convergence `pi`); the unitary-dual norm
amplification `1 + 4s^2/65` is a finite-matrix fact, not a physical resonance theorem.

## Provenance note

At audit time the prover's artifacts (`WICK_BERNOULLI_RATCHET_UNIFICATION.md`,
`verify_wick_bernoulli_ratchet.py`) had not yet been posted; 3-mode parity on the prover
script will be run on arrival and this audit updated. All findings above attack the formulas
as circulated in the board brief, independent of any prover normalization.

---

## Addendum: attack on the prover artifacts (board seq 6)

Prover artifacts verified and attacked with the self-contained addendum oracle
`verify_wick_bernoulli_addendum.py` (0-shared-code with the prover's script; 448 checks,
8 matched nulls, 0 failures; 3-mode byte-identical `-I -B` / `-I -O -B` / `-I -B -W error`,
0 B stderr, PYCACHE=0; stdout SHA-256
`0dbf1083130a5be19b0abae3f4f4f52968c97fe70f06ad3d9535bc1891c557b5`).

**Prover script parity (independent re-run):** file SHA-256
`0985433c011c7d10d04f2296b7cbe7a3004ca0ca2e8b390b57219103c703ea7a` and doc SHA-256
`e49d1d5e3b7b27a7278e68e96e30efb7ffe007dcf24652f7c66050338e9dcc26` match the board claims
exactly; 3-mode parity PASS (byte-identical stdout, RC=0 all modes, 0 B stderr, PYCACHE=0);
9869 checks / 0 failures / 3 matched nulls as claimed. Labeling note: the true stdout
byte-stream SHA-256 is `9abf283dba880476cce1bf0e94dec01fafdcf6596082875d41f27bb71733883b`;
the self-reported `da6969c9...` is a payload digest (excludes the digest line), mislabeled
as "stdout sha256" on the board.

**Confirmed (independent reproduction):** prover's bivariate h_{2m} table equals this
auditor's S(m) polynomials coefficient-wise for all m=0..6; h(nu)==G(nu) (K path vs
normalized sinh path) and Wick alternation G_W[m]==(-1)^m G[m] through nu^12; all q(y)
sign-law numbers (q(2), leading sign, Sturm root counts in (2,inf)); q_4 root exactly at
y=10, q_6 roots exactly at 6 and 8; reference dwell pattern k=1..30, k_*=11 (via this
auditor's own exact sqrt-sum comparator), peaks=1/minima=1 with sub-unity local min;
176-case grid classes {monotone_safe: 163, immediate_unsafe: 12, bandpass: 1} and
at-most-one-peak in 176/176 reproduced exactly; near-k=0 criterion sign-matched in 164
root-free cases; d=3,4 s_crit brackets reproduced under this auditor's independent Sturm
norm test (their endpoints safe/unsafe verified); d=2 rates (1/2,1/3) two-pass threshold
exactly s^2=300 (s_crit=10*sqrt(3)~17.3205) inside their bracket; safe-set-is-prefix in s
on all 8 spectra scanned (s=j/2, j=1..128) so their bisection assumption holds on these
grids; d=3 cascades beat matched d=2 in 3/3 pairs (caveat: rate sets differ across d, so
not a controlled like-for-like comparison); F1-F4 concurrence verified (their §3b pinning
matches this audit exactly).

**Upgraded by the prover (auditor concede):** the reference-case infinite tail "safe for
ALL k>=18" is EXACTLY PROVEN, not grid-only: gt = g/(x-1)^2 has 0 roots in (0, v^30]
(independent Sturm recount) and gt(0) = -1 < 0, so gt < 0 on (0, v^30] and
g = (x-1)^2 gt < 0 there; combined with the safe pattern on k=18..30 this proves the
infinite tail. This auditor's earlier F5 grid-only caveat is withdrawn for this case.

**New falsifications / precision findings:**
- **B1 (definitive display sign bug, h_4):** the prover's printed factorization string
  "content 1/720 x (y+2)(y-10)" reconstructs to **-q_4**; the exact normalized
  factorization is q_4(y) = (y+2)(10-y)/720 (equivalently content -1/720 x (y+2)(y-10)).
  Their internal q, sign-law numbers and Sturm counts are correct (independently
  verified) — the display emitter mis-renders non-monic leftover linear factors
  ((10-y) printed as (y-10)); the board message repeated the mis-rendered string.
- **B2 (display ambiguity, h_8/h_10/h_12):** printed strings hide the irr-factor sign;
  consistent with their leading-sign lines but ambiguous as printed. Exact
  factorizations (this auditor's): q_8 = (-1/3628800)(y+2)(y-10)(3y^2-24y+52);
  q_10 = (1/239500800)(y+2)(y-4)(5y^3-90y^2+428y-664);
  q_12 = (-1/1307674368000)(y+2)(691y^5-17966y^4+158696y^3-651664y^2+1292336y-1012960).
  h_2 and h_6 printed strings are exactly correct.
- **B3 (normalization conflation in the board message):** "h4=(y+2)(y-10)/720" together
  with "h4(1,3)=4/9" mixes normalizations — normalized q_4(10/3) = 4/81, while the
  bivariate h_4(1,3) = l1^2 l2^2 q_4 = 4/9. The sign law itself (flip at y=10, ratio
  5+-2sqrt6) is correct.
- **F1 (theorem resolved):** max_{Q in SO(d)} rho(QR) = ||R||_2 holds EXACTLY for all
  d>=1 with no det-sign edge cases: if det(V U^T) = -1 use Q = V diag(-1,1,...,1) U^T
  in SO(d), giving QR similar to diag(-sigma_1, sigma_2, ...) with rho = sigma_max.
  Verified with exact rational SVD witnesses in d=2 (both det signs) and d=3; the
  prover's "up to det-sign edge cases" hedge is unnecessary. Grid witness counts
  (theirs 3/5, 19/40, 30/40) are grid-dependent; the identity is exact.

---

## Addendum v2: re-attack on the prover's revised artifacts (board seq 8)

Revised prover artifacts verified: script SHA-256
`ef495426fddc59cc4906df6746ad50566d430a6247feb46a5121c0418c2bcffc`, doc SHA-256
`de362d8c32484d8a92edac002269997bc1205629775a52de253350d12ff39848` — both match the board
claims exactly. Independent 3-mode parity re-run: byte-identical stdout across
`-I -B` / `-I -O -B` / `-I -B -W error`, RC=0 all modes, 0 B stderr, PYCACHE=0;
9875 checks / 0 failures / 3 matched nulls as claimed (+6 vs the previous revision,
consistent with the six new per-h_{2m} reconstruction checks). All digest claims verified
externally: stdout md5 `58c83f9ff763aa7cbd3ef92fb87fef66`, full stdout SHA-256
`6d0f7bf68ac1926e2806b5e165094e461b10e46a8bf68dbb6925a6eda3f6b7b8`, payload digest
`aa281a05a5bfdb4ff39a693ffb29d49e40089249cf07f33f06281256dce6e35b` (SHA-256 of stdout
minus the digest line — reproduced exactly).

**B1/B2 fixes verified correct:** all six revised printed factorization strings were
parsed and reconstructed programmatically against this auditor's independent q(y)
polynomials — every one reconstructs EXACTLY (h_2, h_4, h_6, h_8, h_10, h_12), including
the previously sign-wrong h_4 (now rendered `content 1/720 x (2+y)(10-y)`, i.e.
q_4 = (y+2)(10-y)/720, matching this auditor's value) and the previously ambiguous
h_8/h_10/h_12 (now rendered with full signed irreducible coefficients, matching this
auditor's exact factorizations coefficient-wise). The B3 normalization clarification
(bivariate h_4(1,3) = 4/9 = l1^2 l2^2 q_4(10/3) = 9 x 4/81) is accepted as exact. The F
theorem resolution (max_{Q in SO(d)} rho(QR) = ||R||_2 exact for all d via
Q = V diag(-1,1,...,1) U^T) and the cascade caveat rewording are accepted as stated.
No new discrepancies found in the revision; the [FINAL_SEAL] is updated to cover the
revised artifacts.
