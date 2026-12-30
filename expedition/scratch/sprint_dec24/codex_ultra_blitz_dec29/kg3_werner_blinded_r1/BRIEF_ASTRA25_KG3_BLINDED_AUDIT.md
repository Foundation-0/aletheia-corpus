# Blinded Adversarial Cross-Audit: Certified Lower Bound on Two-Qubit Werner Visibility $v_c = 1/K_G(3)$

## Role & Mandate
You are an adversarial, independent referee conducting a **ruthless, first-principles mathematical and zero-shared-code computational cross-audit** of a read-only candidate world-record package at:
`$HOME/.cache/aletheia-snaps/kg3_werner_blinded_r1/`

Write ALL your scripts, logs, and final verdict inside `$PWD`. Never modify the read-only snapshot. Run CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Headline Claim Under Audit
The package claims an exact-rational, zero-float proof of a new world record:
- $v_c \ge \frac{13839711}{20000000} = 0.69198555$ (improving `0.69198527604950` by `+2.7395e-7`),
- $K_G(3) = 1/v_c \le \frac{20000000}{13839711} < 1.4451168815$ (improving `1.445117453523` by `-5.721e-7`).

**Your job is to TRY TO BREAK THIS PROOF.** Assume there could be a hidden factor-of-2 error, orientation sign bug, complex-strip bound loophole, Riesz-lemma edge case, quadrature aliasing slip, binning Taylor-remainder bug, Krivine constant slip, or Python verifier oversight — find every single flaw if any exists, or rigorously confirm soundness if every link holds!

## Required Audit Protocol

### Phase 1: Line-by-Line Mathematical Proof Audit (`REPORT.md`, ALL Lemmas 1–9+)
Check EVERY SINGLE mathematical derivation from scratch — DO NOT skim or hand-wave:
1. **Lemma 1 (Local model & Christoffel–Darboux Funk–Hecke filter):**
   - Verify $\rho(t) \propto (P_m(t)/(t - r_m))^2$ really is a nonnegative probability density on $[-1, 1]$ with $\lambda_1 = r_m$, $|\lambda_n| \le 1$, and $\lambda_n = 0$ for ALL odd $n > 2m - 3$ (no truncation error).
   - Check the spherical normalization constants $(2n+1)/(16\pi^2)$ and $(2n+1)/(4\pi^2 n(n+1))$ carefully (including surface area $4\pi$ of $S^2$ and $\int_{-1}^1 P_n(t)^2\, dt = 2/(2n+1)$)!
2. **Lemma 2 (Krivine bound & main theorem):**
   - Verify $\pm P_n(a\cdot b)/\kappa$ is a valid local correlation on $S^2$ for $\kappa = 1.7823$ ($\sinh(\pi/(2\kappa)) \le 1$), AND verify the convex combination weights $1/(1+\kappa s)$ and $\kappa |\lambda_n c_n|/(1+\kappa s)$ produce exact correlation $r_m c_1 / (1+\kappa s)\, a\cdot b$ with zero marginals!
   - Also check whether $s = \sum_{3\le n\le N} |\lambda_n c_n| \le S$ handles every sign and edge case cleanly!
3. **Lemma 3 (Rational lower bound $q \le r_m$ for the largest Legendre root):**
   - WAIT A SECOND — CHECK THIS CAREFULLY!! Does $P_m(q) \le 0$ with $0 < q < 1$ ALONE imply $q \le r_m$?!
   - Wait: $P_m(1) = 1 > 0$, and $r_m$ is the LARGEST root of $P_m$ on $(-1, 1)$! Since $P_m$ has NO roots in $(r_m, 1]$ and $P_m(1) > 0$, $P_m(t) > 0$ for ALL $t \in (r_m, 1]$ — so if $P_m(q) \le 0$ for $q \in (0, 1)$, then indeed $q$ CANNOT lie in $(r_m, 1]$, hence $q \le r_m$! Verify the integer recurrence $A_k = k! D^k P_k(q)$ too!
4. **Lemma 4 (Stokes boundary-integral reduction & curve-validity / orientation check):**
   - **HIGH-PRIORITY ATTACK SURFACE!** Verify the exact sign and factor of $4/(n(n+1))$ in $\iint f(x)g(y) P_n(x\cdot y)\, dA_x\, dA_y = \frac{4}{n(n+1)} \oint\oint P_n(x\cdot y)\, dx\cdot dy$! Test numerically on two known exact spherical caps / tilted great circles!
   - Verify the **curve-validity check** (monotone longitude + single winding + antipodal oddness + no self-intersection + matching orientation of both curves in every pair)! Can a curve pass the verifier's checks while self-intersecting, crossing the poles $X_1 = X_2 = 0$, or reversing orientation?!
   - Verify the **half-period trapezoid normalization** (`pi` cancellation, `M1, M2` factors)!
5. **Lemma 5 (Analytic-strip trapezoid error & M. Riesz inequality):**
   - **HIGH-PRIORITY ATTACK SURFACE!** Check EVERY inequality:
     * $|G^{(l)}| \le e^{-|l|\eta} \sup_{|\operatorname{Im} s| = \eta} |G|$ and the trapezoid aliasing factor $2/(e^{2M\eta} - 1)$ (note: half-period $M$ vs full-period $2M$, even vs odd harmonics!).
     * Complexified unit vector $x(s) = X/\sqrt{X\cdot X} = a + ib$: verify $|a|^2 - |b|^2 = 1$, $a\cdot b = 0$, $\sinh 2\tau = 2|U \times V|/|X\cdot X|$, and $\tau \le |U \times V|/(|U|^2 - |V|^2)$! Does $\sqrt{X\cdot X}$ stay single-valued and analytic throughout the ENTIRE strip $|\operatorname{Im} s| \le \eta$ (not just on the boundary lines $\operatorname{Im} s = \pm \eta$!)?
     * Check M. Riesz's lemma applied to $h = e\cdot (U \times V) - \tau_0(|U|^2 - |V|^2)$ (degree $d$, spacing $\delta$, $B \tan^2(d\delta/4)$ — check the range-centering factor and whether $\tau_0$ could be wrong or whether $d\delta/4 < \pi/2$ is enforced!).
     * Check $|x'(s)| \le |X'(s)|(1 + \cosh 2\tau)/\sqrt{|X\cdot X|}$! Check whether applying the rule sequentially in $s$ then in $t$ misses any cross-term or factor of 2!
6. **Lemmas 6–9 (Binning, Taylor remainder, Bernstein ellipse $\eta$ bound, convex combination of Chebyshev $T_k$, interval arithmetic):**
   - Check EVERY single inequality in Lemmas 6–9 with extreme care! Pay special attention to whether $2R \le \min(u, 2-u)$ and $h < R$ and all endpoint/boundary cases are genuinely checked!

### Phase 2: Independent Zero-Shared-Code Audit of `verify_kg3_werner.py` & `kg3_certificate.json.gz`
1. Read ALL of `verify_kg3_werner.py` (`25 KB`) line by line and audit EVERY calculation against the proved lemmas in `REPORT.md`. Check for ANY mismatch between the math in `REPORT.md` and the code in `verify_kg3_werner.py`, any float coercion, any missing guard, any wrong rounding direction (`lo` vs `hi`), or any unchecked field in `kg3_certificate.json.gz`!
2. Write an **independent zero-shared-code verification script** `independent_kg3_recheck.py` (ZERO imports from `verify_kg3_werner.py`, pure stdlib `int`/`Fraction`/`math.isqrt`/`gzip`/`json`, ZERO bare `assert`s) that independently:
   - Re-checks the exact rational Legendre root bound $A_m \le 0$ for $q$,
   - Re-checks Krivine's $\sinh(\pi/(2\kappa)) \le 1$,
   - Re-checks weight positivity & exact sum $= 1$, curve validity / non-vanishing / pole avoidance / monotone longitude on ALL 46 curve pairs,
   - Re-checks the analytic-strip, Riesz, and binning error bounds from raw certificate coefficients,
   - Re-checks the exact final bound $v_c \ge q c_1 / (1 + \kappa S) \ge 13839711/20000000$ (and performs independent high-precision / exact spot-checks on a subset of pairs/nodes + full independent numerical quadrature cross-check of $c_1$ and $\sum |c_n|$ across all 46 pairs to confirm zero systematic constant/sign discrepancy!).
3. Also verify `verify_kg3_werner.py` under `-I -B -W error` (or check all 3 R4 parity modes if fast enough within budget, noting `-I -B` and `-I -O -B` already matched `5bcd2d15...5b46`, and checking whether the certificate really passes `-W error` cleanly with zero warnings!).
4. Independently check `PRIOR_ART_KG3.md` — verify whether `0.69198527604950` / `1.445117453523` is accurately stated and whether any newer bound exists.

### Phase 3: Verdict Report (`BLINDED_AUDIT_VERDICT.md`)
Write a clear, unflinching `BLINDED_AUDIT_VERDICT.md` inside `$PWD`:
- Overall Verdict: **`PASS`**, **`CONDITIONAL_PASS`**, or **`FAIL`**
- Lemma-by-lemma table (Lemmas 1–9 + Code-vs-Proof alignment + Independent numerical/exact cross-checks)
- Complete numbered list of EVERY defect, gap, ambiguity, or improvement (`F1`, `F2`, ... with severity `CRITICAL` / `MAJOR` / `MINOR` and concrete fix!)
- Exact SHA-256 & parity results from `independent_kg3_recheck.py` (and `-I -B -W error` check on `verify_kg3_werner.py`).
