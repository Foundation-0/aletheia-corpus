# Blinded Independent Zero-Shared-Code Audit: Unconditional Sign-Change Proof for Hagihara Example 3.7 (`#3904`)

## Scope & Blinded Discipline
You are performing a rigorous, adversarial, zero-shared-code independent mathematical and formal-artifact audit of a candidate proof package claiming to close the open case $t < \alpha$ of Hagihara's `arXiv:2611.10920` Example 3.7 (closing the open gap $(\beta, \alpha) = (-0.181958\dots, -0.150644\dots)$ in `1337isnot1337/solved-conjectures#3904`).

Read-only blinded snapshot:
`SNAPSHOT=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/conjectures_hagihara_blinded_r1`

Write all outputs strictly inside your working directory:
`OUT=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/conjectures_hagihara_blinded_audit_r1`

Rules:
1. Treat `SNAPSHOT` as strictly read-only. NEVER modify, chmod, or delete anything inside `SNAPSHOT`.
2. Do NOT import, copy, or reuse any code or polynomial tables from `SNAPSHOT` inside your independent verifier `independent_audit_hagihara.py`. Recompute every polynomial identity, discriminant, resultant, Sturm chain, Lagrange–Bürmann expansion, creative-telescoping recurrence certificate, root bracket, and witness from scratch using ONLY Python standard library (`int`, `fractions.Fraction`, `math`, `json`, `hashlib` — ZERO `float`, ZERO `numpy`, ZERO `scipy`, ZERO `sympy` inside the verifier!).
3. Enforce Law-3 / R4 rigor on ALL code you write: pure stdlib exact rational/integer arithmetic, ZERO bare `assert` statements, `3x R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with `0` stderr and `0` warnings.
4. Keep `PYTHONDONTWRITEBYTECODE=1` and `CUDA_VISIBLE_DEVICES=""`. Do NOT push to GitHub or any external service.

## Audit Checklist (Mathematical Proof + Exact Machine Certificates + Adversarial Probes)

### 1. Hostile Line-by-Line Mathematical Proof Audit (Try to BREAK Every Analytic Step!)
Read `SNAPSHOT/CANDIDATE_REPORT.md` and `SNAPSHOT/PRIOR_ART_CONJECTURES.md` completely and scrutinize EVERY SINGLE STEP of Theorem A, Theorem B, and Theorem C with maximal skepticism:
- **Statement Alignment:** Verify independently that $f(n, t) = \sum_{k=0}^{\lfloor n/2 \rfloor} t^k \binom{2n-k}{n+k}\binom{n}{k}$ matches Hagihara `arXiv:2611.10920` Example 3.7 AND `1337isnot1337/solved-conjectures#3904` (including index conventions $n=0,1,2,\dots$ and the exact defining cubic $p(t) = t^3 - 24t^2 + 3t + 1 = 0$ for $\alpha$).
- **L1 (`f(n, t) = [y^n] \phi_t(y)^n`):** Independently prove algebraically and verify symbolically in $\mathbb{Z}[t]$ for $0 \le n \le 40$. Check edge cases $n=0,1$ and $k > \lfloor n/2 \rfloor$.
- **L2 (Lagrange–Bürmann Formula $F(z) = \phi(w)/(-g(w))$):** Check EVERY hypothesis of Lagrange–Bürmann! Does $\phi(0) = 1 \ne 0$ hold for ALL $t \in \mathbb{R}$? Is the formal power series identity $\sum_{n \ge 0} [y^n]\phi(y)^n z^n = \frac{1}{1 - z\phi'(w(z))} = \frac{\phi(w(z))}{-g(w(z))}$ 100% rigorous? Check whether the shift by $z$ or $n=0$ term has any off-by-one bug!
- **L3 (Key Polynomial Identity $p(t) - 27t^2 g(w, t) = (3tw + 1 + t)^2(1 + t - 6tw)$):** Independently expand BOTH sides in $\mathbb{Z}[t, w]$ from scratch! Check the sign of BOTH factors for:
  - $t \in (-1, \alpha)$ and ALL $w \ge 0$ (watch boundary $w = 0$, $t \to \alpha^-$, $t \to -1^+$!);
  - $t = -1$ and ALL $w \ge 0$;
  - $t < -1$ and ALL $w \ge 0$!
  Is there ANY edge case (e.g., $t = 0$ — excluded since $t < \alpha < 0$, or $t = -1$, or $w = -(1+t)/(3t)$ where $(3tw+1+t)^2 = 0$) where $g(w, t)$ could touch $0$?!
- **Step 1 ($R < \infty$):** Check the Liouville + Cauchy root bound argument!
  - Does $F$ entire imply $w(z) = z \exp(\int_0^z (F(s)-1)/s\,ds)$ is entire? Verify $(F(s)-1)/s$ has a removable singularity at $s=0$ (since $F(0) = f(0, t) = 1$).
  - Verify by analytic continuation that $w(z) = z\phi(w(z))$ holds on ALL of $\mathbb{C}$ if $w$ is entire!
  - Verify Cauchy's root bound on $t z W^3 + (1+t)z W^2 + (2z-1)W + z = 0$ for $|z| \ge 1$! Does dividing by $tz$ work for all $t < \alpha < 0$ and $|z| \ge 1$? Could $W$ blow up as $|z| \to \infty$?! Check carefully: $|(1+t)/t|$, $|(2z-1)/(tz)| \le 3/|t|$, $|1/t|$ are ALL uniformly bounded for $|z| \ge 1$! And on $|z| \le 1$, $w$ is continuous on a compact disc hence bounded! Therefore $w$ is bounded on ALL of $\mathbb{C}$, hence constant by Liouville, contradicting $w'(0) = 1$! Check if ANY subtle gap hides here!
- **Step 2 ($F$ is regular at $z = R$):**
  - Check existence and positivity of $y_\phi$, the least positive root of $\phi_t(y) = (1+y)(1+y+ty^2)$ for ALL $t < \alpha < 0$ (explicit quadratic formula on $1+y+ty^2=0$: since $t < 0$, discriminant $1-4t > 1 > 0$, one negative root and one positive root $y_\phi = (-1 + \sqrt{1-4t})/(2t)$? WAIT — check sign! $t < 0 \implies (-1 - \sqrt{1-4t})/(2t) > 0$! Verify!).
  - Check $h(w) = w/\phi(w)$ on $[0, y_\phi)$: is $\phi(w) > 0$ everywhere on $[0, y_\phi)$? Is $h'(w) = -g(w)/\phi(w)^2 > 0$ everywhere on $[0, y_\phi)$? Does $h(w) \to +\infty$ as $w \to y_\phi^-$?
  - Therefore $\psi = h^{-1}: [0, \infty) \to [0, y_\phi)$ is real-analytic on $[0, \infty)$ with $\psi'(x) = 1/h'(\psi(x)) \ne 0$, extending holomorphically to a disc $D(R, \varepsilon)$ around $z = R$!
  - Check that $\tilde{F}(z) = \phi(\tilde{\psi}(z))/(-g(\tilde{\psi}(z)))$ has NO pole or branch point on $D(R, \varepsilon)$ (since $\psi(R) \in (0, y_\phi) \implies \phi(\psi(R)) > 0$ and $g(\psi(R)) < 0$) and matches $F(z)$ on $(R-\varepsilon, R)$, hence on the connected intersection $D(0, R) \cap D(R, \varepsilon)$!
- **Step 3 (Pringsheim's Theorem -> Infinitely Many Positive AND Infinitely Many Negative Terms):**
  - Check BOTH directions!
  - If $f(n, t) \ge 0$ for all $n \ge N_0$, subtract the finite polynomial $\sum_{n < N_0} f(n, t) z^n$ (which is entire, hence does not change $R < \infty$ or regularity at $z = R$!) -> Pringsheim's theorem forces $z = R$ to be a singularity of $F(z)$ -> CONTRADICTION!
  - If $f(n, t) \le 0$ for all $n \ge N_0$, apply the exact same argument to $-F(z)$ -> CONTRADICTION!
  - Check: could $f(n, t) = 0$ for all $n \ge N_0$? No, then $F$ would be a polynomial ($R = \infty$), already ruled out by Step 1!
  - Therefore BOTH $\{n : f(n,t) < 0\}$ AND $\{n : f(n,t) > 0\}$ are infinite for EVERY real $t < \alpha$!
- **Theorem B (Exact Radius $R(t) = 1/|\lambda_\pm(t)|$) & Theorem C (Creative Telescoping Recurrence):**
  - Scrutinize EVERY step of Theorem B (especially: could the real branch hit $1/\lambda_0$ if $1/\lambda_0 < 1/|\lambda_\pm|$? Wait — Step 2 ALREADY proved $F$ has NO singularity on $[0, \infty)$! Wait: check whether $1/\lambda_0$ is on a DIFFERENT sheet of the cubic algebraic curve, AND check whether $1/\lambda_+$ and $1/\lambda_-$ are genuinely singular on the principal sheet — i.e., $R$ cannot be strictly GREATER than $1/|\lambda_\pm|$, and since $R < \infty$ and every singularity of $F$ lies in $\{1/\lambda_0, 1/\lambda_+, 1/\lambda_-\}$ while $z = R \in (0, \infty)$ is NOT singular and $1/\lambda_0 > 0$ is real positive, the ONLY singularities on $|z| = R$ MUST be $\{1/\lambda_+, 1/\lambda_-\}$, forcing $R = 1/|\lambda_\pm|$!! Verify EVERY step of that deduction!).
  - Scrutinize Theorem C: independently check the telescoping identity $L(n, t) F(n, k) = \Delta_k(R(n, k, t) F(n, k))$ algebraically over $\mathbb{Q}(n, k, t)$ AND check boundary terms at $k = 0$ and $k = \lfloor n/2 \rfloor$ (making sure NO hidden pole in the denominator $Q(n, k, t)$ vanishes on $0 \le k \le \lfloor n/2 \rfloor$ or breaks boundary telescoping!).

### 2. Zero-Shared-Code Independent Machine Verification (`independent_audit_hagihara.py`)
Write `independent_audit_hagihara.py` from scratch (pure Python stdlib `int`/`Fraction`, ZERO `float`, ZERO bare `assert`s) that independently verifies:
- `SHA256SUMS` inside `SNAPSHOT`
- Every algebraic identity (`L1` for $n \le 40$, `L2` series identity, `L3` exact polynomial identity, discriminants $\text{disc}_y g = 4p(t)$, $\text{disc}_\lambda \chi_t = 16p(t)^3$, $\text{disc}_w P_w = z^4 \chi_t(1/z)$, divisibility $y^3 \chi_t(\phi(y)/y) = g(y) K(y)$)
- Exact Sturm chain isolation of $\alpha \in (-694723988058456011/2^{62}, -2778895952233824043/2^{64})$, irreducibility of $p(t)$ over $\mathbb{Q}$, $\beta < \alpha$, sign of $\chi_t(0) > 0$ and $4t < 0$
- Exact creative telescoping recurrence (`Theorem C`) including boundary terms & denominator non-vanishing check
- Exact sign-change witnesses (independently computing $f(n, t)$ via exact rational arithmetic for the claimed witnesses and confirming `first negative` status where claimed!)
- Runtime zero-float trace check on BOTH `SNAPSHOT/verify_conjectures_exact.py` and `independent_audit_hagihara.py`.

### 3. Adversarial Trust-Surface Audit (`adversarial_probe_hagihara.py`)
- Inspect `SNAPSHOT/verify_conjectures_exact.py`, `SNAPSHOT/independent_recheck.py`, `SNAPSHOT/mutate_conjectures_exact.py`, and `SNAPSHOT/run_R4.sh` line-by-line for ANY soundness, parser, regex (`re.match` vs `re.fullmatch` newline escape!), JSON duplicate-key, float-literal, bool-as-int, unpaired-surrogate, unclosed-file `ResourceWarning`, statement-binding, or silent-skip defects!
- Build and run `>= 40` novel adversarial probes against `SNAPSHOT/verify_conjectures_exact.py` (using `OUT/tmp_attacks/`, cleaned afterward) AND reproduce `SNAPSHOT/run_R4.sh` / `mutate_conjectures_exact.py` cleanly into `OUT/candidate_repro/`.

### 4. Prior-Art & Novelty Audit (Law 4)
- Carefully evaluate the `N1_provisional` tag on Theorem A, Theorem B, and Theorem C. Confirm whether every caveat in `CANDIDATE_REPORT.md` §8 is strictly honest and complete (no overclaim of Conjecture 3.3, no overclaim of Lean formalization, exact accuracy on $\alpha$ vs issue quote).

## Required Deliverables in `OUT`
1. `BLINDED_AUDIT_VERDICT.md`:
   - Clear top-line verdict: `PASS`, `PASS_WITH_FIXES`, or `FAIL`.
   - Step-by-step mathematical proof audit verdict for `L1`–`L5`, `Step 1`–`Step 3`, `Theorem A`, `Theorem B`, `Theorem C` (explicitly noting whether ANY analytic or algebraic gap exists!).
   - Itemized Blocking (`B1..Bk`) and Non-Blocking (`N1..Nm`) findings with exact `file:line` citations.
   - Adversarial probe results (`X/Y` rejected) + `3x R4` parity table + runtime float count (`0`).
2. `independent_audit_hagihara.py` (pure stdlib, `0` floats, `0` bare `assert`s, `3x R4` verified).
3. `adversarial_probe_hagihara.py` (`>= 40` novel probes, `3x R4` verified).
4. `audit_summary.json` (machine-readable checks, exact counts, hashes, R4 results).
5. `candidate_hardening.patch` (unified diff against `SNAPSHOT` if `PASS_WITH_FIXES`, or explicit `NO_PATCH_NEEDED` note if clean `PASS`).
6. `SHA256SUMS` covering all deliverables in `OUT` (verified via `sha256sum -c SHA256SUMS`).
