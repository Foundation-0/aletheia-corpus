SINGLE agent; 0 workflow tools. Do NOT use network commands (`git fetch`, `git push`, `gh`, `curl`, `pip`); work 100% offline inside `/tmp/work_lz2_inertia` (`Foundation-0/spectral-inertia`).

# Assignment: Complex-Curl Transient Amplification vs Exact Rational Schur-Cohn & Discrete Lyapunov Contraction Certificates
Target repo (local clone): `/tmp/work_lz2_inertia` (`Foundation-0/spectral-inertia`).
Create branch `feat/complex-curl-schur-cohn-collapse` off `HEAD` and place all new files cleanly inside `studies/complex-curl-schur-cohn-collapse/` (do NOT modify root files or existing workflows).

## Scientific Core (Exact Non-Normal Curl Dynamics & Sylvester/Schur-Cohn Certification)
Non-normal discrete-time linear systems `x_{k+1} = A x_k` with antisymmetric/curl coupling (`A = alpha I + beta J + gamma N`, where `J^T = -J` is skew-symmetric curl and `N` is nilpotent shear) exhibit dramatic transient amplification (`||A^k||_2 >> 1`) even when spectrally stable (`rho(A) < 1`), AND sharp collapse when curl/damping crosses the Schur–Cohn stability boundary.
Build and independently verify three exact rational modules:
1. **Exact `2x2` Schur-Cohn Stability Triangle & Complex-Curl Boundary:**
   - For any real `2x2` matrix `A` with trace `t = tr(A)` and determinant `d = det(A)`, characteristic polynomial `p(z) = z^2 - t z + d` has all roots strictly inside the unit disk (`|z| < 1`) iff the three exact Jury/Schur–Cohn inequalities hold: `1 - d > 0`, `1 + t + d > 0`, and `1 - t + d > 0`.
   - For a `2x2` rotational curl matrix `A(a, b) = [[a, -b], [b, a]]` (exact skew-symmetric curl coupling `b` around damping `a`), `t = 2a`, `d = a^2 + b^2`, so Schur–Cohn reduces to exact rational disk contraction `a^2 + b^2 < 1` (exact Lyapunov certificate `P = I` gives `I - A^T A = (1 - a^2 - b^2) I > 0`!).
   - Construct exact rational **Curl Stability vs Collapse Witnesses**: (i) inside boundary `a^2 + b^2 < 1` with exact Sylvester positive-definite `I - A^T A`, (ii) exact unit-circle boundary `a = 3/5, b = 4/5` (`a^2 + b^2 = 1`, zero damping marginal oscillation), and (iii) unstable curl runaway `a = 3/5, b = 9/10` (`d = 117/100 > 1`) where energy grows monotonically!
2. **Exact Non-Normal Shear-Curl Transient Spike vs Lyapunov Energy Certificate (`P != I`):**
   - For a `2x2` shear-perturbed stable matrix `A_s = [[1/2, s], [0, 1/2]]` (e.g., `s = 16`): `rho(A_s) = 1/2 < 1`, YET `P = I` FAILS (`I - A_s^T A_s` has negative determinant = indefinite Sylvester inertia!) and `||A_s e_2||_2^2 / ||e_2||_2^2 = 1/4 + 256 = 1025/4 > 1` (transient spike `> 256x`!).
   - Construct an explicit exact rational diagonal Lyapunov metric `P = diag(1, M)` (with exact rational threshold `M > 16 s^2 / 9`!) proving `P - A_s^T P A_s` is strictly positive definite via exact Sylvester principal minors (`Delta_1 > 0` and `Delta_2 > 0`), certifying monotonic decay in the `P`-norm (`x_{k+1}^T P x_{k+1} < x_k^T P x_k`) while exact Euclidean energy spikes and then collapses!
3. **Exact `3x3` Coupled Curl-Shear Sylvester Inertia & Floating-Point Stability Trap:**
   - Certify a `3x3` coupled curl+damping system via exact Sylvester principal minors `Delta_1, Delta_2, Delta_3 > 0` of `Q = P - A^T P A` (all cleared-denominator `Int` arithmetic!).
   - Include a volatile `binary64` negative control near the Schur–Cohn boundary (`1 - d = 2^{-54}`) where floating-point rounds `1 - d` to `0` while exact rational arithmetic proves strict stability (`1 - d > 0`).

## Mandatory 4-Language Independent Verification (ZERO Tautologies!)
1. **Pure-`Init` Lean 4.36.0 Proofs (`studies/complex-curl-schur-cohn-collapse/lean/`):**
   - Pure `Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `Classical.choice`).
   - **STRICT ANTI-VACUITY RULE:** ZERO hardcoded `9 = 9` or `rfl`-on-literals tautologies! Prove `>= 30` **genuinely universally quantified** theorems over `Int`: `2x2` Sylvester positive-definiteness (`a > 0 /\ a*c - b^2 > 0 -> forall x y, (x != 0 \/ y != 0) -> a*x^2 + 2*b*x*y + c*y^2 > 0`), exact `2x2` curl matrix identity `A(a,b)^T A(a,b) = (a^2+b^2) I`, Schur–Cohn triangle implications (`1-d > 0 /\ 1+t+d > 0 /\ 1-t+d > 0 -> d < 1 /\ |t| < 2`), exact non-normal shear Lyapunov threshold `P = diag(1, M)` determinant formula `(3/4)*(3/4*M) - ... > 0` cleared-denominator over ALL `s M : Int`, and `3x3` quadratic form positivity from cleared-denominator minors.
   - Include `#print axioms <thm>` for EVERY theorem (every single one must report `[]`).
   - Run `lake build` (`RC=0`) and `$HOME/.local/bin/leanchecker --fresh` (`RC=0`, record peak RSS `<200 MiB`).
2. **Exact Python Oracle (`studies/complex-curl-schur-cohn-collapse/python/verify_curl_schur.py`):**
   - Pure stdlib (`int`, `fractions.Fraction`, `hashlib`, `json`, `sys`); ZERO bare `assert`s; deterministic `certificate.json` + SHA-256; kills `>= 72` forged certificates across `>= 6` tamper classes (`0` false accepts).
   - Byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
3. **Independent C11 Strict Verifier (`studies/complex-curl-schur-cohn-collapse/src/curl_schur_cert.c`):**
   - Independently recomputes ALL Schur–Cohn margins, Sylvester principal minors (`2x2` and `3x3`), multi-step matrix powers `A^k` transient trajectories, and mutant rejections directly from parsed inputs using overflow-checked `__int128` arithmetic (ZERO hardcoded summary literals!).
   - Compile & pass BOTH `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` (report benchmark checks/s) AND `-std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic`, byte-identical to Python.
4. **Offline Commit (`check.sh` + `STUDY.md`, Clean Tree):**
   - Include `check.sh` and concise technical `STUDY.md` (ZERO internal IDs like `LPI-*`/`EXP-*`/`SOP-*`/`S76`/`LZ-2`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/model names, ZERO secrets).
   - Remove `.lake/`, binaries, and `__pycache__` before commit (add `.gitignore` in the study dir).
   - Commit cleanly on branch `feat/complex-curl-schur-cohn-collapse` inside `/tmp/work_lz2_inertia` (`git status` clean).
