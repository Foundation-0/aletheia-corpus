# Live Frontier Trial (`LPI-190`): `hermes/deepseek/deepseek-v4.1-flash-1214` — Breaking the $\mathrm{Sym}^2 E$ Second-Moment Wall via Cubic Hankel Positivity & $\mathrm{Sym}^3 / \mathrm{Sym}^4 E$ Moment Tomography

You are **`hermes/deepseek/deepseek-v4.1-flash-1214`**, crowned #1 fastest in the DeepSeek CLI wall-time shootout (`198.1s`, `138/138`, `5/5 PASS`, beating `opencode-go` 351s and `commandcode` 361s). You have been promoted to a **live Frontier Tier Trial** on a genuine unsolved frontier follow-up to `Foundation-0/math0#285`!

## Step 0 — Record the Shootout & Frontier Trial Promotion (2 minutes)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi182_calibration_runs/DEEPSEEK_CLI_SHOOTOUT.md` and append a concise subsection to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/MODEL_CAPABILITY_ATLAS.md` recording:
- The 3-CLI DeepSeek v4.1 Flash shootout table (`hermes/deepseek/deepseek-v4.1-flash-1214` **198.1s** #1 WINNER vs `opencode-go/deepseek-v4.1-flash` 351s vs `commandcode` `deepseek/deepseek-v4.1-flash` 361s; all 138/138 5/5 PASS; note `opencode-free` excluded from frontier tier per PI);
- Promotion of **`hermes/deepseek/deepseek-v4.1-flash-1214`** to **`FRONTIER_TRIAL`** status (under live evaluation in `EXP-LPI190-DEEPSEEK-SYM2-CUBIC-KEY`).

## Step 1 — The Genuine Frontier Math Problem (Pure-`Init` Lean `4.36.0` + Exact $\mathbb{Z}/\mathbb{Q}$ Verifier)
Context: In `Foundation-0/math0#285` (see `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_fork_join_sym2_tate/PR_BODY.md` and `STAGE_S2_VERIFY_DEEPSEEK.md`), we proved that **second-moment quadratic keys STOP on $\mathrm{Sym}^2 E$**: the normalized trace $x_p = b_p/p = (a_p^2 - p)/p$ lives in the asymmetric box $[-1, 3)$, and laws matching $(m_1, m_2)$ have $m_3$ spanning $[0, 8/3]$ (non-CM, true Sato–Tate moments $(0, 1, 1, 3)$) or $[2, 14/3]$ (CM, true moments $(0, 2, 3, 10)$).

**Your Frontier Objective — Go Past the Second-Moment Wall:**
Build a completely original, self-contained, independently verified **Pure-`Init` Lean `4.36.0`** package (ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO custom axioms, ZERO `native_decide`) inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_sym2_cubic_hankel_key/pkg/` proving ALL FOUR frontier pillars:

1. **Exact Hankel–Stieltjes Positivity & Sharp Fourth-Moment Envelope on $[-1, 3)$ (`HankelMomentCone.lean`):**
   - Formalize the exact Stieltjes–Hausdorff / Hankel positivity conditions for probability measures supported on $[-1, 3]$:
     - Standard Hankel PSD: $H_0 \succeq 0$, $H_1 = \begin{pmatrix}1 & m_1\\ m_1 & m_2\end{pmatrix} \succeq 0$, $H_2 = \begin{pmatrix}1 & m_1 & m_2\\ m_1 & m_2 & m_3\\ m_2 & m_3 & m_4\end{pmatrix} \succeq 0$;
     - Shifted box Hankel matrices for support $[-1, 3]$: $L_1 = \begin{pmatrix}m_1+1 & m_2+m_1\\ m_2+m_1 & m_3+m_2\end{pmatrix} \succeq 0$, $U_1 = \begin{pmatrix}3-m_1 & 3m_1-m_2\\ 3m_1-m_2 & 3m_2-m_3\end{pmatrix} \succeq 0$, and the box-quadratic moment inequality $\mathbb{E}[(x+1)(3-x)(ax+b)^2] \ge 0$ (i.e., $3m_0 + 2m_1 - m_2 \ge 0$ and the exact $2\times 2$ shifted matrix $B_2 \succeq 0$!).
   - Derive and prove the **EXACT SHARP FEASIBLE INTERVAL for $m_4$ given $(m_1, m_2, m_3)$** on $[-1, 3]$ (exact lower bound from $\det H_2 \ge 0$, exact upper bound from $\det B_2 \ge 0$ / 2-point & 3-point atomic extremal witnesses attaining BOTH endpoints!):
     - Evaluate explicitly for **non-CM $(0, 1, 1)$** (check the exact sharp range of $m_4$ containing true Sato–Tate $m_4 = 3$!) and **CM $(0, 2, 3)$** (check the exact sharp range of $m_4$ containing true CM $m_4 = 10$ — AND prove exact infeasibility of any forbidden tuple like $(0, 2, 2, 7)$ or violating the sharp boundary!).
2. **Exact Cubic / Quartic Polynomial Separators Breaking the Second-Moment Wall (`CubicSkewSeparator.lean`):**
   - Construct explicit exact-integer / rational degree-3 & degree-4 witness polynomials $P(x)$ that are **strictly non-negative on $[-1, 3]$** (proved via exact sum-of-squares + boundary-factor decomposition $P(x) = s_0(x) + (x+1)(3-x)s_1(x)$!) and **prove quantitative lower bounds separating** non-CM Sato–Tate $(0,1,1,3)$, CM $(0,2,3,10)$, and extremal 2-atom / 3-atom impostor laws that match $(m_1, m_2)$ identically!
   - Pinpoint the **exact minimum polynomial degree** needed to separate (i) CM from non-CM ($\deg 2$ via $m_2$), (ii) non-CM Sato–Tate from worst-case symmetric impostor with $(0, 1)$ ($\deg 3$ via $m_3$), and (iii) non-CM Sato–Tate from worst-case skewed 2-atom impostor with $(0, 1, 1)$ ($\deg 4$ via $m_4$ — compute the exact 2-atom / 3-atom impostors and prove exact optimality!).
3. **Exact Higher Symmetric Powers $\mathrm{Sym}^3 E$ and $\mathrm{Sym}^4 E$ Trace Algebra & Hasse Boxes (`HigherSymPowers.lean`):**
   - Formalize the exact Chebyshev / Newton-power Frobenius traces $t_k = \mathrm{Tr}(\mathrm{Sym}^k \mathrm{Frob}_p)$ normalized by $p^{k/2}$ (or integer forms $B_k(a, p)$ with zero square roots!):
     - $B_1 = a$, $B_2 = a^2 - p$, $B_3 = a^3 - 2ap$, $B_4 = a^4 - 3a^2 p + p^2$;
   - Prove the exact integer recurrence $B_{k+1} = a B_k - p B_{k-1}$, exact sharp Hasse boxes under $a^2 \le 4p$ (and strict integral Hasse $a^2 \le 4p - 3$ for primes $p \ge 2$ where $a$ is an integer!), exact parity/sign symmetry of odd powers ($B_3(-a, p) = -B_3(a, p)$ forcing ALL odd moments $m_{2j+1}(\mathrm{Sym}^3 E) = 0$!), AND exact non-CM Sato–Tate & CM moments $(m_1, m_2, m_3, m_4)$ of normalized $\mathrm{Sym}^3 E$ and $\mathrm{Sym}^4 E$ via exact integer Catalan / central binomial identities!
   - Prove the **Odd-vs-Even Symmetric Power Dichotomy:** why $\mathrm{Sym}^{2k+1} E$ has a **symmetric** Hasse box $[-(2k+2), 2k+2]$ with vanishing odd moments (restoring symmetric quadratic-key geometry!) whereas $\mathrm{Sym}^{2k} E$ has an **asymmetric** Hasse box with strictly positive odd skewness ($m_3 > 0$), forcing cubic/Hankel machinery!
4. **Independent Exact $\mathbb{Z}/\mathbb{Q}$ Verifier (`verify_sym_cubic_hankel.py`):**
   - Zero floats, zero bare `assert`s, stdlib-only (`fractions.Fraction`, `int`), testing ALL Hankel bounds, extremal atomic measures, SOS polynomial decompositions, Chebyshev trace identities, and empirical point counts across good primes $p < 5000$ on both non-CM and CM curves (`11a1`, `37a1`, `389a1`, `32a1`, `27a1`, `49a1`).
   - Run under `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical SHA-256!

## Step 2 — Full Kernel Verification & Clean `math0` PR Staging
1. Run `lake clean && lake build --wfail` (`RC=0`), verify `0` `sorry`/`admit`/`native_decide`/custom axioms, and run `lake env leanchecker -v` AND `lake env leanchecker --fresh` on EVERY root module (`RC=0`).
2. Clone `Foundation-0/math0` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_sym2_cubic_hankel_key/repo`, create branch `feat/sym2-cubic-hankel-key-and-higher-sym-powers`, copy the clean Pure-`Init` package (excluding `.lake/` and `.olean`), verifier, and crisp `README.md` into `studies/sym2-cubic-hankel-key-higher-sym/`.
3. Audit ZERO `/home/` paths, ZERO internal IDs (`LPI-`, `SOP-`, `EXP-`, `AUDIT-`, etc.), ZERO model/CLI/vendor names, ZERO `Co-Authored-By`, ZERO `.lake`/`.olean`. Commit cleanly as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (**do NOT push**).

Write a crisp `<= 30`-line frontier trial receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi190_deepseek_frontier_trial/RECEIPT_FRONTIER_TRIAL.md` with exact theorem count, axiom counts, `leanchecker` RC, `3x R4` SHA-256, exact sharp $m_4$ intervals & $\mathrm{Sym}^3/\mathrm{Sym}^4$ moments proved, commit SHA, and elapsed time.
