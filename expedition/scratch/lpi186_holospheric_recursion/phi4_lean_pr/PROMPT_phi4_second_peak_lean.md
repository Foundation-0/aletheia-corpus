# Pure-Init Lean 4.36.0 Formalization: Universal $\Phi_4$ Second Davenport Peak, All-Rank CRT Lift, $\Phi_6$ Braid & Henriksson Endpoint

## Objective
Formalize and verify in **Pure-`Init` Lean 4.36.0** (zero Mathlib, zero `sorry`/`admit`/`native_decide`/custom axioms, `lake build` with `-DwarningAsError=true`, `$HOME/.local/bin/leanchecker -v` AND `--fresh` RC=0) the new exact theorems proved during our Holospheric Recursion & Candidate C kill test:

1. **Universal $\Phi_4$ Second Davenport Peak (`Phi4SecondPeak.lean`):**
   - For ALL $m \ge 2$, let $n = m\Phi_4(m) = m(m^2 + 1) = m^3 + m$.
   - Prove the exact centered-residue lower bound: the geometric triple $c = (1, m, m^2) \in (\mathbb{Z}/n\mathbb{Z})^3$ satisfies $\max(|j \bmod^\pm n|, |jm \bmod^\pm n|, |jm^2 \bmod^\pm n|) \ge m^2$ for every $1 \le j < n$ (i.e., $\lambda_\infty(c; n) = m^2$, hence $\mu(m(m^2+1), 2, 3) \ge m^2$ for ALL $m \ge 2$!).
   - Prove the exact Minkowski upper-bound algebraic identity $(m^2 + 1)^3 - (m(m^2+1))^2 = (m^2 + 1)^2 > 0$ AND the Pigeonhole / Minkowski ceiling theorem $\mu(n, 2, 3)^3 \le n^2$ (hence $\mu(m(m^2+1), 2, 3) \le m^2$), concluding the **exact second Davenport peak equality $\mu(m\Phi_4(m), 2, 3) = m^2$ for ALL $m \ge 2$**!
   - Also certify via `decide +kernel` the exact $m = 6$ rank-2 cliff plateau ($n = 217..221 \implies \mu < 36$, $n = 222 \implies \mu = 36$, matching `verify_phi4_killtest.py`) if fast in kernel, OR certify exact $m = 2, 3, 4$ plateaus + explicit witness for $m = 6$ ($n = 222$) in kernel and verify $n = 217..221$ exhaustively in Python!

2. **All-Rank General-$R$ CRT Lift Threshold (`AllRankCrtLift.lean`):**
   - For ALL $R \ge 2$, $m \ge 2$, $1 \le k \le R$, let $n = m^k(m^{R+1-k} + 1)$ and $g = (1, m, m^2, \dots, m^R) \in (\mathbb{Z}/n\mathbb{Z})^{R+1}$.
   - Prove the **exact dichotomy theorem**: $\lambda_\infty(g; n) = m^R$ **if and only if $k \ge R - 1$**!
     - ($\Leftarrow$ for $k = R - 1$, $n = m^{R-1}(m^2+1) = m^{R+1} + m^{R-1}$, and $k = R$, $n = m^R(m+1)$: prove $\lambda_\infty(g; n) = m^R$ for ALL $R \ge 2, m \ge 2$!)
     - ($\Rightarrow$ for $1 \le k \le R - 2$: construct the explicit small multiple $j$ breaking $m^R$, proving $\lambda_\infty(g; n) < m^R$ for ALL $R \ge 3, 1 \le k \le R - 2, m \ge 2$!)
   - Prove the exact first-break location $r = m^{R-1}$ ($R = 2 \implies r = m$; $R = 3 \implies r = m^2$).

3. **$\Phi_6$ Cyclotomic Braid & Henriksson Discriminant Degeneration (`CyclotomicBraidAndHenriksson.lean`):**
   - Prove for ALL $m \ge 1$: $m^3 + 1 = (m + 1)\Phi_6(m)$, $(2m)^3 + 1 = (2m + 1)\Phi_6(2m)$, the exact identity $4\Phi_6(m) = (2m - 3)(2m + 1) + 7$ (and $(2m+1)\Phi_6(m)$ relations), and the **exact GCD law** $\gcd(\Phi_6(m), \Phi_6(2m)) = 7$ iff $m \equiv 5 \pmod 7$, else $1$!
   - Prove the exact algebraic discriminant degeneration for the Henriksson reciprocal family $P_t(X) = 1 - tX + tX^{24} - X^{25}$:
     $$(23 t^2 + 25)^2 - 2300 t^2 = (23 t^2 - 25)^2$$
     and the exact rational factorization / boundary equivalence at $t = 25/23$ (plus Sturm sign-change kernel check on exact rational sample points inside $[-1, 25/23]$ and outside)!

## Read-Only Input References (DO NOT MODIFY OR DELETE SIBLING DIRS!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi186_holospheric_recursion/phi4_killtest/RECEIPT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi186_holospheric_recursion/phi4_killtest/verify_phi4_killtest.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi186_holospheric_recursion/verify_holospheric_shots.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi186_holospheric_recursion/REPORT_HOLOSPHERIC_RECURSION_DEC20.md`

## Output & Verification Requirements
- Work exclusively inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi186_holospheric_recursion/phi4_lean_pr/`.
- Create a clean Pure-`Init` Lean 4.36.0 package (`lean-toolchain` = `leanprover/lean4:v4.36.0`, `lakefile.toml` with `moreLeanArgs = ["-DwarningAsError=true"]`, `Phi4SecondPeak.lean`, `AllRankCrtLift.lean`, `CyclotomicBraidAndHenriksson.lean`, `CheckAxioms.lean`).
- Run `lake build` (0 warnings/errors), `$HOME/.local/bin/leanchecker -v` AND `$HOME/.local/bin/leanchecker --fresh` (RC=0 on all modules!).
- Build an independent exact-integer/`Fraction` verifier `verify_phi4_braid.py` (ZERO floats, ZERO `math`, ZERO bare `assert`s), run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), verify byte-identical SHA-256.
- Stage a clean git commit (DO NOT PUSH!) inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_phi4_second_peak/` on branch `feat/phi4-second-peak-crt-lift-and-cyclotomic-braid` from `https://github.com/Foundation-0/math0.git`, under `studies/phi4-second-peak-and-cyclotomic-braid/` (clean `README.md`, `PR_BODY.md` in workdir, author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs, ZERO model/CLI/vendor names, ZERO `.lake`/`.olean` tracked).
- Write concise `<=30`-line `RECEIPT.md` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi186_holospheric_recursion/phi4_lean_pr/RECEIPT.md`.
