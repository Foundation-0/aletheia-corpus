# Independent Adversarial Mathematical & Verification Audit

You are performing a blinded, strictly read-only adversarial audit of the self-contained mathematical study bundle located in your current working directory (proving the exact full-real positivity characterization `f_n(t) > 0 for all n >= 0 <==> t >= alpha` for Hagihara's sequence, positive-measure moment representation on `[alpha, 0)`, recurring strict sign changes for `t < alpha` without modulus dominance, plus two errata: ramified branch at `t = -1/2` and the unique real-vs-complex modulus crossover polynomial).

## Audit Scope
Read EVERY file in this directory in full (manuscript, README, primary verifier, independent oracle, mutation suite, orchestrator, certificates, receipts, and SHA-256 manifest). You do NOT have write permissions and must not modify any file.

## Adversarial Checklist
1. **Self-Contained Mathematical Proofs (Every Step From First Principles):**
   - Re-derive every theorem, identity, contour-integral step, and boundary argument directly from `MANUSCRIPT.md`:
     - Exact uniqueness and bracketing of the negative root `alpha` of `(1+t)^3 - 27 t^2 = 0` (noting the two positive roots).
     - Exact constant-term identity `f_n(t) = CT_w (1/w + 2 + (1+t)w + t w^2)^n`.
     - Real-valued contour `w = r(cos theta) e^{i theta}` with `(1+t)r^2 + 2 t c r^3 = 1`: smoothness, single-valuedness, winding number 1, cancellation of `d log r`, exact sum-of-squares positivity of `L'(c) = 2[(1+t c r^3)^2 + t^2 r^6 (1-c^2)] / (r^3 B_0) > 0`, strict positivity of `L(-1) > 0`, and rigorous dominated-convergence limit at `t -> alpha^+`.
     - Necessity for `t < alpha`: exact polynomial identity `p(t) - 27 t^2 g(w) = (1+t+3tw)^2(1+t-6tw)`, `g < 0` on `w >= 0` for `-1 < t < alpha` and `t <= -1`, Lagrange inversion, entire-function growth contradiction, and Pringsheim recurring-sign-change conclusion.
     - Both errata: `t = -1/2` ramified branch (`z = v^2/D`, `F` linear coefficient `1/4`) and exact unique crossover `B^3 s(4s+1) - 4 C^3 = 4s^8 + 265s^7 - 36706s^6 - ... - 256` with monotonicity after dividing by `s^6`.
   - Hunt relentlessly for ANY analytic gap (contour deformation/singularities, branch cuts, dominated convergence hypotheses, Pringsheim removal of finite prefix, edge cases `t = 0`, `t = -1`, `t = alpha`), sign errors, or overclaims.
2. **Exact-Arithmetic Verification & Genuine Independence:**
   - Verify that every headline numeral and identity is genuinely recomputed LIVE using exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.isqrt` ONLY; zero floats, zero bare `assert`s, zero typed-in lookup results).
   - Inspect whether `independent_oracle.py` genuinely uses distinct mathematical algorithms with zero shared helpers or copied code from `verify_hagihara_positivity.py`.
   - Verify unconditional read-only purity in `--check` (including zero disk writes inside `--root` or when `TMPDIR` points inside `--root`), `--write` tamper refusal, strict binary manifest checks (CRLF/unlisted files/dirs/symlinks/root symlinks), and relative `--root`.
3. **Mutation Testing & Crash Accounting:**
   - Verify all 40 semantic mutants mutate genuine mathematical logic (never assertions, separated cleanly from certificate tamper refusals), are killed by BOTH primary verifier and independent oracle, and NEVER miscount unexpected exceptions (`ValueError`, `TypeError`, `KeyError`, `RuntimeError`, `ZeroDivisionError`, `OSError`) as semantic kills (`crash_as_kill == 0`).
4. **Prose, Attribution, & Hygiene:**
   - Check literature attribution, notation consistency, Python version requirements, and absence of host paths or residual internal tracking tokens.

## Output Format (Mandatory)
Start your final response with one exact verdict line:
`VERDICT: PASS | P0:<n> | P1:<n> | P2:<n>`
or
`VERDICT: PASS_WITH_FIXES | P0:0 | P1:<n> | P2:<n>`
or
`VERDICT: FAIL | P0:<n> | P1:<n> | P2:<n>`

Follow with:
- A brief statement of method & execution limits (what you checked directly vs statically).
- `## P0` (critical mathematical, soundness, or self-containment blockers; explicit file:line, counterexample, and exact repair).
- `## P1` (material verification, independence, mutation, proof-precision, or attribution defects; explicit file:line and exact repair).
- `## P2` (minor hygiene, notation, or polish items).

Be completely honest, rigorous, and adversarial. Never wave through a defect; never invent a defect where none exists.
