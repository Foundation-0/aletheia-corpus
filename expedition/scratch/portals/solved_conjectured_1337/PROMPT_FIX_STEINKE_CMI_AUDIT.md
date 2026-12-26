# Repair All 4 Blinded-Audit Findings on `feat/threshold-cmi-private-tag-sharpening-and-kl-walls`

An independent mathematical & Lean audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_steinke_cmi_sharp/repo` (`f6d4ec136e9607df4e4f851e8702b29c8fa06989`) verified **ALL FOUR** sharpening steps from first principles (**Tight CS SOUND, Leaf-cost 3 SOUND, Node charge 4 SOUND, Transport $\exp(D_0) \le 32/17$ SOUND**, certifying improper $C_I < 144579/139264 \approx 1.038165$ nats and proper $< 1952085/487424 \approx 4.004901$ nats — 74.9× below `SteinkeZakynthinou.lean:81`'s `300` nats!), and caught **4 real defects** to fix before shipping:

## Required Surgical Fixes
1. **Fix Item 5 (Remove Flawed "Method Floor >= 3.00" Claim):**
   - The audit correctly caught that (P5)/(P6) are *upper* bounds $I(Q,K;S\mid T) \le 2I + 2\ln(1+\sqrt{2})$, NOT lower bounds on proper CMI!
   - Rename `TightnessBarrier.lean` (or rewrite its scope cleanly as `ExpressionFloor.lean` / `TemplateEnvelope.lean`) so it ONLY states what is true: the **upper-bound template expression** $2\ln 2 + 2\ln(1+\sqrt{2}) > 3$ exceeds $3$ nats even if the improper excess $C_I - \ln 2 \to 0$ (explicitly noting this is an arithmetic floor on the *current upper-bound formula*, NOT a lower bound on proper CMI itself!). Remove all claims of a "method floor on proper CMI" or "tightness barrier".
2. **Upgrade Lean Depth with Genuine Quantified Structural Theorems (Delete Vacuous `9 ≤ 9` / `21 ≤ 21`!):**
   - Delete any trivial/vacuous tautologies (`9 ≤ 9`, `21 ≤ 21`, etc.).
   - Add **GENUINE universally quantified structural Lean theorems** (proved algebraically by induction/omega, NOT `decide` on a finite list!) for the core sharpening inequalities:
     1. **Quantified Node-Charge Theorem (`∀ n s : Nat`):** For all `n ≥ 1`, `s ≥ 1`, and `s < 2 * (n + 1)` (in particular any power of two $s = 2^j < 2(n+1)$), prove `((2 * (n + 1) + s - 1) / s) * s ≤ 4 * n` (i.e. $\lceil 2(n+1)/s\rceil \cdot s \le 4n$ — ALL $n \ge 1$ and ALL $s$ in range, plus explicit witness of tightness at `n = 1, s = 2` and `n = 8, s = 16`!).
     2. **Quantified Geometric Cauchy–Schwarz Theorem (`∀ k : Nat`, arbitrary `r : Rat` or integer pair `(p, q)` with `p > q > 0`):** Prove by induction on `k` the exact algebraic identity $(\sum_{j=0}^k r^j)^2 \cdot (r - 1) \cdot (r^{k+1} + 1) = (r + 1) \cdot (r^{k+1} - 1) \cdot (\sum_{j=0}^k r^{2j})$ and hence the strict bound $(\sum_{j=0}^k r^j)^2 \cdot (r - 1) < (r + 1) \cdot (\sum_{j=0}^k r^{2j})$ for EVERY `k : Nat` and EVERY rational `r > 1`!
     3. **Quantified Transport Bound:** Prove for any rational `D` with `0 ≤ D` and `D ≤ 15/32` that `1 / (1 - D) ≤ 32 / 17` and `32 / 17 < 271/100` (with exact rational arithmetic proof that `∑_{m=0}^M D^m / m! ≤ 1/(1-D)`).
     4. **Transcendental Rational Enclosure Proof:** Where rational enclosures for $\sqrt{2}, \ln 2, \ln(1+\sqrt{2}), e$ enter, state the exact transcendental hypotheses explicitly as parameters (e.g. `(h_ln2 : ln2 ≤ 693148/1000000)` or Taylor-series bounds on $\ln 2$ and $\sqrt{2}^2 < 2 < \dots$) so Lean proves **conditional exact arithmetic monotonicity** from explicitly stated transcendental brackets AND separately proves exact algebraic brackets for $\sqrt{2}$ (`(1414213/1000000)^2 < 2 ∧ 2 < (1414214/1000000)^2`)!
   - Ensure README & docstrings state honestly and accurately what is proved universally in Lean (node charge $\forall n, s$, geometric CS $\forall k, r > 1$, exact algebraic $\sqrt{2}$ brackets, exact rational monotonicity of the CMI budget from explicit $\ln 2, \ln(1+\sqrt{2})$ brackets) vs what lives in the companion analytic derivation (full probability-space CMI / shifted-tree learner proof).
3. **Fix Python Verifier (`0` `float()` anywhere!):**
   - Remove the 3 `float(ratio)` calls in failure-message paths (lines ~320/325/335) — print exact `Fraction` values instead! Remove any false "tightness barrier" checks and verify the exact formula value + certified bounds cleanly.
   - Re-run `3× R4` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) and record identical stdout SHA-256.
4. **Fix Hygiene Leak (`RG_EXIT=1`):**
   - Remove `SOP-27` from `README.md:19`, `PrivateTagSharpening.lean:61`, and any other files!
   - Run `rg -n '/home/|Co-Authored-By|sorry|admit|axiom |native_decide|set_option|LPI-|EXP-|SOP-' studies/threshold-cmi-private-tag-sharpening/` — MUST return **`RG_EXIT=1`**!

## Final Verification & Clean Commit
- Re-run `PATH="$HOME/.elan/bin:$PATH" lake build --wfail`, `$HOME/.local/bin/leanchecker --fresh` on EVERY module, and `#print axioms` on EVERY theorem (ONLY standard Lean axioms!).
- Amend commit cleanly on `feat/threshold-cmi-private-tag-sharpening-and-kl-walls` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_steinke_cmi_sharp/repo` (author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, zero `Co-Authored-By`, clean working tree, do NOT push yet!).
- Write a `<=24L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_STEINKE_CMI_REPAIRED.md` with new SHA, quantified theorem names, total theorem count, `lake build --wfail` RC, `leanchecker --fresh` RC, `3× R4` SHA-256, and `RG_EXIT=1`.
