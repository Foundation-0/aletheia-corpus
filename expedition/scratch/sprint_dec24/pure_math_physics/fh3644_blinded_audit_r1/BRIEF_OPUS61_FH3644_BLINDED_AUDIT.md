# Blinded Referee Audit: Fang-Huang Question 7.1 Disproof and Extensions (`#3644`)

ALETHEIA-SCOPE: pure-lean

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/fh3644_blinded_audit_r1`
Read-only submission snapshot: `$HOME/.cache/aletheia-snaps/fh3644_fang_huang_blinded_r1`

## Referee Mandate (Strict Pure Mathematics — Zero Floats in Core, Zero Lean Builds)
You are an independent, adversarial mathematical referee performing a blinded audit of a submitted manuscript (`FANG_HUANG_3644_REPORT.md`, `CLAIMS_SPEC.md`, `PRIOR_ART_FH3644.md`) and its computational verification suite (`verify_fh3644.py`, `independent_recheck.py`, `mutate_fh3644.py`, `run_r4.py`, `witnesses.json`, `survey.json`).

**DO NOT modify anything inside the read-only snapshot.** Copy the submission into `./review/work/` for execution and, if any fixable issues are found, write a clean patched release tree under `./review/patched/`!

## Required Audit Checks
1. **Integrity & Zero-Leak Re-Verification:**
   - Verify `sha256sum -c SHA256SUMS_BLINDED` inside the RO snapshot.
   - Run all verification scripts in `./review/work/` under all three R4 parity modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, byte-identical stdout) and check for `0` bare `assert` statements and `0` core floats.
2. **Adversarial Mathematical Line-by-Line Audit of Every Claim:**
   - **Claim A (Prism complement disproof, `N0`):** Independently re-verify $I_{14} = 2{,}390{,}480 > 2^{21}$, $H_m = \overline{C_m \square K_2}$ connected & vertex-transitive for $m \ge 7$, matching-union embedding into $L_m$, and honest `N0` priority accounting against `solved-conjectures#3644`.
   - **Claim B (Sharp order bounds 14 even / 33 odd & prime orders $p \ge 37$, `N1_provisional`):** Adversarially check $C_s^2$ cycle-packing lemma, connectivity/transitivity of $\overline{C_s^2}$ for $s \ge 32$, exact $I_{32} > 4^{32}$, $I_{33} > 4^{33}$, and the minimality proof that no full-matching construction works for even $s < 14$ or odd $s < 33$. Look for ANY edge case, hidden assumption, or missing small-$s$ exception!
   - **Claim C (Bounded-degree exponential gap, 38-regular on $14a$ vertices, `N1_provisional`):** Verify vertex-transitivity, regularity (`38` — CHECK THIS DEGREE ARITHMETICALLY! $H_7$ has degree $10$ plus $2 \times 14 = 28 \implies 38$!), connectivity, and valid inter-block injection compatibility for ALL $a \ge 4$ (and check $a=3$ too!).
   - **Claim D (Exact spanning optimum for tree / unicyclic-odd / $C_h$ complements, `N1_provisional`):** Try to construct a counterexample to the parity-vector & symmetric-difference proof (especially the 3-disjoint-perfect-matchings case in $D = C_h$ — check small even $h = 4, 6, 8$!).
   - **Claim E (Four-extra-edge junta theorem for all $r$-regular $H, r \ge 2$ AND spectral obstruction, `N1_provisional`):** Scrutinize EVERY reduction step (projection onto edges in copies of $H$, finite case enumeration of 113 target types / 47,132 bounded search decisions, non-completeness/coverage gaps, and spectral inequality hypotheses!). Write your own **0-shared-code independent verifier** (`referee_recheck.py`) to spot-check the hardest steps and search for any counterexample!
   - **Claim F (Honest Prior-Art & Scope Audit):** Verify `PRIOR_ART_FH3644.md` and `CLAIMS_SPEC.md` do not overclaim novelty beyond what is genuinely proved vs existing literature (Ellis-Filmus-Friedgut, Fang-Huang, Berger-Zhao, Alon-Spencer, issue #3644).
3. **Verdict & Patched Tree:**
   - Assign clear verdict: `PASS`, `PASS_WITH_FIXES`, or `REJECT`.
   - If `PASS_WITH_FIXES`, produce `./review/patched/` with ALL blocking issues fixed, re-verified across all 3 R4 modes (`9/9` or `12/12` runs, `0` stderr, `100%` mutation kills, `SHA256SUMS` regenerated).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/fh3644_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md` (with `<= 35`-line Executive Verdict & Claim-by-Claim Table at top).
