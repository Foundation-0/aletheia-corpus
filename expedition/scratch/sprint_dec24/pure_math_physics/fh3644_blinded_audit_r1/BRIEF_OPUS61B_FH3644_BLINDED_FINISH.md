# Blinded Referee Audit Continuation: Fang-Huang Question 7.1 Disproof and Extensions (`#3644`)

ALETHEIA-SCOPE: pure-lean

Working directory: `./` (`fh3644_blinded_audit_r1`)
Read-only submission snapshot: `$HOME/.cache/aletheia-snaps/fh3644_fang_huang_blinded_r1`

## What Is Already Completed On Disk
- `./review/work/` already holds the working copy of the read-only submission snapshot (`r4_work.out` already recorded).
- `./review/referee_recheck.py` (`49 KB`) is already drafted as your independent 0-shared-code pure-integer/Fraction verifier.

## Focused Completion Mandate (CPU-Only, Pure Stdlib `int`/`Fraction`, Zero Bare `assert`s)
1. **Finish & Execute Independent Verifier:**
   - Complete any remaining lines of `./review/referee_recheck.py` (ensuring `0` bare `assert` statements and pure `int`/`Fraction` arithmetic) and run it across all three R4 parity modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, byte-identical stdout). Save exact output + SHA-256 parity receipt to `./review/referee_r4.json`.
   - Confirm `sha256sum -c SHA256SUMS_BLINDED` inside `$HOME/.cache/aletheia-snaps/fh3644_fang_huang_blinded_r1` (never modify the read-only snapshot).
2. **Complete Line-by-Line Adversarial Verdict (`./BLINDED_AUDIT_VERDICT.md`):**
   - Explicitly audit Claims A through F from the submission (`FANG_HUANG_3644_REPORT.md`, `CLAIMS_SPEC.md`, `PRIOR_ART_FH3644.md`):
     - **Claim A (Prism complement disproof, `N0`):** $I_{14} = 2{,}390{,}480 > 2^{21}$, $H_m = \overline{C_m \square K_2}$ connected & vertex-transitive, priority attribution.
     - **Claim B (Sharp order bounds 14 even / 33 odd & prime orders $p \ge 37$, `N1_provisional`):** $C_s^2$ cycle-packing lemma, connectivity, vertex-transitivity, exact counts $I_{32} > 4^{32}$, $I_{33} > 4^{33}$, sharpness at all smaller orders.
     - **Claim C (Bounded-degree exponential gap, 38-regular on $14a$ vertices, $a \ge 4$, `N1_provisional`):** Check degree `38`, vertex-transitivity, connectivity, and exact exponential ratio $(149405/131072)^a$.
     - **Claim D (Exact spanning optimum for tree / odd-unicyclic / $C_h$ complements, `N1_provisional`):** Check parity-vector argument for any hidden edge case or counterexample.
     - **Claim E (Four-extra-edge junta theorem for all $r$-regular $H, r \ge 2$ AND spectral obstruction, `N1_provisional`):** Scrutinize every reduction step, 113 target types / 47,132 decisions, and edge cases ($r=2$, disconnected $H$, small $h$).
     - **Claim F (Honest Prior-Art & Scope Audit):** Verify `PRIOR_ART_FH3644.md` and `CLAIMS_SPEC.md` do not overclaim novelty beyond what is genuinely proved vs existing literature.
   - Assign an unambiguous top-line verdict: **`PASS`**, **`PASS_WITH_FIXES`**, or **`REJECT`**.
   - List every confirmed issue (blocking vs minor, with exact file/line references and concrete fixes if `PASS_WITH_FIXES`).
   - Do NOT mention any internal workflow identifiers or host usernames in `BLINDED_AUDIT_VERDICT.md`.
   - Do NOT leave stray `.pyc` files or background processes behind.
