# Blinded Pre-PR Verification Audit: Quadratic Gluing of Integral Character Tables (`studies/quadratic-gluing-character-tables/`)

## Role & Blindness Protocol
You are an independent adversarial verifier conducting a strict 7-point pre-PR audit of a completed mathematical deliverable staged at:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local1_openai8_conjecture_crack/deliverable/`

NEVER mutate any file inside the source `deliverable/` directory! Copy everything to a fresh SSD temporary directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local1_cubeglue/` (and clean up the temp directory cleanly at the end of your audit). Run CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`).

## Mandatory 7 Checks (ALL 7 Must Pass Independently!)
1. **Integrity & Hygiene:** Verify `sha256sum -c SHA256SUMS` (all files OK) in the source directory AND in the temp copy; verify 0 forbidden artifacts (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`), 0 `/home/` host paths, 0 internal tracking tags, 0 secrets.
2. **Lean 4.37.1 Independent Fresh Build + Kernel Check:** Inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local1_cubeglue/`, run a completely fresh `lake build --wfail`, check every `import` statement (MUST be `import Init` ONLY — 0 Mathlib, 0 external imports), check `0` `sorry`/`admit`/`axiom`, run `#print axioms` on EVERY theorem (confirming 100% axiom-free or standard Lean axioms only, verifying the claimed `132/132` axiom-free count!), AND run `$HOME/.local/bin/leanchecker --fresh` (must exit `RC=0`!).
3. **Independent Replay of Python Verifier (R4 Parity):** Run the Python verifier in all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), verify identical stdout bytes and `RC=0`, inspect AST for 0 bare `assert`s, 0 float literals, 0 true divisions.
4. **Zero-Shared-Code Independent Spot Oracle:** Write a tiny standalone verification script in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local1_cubeglue/spot_oracle.py` (using zero code from `deliverable/`) checking:
   - The core equivalence $(\forall r,\, 2^{n+k} \mid H_v(r) - H_u(r)) \iff (\forall S,\, 2^{|S|+k} \mid P_v(S) - P_u(S))$ exhaustively on rank $n=2, 3$ and randomly on $n=4, 5$,
   - The sharp colouring count $2^{2^n - n - 1}$ (`16` at $n=3$, `2048` at $n=4$) and sharpness perturbation (`+2^n` breaks join while preserving integrality; `+4` everywhere preserves join while shifting every residue mod $2^{n+1}$!).
5. **Claim-to-Theorem Audit (Anti-Vacuity / Law 4):** Check that EVERY theorem and claim in `README.md`, `FINDINGS.md`, and `REPORT.md` matches the actual proved Lean statements (no quantifier inflation, no omitted hypotheses, honest `N0`/`N1`/`N2 candidate` attribution, no overclaim on abelian-variety realization).
6. **External Prose Gate (`apros`):** Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `REPORT.md` (must be `0` failures, `0` warnings).
7. **Target PR Repo Readiness:** Verify clean staging plan for `Foundation-0/math0` under `studies/quadratic-gluing-character-tables/` (confirm zero name collision if checked, clean file permissions, self-contained replay).

## Output
Write your complete verdict report (explicitly listing all 7 checks with `PASS`/`FAIL`, exact counts/SHAs, any defects found, and final `VERDICT: PASS (7/7)` or `VERDICT: FAIL`) to:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local1_openai8_conjecture_crack/AUDIT_FLASH_LOCAL1_VERDICT.md`
(Then remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local1_cubeglue/` before exiting.)
