# Full Technical Audit: Foundation-0/math0 PR #301 (ABC Proof Related)

You are auditing peer PR `#301` on public repository `Foundation-0/math0` (`https://github.com/Foundation-0/math0/pull/301`).

## Mandatory Constraints
1. **Read-Only on GitHub:** Inspect via `gh` CLI only; DO NOT post comments, merge, or modify the PR.
2. **Zero-Skim Inspection:**
   - Fetch full PR metadata (`gh pr view 301 --repo Foundation-0/math0 --json number,title,author,state,baseRefName,headRefName,body,commits,files,comments,reviews,statusCheckRollup,createdAt,updatedAt`).
   - Fetch the complete PR diff (`gh pr diff 301 --repo Foundation-0/math0`). Save full diff to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/pr301.diff`.
   - Inspect EVERY changed/added file (Lean, Python, Markdown, configs): check for `sorry`, `admit`, custom `axiom`, `native_decide`, vacuous hypotheses, `#print axioms`, imports, and CI status.
   - Check local `math0` checkout (if present under `[REDACTED_SECRET:unix_home_path]/Projects/math0`) or verify exact mathematical identities via a tiny standalone exact Python script (`0` bare asserts, R4 parity) if needed. Do NOT mutate local `math0` working tree!
3. **Analytical Depth (Laws 2, 3, 4, 5):**
   - Steelman what PR `#301` proves or constructs (exact theorem statements, bare mathematical operators, relation to ABC conjecture / `lsernau/abc-lean` / Szpiro / Frey / elliptic curves / modular forms / `psi^m` amplification / Mahler-Mason / heights).
   - Check honesty & scope (`N0/N1/N2`, proved vs conditional vs axiomatized vs finite witness).
   - Identify any genuine bugs, gaps, vacuity risks, missing guards, or concrete improvements we can offer the peer.
   - Map exact bare-operator cross-pollination with our existing `Foundation-0/math0` theorems and public `LPI-262..265` math invariants (ZERO private repo prose!).
4. **Public Cleanliness:** ZERO em dashes (U+2014) and ZERO en dashes (U+2013) in all outputs!

## Deliverables (Write Both Files!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/REPORT_MATH0_PR301.md`: Complete structured audit (PR metadata, file-by-file inventory, Lean axiom/CI audit, mathematical substance & bare-operator extraction, steelman + flaws/review suggestions, convergence with our public math work).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_pr301/RECEIPT_MATH0_PR301.md` (`<=25` lines): PR author/title/state/head SHA, files changed, CI/axiom status, core mathematical finding, key convergence/review recommendations, SHA-256 of report + diff, `em=0 en=0`.
