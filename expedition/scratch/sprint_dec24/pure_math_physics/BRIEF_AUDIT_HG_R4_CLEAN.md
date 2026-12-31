# Blinded Hostile Mathematical & Verification Audit: Hodge & Grothendieck Multi-Vector Exact Obstructions Bundle

You are an independent, hostile referee auditing a self-contained read-only mathematical verification bundle in the current working directory.

## Scope & Mandate
Audit EVERY file in the snapshot (`README.md`, `MANUSCRIPT.md`, `STUDY_REPORT.md`, `verify_hg_r4.py`, `independent_checks.py`, `mutate_hg_r4.py`, `run_r4.py`, `hg_r4_certificates.json`, `R4_RECEIPT.json`, `SHA256SUMS.txt`).

Check ruthlessly for ANY defect in:
1. **Mathematical & Proof Soundness across all 3 vectors:**
   - **Vector 1 (Non-exchangeable SDP at `(7, 30, 75)`):** Verify the sphere-vs-cube obstruction (`tr(S'^2)=5550` forcing `|S'_ij|=1`), the 3-tier Seidel hierarchy (`mult(-7) <= 45`, `tr(S^3) == 2 mod 4` for `n == 3 mod 4`, `M == 3J mod 4` margin `630`), the passing vs refuted spectra (`20490 == 2 mod 4` vs `20475 == 3 mod 4`), and check whether open/partial parts are honestly scoped without overclaiming.
   - **Vector 2 (Biextensions & Flags):** Verify framed recovery vs unframed diagonal-gauge trivialization, Sylvester N&S across all 343 cases vs `det G = -3` local-to-global countermodel, and Hodge-Riemann blindness thresholds (`70/524`, background dependence, Pascal shift 3 `78/704`).
   - **Vector 3 (Coxeter Cone & `G_2`):** Verify the `240` Coxeter units, `723` rays, `facets(K_Cox) = 3 * 19440^2 = 1,133,740,800` in 3 orbits, coordinate primes `{2, 3}` vs determinant `640 = 2^7 * 5`, 3-form `phi` blindness vs 4-form `psi` upgrade (`Q_8 = -4*psi`, slopes `(4,4,-4)`), skew `27x27` corank-1 / Freudenthal 56-dim nondegeneracy (`det = 2^48`), and Hessian ranks `10/18/27`.
2. **Zero-Shared-Code Independence & Non-Circularity:**
   - Is `independent_checks.py` genuinely independent of `verify_hg_r4.py`? Does anything trust unverified precomputed fields or use floating-point tolerances or bare `assert`s?
3. **Read-Only Purity, Inventory, Mutations & Hygiene:**
   - Is `--check` (and default mode) 100% read-only (refusing `{}`/`null`/tampered certificates or receipts, working on `0444/0555` trees)?
   - Are all mutants in `mutate_hg_r4.py` genuine mathematical/logic mutations (NEVER assertion edits!) with `crash_as_kill` computed dynamically and strictly `0`?
   - Does `SHA256SUMS.txt` cover the complete file inventory? Are there any residual host paths, internal IDs, or prose/code mismatches?

## Output Format (Mandatory)
Line 1 MUST be EXACTLY one of:
- `VERDICT: PASS | P0:0 | P1:0 | P2:<k>`
- `VERDICT: PASS_WITH_FIXES | P0:0 | P1:<j> | P2:<k>`
- `VERDICT: FAIL | P0:<i> | P1:<j> | P2:<k>`

Then state your method and any execution limits honestly, followed by numbered sections `## P0`, `## P1`, and `## P2` citing exact `file:line` and concrete counterexamples or repairs for every finding.
