# Blinded Hostile Mathematical & Verification Audit: Quantum Distance-4 Upper Bounds (`n=19,21,23,25`) and Classical `A(18, 6) <= 680`

You are an independent, hostile referee auditing a self-contained read-only mathematical verification bundle in the current working directory.

## Scope & Mandate
Audit EVERY file in the snapshot (`README.md`, `MANUSCRIPT.md`, `verify_quantum_d4_and_a18_6.py`, `independent_oracle.py`, `mutate_records.py`, `run_r4.py`, `certificates/*.json`, `PRIMARY_VERIFICATION.json`, `ORACLE_VERIFICATION.json`, `MUTATION_REPORT.json`, `R4_RECEIPT.json`, `SHA256SUMS.txt`).

Check ruthlessly for ANY defect in:
1. **Mathematical & Certificate Soundness:**
   - Are the quantum `((n, K, 4))_2` upper-bound proofs (`n=19 -> K <= 121735`, `n=21 -> K <= 490504`, `n=23 -> K <= 1973810`, `n=25 -> K <= 7934894`) mathematically valid? Verify every inequality, Krawtchouk / shadow / dual polynomial identity, positivity/PSD certificate, divisibility/integrality step, and exclusion of `K_ceil + 1` and all larger `K` (including non-degenerate/impure or degenerate code cases if applicable!).
   - Is the classical binary code upper bound `A(18, 6) <= 680` (Terwilliger / SDP / `H_2` certificate) mathematically valid? Verify exact PSD / Sylvester / Cholesky / LDL^T checks, normalization, symmetry reduction, and exclusion of `681` and all larger code sizes.
   - Does any claim in `README.md` or `MANUSCRIPT.md` overclaim novelty or misstate Grassl / Brouwer / literature baselines?
2. **Zero-Shared-Code Independence & Non-Circularity:**
   - Is `independent_oracle.py` genuinely independent of `verify_quantum_d4_and_a18_6.py` (orthogonal derivations, no copy-pasted logic, no trusting precomputed fields)?
   - Are all checks strictly exact (`int`, `fractions.Fraction`, `math.isqrt`; zero floating-point tolerances, zero bare `assert`s)?
3. **Read-Only Purity, Inventory & Mutation Integrity:**
   - Is `--check` (and default mode) 100% read-only (never writing/truncating/touching files, refusing `{}`/`null`/tampered certificates or receipts, working on `0444/0555` read-only trees)?
   - Do mutants in `mutate_records.py` alter genuine underlying mathematical logic/certificates (NEVER assertions!), and are unexpected exceptions (`RuntimeError`, `TypeError`, `KeyError`, `ZeroDivisionError`, etc.) strictly excluded from semantic kills (`0` crash-as-kill)?
   - Does `SHA256SUMS.txt` cover the complete file inventory? Are there any host-path, secret, or internal-ID leaks, or prose discrepancies?

## Output Format (Mandatory)
Line 1 MUST be EXACTLY one of:
- `VERDICT: PASS | P0:0 | P1:0 | P2:<k>`
- `VERDICT: PASS_WITH_FIXES | P0:0 | P1:<j> | P2:<k>`
- `VERDICT: FAIL | P0:<i> | P1:<j> | P2:<k>`

Then state your method and any tool/execution limits honestly, followed by numbered sections `## P0`, `## P1`, and `## P2` citing exact `file:line` and concrete counterexamples or repairs for every finding.
