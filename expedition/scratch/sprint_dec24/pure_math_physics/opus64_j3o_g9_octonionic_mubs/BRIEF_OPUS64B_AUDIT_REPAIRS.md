# Repair Brief: Exceptional Jordan Algebra $J_3(\mathbb{O})$ — 13 MUBs, $G_9$, and Coordinate-Free $Q_8$

## Mission
Repair EVERY blocker (`B1`–`B4`) and warning (`W1`–`W5`) identified in the independent adversarial audit report `BLINDED_AUDIT_J3O_G9_MUBS_VERDICT.md` in the current working directory.

All headline results survived independent zero-shared-code exact arithmetic verification:
- 13 exact mutually unbiased frames over $\mathbb{Q}(\sqrt{3})$ and determinant law on all 286 triples
- Smooth 12-dimensional fixed-base 4th-frame solution space
- Exact 4 maximal 4th frames and 5-frame maximal extension impossibility
- $G_8 = 2\nabla_C Q_8$, $G_9$ structural identity and 4 pairings, special-algebra vanishing
- Both coordinate-free 2-term formulas for $Q_8$
- Sharp $\sup \|G_8\|^2 = 32/81$, exact non-MUB lower bound $v$ for $\|G_9\|^2$ with explicit Hermitian witness
- $F_4$ invariant dimensions `(77, 8, 2)`

## Mandatory Fixes (Address Every Item in `BLINDED_AUDIT_J3O_G9_MUBS_VERDICT.md`)

1. **B1 — Unrestricted invariant-uniqueness statement (`REPORT.md:56–59`):**
   - Replace the false unrestricted factorization/uniqueness statement with the true low-degree uniqueness theorem (adding the exact degree restriction spelled out in Section 11 of `BLINDED_AUDIT_J3O_G9_MUBS_VERDICT.md`), and include the explicit counterexample / remark explaining why the unrestricted claim fails without degree restrictions.
   - Add exact verification checks + mutation guards covering the repaired low-degree proof.

2. **B2 — Stabilizer assertion & frame labelling (`REPORT.md:32–46`):**
   - State precisely how the stabilizer depends on ordered vs. unordered frame labelling and base-frame fixing, spell out Step 1 of the rigidity proof cleanly without hand-waving, and verify the exact finite stabilizer group under each labelling convention.

3. **B3 — Fail-closed fixed-manifest verification coverage:**
   - Replace open-ended count checks with a strict fixed `EXPECTED_CHECKS` manifest in the verifier so omitting ANY noncollinear triple, diagonal/off-diagonal coordinate, maximal moduli point, character check, or sign-conjugation check fails closed with non-zero exit code.
   - Add completeness-guard mutants (matching every adversarial edit listed in `B3` of the audit report, plus structural mutations) so 100% of mutants are killed by their assigned named check!

4. **B4 — Parity manifest and artifact integrity:**
   - Re-run the full `3x R4` parity runner (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s, 0 warnings, byte-identical stdout and JSON) AFTER all edits are finalized, ensuring `R4_PARITY.json` records the EXACT final SHA-256 digest of `verify_report.json` and every artifact in `SHA256SUMS.txt`.
   - Confirm `sha256sum -c SHA256SUMS.txt` exits 0 with 100% files `OK`.

5. **Warnings `W1`–`W5`:**
   - **W1:** Specify the exact phase convention in the 13-frame construction rule.
   - **W2:** Make the study self-contained (eliminate avoidable parent-study dependency, or prove/verify the needed lemma locally with exact arithmetic).
   - **W3:** Align verifier check labels accurately with what each check proves (and extend symbolic/general off-slice tests where feasible without floats).
   - **W4:** Strengthen weak constant-only mutants with genuine structural/algebraic mutations.
   - **W5:** Update the quaternionic dimension-3 MUB prior-art statement accurately per the audit note (cite Chterental–Đoković Problem 6.3 and subsequent literature honestly).

## Deliverables & Acceptance Gates
1. Updated `OPUS64_J3O_G9_MUBS_REPORT.md` AND mirrored `MANUSCRIPT.md` (clean publication-ready prose, zero internal tags/paths).
2. Updated zero-float verifier, fixed `EXPECTED_CHECKS` manifest, strengthened mutation suite (100% killed, 0 survived, 0 misattributed), and `run_r4.py`.
3. Fresh `verify_report.json`, `mutation_report.json`, `R4_PARITY.json` (with exact final `verify_report.json` SHA-256), and `SHA256SUMS.txt` (`sha256sum -c SHA256SUMS.txt` RC=0).
4. Write `OPUS64B_REPAIR_REPORT.md` containing a finding-by-finding table (`B1`–`B4`, `W1`–`W5`) mapping every audit point to exact file/line fixes, named checks, mutation kills, `3x R4` status, and `SHA256SUMS.txt` confirmation.

## Strict Constraints
- Pure mathematics / exact arithmetic (`int`, `fractions.Fraction`, `SymPy` exact, zero floats in proofs/oracles, zero bare `assert`s).
- Do NOT write `__pycache__` (`PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`).
- Do NOT leave stale temporary files in `SHA256SUMS.txt`.
