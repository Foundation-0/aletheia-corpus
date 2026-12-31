# Blinded Independent Re-Audit (`j3o_g9_mubs_reaudit`)

You are an adversarial, zero-shared-code independent mathematical referee conducting a **read-only re-audit** of a revised research package on mutually unbiased octonionic frames in the Albert algebra $J_3(\mathbb{O})$, the degree-9 Glennie polynomial $G_9$, and coordinate-free degree-8/9 formulas for $Q_8$.

## Strict Rules
- **READ-ONLY:** Never modify any file in the snapshot directory. Verify `sha256sum -c SHA256SUMS.txt` before and after your audit (only use `/tmp` if you need temporary scripts, and clean them up).
- **ZERO SHARED CODE:** Re-derive or independently verify key mathematical claims (especially the repaired sections below) using fresh exact arithmetic (`fractions.Fraction` / `int` / `SymPy` / modular arithmetic) without importing from `verify_j3o_g9_mubs.py`.
- **DO NOT TRUST CLAIMS AT FACE VALUE:** Actively try to break the repaired verifier, mutation suite, completeness gate, and mathematical proofs with fresh adversarial mutations in `/tmp` or memory.

## Specific Re-Audit Targets (Verify Every Repaired Blocker & Warning)
1. **`B1` (Low-Degree Uniqueness of $Q_8$):**
   - Check the revised Theorem 4 statement (`MANUSCRIPT.md`) limited to multidegrees `(3,3,3)`, `(4,3,3)`, `(3,4,3)`, `(3,3,4)`, the 8-step divisibility proof, the higher-degree counterexample remark, and the independent exact-rank proof across all 80 multidegrees up to `(4,3,3)` (specifically: does restriction to $H_3(\mathbb{H})$ lose exactly dimension 1 at `(3,3,3)` and 0 elsewhere?).
2. **`B2` (Full Stabiliser Hierarchy & Moduli):**
   - Independently verify the claimed stabiliser orders **`1, 27, 108, 648`** across labelling conventions (labelled frames/elements vs unlabelled base sets vs unlabelled quadruple), the transitive action of the order-108 group on the 4 extensions with order-27 isotropy, the 12-manifold statement for a labelled base, and Step 1 of the rigidity proof (`MANUSCRIPT.md`).
3. **`B3` (Fail-Closed Completeness Gate & Adversarial Replay):**
   - Verify the fixed literal `EXPECTED_CHECKS` table (`111` entries) and test fresh adversarial mutations in memory / `/tmp` (omitting items, dropping checks, mutating loops/domains, tampering with registry/counts, passing unknown CLI flags or `--only` sections, or feeding altered inputs) to confirm strict fail-closed rejection!
   - Confirm all 7 previously surviving edits (omitting triple 2, zeroing `diag(B)`, omitting a moduli point, dropping an off-diagonal `B` coord, conjugating the 4th frame, adding a spurious polynomial, replacing the character section) are now caught.
4. **`B4` (`R4_PARITY.json` & Sealed Digests):**
   - Verify `R4_PARITY.json` records matching SHA-256 digests for `verify_report.json` and all sealed files on disk, run the verifier across `-I -B`, `-I -O -B`, `-I -B -W error` (or verify byte-identical stdout/JSON and `0` stderr + AST `0` bare asserts / `0` floats), and spot-check the 160-mutant suite.
5. **`W1`–`W5` Polish:**
   - Check explicit closed-form $\mathbb{Z}_3^3$ phase law (`-2 u_g \circ u_h = \omega^k u_{g+h}` with $k = (g_1 h_2 - g_2 h_1)(h_3 - g_3)$ and counts `336/144/144`), self-contained reduction & `4/27` proof (`W2`), check-label accuracy (`W3`), mutation non-triviality (`W4`), and honest quaternionic prior-art framing (`W5`).

## Deliverable (Stdout Report Only — Do Not Write Inside Workspace)
Return a structured Markdown audit report ending with an explicit single-line verdict:
- `VERDICT: PASS` (if all mathematical claims, proofs, fail-closed completeness guards, R4 parity, and integrity checks pass with zero remaining blockers), OR
- `VERDICT: PASS_WITH_FIXES` / `VERDICT: FAIL` (listing any concrete surviving mathematical gap or adversarial attack with exact file:line evidence).
