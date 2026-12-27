# Resume & Seal: Arrow Impossibility, VCG / Green-Laffont Budget-Balance, Gale-Shapley / Rural-Hospitals, & $3f+1$ Byzantine Consensus

You are resuming and completing the pure mathematics, social-choice, mechanism-design, matching, and distributed-consensus formal verification package inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/deliverable/`.

## Critical Preservation Rule
- **DO NOT DELETE OR REWRITE FROM SCRATCH** the 15 compiled Lean 4 modules already built in `deliverable/lean/MechanismConsensus/` (`Arrow`, `Balance`, `Basic`, `Checker`, `Consensus`, `Crash`, `Groves`, `King`, `Lattice`, `Majority`, `Matching`, `Quorum`, `SmallMarkets`, `Strategy`, `Voting` — 310 theorems/lemmas with 0 `sorry`/`axiom`), `deliverable/lean/MechanismConsensus.lean`, or `deliverable/mechanism_consensus_cert_checker.py`.
- Re-read the original specification at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/PROMPT_OPUS56_V18_MECHANISM_MATCHING_CONSENSUS.md` to ensure every promised pillar, certificate suite, and falsification of common textbook phrasings is sealed.

## Required Completion Steps
1. **Verify & Finalise the Lean 4 (`Init`-only) Library:**
   - Check `deliverable/lean/MechanismConsensus.lean` and `deliverable/lean/lakefile.lean`.
   - Add a `CertificateSuite.lean` (or `Tests.lean`) module if not already present so the Lean checker proves exact genuine / tampered / malformed verdicts across all 4 pillars (Arrow/Condorcet/Black/Gibbard-Satterthwaite, VCG/Clarke-pivot/Green-Laffont budget-balance impossibility, Gale-Shapley/Rural-Hospitals/lattice/truncation manipulation, and $3f+1$ Byzantine quorum safety vs $n \le 3f$ impossibility + crash-fault vs Byzantine gap).
   - Run `lake build` (RC=0, zero warnings/errors), verify with `$HOME/.local/bin/leanchecker --fresh` (NEVER pass `--help` to `leanchecker`!), AND run an independent `#print axioms` check across all main theorems confirming ZERO `sorryAx`, ZERO custom axioms (note exact total theorem count and axiom-free theorem count).
2. **Finish & Verify the Independent Zero-Shared-Code Exact-Rational Python Checker & Test Suite:**
   - Complete any remaining tests/harnesses for `deliverable/mechanism_consensus_cert_checker.py` (using exact `int`/`fractions.Fraction`, zero bare `assert`s), generating genuine, tampered, and malformed certificates across all 4 pillars and verifying **exact fault-tag parity** between Python and Lean (`Checker.lean`).
   - Emit deterministic `deliverable/receipt.json` and confirm byte-identical deterministic execution across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (with `PYTHONDONTWRITEBYTECODE=1` and zero `__pycache__`).
3. **Write Publication-Grade External Prose (`deliverable/FINDINGS.md` and `deliverable/README.md`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first and follow Raz's clean, dense, factual voice (no stock intros, no hype, **zero em-dashes U+2014**, zero `/home/` paths, **zero internal IDs** such as `V18`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, zero `.html` files).
   - Cite exact theorem names, `file:line` anchors, exact rational numbers, exact check counts, and every counterexample/falsification of loose textbook claims.
   - Verify `0` failures and `0` warnings on BOTH files:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/FINDINGS.md --dupes --strict
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict
     ```
4. **Seal `deliverable/SHA256SUMS`:**
   - Exclude `.lake/` and `__pycache__/` from `SHA256SUMS`.
   - Generate `deliverable/SHA256SUMS` with relative paths from `deliverable/` and verify `(cd deliverable && sha256sum -c SHA256SUMS)` exits 0 with 100% `OK`.
   - Confirm `deliverable/FINDINGS.md` exists, is self-contained, and matches every proof & test receipt on disk.
