# Resume & Seal: Exact Optimal Transport Duality, Detailed Balance vs Cycle-Affinity Dissipation, Discrete JKO Gradient Flows, & Precision-Dissipation Bounds

You are resuming and completing the pure mathematics and statistical mechanics formal verification package inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v17_equilibrium_transport_dissipation/deliverable/`.

## Critical Preservation Rule
- **DO NOT DELETE OR REWRITE FROM SCRATCH** the 17 Lean 4 modules already built in `deliverable/lean/EqTransport/` (`Attain.lean`, `Basic.lean`, `Checker.lean`, `Current.lean`, `Entropy.lean`, `Examples.lean`, `Flow.lean`, `LinAlg.lean`, `Log.lean`, `Markov.lean`, `Metric.lean`, `Network.lean`, `Potential.lean`, `Precision.lean`, `Tests.lean`, `Transport.lean`, `Walk.lean` — ~370 theorems/lemmas already written with 0 `sorry`/`axiom`).
- First inspect `deliverable/lean/lakefile.lean`, `deliverable/lean/EqTransport/Tests.lean`, and `deliverable/lean/EqTransport/Checker.lean`, plus check what already compiles via `lake build`.
- Re-read the original specification at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v17_equilibrium_transport_dissipation/PROMPT_OPUS56_V17_EQUILIBRIUM_TRANSPORT.md` so every single promised pillar, counterexample, and falsification is sealed.

## Required Completion Steps
1. **Finish & Compile the Lean 4 (`Init`-only) Library:**
   - Ensure root import `deliverable/lean/EqTransport.lean` exports all modules cleanly.
   - Complete any unfinished proofs/certificate-checker tests in `Tests.lean` (or `CertificateSuite.lean`) covering all 4 pillars:
     1. Exact Optimal Transport duality ($W_1$, Monge splitting, Kantorovich dual attainability & counterexamples);
     2. Kolmogorov detailed balance vs Schnakenberg cycle-affinity dissipation ($\Sigma_{\mathrm{alg}} = 0 \iff J = 0$, cycle decomposition, non-reversible steady currents);
     3. Discrete JKO gradient flows vs curl obstruction & explicit Euler $2/L$ stability cliff;
     4. Exact rational precision-dissipation bound (discrete thermodynamic uncertainty relation $V_c / J_c^2 \cdot \Sigma_{\mathrm{alg}} \ge 2$) & Onsager reciprocity ($L = L^\top$) — plus any common textbook oversimplifications proved false with exact rational counterexamples!
   - Run `lake build` (RC=0, zero warnings/errors) and verify with `$HOME/.local/bin/leanchecker --fresh` (NEVER pass `--help` to `leanchecker`!) AND an independent `#print axioms` check across all main theorems confirming ZERO `sorryAx`, ZERO custom axioms (pure `Init` / standard kernel axioms only; note how many theorems are completely axiom-free).
2. **Build the Independent Zero-Shared-Code Exact-Rational Python Checker & Test Suite (`deliverable/python/`):**
   - Implement exact `fractions.Fraction` / `int` verifier (`deliverable/python/check_eq_transport.py`) and comprehensive adversarial test suite (`deliverable/python/test_eq_transport.py`) generating genuine, tampered, and malformed certificates across all 4 pillars and verifying **exact fault-tag parity** with the Lean `Checker.lean` executable/theorems.
   - Zero bare `assert` statements; write deterministic `deliverable/python/receipt.json` (and verify byte-identical deterministic execution across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, with `PYTHONDONTWRITEBYTECODE=1` and zero `__pycache__`).
3. **Write Publication-Grade External Prose (`deliverable/FINDINGS.md` and `deliverable/README.md`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first and follow Raz's clean, dense, factual voice (no stock intros, no hype, **zero em-dashes U+2014**, zero `/home/` paths, **zero internal IDs** such as `V17`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, zero `.html` files).
   - Cite exact theorem names, `file:line` anchors, exact rational numbers, exact check counts, and every counterexample/falsification.
   - Run and verify `0` failures and `0` warnings on both `deliverable/FINDINGS.md` and `deliverable/README.md`:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/FINDINGS.md --dupes --strict
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict
     ```
4. **Seal `deliverable/SHA256SUMS`:**
   - Remove any `.lake/` or `__pycache__/` paths from the manifest (keep only source/deliverable files; leave `.lake/` out of `SHA256SUMS`).
   - Generate `deliverable/SHA256SUMS` with relative paths from `deliverable/` and verify `(cd deliverable && sha256sum -c SHA256SUMS)` exits 0 with 100% `OK`.
   - Confirm `deliverable/FINDINGS.md` exists, is self-contained, and matches all on-disk proof & test receipts.
