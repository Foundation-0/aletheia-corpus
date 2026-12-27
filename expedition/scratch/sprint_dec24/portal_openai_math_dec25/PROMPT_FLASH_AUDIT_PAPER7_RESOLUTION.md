# Cross-Family Independent Audit of Paper 7 Adaptive-Erasure Resolution (`RESOLVED_IN_TEXT`)

You are an independent cross-family mathematical auditor (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`). Zero shared code with the deliverable scripts!

## Target Deliverable to Audit
- Deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/paper7_adaptive_erasure_strike/deliverable/`
- Raw T0 `.tex` source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/raw_t0/dec25_tex/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026.tex`

## Mandatory Independent Checks
1. **Raw `.tex` Verification:** Inspect lines `2450–2510`, `2860–2875`, `2970–3005`, `3285–3325`, `3570–3585`, `4625–4645`, `4945–4960`, `5165–5205`, and `5455–5465` directly in the raw `.tex` file. Does Paper 7 genuinely establish uniform erasure across ALL subset/edge selections before taking expectation (i.e. is `RESOLVED_IN_TEXT` 100% faithful, or is any subtlety/dependency still left open)?
2. **Independent Zero-Shared-Code Verifier (`audit/audit_paper7.py`):**
   - Pure Python stdlib (`fractions.Fraction`, `int`, zero floats, zero bare `assert`s).
   - Independently verify:
     (a) the fixed-cut expectation $\varepsilon_m = 1/(4m)$ rational counterexample achieving $2m$ blowup ($1/2$ rank loss) and exact $1/(2c)$ bound for $c$ blocks;
     (b) the convex visibility-weight gap positivity iff non-affine on $[1 - b/F, 1]$ (test both affine boundary and strictly convex examples);
     (c) brute-force $\mathbb{F}_5$ enumeration of all 125 triples and 625 quadruples for labels $0, t^2, t$ (energies $3/2, 4/3, 3/2$ and 25 fibers of size 5 each) PLUS 4 tampered negative controls that MUST fail!
   - Run `audit/audit_paper7.py` under `-I -B`, `-I -O -B`, `-I -B -W error` and verify byte-identical deterministic output.
3. **Deliverable Integrity & Lean Check:**
   - Verify `sha256sum -c SHA256SUMS` (if present in deliverable) and run deliverable's own verification script(s) under 3-flag parity.
   - Inspect `Paper7Seam.lean` for any `sorry`, `axiom`, `native_decide`, or vacuous theorem statements; verify `lean_replay.txt` axioms (do NOT re-run `lake build` if it takes >60s; check `leanchecker --fresh` or inspect `lean_replay.txt` honestly and state exact scope).
4. **Outputs (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/paper7_adaptive_erasure_strike/audit/`):**
   - `audit_paper7.py`
   - `AUDIT_REPORT.md` (clear verdict: `CONFIRMED_RESOLVED`, `PARTIAL`, or `DISPUTED`, citing exact raw `.tex` line numbers and any remaining subtleties!)
   - `FINDINGS.md` (`<=25L` compact summary)
   - `SHA256SUMS`
