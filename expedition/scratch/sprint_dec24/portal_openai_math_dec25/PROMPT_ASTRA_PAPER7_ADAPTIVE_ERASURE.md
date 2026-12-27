# Frontier Mathematical Strike: Paper 7 Adaptive-Edge Uniform Erasure Seam (BSD over Number Fields, Dec 25, 2026)

You are a frontier analytic number theorist, probabilist, and formal verifier (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, max 4 worker processes).

## Exact Target Seam (Already Independently Confirmed Against Raw T0 `.tex`)
Primary raw T0 `.tex`:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/raw_t0/dec25_tex/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026.tex`
Prior independent audit reports (use targeted slices; read the actual `.tex` lines directly!):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_5_8/deliverable/WHY_PEEL_PAPERS_5_8.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/unified_8paper_synthesis/deliverable/CROSS_FAMILY_AUDIT_AND_BRAIDING.md`

Specifically inspect lines `2400-2600`, `4500-4700`, `5050-5300`, `5450-5650` (and every lemma/proposition they reference!) of Paper 7's raw `.tex`.
Two independent audits flagged that Paper 7 proves the $O(\varepsilon_H)$ prime-graph erasure bound only for **fixed** edge/prime subsets, whereas the transport/energy-gap argument applies it to **adaptively selected** edge sets — and changing only the even-weight $W = t^2 \to W = t$ removes the `3/2 - 4/3 = 1/6` energy gap while keeping every fiber size equal to `5`.

## Core Mission (Write All Deliverables Into `deliverable/`)
Execute a rigorous Law-2 Steelman + Law-3 Adversarial Falsification + Law-5 Bare-Operator investigation of this exact seam:

1. **Exact Textual Reconstruction of the Seam:**
   - Extract the verbatim hypothesis, statement, proof chain, and exact dependency graph of the erasure / transport / energy-gap lemmas from Paper 7's `.tex` (cite exact line numbers!).
   - Determine with 100% precision:
     (a) Is the adaptive-edge selection genuinely unguarded in Paper 7's text, OR does an earlier/later lemma in Paper 7 secretly supply a union bound / bounded-VC / finite-net / deterministic covering that makes it uniform?
     (b) Exactly where does $W = t^2$ (strictly convex / second-moment quadratic weight) enter the near-graph energy gap $\sigma[(N - \gamma/\sigma)^{-1} - 1/N]$ vs $W = t$?

2. **Steelman Repair vs Sharp Counterexample (Prove One — Or Both with Exact Sharp Boundary!):**
   - **Attack Path (Counterexample / Obstruction):** Construct an explicit finite exact-rational prime-graph / hypergraph transport model satisfying EVERY stated hypothesis of Paper 7's fixed-set erasure lemma where an **adaptively selected** edge subset breaks the $O(\varepsilon_H)$ erasure bound and collapses the energy gap — quantify the exact blowup as a function of $(N, \sigma, \gamma, \varepsilon_H)$!
   - **Steelman Path (Exact Repair):** Identify the **minimal sharp additional hypothesis** (e.g., covering-number / Vapnik-Chervonenkis / metric-entropy bound on the family of admissible transport cuts, martingale / Azuma-Hoeffding / Talagrand concentration, or deterministic expander/spectral edge-distribution bound) that upgrades fixed-set erasure to uniform adaptive-edge erasure, and check whether Paper 7's prime-graph objects actually satisfy it!
   - **Exact $W = t^2$ vs $W = t$ Weight Convexity Analysis:** Prove the sharp necessary and sufficient condition on the weight function $W$ (e.g., strict convexity / Jensen gap / Cauchy-Schwarz defect) that sustains the non-zero energy gap $\sigma[(N - \gamma/\sigma)^{-1} - 1/N] > 0$, generalizing the `W = t^2 -> W = t` (`1/6 -> 0`) toy falsifier into a general exact theorem!

3. **Zero-Shared-Code Exact Verification + Optional Lean 4 Theorem:**
   - Build `deliverable/verify_paper7_seam.py` (exact `int` / `fractions.Fraction` arithmetic, ZERO bare `assert`s, explicit `if not cond: raise RuntimeError(...)`, plus tampered negative controls) verifying:
     - Exact rational adaptive-edge counterexample / obstruction bounds across a scaling family;
     - Exact rational steelman repair bound (where the minimal extra hypothesis holds);
     - Exact rational Jensen / convexity weight-gap theorem (`W = t^2`, `W = t`, general convex $W$).
   - Build `deliverable/independent_check.py` (zero shared imports from `verify_paper7_seam.py`, 0 bare asserts) independently checking the counterexample, repair bound, and weight-gap identity.
   - If a clean self-contained algebraic core emerges (e.g., the exact weight-convexity gap identity or adaptive-vs-fixed erasure separation inequality), formalize it in `deliverable/Paper7Seam.lean` using the locally installed Lean 4 toolchain (reuse `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/deliverable/lean` toolchain — ZERO network downloads!) and run `$HOME/.local/bin/leanchecker --fresh` -> `deliverable/lean_replay.txt` (`RC=0`, zero `sorry`, standard axioms only!).

4. **External-Clean Sealed Deliverables (`deliverable/`):**
   - `PAPER7_ADAPTIVE_ERASURE_REPORT.md` (exact `.tex` citations, verdict `GENUINE_GAP_PROVED` / `RESOLVED_IN_TEXT` / `REPAIRABLE_WITH_HYPOTHESIS`, full proofs, counterexamples, scaling tables).
   - `FINDINGS.md` (`<=30` lines: verdict, exact equations, verbatim numbers, file pointers).
   - `README.md` (clean external-ready summary: zero internal IDs like `W1`/`W2`/`V*`/`R*`/`SOP-*`/`LPI-*`, zero `/home/` paths, zero em-dashes U+2014).
   - `receipt.json` (deterministic output verified byte-identical under `python3 -I -B`, `-I -O -B`, and `-I -B -W error`).
   - `SHA256SUMS` (`sha256sum -c SHA256SUMS` `RC=0`).
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0 PASS`) on `README.md`, `FINDINGS.md`, and `PAPER7_ADAPTIVE_ERASURE_REPORT.md`.
