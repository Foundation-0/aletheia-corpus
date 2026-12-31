# Blinded Independent Mathematical & Verification Review: Filtered Operators, Calibrated Extensions, Exceptional Cubic Compression, and Symmetric Filtration Ambiguity

You are an independent mathematical referee and software verification reviewer conducting a **full blinded review** of a pure-mathematics exact-arithmetic study located in the current working directory (a read-only snapshot).

## Review Rules & Environment Discipline
- Treat every proof, formula, table, and script in the current working directory as an untrusted submission. Do not accept any theorem or numerical claim without independently verifying the logic and re-computing critical cases from scratch using zero shared code.
- The current working directory is read-only; do NOT write inside it. Use `/tmp/review_filtered_ops/` for any temporary verification or fresh-write copies, and delete `/tmp/review_filtered_ops/` completely before finishing (`test ! -e /tmp/review_filtered_ops`).
- Write your complete verdict report strictly to `../langlands_hg_audit_verdict.md`.
- Keep all computations CPU-only with `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` (zero `__pycache__` or `.pyc` files anywhere).

## Comprehensive Mathematical & Verification Checklist
1. **Integrity, Clean Replay & Independent Implementation Audit:**
   - Run `sha256sum -c SHA256SUMS.txt` on the read-only snapshot (`8/8 OK`).
   - Copy the 9 sealed files (`SHA256SUMS.txt` + 8 manifested files) to `/tmp/review_filtered_ops/replay/` and run `python3 -I -B run_r4.py --check --jobs 2`. Confirm exact counts (`62` arithmetic fields, `98/98` mutations killed, `3` modes byte parity, `0` survivors/misattributions/exception-only, `AST-folded=PASS`, `PYCACHE=0`).
   - Inspect `independent_checks.py`, `verify_langlands_hg.py`, `mutate_langlands_hg.py`, and `run_r4.py`:
     - Verify whether `independent_checks.py` genuinely re-derives the 62 fields independently rather than copying helper functions or reading cached values from `langlands_hg_certificates.json`.
     - Verify zero bare `assert` statements and zero `float`/`complex` arithmetic in all verification scripts.
     - Test fresh-write resilience on `/tmp/review_filtered_ops/probe/`: edit a formula in `verify_langlands_hg.py` OR a theorem/numeral in `MANUSCRIPT.md` / `STUDY_REPORT.md` and run `run_r4.py --write --jobs 2` — confirm that the write cleanly refuses to seal false results without corrupting the bundle.
2. **Axis A (Connecting Map, Truncated Length Loss, Biextensions & Coupled Apartment Types):**
   - Check the proof of the connecting-map length-loss identity $I_T(r) - I_T(\min(r, v(t)))$ and central commutator modulo the valuation ring.
   - Independently verify from scratch (zero shared code) the rank $1 \times 1$ counterexample $(1,1)$ vs $(0,2)$, the equal apartment tips $(1/9, 2/9)$ yielding coupled types $(0,3,3)$ and $(0,2,4)$ at diagonal depth 2 with unit corner, the fused profiles $(3,6,6,6)$ vs $(2,4,5,6)$, and the degree-3 order-3 tensor $(8,10,10,10)$.
   - Check all stated hypotheses and qualifications (specified marking, non-recovery of archimedean height).
3. **Axis B ($G_2 \subset F_4$ 3-Form Tomography, 29-Reading Cubic Recovery & Integral Order Probes):**
   - Independently verify the `-2*phi` pure-imaginary cubic identity, the inertia split between split and compact metrics, the 240 signed forms / 15 basis tests, the determinants `-512 h^3` and `-8192 h^3`, and the claim that **29 continuous readings are both necessary and sufficient** on the regular compact normal chart (and 19 for a known pair). Look carefully for hidden rank-deficiency or boundary-chart exceptions!
   - Independently verify the integral part: 16 vs 240 units per slot, 51 vs 723 eligible rays, `196,608` facets, 3 half-unit tests detecting enlargement, 4 identifying the order, exactly `140` working 4-subsets, and the mixed Cartan gcd `345,600`.
4. **Axis C (Finite Quaternion Trace-Self-Dual Lattice Rigidity vs Polarization & $(7,30,75)$ Averaging):**
   - Carefully check the construction of the minimal real dimension 8 counterexample with inertias `(8,0)` and `(4,4)` separating trace-self-dual lattice rigidity from polarization. Verify associativity, self-duality, compatibility of the two turns, and minimality (could dimension 4 or 6 work, or is 8 genuinely minimal up to sign?).
   - Independently check the $(7,30,75)$ count vector `(177705, 921510, 116235)`, averaged primitive eigenvalues, vanishing raw diagonal, and the margin-630 global subset contradiction.
5. **Axis D (Sharp Symmetric Filtration Ambiguity Theorem):**
   - Independently prove or test the sharp width formula $4 + \sum_{s \in S}(s+1)$ and the symmetric polynomial kernel generator
     $$(1-x)(1-y)(1-xy)(y-x)^2 \prod_{s \in S}(1-x^s y)(1-x y^s)$$
     together with the threshold rank = half the coefficient $\ell_1$-norm. Check whether there is any missing factor, degree-edge exception, or non-symmetric leakage!
   - Independently recompute the four nested experiments: widths `(2,3,4,7)`, minimum ranks `(3,4,8,12)`, and distinguishing depths `(0,2,2,0,0,5)` at slopes 1..3.
6. **Novelty, Scope Honesty & Cleanliness:**
   - Verify novelty tags (`N0` vs `N1_prov`), scope boundaries (no global shtuka construction claimed, finite examples vs written general proofs clearly separated), and cleanliness (zero internal tracking codes, zero personal paths, zero unallowlisted artifacts, AST-folded string check).

## Required Verdict Format (`../langlands_hg_audit_verdict.md`)
Start line 1 strictly with ONE of:
- `VERDICT: PASS | P0:0 | P1:0 | P2:<N>`
- `VERDICT: PASS_WITH_FIXES | P0:0 | P1:<M> | P2:<N>`
- `VERDICT: BLOCK | P0:<K> | P1:<M> | P2:<N>`

Then include:
1. Summary table covering Integrity/R4, Axis A, Axis B (continuous & integral), Axis C, Axis D, and Novelty/Scope/Cleanliness (`PASS` / `PASS_WITH_FIXES` / `FAIL`).
2. Independent zero-shared-code recomputation receipt (exact values verified across Axes A–D + fresh-write refusal probe results + confirmation `/tmp/review_filtered_ops` deleted).
3. Numbered findings separated strictly by severity (`P0`, `P1`, `P2`) with exact `file:line` references and concrete repair criteria (write `None` under any empty tier).
