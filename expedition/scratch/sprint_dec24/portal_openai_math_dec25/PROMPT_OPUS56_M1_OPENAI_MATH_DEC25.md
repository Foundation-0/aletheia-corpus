# MATH FRONTIER M1 — Adversarial Load-Bearing Audit & Bare-Operator Extraction of `openai/math` December 25, 2026 (Family 387)

You are an independent frontier mathematical auditor and researcher (`claude-opus-5-6 --thinking xhigh`). Follow strict mathematical rigor: steelman first (Law 2), never dismiss by prejudice, AND never accept a claimed Millennium-scale theorem without checking every single definition, quantification, and load-bearing step down to exact raw source (Laws 3 & 4)!

## Working Directory & Raw T0 Source
- Working dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/m1_audit`
- Harvested raw T0 source (`8` `main.tex` = `9.7 MB` + `11` Lean files + `EXCAVATION_BRIEF.md` + `raw_history.md`):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/`
- Cap any multiprocessing to `<= 4` workers and do NOT touch the GPU (`CUDA_VISIBLE_DEVICES=""`).

## Mandatory Deep Audit & Extraction Objectives
1. **Lean Definition & Statement Fidelity Audit (`BirchSwinnertonDyer.lean`, `MinimalEquation.lean`, & `11` Comparator Stubs):**
   - Inspect the exact Lean files in `../raw_t0/`!
   - Check line-by-line:
     - Does `BirchSwinnertonDyer.lean` prove the **classical** Birch–Swinnerton-Dyer conjecture for elliptic curves / abelian varieties, OR does it rely on synthetic/abstract definitions, non-standard `L`-function definitions, hidden hypotheses, or Comparator challenge stubs (`sorry=1`)?
     - Pinpoint exact file, line numbers, theorem signatures, and any gap between the Lean statement and the classical conjecture!
2. **Ruthless Load-Bearing Audit of the Two Extraordinary Analytic Claims:**
   - **Target A (Paper VII — Prime-Graph Energy-Gap Frobenius Cancellation):** Paper VII reportedly applies a shift $x \mapsto x - [P(W)m] \bmod \ell^k$ to force a smooth character/Frobenius sum $\ll X^\varepsilon$, claiming to save $X^{1/2-\varepsilon}$ beyond the Weil bound to obtain Strong BSD / zero-freeness!
     - Read the EXACT LaTeX proof in `../raw_t0/` line-by-line!
     - Write a zero-shared-code Python exact numerical/symbolic test script (`test_prime_graph_shift.py`, zero bare `assert`s) testing the claimed shift inequality on concrete small primes/curves ($E/\mathbb{F}_p$, $\ell^k$, $P(W)$) — **does the claimed $X^\varepsilon$ bound actually hold, or is there an exact algebraic/combinatorial/quantifier flaw (e.g., hidden dependence on $W$, circularity, swapped quantifiers, trivial cancellation only on a degenerate subset, or mismatch between twisted sums and the Euler product)?** Provide the exact minimal counterexample or proof line if flawed, OR verify every step if sound!
   - **Target B (Paper I — Half-Line Nonnegative Fourier-Jet Interpolation $O(e^{-B|x|})$ -> Artin Holomorphy & RH):**
     - Read the EXACT LaTeX proof of the half-line nonnegative Fourier-jet interpolation theorem in `../raw_t0/`!
     - Check (a) whether the half-line Fourier-jet majorant genuinely exists and is valid (test numerically & symbolically in `test_fourier_jet.py` — can we extract this exact operator for sharp spectral/Delsarte bounds in `Foundation-0/math0`?!), AND (b) whether the step from Fourier-jet majorants to **Artin holomorphy / RH** is airtight or contains a fatal gap (e.g., hidden pole/order-of-growth/positivity violation)!
3. **Genuine Novel Mathematical Extraction — Closing Paper II's Open $K_3$ Non-Forest Cycle RR Problem:**
   - Paper II (`Synthetic Arithmetic Cohomology`) proves a forest-determinant Riemann–Roch identity $\chi(D) = \det(M)$ and explicitly leaves **non-forest cycles** (starting with the 3-axis triangle $K_3$) OPEN!
   - Extract the exact definition of Paper II's multiplicative length category and compute/prove the **exact cycle discrepancy $\chi(D) - \det(M)$ on $K_3$** (with exact rational/integer computation script `k3_cycle_rr.py` + theorem statement + Lean blueprint!).

## Deliverable (`deliverable/`)
- `deliverable/test_prime_graph_shift.py`, `deliverable/test_fourier_jet.py`, `deliverable/k3_cycle_rr.py`, `deliverable/run_all.py` (zero bare `assert`s; passes `python3 -I -B`, `-I -O -B`, `-I -B -W error` in `<= 60s`).
- `deliverable/AUDIT_REPORT.md` (full forensic citations `file:line`, minimal counterexamples or verified proofs, exact Law-4 verdicts per paper: `VERIFIED` / `GAP_FOUND` / `VACUOUS` / `OPEN_EXTRACTED`).
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`; write crisp `deliverable/FINDINGS.md` (`<= 42` lines, zero internal IDs, zero em-dashes, zero `/home/` paths) passing `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
- Generate `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK).
