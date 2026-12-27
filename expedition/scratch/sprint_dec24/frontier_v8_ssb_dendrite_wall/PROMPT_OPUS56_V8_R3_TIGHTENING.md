# Solid-State Battery Dendrite & CCD Wall — Round 3 Tightening (Finite-Thickness Continuous-Depth Design & Exact Reverse-Pulse Boundary)

You are leading Round 3 of a rigorous physical-engineering ping-pong on solid-state lithium metal battery fracture mechanics (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, cap Python multiprocessing `<= 4` workers).

## Context & Adversarial R2 Audit Findings to Resolve
Your original Round 1 study is in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/deliverable/`.
An independent cross-family Round 2 audit (`deliverable/AUDIT_FINDINGS.md`, `deliverable/audit_verifier.py`, `deliverable/solver_probes.py`, `deliverable/audit_receipt.json`) verified your numerical rebuild, half-plane stress intensity, force balance, stripping arithmetic, and 9 Lean theorems, **but returned `PARTIAL` due to 4 genuine physical obstructions:**
1. **Finite-thickness plate magnification:** A `20 µm` crack in a `0.1 mm` solid-electrolyte separator increases uniform-load stress intensity $K_I$ by **`+21.9%`** vs the semi-infinite half-plane model (invalidating transfer of half-plane skin designs to real thin `50–100 µm` ceramic/sulfide separators!).
2. **Untested continuous-depth failure:** Two crack depths between/below the discrete table points fell below the claimed `5` and `10 mA/cm²` continuous design targets!
3. **Asymmetric reverse-pulse counterexample:** A `0.1 s` asymmetric pulse waveform in LPSCl reduced peak crack loading by **`1.54%`** at equal average current (both implementations confirmed it), falsifying universal DC optimality!
4. **Buried fracture & stripping overshoot:** A `1.5 µm` full-length buried crack gave `0.22938 MPa√m` vs assumed `0.23 MPa√m` toughness (hair-trigger margin), and stripping predictions overshot experimental values by `51.4%` and `46.2%`!

## Your Round 3 Mission (Solve What Can Be Solved, Certify Exact Obstructions Honestly!)
Work inside a NEW clean directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/r3_deliverable/` (do NOT overwrite or mutate anything in `deliverable/`!).
1. **Finite-Thickness Separator Fracture Operator (`h = 50, 100, 200 µm`):**
   - Implement exact finite-width strip weight-function stress intensity $K_I(a/h)$ (Fett-Munz / Tada-Paris-Irwin weight function for finite plate width $h$, benchmarked against independent degree-20 expansion AND half-plane $a/h \to 0$ limit!).
   - Quantify the exact thickness penalty factor $\Phi(a/h)$ across $a/h \in [0.005, 0.5]$ for LLZO and LPSCl.
2. **Continuous-Depth Certified Graded-Skin Minimax Design:**
   - Replace discrete-point fitting with a **continuous-depth envelope guarantee** over ALL $a \in [a_{\min}, a_{\max}]$ using piecewise-monotone / Lipschitz interval enclosure bounds (exact rational `fractions.Fraction` certificate verifying $\max_{a \in [a_{\min}, a_{\max}]} K_I^{\mathrm{net}}(a) \le K_{Ic} - \delta_{\mathrm{margin}}$ with explicit core tensile-stress cap and realistic margin on buried flaws!).
   - Honestly state the exact achievable CCD on `0.1 mm` LLZO and LPSCl membranes — if `10 mA/cm²` is physically unattainable at `h = 0.1 mm` under the core-tension cap, **prove that sharp upper-bound obstruction** rather than inflating claims!
3. **Exact Characterization of Reverse-Pulse vs DC Optimality (Turning R2's Counterexample into a Sharp Theorem!):**
   - Analyze WHY the asymmetric `0.1 s` LPSCl pulse beat DC by `1.54%` (nonlinear power-law creep $n$ + transient relaxation vs viscous/plastic dissipation!).
   - Derive and verify the exact dimensionless crossover boundary (in creep exponent $n$, pulse period / relaxation timescale $\tau_p / \tau_{\mathrm{rel}}$, and reverse-duty ratio) separating the regime where asymmetric reverse pulsing strictly lowers peak $K_I$ vs where DC is strictly optimal! Quantify the maximum physically achievable pulse gain at realistic duty cycles (e.g. `1–15%` gain or an exact tight ceiling).
4. **Stripping Calibration Gap Diagnosis:**
   - Diagnose the `+51.4% / +46.2%` stripping overshoot against the cited experimental data (void-coalescence contact-area loss / interfacial vacancy-diffusion resistance vs bulk creep) and state clearly what is physically calibrated vs what remains an empirical parameter.
5. **Formal Verification, Independent Reproduction & Seal (`r3_deliverable/`):**
   - `R3_SSB_FINITE_THICKNESS_REPORT.md` (clear, Law-4 honest verdicts split into `VERIFIED`, `PARTIAL`, `OBSTRUCTION`)
   - `FINDINGS.md` (`<=30L` executive summary with exact numbers & formulas)
   - `README.md` (reproduction instructions)
   - `ssb_r3_solver.py` + `verify_r3_certificates.py` (0 bare `assert`s, exact `Fraction` interval certificates + >=8 tampered negative controls that MUST fail, verified under `-I -B`, `-I -O -B`, `-I -B -W error` with byte-identical `r3_receipt.json`)
   - `FiniteThicknessLimit.lean` (Lean 4 formalization of the finite-thickness monotonicity, continuous-interval envelope soundness, and reverse-pulse convexity/non-convexity Jensen split — zero `sorry`, zero `native_decide`, zero custom axioms; verify with `lean` + `leanchecker --fresh` if available, else record exact Lean check status cleanly!)
   - `SHA256SUMS` (verified `sha256sum -c SHA256SUMS` exits 0).
