# Track S256 Arms B & D Blinded Audit

- Source log: `$HOME/Projects/expedition/scratch/S256_ARM_BD_BLIND_AUDIT_vibe.log` (`sha256:6db690120238789e`)

All five files read in full. Static adversarial review complete; findings below.

**Area 1 — Arm B (`solg_sim.py`):** Genuine projected fixed-step RK4 on the bidirectional SOLG ODE (`make_rhs`, lines 247–295, matches the documented Traversa–Di Ventra form: `G=0.5 q_n min_{j≠n} a_j` for all literals, `R=0.5(q_n−v_n)` only at argmin). Solve acceptance is fail-closed via exact `verify()` on `sign(v)` every step; the planted assignment is discarded (`cls, _ = planted_instance(...)`, line 348) and never enters the dynamics. CMOS mismatch (`build_mismatch`, per-gate `g` + per-clause `ra/rb` scaled by `delta∈{0,5,10,20%}`) and thermal noise (Euler–Maruyama kick `σ√dt·N(0,1)` on `v` after each RK4 step, lines 330–333) are authentically in the ODE loop. B0/B1/B2 are real implementations with incremental clause-eval accounting; DPLL output re-verified by the independent exact evaluator; R5-UNSAT false-SAT is structurally impossible (stated honestly in the docstring) and R5-sign-flip flips `dv` sign in the live RHS (line 291). **Clean.**

**Area 2 — Arm D (`fluid_physarum_sim.py`):** `physarum()` (lines 470–510) iterates `D ← (1−hγ)D + h|q|` with q from compacted-core CG — it never calls `dijkstra`/`sp_edge_flags` (those are used only for metric labeling in `study_graph`). `solve_flow_checked` backpressure branch is peel+Dijkstra by definition (a search operator), and its returned flow is an honest full-graph Darcy re-solve. `exact_flow_Q` is genuine Gauss–Jordan over `fractions.Fraction` with positive-conductance and singular-system guards. R5-DISCONN/SIGN-FLIP/GAMMA0 and the leapfrog acoustic blind-trap PDE all hit the real entrypoints with no stubs. **Clean.**

**Area 3 — Tests:** 12 `unittest` methods, zero bare `assert`s, no tautologies; strict duplicate-key/NaN-rejecting JSON loader, bit-exact verdict re-derivation, sha256 integrity, live exact-Q conservation, Dijkstra parity, and live R5 rejections. **Clean.**

**Area 4 — Verdict/Report:** Spot-checked every reported number against `ARM_BD_VERDICT.json` verbatim (100.5/143.0 steps, 9.79e-13, 7.90e-10 gap, 2.45e-8, 0.746×, 7.617→3.63e-10, all sha256s, N=10..30 gate-step products 3,160.5/11,475/38,592) — all match. Law-4 `N0` prior-art list is accurate and consistent; Law-5 AND-coupling obstruction is explicitly stated with zero P=NP smuggling in both files. No raw `[REDACTED_SECRET:unix_home_path]` paths or secrets (report uses `$HOME`; the test constructs the forbidden literal by concatenation). One static discrepancy noted below.

```
AUDIT_VERDICT: PASS

1. Arm B soundness/fairness:      PASS — genuine RK4 SOLG ODE, fail-closed exact verifier, authentic mismatch+noise, honest R5 controls
2. Arm D soundness/math:          PASS — no Dijkstra peeking in Physarum, genuine exact-Fraction conservation, real R5/PDE controls
3. Test suite:                   PASS — 12 unittest methods, 0 bare asserts, genuine verdict/parity/R5 verification
4. Report/verdict consistency:   PASS — all numbers match verbatim; N0 and Law-5 statements honest; hygiene clean

DEFECTS:
1. [P2] test_arm_bd.py:108 asserts len(raw_runs)==900 and ARM_BD_VERDICT.json records total_solg_runs=900,
   but solg_sim.py:412-435 (run_study) constructs 1500 jobs (720 locked grid + 600 EXT_CELLS exploratory
   + 120 UNSAT + 60 sign-flip), so current code would emit 1500 raw runs. The recorded 900 is internally
   consistent between test and verdict but not derivable from the generator as written — likely the
   results predate EXT_CELLS or the builder excludes exploratory cells. Resolvable only with
   build_arm_bd_verdict.py / ARM_B_RESULTS.json (outside the five audited files).
```

No P0 or P1 defects found; the single P2 is a reproducibility/counting ambiguity, not a soundness hole.
