# Task W15-B3: Full 1,245/1,245 Exact-Z MatMul Pareto Sweep + Budnitz Schur-Complement Inertia Deep Audit

You are running in `$HOME/Projects/expedition`. Do NOT write anything to `/tmp` (RAM tmpfs is 80% full); put all temporary/working files inside `scratch/lpi206_ml_campaign/w15b3_work/`.

## Part 1: Complete 1,245/1,245 Exact-Integer Brent Verification (ZERO Network Calls, ZERO SKIP)
All 1,245 explicit matrix multiplication JSON schemes are already saved locally under:
`scratch/lpi206_ml_campaign/w15b_portals/matmul-explicit-schemes/r01` .. `r10`.

1. Inspect `scratch/lpi206_ml_campaign/w15b_portals/sweep_all_1245_schemes.py` and one JSON schema first to confirm exact JSON field names (`m`, `n`, `p`, `rank`, `u`, `v`, `w` or equivalent, rational strings/ints).
2. Write a standalone, zero-bare-assert (`if not ...: raise RuntimeError(...)`) Python script `scratch/lpi206_ml_campaign/w15b3_work/verify_all_1245_exact.py` that verifies **ALL 1,245/1,245** local JSON schemes with **0 SKIP**:
   - Exact integer common-denominator Brent verification: scale each factor tensor `U, V, W` by exact integer LCMs `D_u, D_v, D_w` so `U_int, V_int, W_int` are exact Python `int`s, and verify the exact integer tensor identity
     `sum_r U_int[i,j,r] * V_int[k,l,r] * W_int[m,n,r] == (D_u * D_v * D_w) * delta_{j,k} * delta_{i,m} * delta_{l,n}`
     (compute via fast exact Python `int` matrix/vector inner products or bilinear basis evaluation — verify `(m*n)*(n*p)*(m*p)` entries cleanly; optimize the inner loop with exact integer sparse nonzero lists so all 1,245 schemes finish in <60s!).
   - Independent cross-check (`0` shared code): run an independent `fractions.Fraction` Brent verifier on:
     (a) the Top 25 Pareto schemes (best `omega_eff = 3*log(R)/log(m*n*p)`, best dyadic product savings, lowest growth factor `G`, lowest addition count), AND
     (b) 60 deterministic corrupted controls (single-entry perturbation) verifying `60/60` rejected by BOTH integer and `Fraction` verifiers.
   - Compute for EVERY verified scheme:
     - `(m, n, p, R)`, schoolbook products `m*n*p`, product reduction `%`, `omega_eff = 3*ln(R)/ln(m*n*p)`,
     - Exact rationality class: `pure_int` (`D_u=D_v=D_w=1`), `pure_dyadic` (all reduced denominators are powers of 2), or `non_dyadic`,
     - `max_abs_coeff`, `max_denom`, bilinear growth factor `G = sum_r ||u_r||_1 ||v_r||_1 ||w_r||_1` (or exact norm definition matching `REPORT_W15B_MATMUL_BUDNITZ_PORTALS.md` — state the exact formula!), direct naive addition count vs schoolbook `m*p*(n-1)`, and `nnz`.
   - Extract the **complete corpus-wide Pareto frontier** for:
     1. Asymptotic exponent (`omega_eff` top 15),
     2. ML/kernel-viable dyadic/integer frontier (`pure_int` or `pure_dyadic`, `max_abs_coeff <= 4`, sorted by product reduction % and lowest `G / (m*n*p)` and lowest addition ratio),
     3. Check if ANY scheme in all 1,245 beats schoolbook on `G` or comes close to practical INT4/INT8/BF16 stability (run matched synthetic BF16/INT8/INT4 error simulation on the top 5 lowest-`G` dyadic schemes vs schoolbook).
   - Run **3x R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and verify byte-identical JSON SHA-256 + `0` bare `assert`s via `ast.parse`.

## Part 2: Jacob Budnitz `reduced-graphs-attaining-inertia-equality` & Conway-99 Deep Audit (Law-5 Bare-Form Transfer)
1. Fetch `https://jacobbudnitz.com/mathematics/reduced-graphs-attaining-inertia-equality/` (and its linked PDF) into `scratch/lpi206_ml_campaign/w15b3_work/` using `curl -fsSL` (save HTML + PDF + `pdftotext` text). Also check if `budnitz_conway-99-obstructions.html` or `.txt` (already in `scratch/lpi206_ml_campaign/w15b_portals/`) contains any GitHub/Zenodo/companion data URL.
2. Extract verbatim:
   - The exact definitions (`reduced graph`, `inertia equality`, signed/unsigned adjacency or Laplacian matrix, exact theorem statements, and proof mechanism).
   - Apply **Law-5 Stage A -> B (Own-Terms-First)** and the **4-Step Bare-Form Transfer Test** against our Schur-complement inertia crystal (`C1+C2+C8`):
     - `In(M) = In(A) + In(D - B^* A^{-1} B)` (Haynsworth inertia additivity),
     - `Lambda_2 = L_{BB} - L_{BI} L_{II}^{-1} L_{IB}` (Kron/Schur Dirichlet-to-Neumann reduction).
   - Write an independent exact-`fractions.Fraction` / `SymPy` Python test `scratch/lpi206_ml_campaign/w15b3_work/test_budnitz_inertia_exact.py` that constructs concrete reduced graph examples from Budnitz's paper, verifies his inertia-equality identity exactly over `Q`, AND tests whether an **unchanged** Haynsworth Schur-complement identity / Kron reduction operator maps cleanly onto his theorem (PASS/FAIL + exact obstruction if it fails!).
3. Apply full **SOP-25 x SOP-27 T1-T4 false-bedrock sieve** to both Part 1 and Part 2.

## Deliverables
1. `scratch/lpi206_ml_campaign/REPORT_W15B3_FULL_MATMUL_BUDNITZ_SCHUR.md` (full technical report with exact tables, SHA-256s, exact formulas, Budnitz theorem extraction, exact-Q transfer test verdict, and T1-T4 ledger).
2. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W15B3_MATMUL_AND_BUDNITZ_SCHUR.md` (compact SOP-27 T1-T4 why-peel companion).
3. `scratch/lpi206_ml_campaign/RECEIPT_W15B3_FULL_MATMUL_BUDNITZ_SCHUR.md` (strictly `<=20` lines, exact counts, SHA-256s, top Pareto schemes, Budnitz transfer verdict).
