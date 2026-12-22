# Finish ASTRA_WHY_PEEL_BEDROCK.md (Why 4, Why 5, T1-T4 Sieve) & RECEIPT_ASTRA_WHY_PEEL.md

Your prior run ALREADY built and verified `verify_why_peel_hadamard_mechanism.py` (24,240 B, 3-mode R4 bit-identical stdout SHA-256 `e014ce911503ef6a12ce33fba934644c5646d60b8029e0edcca509d77e6d1e16`, `17` tamper checks across `15` distinct failure modes, `PASS`!) AND wrote `Why 1` through `Why 3` of `ASTRA_WHY_PEEL_BEDROCK.md` (226 lines).
Do NOT rewrite `verify_why_peel_hadamard_mechanism.py` or redo `Why 1..3`!

## Exact Finishing Steps (Budget 180s)
1. Read the tail of `ASTRA_WHY_PEEL_BEDROCK.md` and inspect the Schur/Clebsch/Witt/Gate/Swaps checks already verified in `verify_why_peel_hadamard_mechanism.py`.
2. Finish `ASTRA_WHY_PEEL_BEDROCK.md` cleanly by appending:
   - **Why 4. Why sector conditioning before squaring strictly beats pooled lifts** (citing your exact verified Schur gap `(1, -1)^2/3`, pooled false positive, Clebsch `215/4096 > 3/64 > 1/32` with `Var = 3/4096`, and Witt `p = 5, 7` `e` increments `3q` / `(3p-1)q`).
   - **Why 5. Exact Coordinate-Free Bedrock & Where It Stops** (copy-tensor-contract diagram; exact neural-gate rank `3 -> 6`, affine separation, Frobenius metric `(1,1,1,2,2,2)`, softmax cubic obstruction `-1/48`; and the explicit `N = 2` (`36 > 19`) and `N = 3` (`351 > 271` at `m = 3`) tensor-swap residual separating `Alt^2` transpose rigidity from `Sym^2` `DNN \ CP`).
   - **Brutal T1-T4 False-Bedrock Sieve:**
     - **T1 (Selection-Bias / Tool-Artifact):** What is forced merely by 3D trace-one PSD geometry vs what is genuinely nontrivial (`k=3` permanent CP vs `k_dd=73/120`, intermediate "neither" interval on the rational path inside `DNN \ CP`).
     - **T2 (Basis / Metric / Representation Swap):** What survives orthogonal/projective/$\mathbb{F}_p$ swaps vs what fails (vertex-basis non-invariance of entrywise `G o G`, softmax `-1/48` non-polynomiality).
     - **T3 (Dual / Quotient / Inversion Flip):** Primal compression vs dual copositive separation, and why `Alt^2` transpose rigidity is algebraically distinct from `DNN \ CP`.
     - **T4 (True-Bedrock Certificate):** Reproducibility section referencing `verify_why_peel_hadamard_mechanism.py` (`e014ce911503...`, 17 tamper checks, 15 distinct reasons).
3. Replace any internal ID (`SOP-27`, `LPI-*`, `KG-*`, `Cluster *`) in `ASTRA_WHY_PEEL_BEDROCK.md` with clean mathematical headings (e.g. `## Verdict`) and run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py` on BOTH `ASTRA_WHY_PEEL_BEDROCK.md` and `verify_why_peel_hadamard_mechanism.py` until both report `ok=True` (0 dashes, 0 host paths, 0 internal IDs, 0 private names).
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi292_hadamard_why_peel/RECEIPT_ASTRA_WHY_PEEL.md` (STRICTLY <= 22 lines) with:
   - Exact bedrock verdict (1-2 lines)
   - Key new verified theorems (`k=3` permanent CP vs `73/120`, rational path with "neither" gap `(2,3)/10^10` to `(1/400, 1/390)`, `N=3` swap `351 > 271`, softmax cubic `-1/48`)
   - T1-T4 verdict summary
   - R4 stdout SHA-256 (`e014ce911503...`), tamper count (`17/15`), hygiene `ok=True`
   - SHA-256 of `ASTRA_WHY_PEEL_BEDROCK.md` and `verify_why_peel_hadamard_mechanism.py`
