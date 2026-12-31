# Frontier Pure-Mathematics & Exact-Operator Strike: Real FMM Corpus (AlphaTensor F_2 & Oblique Dyadic Z[1/2]) Mod-4 Witt-Carry Census + Blinded Proof Audit & Generalization of Budnitz's F_2 Lifting / Chiral Group-Ring Canons

## Authoritative Harvested Inputs on Disk (Read Directly!)
1. Harvest receipt & file map:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/FMM_BUDNITZ_HARVEST_RECEIPT.md`
2. Real FMM scheme corpora (already cloned locally!):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/t0_raw/fastmatrixmultiplication/` (inspect `schemes/known/alpha_tensor/factorizations_f2.npz`, `lift_schemes.py`, `src/lifting/ternary_solver.py`, and other `Z2` / `ZT` scheme files!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/t0_raw/fmm-oblique-records/` (inspect `schemes_classic_le16/*.json.gz` dyadic `Z[1/2]` record schemes!)
3. Harvested Budnitz mathematical manuscripts (converted text in `t0_raw/budnitz_pdfs/`):
   - Inspect all `.txt` files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/t0_raw/budnitz_pdfs/`, focusing especially on:
     (a) `no-binary-proper-lifting-has-algebraic-degree-two`
     (b) `one-sided-mod-two-canons`
     (c) `binary-correlation`
     (d) `thresholds-for-a-modular-intersection-bound`

## Frontier Mission (100% Exact Integer Arithmetic, Zero Floats, Zero Handwaving!)
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/astra120_fmm_real_witt_and_budnitz_audit/`.

### Part 1: Exact Mod-4 (Z/4Z) & Higher-Order Witt-Carry Census of REAL FMM Schemes!
1. **AlphaTensor & Real `F_2` FMM Corpus (`factorizations_f2.npz` + `Z2` schemes in `t0_raw/fastmatrixmultiplication/`):**
   - Load EVERY binary (`F_2`) matrix-multiplication factorization `<m, n, k>` of rank `R` present in `factorizations_f2.npz` (and any small/medium `Z2` schemes in the repo) using pure exact integer parsing (Note: `.npz` is just a standard ZIP of `.npy` binary arrays — write a tiny pure-stdlib `zipfile` + `struct` `.npy` reader so `verify_fmm_witt_budnitz.py` needs ZERO numpy/external packages and uses 100% exact `int`!).
   - For EACH real `F_2` factorization $T = \sum_{i=1}^R u_i \otimes v_i \otimes w_i \equiv M_{\langle m,n,k\rangle} \pmod 2$:
     (i) Independently verify exact mod-2 equality $T \equiv M_{\langle m,n,k\rangle} \pmod 2$,
     (ii) Compute the **EXACT fixed-target $\mathbb{Z}/4\mathbb{Z}$ relative Witt-carry lifting system** (does there exist a lift $\tilde{u}_i, \tilde{v}_i, \tilde{w}_i \in (\mathbb{Z}/4\mathbb{Z})^d$ such that $\sum_{i=1}^R \tilde{u}_i \otimes \tilde{v}_i \otimes \tilde{w}_i \equiv M_{\langle m,n,k\rangle} \pmod 4$?),
     (iii) Compute the **EXACT sign-equivalence / diagonal-gauge $\mathbb{Z}/4\mathbb{Z}$ lifting system** AND **Hensel/tangent-space defect rank** ($\dim \mathrm{coker}(\mathrm{d}T)$ over $\mathbb{F}_2$!),
     (iv) **CRUCIAL QUESTION:** For **AlphaTensor's famous `<4,4,4>` rank-47 `F_2` scheme** (and `<3,3,3>` rank-23, `<2,4,5>`, `<3,4,4>`, `<4,5,5>`, `<5,5,5>`, etc.), **DOES IT ALREADY FAIL AT $\mathbb{Z}/4\mathbb{Z}$ (NONZERO RELATIVE WITT CARRY), OR DOES IT LIFT TO $\mathbb{Z}/4\mathbb{Z}$ (AND WHAT ABOUT $\mathbb{Z}/8\mathbb{Z}$)?!** If ANY real record `F_2` scheme fails $\mathbb{Z}/4\mathbb{Z}$, extract an **explicit minimal dual detector tensor $D \in \mathbb{F}_2^{m^2 \times n^2 \times k^2}$** with $\langle D, \mathrm{Im}(\mathrm{d}T) \rangle = 0$ and $\langle D, \mathrm{carry}(T, M) \rangle = 1 \pmod 2$ — a **one-line exact algebraic certificate of non-liftability to $\mathbb{Z}$**!!
   - Also check `t0_raw/fmm-oblique-records/schemes_classic_le16/*.json.gz`: clear denominators $2^e$ on the dyadic $\mathbb{Z}[1/2]$ record schemes (`2^e T = 2^e M` over $\mathbb{Z}$), extract their exact $2$-adic valuation / leading-zero-sum cancellation mod $2$, and measure their exact $2$-adic Witt-carry structure!

### Part 2: Adversarial Pure-Math Audit & Exact-Operator Extensions of Budnitz's 4 Convergent Papers (`t0_raw/budnitz_pdfs/`)
1. **Audit every theorem/claim in the 4 harvested Budnitz papers** (`no-binary-proper-lifting-has-algebraic-degree-two`, `one-sided-mod-two-canons`, `binary-correlation`, `thresholds-for-a-modular-intersection-bound`):
   - Confirm soundness OR flag any gap/edge-case/counterexample with exact line citations!
2. **Prove & Machine-Verify at least ONE brand-new exact generalization / cross-domain theorem bridging Budnitz's operators to our exact group-ring / lifting work:**
   - **Target 2A (Chiral Group-Ring Canons `A·B ≡ J_G (mod p)` & Mod-4 / Hadamard Lifting!):**
     Budnitz characterized one-sided mod-2 canons $A \cdot B \equiv J_G \pmod 2$ in $\mathbb{F}_2[G]$ (right-not-left chiral motifs in dihedral groups!).
     - First, verify the exact smallest non-abelian chiral mod-2 canon (`|G| = 6, 8, 10, 12, 14, 16, ...`) exhaustively over ALL non-abelian groups up to order `24` (or `32`)!
     - Second, **LIFT IT:** Does a chiral one-sided mod-2 canon $A \cdot B \equiv J_G \pmod 2$ (where $A \cdot B = J_G$ in $\mathbb{F}_2[G]$ but $B \cdot A \neq J_G$ or no left-canon partner exists) admit a **mod-4 Witt-carry obstruction** when trying to lift $(A, B)$ to $\{0,1\}$ or $\{\pm 1\}$ matrices in $(\mathbb{Z}/4\mathbb{Z})[G]$ (or $\mathbb{Z}[G]$), AND **what happens over odd primes $\mathbb{F}_3[G]$** (do one-sided chiral mod-3 canons $A \cdot B \equiv J_G \pmod 3$ exist, and what is the smallest group order $|G|$)?!
   - **Target 2B (Degree-2 Proper Lifting vs Higher Degree / Odd Prime Moduli):**
     Check whether Budnitz's cyclic-ring obstruction (`no-binary-proper-lifting-has-algebraic-degree-two`) has a sharp threshold at algebraic degree `3` (explicit smallest degree-3 proper lifting or obstruction!) or odd prime power $p^k$!

## Strict Deliverables & Verification
Write inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/astra120_fmm_real_witt_and_budnitz_audit/`:
1. `ASTRA120_FMM_REAL_WITT_AND_BUDNITZ_REPORT.md` (rigorous mathematical report with full AlphaTensor/`Z2` Witt-carry table, explicit dual non-liftability detectors if found, dyadic `Z[1/2]` analysis, Budnitz 4-paper audit verdicts, and new proved chiral group-ring / lifting theorems!).
2. `verify_fmm_witt_budnitz.py` (100% stdlib exact `int` arithmetic — ZERO numpy/scipy/floats! Deterministic, fast `< 180s`, verifies every single table row, dual detector, and theorem!).
3. Run 3-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, `0B` stderr, `PYCACHE=0`).
4. Write a concise `<=26`-line receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/ASTRA120_FMM_REAL_WITT_AND_BUDNITZ_RECEIPT.md`
   summarizing the AlphaTensor `<4,4,4>` rank-47 & full `F_2` FMM mod-4 Witt-carry census (exact count liftable vs obstructed!), dyadic findings, Budnitz 4-paper audit verdicts, new proved chiral/lifting theorems, 3-mode stdout SHA-256, wall times, and `PYCACHE=0`.
