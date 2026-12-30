# Door 21-Math — Complete Killing-Cartan Classification of Mixed-Weight Coxeter Prime Collapse (`A_n, B_n, C_n, D_n, G_2, F_4, E_6, E_7, E_8`)

**Scope:** Pure mathematics (exact-`Q`/`Z` Lie theory, root systems, Coxeter & dual Coxeter numbers, arithmetic denominator ideals for Jihao Liu `liuXiv:2612.0205 v2`).
**Execution Discipline:** CPU ONLY (`CUDA_VISIBLE_DEVICES=""`). **DO NOT run `lake` or Lean compilation** in this job (GPU benchmark is currently active; zero Lean+GPU overlap per K-06). Use exact stdlib Python (`int`, `fractions.Fraction`, `math.gcd`, `math.lcm` — ZERO floats, ZERO bare `assert`s) with R4 3/3 byte-identical verification (`-I -B`, `-I -O -B`, `-I -B -W error`, `cmp`).

## Verified Anchor (Read Targeted Sections Only)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door17_liu_exceptional_denominators/DOOR17_LIU_EXCEPTIONAL_DENOMINATORS_REPORT.md` (and its verifier script in that folder) to match the EXACT mathematical definition of the leg-excursion denominator integer `E_G(w)` / `e(G)` and the mixed-weight GCD ideal from Jihao Liu `liuXiv:2612.0205 v2` (§10-12 / Theorem 1.2 / Theorem 10.13 / Cor 10.14).

Door 17 ALREADY proved for all 5 exceptional simple groups (`G_2, F_4, E_6, E_7, E_8`):
- Over `Qbar_ell`, Theorem 1.2 imposes no restriction on `p`.
- Over `Z` / integral `Z_ell` / mod-`ell` coefficients, varying Hecke weights across the `m` legs collapses the prime support of the integral collision ideal from `P_{|Phi(G)|}` all the way down to the exact Coxeter primes `P_{h(G)}`, eliminating **92** integral primes across `G_2, F_4, E_6, E_7, E_8` (e.g., for `G_2`: `<=12 -> <=6`, removing `7, 11`, with all-tuples GCD `345,600 = 2^9 3^3 5^2`).

## Core Research Objectives (Prove General Theorem Across ALL Killing-Cartan Simple Lie Types!)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door21_killing_cartan_coxeter_collapse/`

1. **Exact Formula & Classification Across ALL Classical Families (`A_n, B_n, C_n, D_n`):**
   - Implement exact root-system & Weyl-group / coroot / height / dominant-weight generators from scratch in pure integer Python for EVERY classical family:
     - `A_n` (`n = 1..12`), `B_n` (`n = 2..10`), `C_n` (`n = 2..10`), `D_n` (`n = 4..10`), PLUS cross-check all 5 exceptionals (`G_2, F_4, E_6, E_7, E_8`).
   - Compute the EXACT fixed-weight vs. mixed-weight integral denominator / collision-ideal GCD and its exact prime support for every rank in range!
2. **Decide the Crucial Non-Simply-Laced Question: Coxeter `h(G)` vs. Dual Coxeter `h^v(G)` (and Langlands Dual `G` vs `G^v`)!**
   - For simply-laced types (`A_n, D_n, E_6, E_7, E_8`), `h(G) = h^v(G)`.
   - For non-simply-laced types (`B_n, C_n, F_4, G_2`), `h(G)` and `h^v(G)` DIFFER:
     - `G_2`: `h = 6`, `h^v = 4` (Door 17 got prime `5` surviving in `345,600 = 2^9 3^3 5^2`! Wait: check whether `5` survives for BOTH `G_2` and its Langlands dual, and why!)
     - `F_4`: `h = 12`, `h^v = 9` (does prime `11` survive or vanish? Check Door 17!)
     - `B_n`: `h = 2n`, `h^v = 2n - 1` (e.g., `B_3`: `h=6, h^v=5`; `B_4`: `h=8, h^v=7`; `B_6`: `h=12, h^v=11`!)
     - `C_n`: `h = 2n`, `h^v = n + 1` (MASSIVE gap! E.g. `C_6`: `h = 12` vs `h^v = 7` — primes `11`! `C_8`: `h = 16` vs `h^v = 9` — primes `11, 13`!)
   - **PROVE rigorously** which invariant controls the exact mixed-weight prime support (and exact `p`-adic valuation `v_p(gcd)`) across ALL simple types `A_n, B_n, C_n, D_n, G_2, F_4, E_6, E_7, E_8`: is it `h(G)`, `h^v(G)`, the highest root/coroot height `+1`, the Weyl-group order primes, the torsion primes / bad primes, or a sharp piecewise exact formula?
   - Explicitly test Langlands duality `B_n <-> C_n`: does `G` vs `G^v` produce DIFFERENT mixed-weight prime supports or identical ones?
3. **General Symbolic Proof (All Ranks `n >= 1`, Not Just Finite Tables!) + Exact `p`-Adic Valuation Theorem:**
   - Give a complete, airtight, elementary mathematical proof valid for **ALL** `n >= 1` (`A_n, B_n, C_n, D_n`) and all 5 exceptionals (`G_2, F_4, E_6, E_7, E_8`), isolating:
     - (a) Upper bound on primes dividing the all-tuples mixed-weight GCD (why every prime `p > P_max(G)` is annihilated by an explicit small witness family of weight tuples!),
     - (b) Sharp lower bound / divisibility proof (why every prime `p <= P_max(G)` truly divides EVERY admissible weight tuple's invariant, or exact exceptions if any prime `<= h(G)` drops out!),
     - (c) Exact count of eliminated primes as a function of rank `n` (asymptotic comparison: `pi(|Phi(G)|) ~ O(n^2 / log n)` vs `pi(P_max(G)) ~ O(n / log n)` — an **`O(n)`-fold asymptotic collapse** of integral collision primes!!).
4. **Pure-`Init` Lean 4.33.1 Formalization Blueprint (UNCOMPILED — Ready for Instant Door 21-Lean Strike!):**
   - Provide a crisp modular blueprint (`LEAN_PROOF_BLUEPRINT.md`) specifying the exact pure-`Init` definitions and theorem statements for `A_n, B_n, C_n, D_n, G_2, F_4, E_6, E_7, E_8` so our next Lean worker (once GPU frees up) can compile it to 0-sorry pure-`Init` Lean 4.33.1 in one clean pass.

## Deliverables (in `door21_killing_cartan_coxeter_collapse/`)
1. `verify_door21_killing_cartan_collapse.py` — exact integer/rational oracle verifying all classical families `A_1..A_12`, `B_2..B_10`, `C_2..C_10`, `D_4..D_10` and all 5 exceptionals `G_2, F_4, E_6, E_7, E_8` (with explicit witness tuples eliminating every prime above the sharp bound, and exact proof checks for surviving primes).
2. `verify.sh` — AST lint + R4 3/3 byte-identical verification (`-I -B`, `-I -O -B`, `-I -B -W error`, `cmp`) -> `verify_stdout.txt`, `verify_receipt.txt`.
3. `LEAN_PROOF_BLUEPRINT.md` — exact pure-`Init` Lean 4.33.1 theorem architecture.
4. `SHA256SUMS` covering all artifacts.
5. `DOOR21_KILLING_CARTAN_COXETER_COLLAPSE_REPORT.md` — Law-4 truth-tagged report with complete closed-form theorem across all Killing-Cartan types, `B_n <-> C_n` Langlands-duality verdict (`h` vs `h^v`), and honest novelty accounting (`N0`/`N1`/`N2`).
