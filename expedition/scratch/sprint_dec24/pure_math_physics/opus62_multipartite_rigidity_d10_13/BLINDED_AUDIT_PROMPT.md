# Independent Adversarial Mathematical & Code Audit (Read-Only)

You are performing a strict, independent adversarial audit of a claimed pure-mathematics classification of the generic $d$-rigidity of complete multipartite graphs $K_{n_1,\dots,n_k}$ (claiming an exact closed-form rank formula for all $d, k$ whenever $n_1 \ge d+1$, universal necessity of `STAR` and `TRI`, complete computer-assisted classification `Maxwell + STAR + TRI` for all $2 \le d \le 16$, wedge self-stresses, and exact first failure dimensions $d=15, 16$ of `O + Split-Q`).

Your working directory is a read-only snapshot containing `REPORT.md`, `classify_mprig.py`, `verify_mprig.py`, `mutate_mprig.py`, `run_r4.py`, `MPRIG_DATA.json`, `R4_PARITY.json`, and `scratch/scan.cpp`.

Your job is to TRY TO BREAK THIS RESULT. Be maximally skeptical and rigorous:

1. **Hand Proofs Audit (Theorems 1, 2, 4, Reduction Lemmas, Lemma E):**
   - Check every logical step of Theorem 1 (especially the claim that generic points impose independent conditions on block-diagonal quadrics in Step 4 and Step 5 — is there ANY hidden degeneracy or edge case where $n_1$, $q$, or $n_j$ breaks the rank count?). Test Theorem 1 independently against small & boundary cases (including $q = d$, $q = d+1$, $n_1 = d+1$, equal parts, singletons).
   - Check Theorem 2 (`STAR` and `TRI` necessity — does `TRI` genuinely use Carlini-Catalisano-Geramita without any missing exceptional case, or could three subspaces have an unexpected intersection dimension?).
   - Check the Contraction Lemma (is setting $g$ removed vertices to the same Gale vector $e$ actually valid generically without creating unintended dependencies in the projected Gale matrix, and is $\sum_{i \in I}(n_i-1) \le m$ sufficient to force all $c_v = 0$?).
   - Check Lemma E (finiteness & completeness of the search space: is $N \le 4d+4$ airtight? Could a valid base or violator slip past the enumeration bounds in `classify_mprig.py` or `verify_mprig.py`, especially for $d=11..16$ where brute force over all window tuples is NOT run in `verify_mprig.py`?).
   - Check Theorem 4 (wedge self-stresses: are they genuinely equilibrium self-stresses at EVERY placement, and do they genuinely span the claimed dimensions for $K_{11,7,6}$ in $\mathbb{R}^{10}$ and $K_{17,8,6,5}$ in $\mathbb{R}^{16}$?).

2. **Independent Code & Arithmetic Execution (Zero Shared Trust):**
   - Inspect `classify_mprig.py`, `verify_mprig.py`, and `mutate_mprig.py` for subtle bugs, tautologies, shared assumptions, modular false positives (e.g., prime luck), or skipped edge cases.
   - Run independent read-only checks (writing nothing to the read-only snapshot — use `/tmp` if you need scratch files, and delete them before finishing) verifying:
     (a) `python3 -I -B verify_mprig.py --only S1,S2,S3,S4,S7,S8,S9 --dmax 13` (or full `verify_mprig.py` if time allows — keep total runtime well within budget),
     (b) an independent from-scratch exact rational/modular rigidity-matrix rank check written by YOU (zero shared code) on the headline boundary/exception graphs: $K_{11,7,6}$ in $\mathbb{R}^{10}$, $K_{17,7,4,4,2}$ in $\mathbb{R}^{15}$, $K_{17,8,6,5}$ in $\mathbb{R}^{16}$, $K_{20,9,5,5}$ in $\mathbb{R}^{16}$, plus at least 5 rigid base tuples from `MPRIG_DATA.json` and 5 boundary cases of Theorem 1,
     (c) an independent verification of Lemma E's enumeration completeness at $d=11, 12$ (checking whether any tuple violating `Maxwell + STAR + TRI` or any minimal base could be missed by `violating()` or `find_bases()`).

3. **Novelty & Scope Integrity:**
   - Verify whether any claim overreaches what is actually proved (e.g., $d \ge 17$, partial modular vs exact rational certification for $d = 14..16$, `STAR`/`TRI` vs literature).

4. **Output Format (Mandatory):**
   Conclude your final response with a crisp structured verdict containing:
   - `VERDICT: PASS` | `PASS_WITH_FIXES` | `FAIL`
   - `BLOCKERS:` (list every mathematical gap, soundness bug, or unproved overclaim; write `NONE` only if zero blockers exist)
   - `WARNINGS:` (minor/presentation/scope caveats)
   - `INDEPENDENT_CHECKS:` (exact numerical/rank results from your own zero-shared-code checks)
   - `SUMMARY:` (concise assessment of whether Theorems 1–4 and the $d \le 16$ classification stand up under adversarial attack).
