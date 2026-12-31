# Blinded Independent Mathematical & Verification Audit: Full-Vector Glennie Bounds (`G_8`), Reusable `F_4` Reduction (`81D -> 29D`), Eigenvalue Collisions, and Jordan Associator Supremum on `J_3(O)`

You are performing a **blinded, read-only, adversarial mathematical and code audit** of the snapshot directory you are invoked in (`MANUSCRIPT.md`, `REPORT.md`, `verify_f4_glennie_reduction.py`, `mutate_f4_glennie_reduction.py`, `run_r4.py`, `R4_RECEIPT.json`, `SHA256SUMS.txt`).

## Rules & Constraints
1. **Strict Read-Only Snapshot:** Do NOT edit any file inside the snapshot directory (it is `chmod a-w`). Do NOT create `__pycache__` (`PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`). Use `/tmp` only if you need ephemeral scratch scripts, and delete them before exit.
2. **Exact Deliverable Path:** Write your complete verdict report to the exact file path specified as `--expect`:
   `$HOME/.cache/aletheia-snaps/f4_glennie_reduction_audit_verdict.md`
   (Expand `$HOME` to the actual home directory in the environment, or write directly to the exact `--expect` path.)
3. **Top-Line Verdict Format (Mandatory):** Line 1-2 of your verdict file MUST state:
   `VERDICT: PASS` (or `PASS_WITH_FIXES` or `FAIL`)
   `P0: <n> | P1: <n> | P2: <n>`
   followed immediately by a concise list/table of every finding (`P0` = mathematical error / false claim / counterexample; `P1` = missing proof step, boundary/degeneracy gap, or unproved gap in a theorem; `P2` = clarification, precision/convention note, or verification/mutation coverage weakness), with exact `file:line` pointers and concrete repairs.

## Audit Scope (Adversarial Tomography)
Verify EVERY theorem (Theorems 1–11), algebraic identity, normalization convention, boundary/degenerate stratum, orbit/stabilizer claim, and code invariant independently from first principles — do NOT rubber-stamp the manuscript or trust the bundled verifier blindly:

1. **Normalization & Independent First-Principles Oracle (`G_8`, `Q_8`, `G_9`, `[A,B,C]`):**
   - Independently build the Albert algebra `J_3(O)` from raw octonion multiplication (zero shared code with `verify_f4_glennie_reduction.py`), verify the stated `G_8` normalization (`<G_8, C> = 3 Q_8` vs doubled `6 Q_8` -> `8/81` vs `32/81`), check Controls 1 & 2, and spot-check on fresh integer/rational triples.

2. **Part 1 — Theorems 1–5 (`||G_8||^2` Factorization, `sup = 8/81`, Equality Orbits, Universal Gram-Determinant Bounds, Critical Values):**
   - **Theorem 1:** Independently verify the exact identity `||G_8||^2 = 2 Delta(a)^2 (s t v)^2 e_2(M_C M_C^*)` for `A` diagonal, `B` normal, `C` arbitrary. Check every edge case, repeated eigenvalue, zero off-diagonal, and normalization factor.
   - **Theorem 2:** Check all three sum-of-squares identities yielding `sup ||G_8||^2 = 8/81` on spin-1 triples AND the claimed direct implication `|Q_8| <= 4/27`. Check whether any boundary or degenerate case is missed.
   - **Theorem 3:** Check the equality classification: are there genuinely **exactly two `F_4`-orbits** of spin-1 triples (`Q_8 = +/- 4/27`) and a **circle of orbits** among traceless normalized triples? Watch closely for gauge-order / stabilizer / boundary-stratum gaps (e.g., can `B` or `C` degenerate while still attaining `8/81`?).
   - **Theorem 4:** Independently verify BOTH sharp universal bounds for ALL triples (not just spin-1!):
     `||G_8||^2 <= det(Gamma_2) (det(Gamma_3))^2 / 2592` and `Q_8^2 <= (det(Gamma_3))^3 / 23328`, including sharpness witnesses and degenerate rank cases.
   - **Theorem 5:** Check the classification of positive critical values on the three spheres (`2/27` — not a local maximum — and `8/81`), especially whether criticality on the full product of spheres is checked in ALL tangent directions (including non-orbit directions) and whether any degenerate critical stratum could yield another positive critical value!

3. **Part 2 — Theorem 6 (`81D -> 29D` `F_4` Reduction on Every Stratum):**
   - Check the claimed bijective Gram/determinant quotient at EVERY rank/degenerate stratum and the claim that no hidden extremizers escape the 29D normal form. Verify exact monomial counts (`171` for `||G_8||^2` in transverse gauge, `34,482` for `||G_9||^2`, `243` for `16||[A,B,C]||^2`) and the negative result that `81 -> 29` does NOT factor `||G_9||^2`.

4. **Part 3 — Theorems 7–9 (Eigenvalue Collisions & Divisibility):**
   - Check the vanishing-order criteria, representation criterion, frame-only residual iff `degree = 3m`, the repeated-eigenvalue `||G_8||^2 = 8/81` with `Q_8 = 0` witness, and the `tr(A o B o C)` spin-1 vs `2/sqrt(3)` separation.

5. **Part 4 — Theorems 10–11 (`G_9` Degree-<=2 Pairings & Jordan Associator Supremum):**
   - **Theorem 10:** Verify that all pairings of `G_9` with words of degree `<= 2` are multiples of `Q_8` and verify sharp suprema `8/9` and `8/27`.
   - **Theorem 11:** Verify the sharp Jordan associator bound `||[A,B,C]||^2 <= (1/4) ||B_0||^2 (||A_0||^2 ||C_0||^2 - <A_0, C_0>^2)` (`= 2` on spin-1 triples), its equality classification (circle of orbits with stabilizer `Spin(7)`), and test with an independent randomized/numerical search for any counterexample!

6. **Independent Code, R4, AST & Mutation Audit:**
   - Run with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`:
     - `sha256sum -c SHA256SUMS.txt` (before AND after audit)
     - `python3 -I -B run_r4.py --check`
     - Direct 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`) of `verify_f4_glennie_reduction.py` and `mutate_f4_glennie_reduction.py`
   - AST-check zero bare `assert`s, zero float/complex literals or true division in proof arithmetic, and test fresh adversarial mutations of `verify_f4_glennie_reduction.py` (in `/tmp`, delete before exit) to check for any untested verification gaps.
   - Audit novelty/scope claims (`N0`/`N1`/`N2_provisional`) and flag any missing literature caveats or unproved connecting claims.
