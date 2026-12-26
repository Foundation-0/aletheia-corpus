# Task: Pure-Init Lean 4.36.0 Formalization + PR to Foundation-0/math0 — Tropical Totally Nonnegative Dominant Cancellation & LGV Bottleneck Gap

You are executing a clean **`V0` 1-pass deterministic ship** to **`Foundation-0/math0`** (branch `feat/tropical-tn-cancellation`, folder `projects/tropical-tn-cancellation/`).

## Verified Ground Truth Already on Disk
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p671_tropical_tn_cancellation/verify_p671_tropical_tn.py` (100/100 exact-Z/Q checks PASS, 0 floats, 0 bare asserts)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p671_tropical_tn_cancellation/P671_TROPICAL_TN_CERT.json` (SHA-256 `fe2fd16b952a021155b0c73df34dca0a06060e7703fb471c3d8f9fc7a4668c2f`, bit-identical across `3x -I`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p671_tropical_tn_cancellation/FINDINGS.md`

## Exact Deliverables (Zero Mathlib, Pure-Init Lean 4.36.0, `#print axioms []`, `leanchecker --fresh RC=0`)
1. **Fresh Repo Clone:**
   - Clone `https://github.com/Foundation-0/math0` (`--depth 1`) into `/tmp/math0_p671_tropical_tn_v0`, checkout new branch `feat/tropical-tn-cancellation`, and create `projects/tropical-tn-cancellation/`.
   - Inspect existing `projects/` folders (or recent PR style in `math0`) for consistent structure: `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`), `lean/lakefile.lean`, `lean/TropicalTNCancellation.lean`, `verify_tropical_tn_cancellation.py`, `TROPICAL_TN_CANCELLATION_CERT.json`, `README.md`.
2. **Clean Python Verifier & Certificate (`audit-check` 0 failures!):**
   - Copy & clean `verify_p671_tropical_tn.py` -> `projects/tropical-tn-cancellation/verify_tropical_tn_cancellation.py`, **removing ANY hardcoded `[REDACTED_SECRET:unix_home_path]` path** (write `TROPICAL_TN_CANCELLATION_CERT.json` relative to `Path(__file__).resolve().parent`!) and **removing ALL internal IDs** (`P671`, `SOP-*`, `Track S*`, `LPI-*`, `EXP-*`, etc.).
   - Re-run `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) inside `projects/tropical-tn-cancellation/` and confirm bit-identical SHA-256 of `TROPICAL_TN_CANCELLATION_CERT.json` with `"all_checks_passed": true`.
3. **Pure-Init Lean 4.36.0 Formalization (`projects/tropical-tn-cancellation/lean/TropicalTNCancellation.lean`):**
   - **STRICT RULES:** Pure `Init` ONLY (`import` nothing outside Lean 4.36.0 `Init`), **ZERO `sorry`**, **ZERO `native_decide`**, **ZERO `propext` / `Classical.choice` / `Quot.sound`** — every single theorem must report `does not depend on any axioms` (`[]`) under `#print axioms`!
   - Formalize **general symbolic theorems** (not just ground `decide` checks — prove genuine universally quantified structural theorems, plus verified concrete witnesses!):
     1. **Theorem 1 — Positivity Kills Cross-Minor Cancellation (General Universally Quantified):**
        For any finite list `xs : List Int` (representing leading dominant principal-minor coefficients $\Delta_I(c)$ over $I \in I_k(A)$), if every element satisfies `0 <= x` (guaranteed for every principal minor of a totally nonnegative matrix over an ordered valued field $K$), then `xs.sum = 0 <-> ∀ x ∈ xs, x = 0` (and strictly `xs.sum > 0` whenever at least one `x ∈ xs` satisfies `0 < x`). Prove the exact signed contrast witness (`[1, -1]` has sum `0` with nonzero entries, matching our explicit $3\times 3$ non-TN lift of `[[0,0,5],[0,0,5],[5,5,10]]`!).
     2. **Theorem 2 — Exact $2\times 2$ Monge Tropical Singularity & LGV Vertex-Disjoint Bottleneck Gap (Universally Quantified over `Int`):**
        - Define `monge2 (a b c d : Int) : Prop := b + c ≤ a + d` and `tropPerm2 (a b c d : Int) : Int := max (a + d) (b + c)`.
        - Prove `monge2 a b c d -> tropPerm2 a b c d = a + d`.
        - Prove strict Monge (`b + c < a + d`) implies strict uniqueness of the diagonal matching (`a + d > b + c`), forbidding intra-minor dominant cancellation for ANY positive leading coefficients `c11 c22 > 0`.
        - For the exact bidiagonal LDU planar-network lift with edge valuations `(a, b, c, d')` where `A = [[a, a+b], [a+c, max (a+b+c) d']]` and determinant valuation `a + d'`:
          - Prove `tropPerm2 a (a+b) (a+c) (max (a+b+c) d') = a + max (a+b+c) d'`.
          - Prove the **Exact LGV Vertex-Disjoint Bottleneck Gap Identity**:
            `tropPerm2 a (a+b) (a+c) (max (a+b+c) d') - (a + d') = max 0 (a + b + c - d')`!
          - Prove this gap is strictly positive (`> 0`) **if and only if** `d' < a + b + c` (the shared vertex-1 bottleneck path strictly beats the vertex-disjoint direct path!), and `= 0` **if and only if** `a + b + c ≤ d'`!
     3. **Theorem 3 — General $3\times 3$ Strict Monge Diagonal Dominance (Universally Quantified over `Int`) & Exhaustive 16-Pattern Boundary:**
        - Define `StrictMonge3 (A : Fin 3 -> Fin 3 -> Int) : Prop` via the four elementary adjacent $2\times 2$ strict Monge inequalities:
          `A 0 1 + A 1 0 < A 0 0 + A 1 1`, `A 0 2 + A 1 1 < A 0 1 + A 1 2`, `A 1 1 + A 2 0 < A 1 0 + A 2 1`, `A 1 2 + A 2 1 < A 1 1 + A 2 2`.
        - Prove symbolically for **ALL integer $3\times 3$ matrices** satisfying `StrictMonge3 A`:
          - Every non-adjacent $2\times 2$ principal minor also satisfies strict Monge (`A 0 2 + A 2 0 < A 0 0 + A 2 2`!).
          - The identity permutation weight `A 0 0 + A 1 1 + A 2 2` **strictly exceeds all 5 non-identity permutations** in $S_3$!
          - Hence EVERY principal minor ($k = 1, 2, 3$) has strictly unique dominant permutation = identity, so for ANY positive leading coefficients, $\Delta_I(c) = \prod_{i \in I} c_{ii} > 0$ and `D_k(c) > 0` unconditionally!
        - Also prove the weak Monge version (`WeakMonge3 A` implies identity weight $\ge$ all 5 other permutations in $S_3$, AND the exact equality characterization: a $2\times 2$ principal minor ties iff its corresponding elementary Monge inequalities are tight!).
        - Certify all 16 realizable tight/strict corner patterns for $n=3$ plus the explicit $3\times 3$ signed non-TN cross-minor cancellation witness and $3\times 3$ / $4\times 4$ LDU bottleneck-gap witnesses!
   - **Serialize Lean build with `flock /tmp/lean_build.lock`** (NO `-j 1` on Lean 4.36.0!):
     ```bash
     flock /tmp/lean_build.lock bash -lc 'cd /tmp/math0_p671_tropical_tn_v0/projects/tropical-tn-cancellation/lean && lake build && lake env "$HOME/.local/bin/leanchecker" --fresh TropicalTNCancellation'
     ```
   - Verify `#print axioms` on EVERY theorem reports zero axioms (`does not depend on any axioms`).
4. **Prose (`apros` style, zero internal IDs), Audit, Push & PR:**
   - Write `projects/tropical-tn-cancellation/README.md` in crisp, grounded mathematical prose (British spelling ok, no stock AI intros, no internal IDs, no `/home/` paths, no AI/vendor/model names; cite Saeidi Dahaki & Manjegani `arXiv:2610.06887` cleanly as prior art for the pointwise Newton-polygon breakpoint criterion and clearly scope what is proved here).
   - Run `"$HOME/.local/bin/aletheia" audit-check <file> --safety-scan` on EVERY staged file (`0` failures, `0` personal path leaks, `0` secrets!).
   - Commit on `feat/tropical-tn-cancellation`, push standalone (`git push -u origin feat/tropical-tn-cancellation`), and open the PR on `Foundation-0/math0` (`gh pr create --repo Foundation-0/math0 ...`).
   - Write receipt (PR URL, commit SHA, exact theorem count, axiom check `[]`, `leanchecker --fresh RC=0`, `3x -I` SHA-256, `audit-check` result) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p671_tropical_tn_lean_pr_receipt.txt`.
