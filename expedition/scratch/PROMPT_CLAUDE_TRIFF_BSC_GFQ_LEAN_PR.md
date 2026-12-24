Formalize the verified discrete coding / Fourier-moment / MacWilliams results from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/trifference_bsc_coding/` in Pure-`Init` Lean `v4.36.0` (`[]` axioms) and open a clean PR on `Foundation-0/gfq-codes` (`feat/trifference-bsc-coding-bounds`).

IMPORTANT WORKFLOW RULES (to finish cleanly within budget):
- On Turn 1, clone `Foundation-0/gfq-codes` directly into `/tmp/gfq_triff_bsc` (`git clone --depth 1 https://github.com/Foundation-0/gfq-codes.git /tmp/gfq_triff_bsc`), create branch `feat/trifference-bsc-coding-bounds`, and inspect existing top-level directory layout (place our new folder cleanly under `studies/trifference-bsc-coding/` or matching existing convention in `gfq-codes`). Do NOT waste turns building scratch files outside `/tmp/gfq_triff_bsc`.
- Serialize EVERY `lake build` and `leanchecker` call with `flock /tmp/lean_build.lock`.
- Pure `Init` Lean `v4.36.0` ONLY (`leanprover/lean4:v4.36.0`, NO Mathlib, NO `sorry`, NO `native_decide`, NO `axiom`). EVERY `theorem` in `TrifferenceBscCoding.lean` MUST report `does not depend on any axioms` (`[]` — ZERO `propext`, `Quot.sound`, `Classical.choice`, `Lean.ofReduceBool`). Keep proofs direct and fast (use explicit `Nat`/`Int` algebraic identities, `rfl`, `decide` on small finite domains, and structural induction — avoid heavy metaprogramming unless needed).

Source oracle already verified (`1,975/1,975` checks PASS, `3x -I` SHA-256 `323f356481735c3f7bbb7c238846bcd6df2a0a7627a1313217658884cbdbe51b`, `audit-check PASS` `0` leaks):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/trifference_bsc_coding/verify_trifference_bsc_coding.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/trifference_bsc_coding/TRIFF_BSC_CODING_CERT.json`

Required Pure-`Init` Lean `v4.36.0` (`[]`-axiom) theorems in `lean/TrifferenceBscCoding.lean`:
1. **Pillar 1 — Trifference `F_2^2`-Subspace Quadruple Kernel & Tetracode 4th-Moment Bound:**
   - Define `F_2^2` embedding `{0,1,2} -> {(0,0),(1,0),(0,1)}`, XOR, inner product, and quadruple kernel `Phi_t(a,b,c,d)`.
   - Prove for ALL `(a,b,c,d) in {0,1,2}^4` (`81/81` quadruples): `a ^^^ b ^^^ c ^^^ d = 0` iff `(a,b,c,d)` is paired (even symbol multiplicities), and NEVER when 3 distinct symbols appear (`0 ^^^ 1 ^^^ 2 = 3 not in {0,1,2}`).
   - Define the ternary tetracode `[4,2,3]_3` (`M = 9`) and prove by kernel-checked `decide` (`[]` axioms):
     * It is **trifferent** across all `84` triples of distinct codewords;
     * Exact weight/distance distribution `A_0 = 1, A_3 = 8` (MDS minimum distance 3);
     * Exact closed-form 4th-moment polynomial matches `F_tetra(t) = 6561 + 972 t + 54 t^2 + 28332 t^3 + 21681 t^4` at rational sample points and gives `F_tetra(1/3) = 8208 <= 36864` (`ratio = 57/256`).
   - **UNIVERSAL `Nat` / rational theorem (for ALL `p q : Nat` with `p <= q`, representing ANY rational `t = p/q in [0, 1]`):**
     Prove `F_tetra(p/q) <= 9 * (2 + 2*(p/q))^4 * 81` (denominator-cleared exact `Nat` inequality!) using the exact positive remainder decomposition:
     `729 * (2*q + 2*p)^4 = (6561*q^4 + 972*p*q^3 + 54*p^2*q^2 + 28332*p^3*q + 21681*p^4) + (5103*q^4 + 45684*p*q^3 + 69930*p^2*q^2 + 8307*p^3*q + 10017*p^3*(q - p))`!
   - **Non-trifferent sharpness / falsifier theorem:** For full `{0,1,2}^4` at `t = 1/3`, prove `82^4 > 9 * (8/3)^4 * 81^2` (integer cleared form: `82^4 * 81 > 9 * 8^4 * 81^2`, i.e., `45212176 > 2985984`), proving trifference is structurally necessary!
   - Also prove `n = 1` exact moment `81 + 3*t` and `82 <= 216` at `t = 1/3`.

2. **Pillar 2 — Universal Pythagorean-Rational BSC Pair-Energy & Subcritical Threshold Theorems:**
   - Parametrize exact rational BSC crossover `p = u^2 / (u^2 + v^2)`, `1 - p = v^2 / (u^2 + v^2)`, `Z = 2*u*v / (u^2 + v^2)` for `u v : Nat` (`0 < u <= v`).
   - **Universal `R_3` exact Bhattacharyya bound (for ALL `u v : Nat` with `u <= v`):**
     Prove `3*u^4*v^2 + u^6 <= 8*u^3*v^3` (and strict `<` for `0 < u <= v`) via the exact positive identity `8*u^3*v^3 = (3*u^4*v^2 + u^6) + u^3 * ((v - u)*(8*v^2 + 5*u*v + 5*u^2) + 4*u^3)`!
   - **Universal `R_3` subcritical `1/sqrt(3)` pair-energy bound (for ALL `u v : Nat` with `u <= v`):**
     Prove `3 * (3*u^4*v^2 + u^6)^2 <= (8*u^3*v^3)^2` universally!
   - **Subcritical sharpness separation on `R_5`:**
     * Prove `R_5` passes subcritical `5 * P_e(R_5)^2 <= (Z^5)^2` at `(u, v) = (1, 2)` (`5 * (10*1*16 + 5*1*4 + 1)^2 = 163805 <= 1048576 = 32^2 * 32^2`), AND
     * Prove `R_5` FAILS at the critical point `u = v = 1` (`p = 1/2`: `5 * 16^2 = 1280 > 1024 = 32^2`), formalizing why subcriticality (`p < p^*`) is necessary for the `1/sqrt(n)` factor!
   - Concrete exact ML-error vs Bhattacharyya pair-energy inequalities (`P_e^ML <= B(C, p)`) for `R_3, R_5, R_7`, Hamming `[7,4,3]`, Simplex `[7,3,4]`, and Extended Hamming `[8,4,4]` at Pythagorean pairs `(u,v) in {(1,2),(1,3),(1,4),(2,3),(1,5)}`.

3. **Pillar 3 — Universal Exact MacWilliams Self-Dual & Dual Polynomial Identities (for ALL `x y : Int`):**
   - **Ternary Tetracode `[4,2,3]_3` Self-Dual MacWilliams Identity:**
     `(x + 2*y)^4 + 8*(x + 2*y)*(x - y)^3 = 9 * (x^4 + 8*x*y^3)` for ALL `x y : Int`!
   - **Binary Extended Hamming `[8,4,4]_2` Self-Dual MacWilliams Identity:**
     `(x + y)^8 + 14*(x + y)^4*(x - y)^4 + (x - y)^8 = 16 * (x^8 + 14*x^4*y^4 + y^8)` for ALL `x y : Int`!
   - **Binary Hamming `[7,4,3]_2` <-> Simplex `[7,3,4]_2` Dual MacWilliams Identity:**
     `(x + y)^7 + 7*(x + y)^4*(x - y)^3 + 7*(x + y)^3*(x - y)^4 + (x - y)^7 = 16 * (x^7 + 7*x^3*y^4)` for ALL `x y : Int`!
   - Plus corollary instantiating `x = u^2 + v^2`, `y = 2*u*v` to express the exact Bhattacharyya pair energy `1 + B(C, p)` as a dual weight enumerator!

Packaging, Verification & PR Ship:
1. Copy `verify_trifference_bsc_coding.py` and `TRIFF_BSC_CODING_CERT.json` into the study folder and re-run `3x -I` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) confirming `1,975/1,975` checks (`failures=0`) and identical cert SHA-256 across all 3 runs; remove any `__pycache__`.
2. Build and verify Lean under `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock lake build` (0 warnings/errors)
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh TrifferenceBscCoding` (`RC=0`)
   - Check `#print axioms` on EVERY `theorem` in `TrifferenceBscCoding.lean` via a temp file `/tmp/check_triff_axioms.lean` (then delete it!) confirming `N/N []` (`does not depend on any axioms`).
3. Write `README.md` (author: Ahraz Arifuddin — crisp, direct technical prose, no stock AI intros, no internal IDs like `EXP-`/`SOP-`/`LPI-`/`P664`/`Rank`/`Leg`, no model/CLI/vendor names, no `[REDACTED_SECRET:unix_home_path]` paths) and `SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS).
4. Run `$HOME/.local/bin/aletheia audit-check /tmp/gfq_triff_bsc/<study_dir> --safety-scan` confirming `PASS`, `leak_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`. Confirm `grep -rnE "/home/|codex|claude|gemini|mistral|qwen|EXP-|SOP-|LPI-|P664|TRACK" <study_dir>` returns 0 matches.
5. Ensure `.gitignore` excludes `.lake` and `*.olean`, commit cleanly on `feat/trifference-bsc-coding-bounds`, push with `git push -q -u origin feat/trifference-bsc-coding-bounds`, open PR on `Foundation-0/gfq-codes` (`gh pr create`), and write a concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/triff_bsc_gfq_lean_pr_receipt.txt` (PR URL, branch, commit SHA, Lean theorem count `N/N []`, `leanchecker --fresh RC=0`, Python `3x -I` checks + cert SHA-256, `SHA256SUMS PASS`, `audit-check PASS`, committed file list).
