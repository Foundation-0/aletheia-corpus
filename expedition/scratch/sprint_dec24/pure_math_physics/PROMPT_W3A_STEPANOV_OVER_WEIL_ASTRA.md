You are a Frontier Pure Mathematics & Lean 4.37.1 Formalization Specialist (Aletheia Method Laws 1-5).
Mission: Build a verified, non-vacuous standalone Lean 4.37.1 theorem engine (`StepanovOverWeilEngine.lean`) + dual independent R4 exact Python verifiers + concise monograph (`STEPANOV_OVER_WEIL_MONOGRAPH.md`) formalizing the **Stepanov-over-Weil Core Mechanism**: why global auxiliary-polynomial / jet-vanishing coupling (Stepanov's method) breaks through where prime-diagonal Weil/Fredholm factorisations stall, and proving concrete classical & structural theorems completely inside Lean 4.37.1's kernel.

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_stepanov_over_weil_astra/`
Create the directory first if needed.

CRITICAL TOOLING & RESOURCE SAFETY RULES:
1. **NEVER run `leanchecker --help`!** In Lean 4.37.1, `leanchecker --help` triggers a runaway 18+ GiB memory leak. Always invoke `lean -o` and `leanchecker --fresh <Module>` directly, wrapped with:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- ...`
2. Target completion well within 15 minutes (`~900s`) so `SHA256SUMS.txt` and `W3A_RECEIPT.md` are cleanly sealed before the 1200s limit.
3. **Standalone Lean 4.37.1 ONLY (`import Init` or `import Std` ONLY, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`, zero compiler warnings).**
   - Verify BOTH `[REDACTED_SECRET:unix_home_path]/.elan/bin/lean -o /tmp/w3a_lean/StepanovOverWeilEngine.olean StepanovOverWeilEngine.lean` AND `LEAN_PATH=/tmp/w3a_lean [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh StepanovOverWeilEngine` return `RC=0` with `0` warnings/errors, print `#print axioms` for key theorems confirming only standard axioms (`propext`, `Classical.choice`, `Quot.sound` or axiom-free), and clean up `/tmp/w3a_lean`.
4. **Zero-Shared-Code Dual Exact Python Verifiers (R4 3-mode parity):**
   - `verify_stepanov_over_weil.py` and `verify_stepanov_over_weil_independent.py` (stdlib `int`/`fractions.Fraction` ONLY, zero floats, zero bare `assert` statements — raise explicit `SystemExit` on failure).
   - Must return `RC=0` with byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error`, AND include planted negative controls / falsifiers that MUST be caught!

REQUIRED MATHEMATICAL CONTENT (NON-VACUOUS, EXACT KERNEL PROOFS — NO TOY STUBS!):
Reference existing local work cleanly (read only small targeted slices if needed):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi476_stepanov_shtuka_skolem_motives/StepanovShtukaSkolemMotivesBridge.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/HerbertBSDBenchmarkE5.lean`

Prove ALL FOUR pillars in `StepanovOverWeilEngine.lean`:
1. **Pillar I — Exact Siegel-Pigeonhole & Finite-Field Linear Kernel Existence (Zero-Shared-Code Auxiliary Construction):**
   - Prove over any finite field `ZMod p` (or exact `Nat`/`Int` mod prime `p`) or exact `Rat` linear system: whenever an auxiliary polynomial space has `M` free coefficients and imposes `N < M` homogeneous linear vanishing constraints (`A x = 0` over `Rat` via exact row-echelon/Gaussian elimination certificate or finite-field counting `p^M > p^N`), there exists a **nonzero** auxiliary polynomial `P != 0` satisfying all `N` constraints simultaneously.
   - Prove the exact **Multiplicity-vs-Degree Ceiling**: for a nonzero polynomial `F` of degree `d` over a field (formalised cleanly via exact polynomial arithmetic over `Rat` or `ZMod p` with `Fact (Nat.Prime p)` / explicit `Nat.Prime p`), if `F` vanishes to order `>= m_i` at distinct points `x_1, ..., x_k` (using exact formal Taylor/Hasse shift `F(X + a)` divisibility by `X^{m_i}`!), then `sum m_i <= d`. Prove explicit non-triviality/non-vanishing lemmas (`F != 0` from a witness monomial or degree separation `deg(g_i) < p` in Stepanov's `F(X) = sum g_i(X) X^{i p}` trick!).
2. **Pillar II — Exact Mason-Stothers Polynomial `abc` Theorem (The Function-Field Prototype of Stepanov/Wronskian Jet Vanishing!):**
   - Formalize exact univariate polynomials over `Rat` (`List Rat` normalized or `RatPoly` with exact `add`, `mul`, `deriv`, `deg`, `dvd`, `radical_deg` via `gcd(P, P')`!).
   - Prove the exact **Wronskian Identity & Derivative-Divisibility Lemma**: for `A + B = C` with `gcd(A, B) = 1` and not all constant, the Wronskian `W = A * B' - A' * B` satisfies `W = A * C' - A' * C = C * B' - C' * B`, `W != 0` (unless `A' = B' = C' = 0`, impossible over char 0 for non-constant `A, B, C`), AND every repeated factor divides `gcd(P, P')`, yielding the exact **Mason-Stothers Theorem**:
     `max(deg A, deg B, deg C) <= deg(rad(A * B * C)) - 1` (equivalently `deg C + deg(gcd(A,A')) + deg(gcd(B,B')) + deg(gcd(C,C')) <= deg A + deg B + deg C - 1`, or exact multiplicity-sum form over any finite root set + exact `gcd(P, P')` degree form in char 0!).
   - Verify concrete sharp examples (`t^n + 1 = (t^n + 1)` vs Fermat `A^n + B^n = C^n` impossibility for `n >= 3` non-constant coprime polynomials — prove **Polynomial Fermat's Last Theorem for `n >= 3`** directly as a corollary of Mason-Stothers in Lean's kernel!!).
3. **Pillar III — Exact Stepanov Point-Count Certificate on Concrete Elliptic & Hyperelliptic Curves over `F_p`:**
   - Implement exact Stepanov auxiliary polynomial construction `F(X) = sum_{i,j} c_{ij} X^i (X^p)^j` (or hyperelliptic `y^2 = f(X)` over `F_p`) with concrete kernel-checked certificates for multiple explicit primes `p` (e.g. `p = 5, 7, 11, 13, 17, 19, 23` and `E_5: y^2 = x^3 - 25x` mod `p` connecting directly to Herbert's benchmark!), proving both:
     - Exact non-vanishing of the Stepanov polynomial via Frobenius degree separation, AND
     - Exact Hasse-Weil upper/lower point-count bracket `| #E(F_p) - (p + 1) | <= 2 * sqrt(p)` (squared integer form `(#E(F_p) - (p + 1))^2 <= 4 * p`) on concrete curves, plus the general algebraic implication: any valid Stepanov auxiliary certificate `(d, m, S)` with `F != 0`, `deg F <= d`, vanishing to order `>= m` on `S` enforces `|S| * m <= d`.
4. **Pillar IV — Exact Stepanov-vs-Diagonal-Weil Separation Theorem (Unifying `LPI-475` Herbert §9 + `LPI-476` + `definition#73/#75`):**
   - Formalize the exact bare-operator obstruction showing WHY **prime-diagonal / single-site decoupled operators** cannot enforce a global vanishing/coercivity constraint across coupled sites (any block-diagonal family `diag(A_1, ..., A_k)` with positive local spectral floor `>= c > 0` has global spectrum bounded below by `c`, so adding more independent sites can NEVER produce a global zero or cancel local positive defects; and changing a single diagonal entry leaves all other sites invariant).
   - Contrast with the **Stepanov Global-Coupling Operator** (finite-rank Vandermonde/Hasse-jet evaluation map `Ev_S : V_d -> k^{|S| * m}`): every evaluation site couples through the SAME ambient coefficient vector `c in V_d`, so `dim V_d > |S| * m` forces a single nonzero global section `F in ker(Ev_S)` whose degree `d` simultaneously bounds ALL sites `sum_{x in S} ord_x(F) <= d`.
   - Prove the exact structural bridge into `P1 + P2 + P4` (`definition#73` coercivity defect: `global_defect <= degree_budget - multiplicity_yield`, trapping/contradiction whenever `multiplicity_yield > degree_budget`!) AND include explicit honest scope boundaries (distinguishing proved char-0 polynomial `abc` / finite-field Stepanov certificates / bare-operator coupling separation from open unconditional integer `abc`, general `GL_n` motivic RH, or unconditional effective Subspace over number fields).

DELIVERABLES (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_stepanov_over_weil_astra/`):
1. `StepanovOverWeilEngine.lean` (clean, self-contained, zero `/home/` paths, zero internal IDs, zero model/vendor names, zero em/en dashes — publication-ready!).
2. `verify_stepanov_over_weil.py` & `verify_stepanov_over_weil_independent.py` (dual zero-shared-code exact Python verifiers, 3-mode R4 parity, planted mutant/negative-control kills).
3. `STEPANOV_OVER_WEIL_MONOGRAPH.md` (crisp, rigorous British-English analysis: exact theorem table, Mason-Stothers -> Polynomial FLT proof map, Stepanov vs Diagonal-Weil obstruction contrast, connection to `P1+P2+P4` and `E_5`, honest scope boundary).
4. `W3A_RECEIPT.md` (verbatim `lean -o` + `leanchecker --fresh` RC=0 streams, `#print axioms` inventory, 3-mode Python R4 byte-identical digests, negative control results).
5. `SHA256SUMS.txt` covering all deliverables above (`sha256sum -c SHA256SUMS.txt` PASS).
