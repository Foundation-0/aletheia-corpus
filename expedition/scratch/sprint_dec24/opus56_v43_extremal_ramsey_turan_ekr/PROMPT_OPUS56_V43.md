You are working in a pure-mathematics Lean 4.37.1 formalization and exact-certificate workspace.

MISSION (`OPUS56_V43` — Exact Extremal Graph Theory, Turán's Theorem, Kővári–Sós–Turán $C_4$-Free Bound, Ramsey's Theorem & Exact $R(3,3)=6, R(3,4)=9, R(3,5)=14, R(4,4)=18$ via Paley $P_{17}$, Schur's Theorem, Erdős–Ko–Rado, and Exact Certificate Kernel):
Build a self-contained, `Init`-only Lean 4.37.1 + zero-dependency stdlib Python study in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v43_extremal_ramsey_turan_ekr/deliverable/`
designed to ship cleanly into `[REDACTED_SECRET:private_org_ref]` under `studies/extremal-ramsey-turan-ekr/`.

STRICT ENGINEERING & VERIFICATION REQUIREMENTS:
1. Toolchain & Axioms:
   - Lean toolchain strictly `leanprover/lean4:v4.37.1` (`Init`-only library, ZERO Mathlib, ZERO external Lean dependencies; `AxiomAudit.lean` may import `Lean` solely for reflection auditing while `ExtremalRamsey` itself imports nothing outside `Init`).
   - ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO `unsafe`, ZERO `implemented_by`, ZERO `extern`.
   - Use ONLY standard axioms (`propext`, `Classical.choice`, `Quot.sound` at most; keep constructive/decidable proofs axiom-free wherever natural).
   - Must pass BOTH `lake build --wfail` (0 warnings!) AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v ExtremalRamsey` (exit code 0).
   - Include `AxiomAudit.lean` and receipt verifying exact public theorem count, axiom-free count, and `0` forbidden axioms.
   - IMPORTANT: DELETE `.lake/` completely before computing `SHA256SUMS`, so the deliverable contains ZERO `.lake/` artifacts while `lake build --wfail` reproduces cleanly from source.

2. Mathematical Scope — Five Unified Pure-Math Pillars (General Theorems, NO Size Caps Unless Stated, PLUS Exact Minimal Extremal Witnesses & Obstructions!):
   - **Pillar 1 — Mantel's Theorem, Turán's Theorem (ALL $r, n$) & Exact Turán Graph Sharpness:**
     * Formalize finite simple graphs on `Fin n` (irreflexive, symmetric, decidable adjacency) with exact edge count `e(G)`, degree `deg(v)`, cliques `K_r`, independent sets `I_s`, and `r`-partite Turán graphs `T(n, r)`.
     * Prove **Handshaking Lemma** (`∑ deg(v) = 2 e(G)`) and **Mantel's Theorem** (`K_3`-free implies `e(G) ≤ n^2 / 4`, with exact equality achieved by `K_{⌊n/2⌋, ⌈n/2⌉}`).
     * Prove **Turán's Theorem for ALL `r ≥ 1` and ALL `n`** (via Zykov symmetrization OR induction deleting a maximum `K_r` OR probabilistic/Lagrangian double-counting): every `K_{r+1}`-free simple graph on `n` vertices satisfies `e(G) ≤ e(T(n, r))` (and `2 r · e(G) ≤ (r - 1) n^2` in exact integer form!), AND prove `T(n, r)` is `K_{r+1}`-free and achieves the exact bound `e(T(n, r))` for every `n, r ≥ 1`!
     * Prove exact **Turán Super-Saturation / Threshold Sharpness**: adding ANY single non-edge to `T(n, r)` (`n > r`) immediately creates a `K_{r+1}`!
   - **Pillar 2 — Kővári–Sós–Turán $C_4$-Free Double-Counting Bound & Exact Polarity Sharpness:**
     * Prove **Reiman / Kővári–Sós–Turán $C_4$-Free Bound** for ALL finite simple graphs `G` on `n` vertices (ZERO floats!): if `G` contains NO 4-cycle `C_4`, then `∑_v C(deg(v), 2) ≤ C(n, 2)` via cherry double-counting, and by discrete integer Cauchy–Schwarz (`n ∑ d_v^2 ≥ (∑ d_v)^2 = 4 e^2`), prove the exact integer inequality:
       `4 e(G)^2 - 2 n e(G) ≤ n^2 (n - 1)` (equivalently `e(G) (2 e(G) - n) ≤ n C(n, 2)`, carefully checking signs and small `n`!).
     * Prove **Exact Bipartite Kővári–Sós–Turán (`K_{2,2}`-free on `m × n` bipartite graph)**: `∑_{u ∈ L} C(deg(u), 2) ≤ C(n, 2)` and exact integer consequence for `e(G)`.
     * Construct explicit `C_4`-free graphs proving exact sharpness/tightness on small orders (`n = 4..8`, e.g., `C_5` at `n=5` has `e=5`, Peterson graph at `n=10` has `e=15`, AND the Heawood graph / `PG(2, 2)` bipartite Fano incidence graph on `7 + 7` vertices with `21` edges achieving exact equality `7 · C(3, 2) = 21 = C(7, 2)`!!).
   - **Pillar 3 — General Ramsey Existence Theorem, Exact Small Ramsey Numbers (up to $R(4,4) = 18$ via Paley $P_{17}$!) & Schur's Theorem:**
     * Prove **Erdős–Szekeres General Ramsey Existence & Binomial Upper Bound** for ALL `s, t ≥ 1`: every 2-coloring of edges of `K_n` with `n ≥ C(s + t - 2, s - 1)` contains either a red `K_s` or a blue `K_t`! Also prove the exact refinement: if `R(s - 1, t)` and `R(s, t - 1)` are BOTH even, then `R(s, t) ≤ R(s - 1, t) + R(s, t - 1) - 1` (parity handshaking lemma on odd-regular degree!!).
     * Prove **EXACT Ramsey Numbers (BOTH lower-bound witness graph AND upper-bound forced-clique theorem!)**:
       - **`R(3, 3) = 6`:** `C_5` is `K_3`-free and `I_3`-free (`R(3,3) > 5`), and every `6`-vertex graph has a `K_3` or `I_3`.
       - **`R(3, 4) = 9`:** the `8`-vertex cyclic circulant graph with differences `{±1, ±4}` (check carefully — verify exact differences in Lean! e.g. Wagner / circulant `C_8(1,4)` has no `K_3` and no `I_4`!) proves `R(3,4) > 8`, AND the even-even parity theorem (`R(2,4)=4`, `R(3,3)=6` both even!) gives `R(3,4) ≤ 4 + 6 - 1 = 9`!
       - **`R(3, 5) = 14`:** the `13`-vertex cyclic circulant graph with differences `{±1, ±5}` (quadratic non-residues? Check exact differences!) is `K_3`-free and `I_5`-free (`R(3,5) > 13`), AND `R(3,5) ≤ R(2,5) + R(3,4) = 5 + 9 = 14`!
       - **`R(4, 4) = 18`:** the `17`-vertex **Paley Graph `P_{17}`** (edges `(i - j) ∈ {1, 2, 4, 8, 9, 13, 15, 16} mod 17`, self-complementary quadratic residues mod 17!) is proved `K_4`-free AND `I_4`-free (`R(4,4) > 17`), AND `R(4,4) ≤ R(3,4) + R(4,3) = 9 + 9 = 18`! (All four upper bounds follow algebraically from the general theorem + parity refinement in ~5 lines each!! Zero brute-force upper-bound search needed!!)
     * Prove **Schur's Theorem (General `k`-color existence from multicolor Ramsey!)** AND exact small Schur numbers **`S(1) = 1`, `S(2) = 4`** (`{1,4}, {2,3}` sum-free on `1..4`; every 2-coloring of `1..5` has monochromatic `x + y = z`!) and **`S(3) = 13`** (explicit 3-coloring of `1..13` sum-free `{1,4,10,13}`, `{2,3,11,12}`, `{5,6,7,8,9}` proved sum-free, plus exact upper-bound certificate / proof that every 3-coloring of `1..14` has a monochromatic `x + y = z`!).
   - **Pillar 4 — Erdős–Ko–Rado Theorem (Katona's Cyclic Method for ALL $n \ge 2k$) & Exact Obstruction for $n < 2k$:**
     * Formalize `k`-element subsets of `Fin n` and intersecting families (`∀ A B ∈ F, (A ∩ B).Nonempty`).
     * Prove **Katona's Circle Lemma**: for ANY cyclic ordering of `Fin n` (`n ≥ 2k`, `k ≥ 1`), an intersecting family `F` contains at most `k` cyclic intervals of length `k`!
     * Prove **Erdős–Ko–Rado Theorem for ALL `n ≥ 2k`, `k ≥ 1`** by exact double-counting over cyclic orderings (or exact integer cross-multiplied form `|F| · n ≤ k · C(n, k)`, equivalently `|F| ≤ C(n - 1, k - 1)`, ZERO floats!), prove exact sharpness via the star family `{A | 0 ∈ A}` of size `C(n - 1, k - 1)`, AND prove the **strict boundary obstruction for `n < 2k`**: when `k ≤ n < 2k`, the complete family of ALL `C(n, k)` subsets is intersecting and strictly exceeds `C(n - 1, k - 1)` (for `n > k`)!
   - **Pillar 5 — Verified Exact Certificate Kernel + `>= 1,000` Lean Kernel == Python Exact Fault-Code Parity:**
     * Build a verified Lean certificate checker `check : CertPkg → CheckResult` with an explicit typed `FaultCode` enum covering ALL five pillars (Turán `K_{r+1}`-free / super-saturated clique witnesses, `C_4`-free & Fano-incidence equality certificates, Ramsey lower-bound avoidance graphs `C_5 / C_8 / C_13 / P_17` & forced monochromatic clique certificates, Schur sum-free coloring & monochromatic `x + y = z` certificates, Erdős–Ko–Rado intersecting-family & star-sharpness / `n < 2k` full-family certificates) with a proved soundness theorem `check_sound : check pkg = .ok → Valid pkg`!
     * Build a standalone stdlib-only Python verifier `src/verify.py` (ZERO third-party packages, ZERO bare `assert`s, ZERO float literals, ZERO shadowed nested loop variables for CodeQL cleanliness) that:
       1. Independently verifies all stored exact certificates + checks Lean kernel == Python parity INCLUDING exact fault code on **at least `1,000` random mutants + stored certificates** hitting EVERY `FaultCode` variant!
       2. Runs byte-identical across ALL 3 Python invocation modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
       3. Includes `NegativeControls.lean` (`>= 6` false Lean claims refused by Lean kernel) and tampered-package rejections in Python (`>= 6`).
     * If you discover ANY subtlety or inaccuracy in any prompt claim above (for instance exact circulant difference set for `R(3,4)=9` or `R(3,5)=14`, edge cases `k = 0` or `n = k` in EKR, or `n = 0` in KST), DO NOT fudge or weaken silently — catch it, prove the exact mathematical truth, and document every correction clearly in the report!

3. External Writing Gate (`apros` MANDATORY):
   - BEFORE writing `deliverable/README.md` or `deliverable/RESULTS.md`, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Write crisp, clear, direct technical prose in Raz's voice: ZERO em dashes (`—`), ZERO stock intros, ZERO internal IDs (`OPUS56_V43`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO model/agent names, ZERO `.log` files in `SHA256SUMS`.
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on BOTH `deliverable/README.md` and `deliverable/RESULTS.md` and achieve `0` errors / `0` warnings!

4. Deliverable Manifest & Final Report:
   - Delete `.lake/` completely before computing `SHA256SUMS` inside `deliverable/` (`sha256sum` sorted relative paths, verified via `sha256sum -c SHA256SUMS`).
   - Write a concise, exact summary report to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v43_extremal_ramsey_turan_ekr/OPUS56_V43_REPORT.md`
     covering: total public Lean theorems, axiom-free count, forbidden axiom count (`0`), `lake build --wfail` & `leanchecker --fresh` timings/exit codes, exact theorems proved across Pillars 1–5, every brief correction caught, Lean==Python mutant parity count & fault-code coverage, 3-mode Python SHA-256 parity, `SHA256SUMS` count, and `apros` gate results.
