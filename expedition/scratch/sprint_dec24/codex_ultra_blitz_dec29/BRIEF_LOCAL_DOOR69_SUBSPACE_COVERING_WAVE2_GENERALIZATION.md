# Door 69 — Parametric Family Generalization of Conditional-Deficit Subspace Bounds `A_q(n, d; k)` & Extended-Parity Disjoint-Support Covering LP Duals `K_2(n, R)` / `K_3(n, R)` + Pure-`Init` Lean 4 `SubspaceCoveringBounds.lean`

**Environment & Rules:**
- **CPU-ONLY!** ZERO GPU usage (`CUDA_VISIBLE_DEVICES=""`). Do NOT invoke `lake build` or `leanchecker` here (write `SubspaceCoveringBounds.lean` cleanly as pure-`Init` Lean `v4.37.1` `uncompiled_source` for our dedicated `--pool lean` compiler worker).
- **Zero-Float-Trust Exact Integer & Rational Arithmetic (Law 3):** Every conditional-deficit variance bound, cubic uncovered-projective-line inequality, Johnson/recurrence propagation step, disjoint-support excess cut, and Krawtchouk LP dual certificate MUST be verified in exact `int` / `fractions.Fraction` arithmetic with **ZERO floating-point trust**!
- **Read-Only Reference to Wave 1 (`Door 60`):** Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door60_subspace_covering_codes/search/subspace_proofs.md` and `lower.md` (read-only! Do NOT modify anything in `door60_subspace_covering_codes/`!) to build directly on BOTH new analytical proof engines that just produced 4 `N1` records ($A_3(10,6;4) \le 558,731$, $A_4(10,6;4) \le 17,110,259$, $A_5(10,6;4) \le 246,503,728$, $K_2(27,2) \ge 380,673$).
- **Live Literature Freshness & Honest Novelty Accounting (Law 4):** Compare against ALL strongest published comparators — Heinlein–Kiermaier–Kurz–Wassermann (`HKKW`, `arXiv:1601.02864`), Kiermaier–Kurz (`arXiv:1707.00650`), Kurz's 2019–2025 subspace-code surveys (e.g. `arXiv:1912.06254`, `arXiv:2112.11763`, `arXiv:2204.06041`, `subspacecodes.uni-bayreuth.de` if reachable), and Kéri's Tables (`old.sztaki.hu/~keri/codes/`) + Östergård / Gijswijt / Schrijver / van Wee covering-code bounds. Label strictly: `N1` ONLY for parameters NOT already cut in `Door 60` that strictly improve the best published comparator (or strictly tighten a `Door 60` bound further!), `N0` for reproductions/ties, `OBSTRUCTION` for proved tightness limits of the proof engine.
- **R4 Parity & Negative Mutation Suite:** Every Python verifier must pass `-I -B`, `-I -O -B`, and `-I -B -W error` with `0` bare `assert`s and a negative mutation suite proving every tampered rational dual or variance certificate fails.

---

## Mission: Turn Wave 1's Two Analytical Discoveries Into Massive Parametric Family Sweeps + Lean 4 Proofs!

### Pillar A — Parametric Generalization of the $q$-ary Conditional-Deficit Variance + Cubic Uncovered-Line Theorem for $A_q(n, 2k-2; k)$ & $A_q(n, d; k)$
1. **Parametric Sweep Beyond $(q \in \{3,4,5\}, n=10, d=6, k=4)$:**
   - Systematically generalize the conditional-deficit hyperplane variance + cubic uncovered-line inequality (AND test stronger **higher-moment / pairwise-hole-graph / double-counting-on-planes** refinements!) across:
     - **$k = 4, d = 6$:** $n = 10$ for $q \in \{7, 8, 9, 11, 13, 16\}$ (general symbolic polynomial theorem in $q$? Check whether there is a **CLOSED-FORM SYMBOLIC THEOREM FOR ALL PRIME POWERS $q \ge 3$** proving $A_q(10, 6; 4) \le \text{explicit rational/polynomial formula in } q$ strictly beating Kiermaier–Kurz for EVERY prime power $q \ge 3$!!), AND $n \in \{11, 12, 13, 14, 15, 16\}$ via exact Johnson-type + conditional-deficit recursion!
     - **$k = 3, d = 4$:** $n \in \{8, 9, 10, 11, 12, 13, 14\}$, $q \in \{2, 3, 4, 5, 7, 8, 9\}$ (especially $A_q(n, 4; 3)$ where $n \equiv 2 \pmod 3$ or $n \equiv 1 \pmod 3$, e.g. $A_q(8,4;3), A_q(11,4;3), A_q(14,4;3)$ — compare carefully against Kurz's exact $q$-divisible-set / vector-space-partition theorems!).
     - **$k = 5, d = 8$ and $k = 6, d = 10$:** $n = 2k + 2$ (e.g., **$A_q(12, 8; 5)$** and **$A_q(14, 10; 6)$** — the exact higher-$k$ analogues of $(10, 6; 4)$!!), plus $n = 2k+1, 2k+3, 2k+4$ across $q \in \{2, 3, 4, 5, 7, 8, 9\}$!
     - **Johnson-Recursion Propagation:** Every single new base improvement on $A_q(n_0, d; k_0)$ automatically propagates upward via the exact Johnson inequality $A_q(n, d; k) \le \left\lfloor \frac{[n]_q}{[k]_q} A_q(n-1, d; k-1) \right\rfloor$ (and $q$-divisible remainder tightening!) to higher $(n, k)$! Compute EVERY cascaded improvement rigorously in exact integer arithmetic!
2. **Closed-Form Infinite-Family Theorem Hunt (`HEADLINE PRIZE`):**
   - Check whether the `Door 60` $q \in \{3, 4, 5\}$ proof for $A_q(10, 6; 4)$ lifts to a **UNIVERSAL SYMBOLIC THEOREM FOR ALL $q \ge 3$** (and/or ALL $k \ge 4, n = 2k+2, d = 2k-2$!) proved by exact symbolic polynomial positivity in $\mathbb{Q}[q]$! If so, that proves an **INFINITE FAMILY OF NEW WORLD-RECORD SUBSPACE CODE BOUNDS** in one stroke — and we can formalize that exact infinite-family theorem in pure-`Init` Lean 4!

### Pillar B — Parametric Generalization of Extended-Parity Disjoint-Support + Krawtchouk LP Duals for Covering Codes $K_2(n, R)$ & Ternary / $q$-ary Covering Codes $K_3(n, R)$
1. **Binary Covering Codes $K_2(n, R)$ (`R = 2, 3, 4`, `n = 14..38`):**
   - Generalize `Door 60`'s even-parity extension + disjoint size-2/size-4/size-6 support counting inequality + van Wee excess cuts + exact-rational Krawtchouk LP dual engine (`highs`/`scipy` solve -> exact rational dual reconstruction -> 100% exact `Fraction` verification!) across:
     - $R = 2$, $n \in [17, 36]$ (checking if $K_2(27, 2)$ can be pushed even further beyond `380,673`, AND hunting strict `N1` lower-bound cuts across $n = 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33$!).
     - $R = 3$, $n \in [14, 33]$ (many huge open gaps in Kéri's Tables for radius-3 covering codes!).
     - $R = 4$, $n \in [16, 33]$!
2. **Ternary Football-Pool & $q$-ary Covering Codes $K_3(n, R)$ (`R = 1, 2, 3`, `n = 6..18`) & $K_4(n, R)$:**
   - Formulate the exact $q$-ary generalization of the disjoint-support + excess-counting + ternary Krawtchouk LP dual (including exact ternary Football Pool $K_3(n, 1)$ for $n = 6, 7, 8, 9, 10, 11, 12, 13, 14$ and $K_3(n, 2), K_3(n, 3)$!), comparing tightly against Kéri's live ternary tables (`3_tables.pdf` / Östergård–Kéri–Gijswijt records)!
   - Also check whether constructive local-search/amalgamation/group-orbit upper bounds improve any open binary or ternary covering-code upper bound $K_q(n, R)$!

### Pillar C — Pure-`Init` Lean 4 Kernel (`SubspaceCoveringBounds.lean`, `uncompiled_source`)
Write a clean, self-contained pure-`Init` Lean 4 (`v4.37.1`, `import Init` only, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`) module `SubspaceCoveringBounds.lean` proving:
1. Exact **Conditional-Deficit Variance Inequality & Cubic Uncovered-Line Algebraic Bound** (ideally the **infinite-family symbolic theorem** over all $q \ge 3$ proved directly by polynomial non-negativity in `Int`/`Nat` — plus explicit exact corollaries for $q = 3, 4, 5, 7, 8, 9$!).
2. Exact **Johnson Subspace Recursion Inequality** ($[k]_q \cdot A_q(n, d; k) \le [n]_q \cdot A_q(n-1, d; k-1)$).
3. Exact **Extended-Parity Disjoint-Support Inequality & Rational Dual Certificate Verifier** proving $K_2(27, 2) \ge 380,673$ (plus any new Wave 2 `N1` covering bounds!) in pure `Init` Lean 4!
*(Leave `SubspaceCoveringBounds.lean` syntactically pristine as `uncompiled_source` — do NOT run `lake` here!)*

---

## Deliverables (write ALL inside current working directory)
1. `DOOR69_SUBSPACE_COVERING_WAVE2_REPORT.md` — concise, rigorous report with full summary of every new `N1` bound (including any infinite-family symbolic theorem!), exact comparator citations, cascade tables, `N0`/`N1`/`OBSTRUCTION` verdicts, and `file:line` pointers.
2. Exact zero-float verifiers + negative mutation suite:
   - `verify_door69_exact.py` (verifies every symbolic/finite subspace inequality, every Johnson cascade step, every exact-rational Krawtchouk LP dual for $K_2$ & $K_3$, plus negative mutation suite rejecting every tampered dual/gap!)
   - `run_r4.py` -> `R4.txt` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s)
3. Exact certificate artifacts (`certificates/subspace/*.json`, `certificates/covering/*.json`, `results/subspace_n1_table.csv`, `results/covering_n1_table.csv`).
4. `SubspaceCoveringBounds.lean` (`uncompiled_source`, pure-`Init` Lean `v4.37.1`, `0 sorry`, `0 axiom`).
5. `SHA256SUMS` (100% verified via `sha256sum -c SHA256SUMS`).
