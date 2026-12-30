# CLOUD_C09: Wave-2 Fast Matrix Multiplication Rank-Reduction, Oblique Tensors & Addition-Circuit CSE Beyond Door 72

You are running as a Codex Cloud Ultra frontier algebraic-complexity & tensor-decomposition researcher (`gpt-6.3-astra`, ultra effort).

## Context & Baseline Already Achieved (PUSH STRICTLY BEYOND Door 72!)
In our already-completed Wave 1 (`Door 72`, `FastMatMulCert.lean`), against live pinned `dronperminov/FastMatrixMultiplication` (`28f5876c`) and `heht24-cyber/fmm-oblique-records` (`8822c8e8`), we ALREADY set **20 strict `N1` records**:
- 2 shorter addition circuits (`2×6×8` `307->305`, `3×8×8` `487->486`),
- 14 ternary sparsity records (`6×6×6` `2215->1860`, `5×6×6` `1717->1504`, `3×6×6` `1210->1005`, `5×5×5` `1045->967`, `3×3×5` `265->259`, etc.),
- 4 rational/oblique sparsity records (`4×4×4` $r=48$ `1072->681`, `9×11×11` `39287->30080`).

## Mission (Wave-2 Historic FMM Rank, Sparsity, & Addition-Circuit Assault!)
Clone BOTH live repos directly in the cloud sandbox:
- `https://github.com/dronperminov/FastMatrixMultiplication` (check latest `HEAD` commit & ALL branches/PRs!)
- `https://github.com/heht24-cyber/fmm-oblique-records` (check latest `HEAD` commit & ALL branches/PRs!)
- Also check `https://github.com/google-deepmind/alphatensor` / Moosbauer–Poole / Kauers–Moosbauer / Smirnov / Sedoglavic / Mårtensson / Arai–Ichikawa–Hukushima 2024–2026 live rank tables!

Attack **FOUR frontier objectives** (write fast C++20/OpenMP flip-graph + CSE + exact-$\mathbb{Q}$ Hensel-lifting/elimination engines in the cloud sandbox!):
1. **Strict Bilinear RANK Reductions over $\mathbb{Z}, \mathbb{Q}, \mathbb{F}_2$, or $\mathbb{F}_3$ (The Crown Jewel!):**
   - Run deep multi-start flip-graph + plus-transition + cyclic-symmetry + alternating-least-squares-to-exact-$\mathbb{Q}$ lifting on frontier rectangular & square tensors (`3×4×5`, `3×5×5`, `4×4×5`, `4×5×5`, `3×3×6`, `3×4×6`, `4×4×4` over $\mathbb{F}_2$/$\mathbb{Q}$ [$r \le 47$], `5×5×5` [$r \le 93$ or $\mathbb{F}_2$ $r \le 92$], `2×n×m`, `3×3×3` mod 2 / mod 3 / $\mathbb{Q}$, and `M_{2,2,2}^k` / oblique / cyclic-invariant blocks)!
   - Even ONE strict rank reduction on ANY open $(n, m, p)$ shape over $\mathbb{Z}$ or $\mathbb{Q}$ (or even $\mathbb{F}_2$/$\mathbb{F}_3$ beating Perminov/Kauers–Moosbauer!) is a major headline breakthrough!
2. **Strict Addition-Circuit (Linear-Map CSE) Reductions:**
   - Apply exact hypergraph / greedy-plus-beam / ILP / SAT-assisted common-subexpression elimination + change-of-basis ($U \mapsto P U$, $V \mapsto Q V$, $W \mapsto R W$ for invertible sparse integer $P, Q, R$!) on benchmark shapes in Perminov's repo (strictly beating BOTH Perminov's live `HEAD` AND our Door 72 `2×6×8 = 305`, `3×8×8 = 486`!).
   - Especially target `3×3×3` ($r=23$), `4×4×4` ($r=48/49$), `2×3×4`, `3×3×4`, `3×4×4`, `3×3×5`, `4×4×5`, `5×5×5`!
3. **Strict Ternary & Rational Sparsity Records:**
   - Push non-zero count (`nnz`) strictly lower via flip-graph preserving rank + sparse-basis conjugation (`GL_n(\mathbb{Z}) \times GL_m(\mathbb{Z}) \times GL_p(\mathbb{Z})`) strictly beating BOTH live repos AND Door 72!
4. **Exact Zero-Float Verification + Pure-`Init` Lean 4.37.1 Certificate:**
   - Verify EVERY new scheme in exact `int`/`Fraction` Python arithmetic checking all $n^2 m^2 p^2$ tensor entries `sum_r U[r,i,j] V[r,k,l] W[r,a,b] = delta_{j,k} delta_{i,a} delta_{l,b}` (and verifying every addition-circuit DAG gate-by-gate to exact matrix equivalence!), zero bare `assert`s, >=200 single-entry/sign mutations rejected at 100%!
   - Formalize the sharpest new compact record directly in pure-`Init` Lean 4.37.1 (`0 sorry/admit/axiom/native_decide/unsafe`)!

## Mandatory Self-Contained Output Contract (`CLOUD_C09_REPORT.md`)
Include verbatim in your final message:
1. Live Commit Receipts (`dronperminov/FastMatrixMultiplication`, `heht24-cyber/fmm-oblique-records`) & Headline Record Table (`shape`, `field`, `metric`, `prior_record`, `new_record`, `delta`, `N1/N2`).
2. Complete Exact Factor Matrices `(U, V, W)` and/or Addition-Circuit Gate Lists for ALL record-breaking schemes (compact verbatim or deterministic seed-free table).
3. Complete Verbatim Python Exact-$\mathbb{Q}$ Verifier + Mutation Suite Output.
4. Complete Verbatim Pure-`Init` Lean 4.37.1 File.
5. 4-Layer Recursive Why-Peel (why flip-graph + sparse-basis conjugation escapes local minima and where the rank-23 / rank-47 algebraic variety wall sits!).
