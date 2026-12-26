# Exact Certificate & AVX-512F Verification Engine: `Foundation-0/riemann-roch-graph-chip-firing-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository for exact Baker–Norine Riemann–Roch theorem on finite graphs, chip-firing games, and Dhar burning certificates:
- GitHub repo: **`Foundation-0/riemann-roch-graph-chip-firing-certs`** (create publicly under `Foundation-0` with `gh repo create Foundation-0/riemann-roch-graph-chip-firing-certs --public --description "Exact integer certificates and AVX-512F verification kernels for the Baker-Norine graph Riemann-Roch theorem, Dhar burning q-reduced divisors, and dollar-game winnability obstructions"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/riemann-roch-graph-chip-firing-certs`

## Core Pure Mathematics Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact Graph Divisors, Principal Laplacian Equivalence & Dhar Burning $q$-Reduced Uniqueness:**
   - On connected finite multigraphs $G = (V, E)$ with genus $g = |E| - |V| + 1$, canonical divisor $K_G(v) = \deg(v) - 2$ ($\deg(K_G) = 2g - 2$), and integer graph Laplacian $L$, prove exact **Degree Conservation** ($\sum_v (D - L f)(v) = \sum_v D(v)$ for every firing script $f \in \mathbb{Z}^V$) and exact **Dhar Burning Algorithm $q$-Reduced Certification** (a divisor $D$ effective away from $q$ is $q$-reduced iff burning from $q$ consumes ALL vertices of $G$!).
   - Certify exact **Uniqueness of the $q$-Reduced Representative** in every linear equivalence class $[D]$ and exact **Winnability Criterion**: $D$ is equivalent to an effective divisor ($r(D) \ge 0$) iff its unique $q$-reduced representative satisfies $D_{\mathrm{red}}(q) \ge 0$!
2. **Exact Baker–Norine Graph Riemann–Roch Theorem & Sharp Genus-$g$ Dollar-Game Obstruction:**
   - Exact computation and verification of the **Baker–Norine Rank** $r(D)$ across trees ($g=0$), cycles ($C_n, g=1$), $K_4$ ($g=3$), $K_{3,3}$ ($g=4$), prism/Petersen-like graphs, and theta multigraphs, verifying exact **Graph Riemann–Roch Identity**:
     $$r(D) - r(K_G - D) = \deg(D) + 1 - g$$
     with explicit winning firing scripts and blocking dual effective divisors certifying BOTH lower and upper bounds on $r(D)$!
   - Exact **Clifford-Type & Genus-Threshold Sharpness Obstructions**:
     - Prove that EVERY divisor with $\deg(D) \ge g$ is winnable ($r(D) \ge 0$), AND construct explicit **Unwinnable Orientation Divisors** of degree $\deg(D) = g - 1$ (from acyclic orientations $D_\mathcal{O}(v) = \operatorname{indeg}_\mathcal{O}(v) - 1$) proving exact tightness of the $\deg(D) \ge g$ threshold!
     - Construct an explicit counterexample proving why greedy single-vertex debt firing can cycle indefinitely when no winning firing exists, whereas Dhar burning terminates in $\le |V|$ steps with an exact unwinnability certificate ($D_{\mathrm{red}}(q) < 0$)!
3. **Exact `binary32` Laplacian Potential Rounding Witness & Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Demonstrate an explicit ill-conditioned firing-script recovery witness where solving $L f = D - D'$ in `binary32` fails integer rounding and violates $D - L\hat{f} \ge 0$, whereas exact integer Dhar burning + exact rational/integer elimination succeeds bit-for-bit!
   - Implement exact integer chip-firing step application ($D' = D - L f$), degree conservation, effectivity checking, and Dhar burning wave propagation kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of graph divisors and firing scripts, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `Foundation-0/riemann-roch-graph-chip-firing-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13V_RIEMANN_ROCH_GRAPH_CHIP_FIRING_CERTS_DEC12.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
