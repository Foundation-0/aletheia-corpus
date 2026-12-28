# Pure Mathematics & Formal Verification (`Init`-Only Lean 4.37.1): Exact Algebraic Coding Theory, $\mathbb{F}_2$ Chain-Complex Homology, Classical Bounds & Matroid Representability Obstructions

You are building an independent, self-contained, zero-Mathlib (`Init`-only Lean 4.37.1) pure-mathematics formalization and exact certificate-verification library for `[REDACTED_SECRET:private_org_ref]` (`studies/coding-homology-bounds/`).

## Pure-Math Scope (Strictly Classical Finite-Field Linear Algebra, Homological Algebra & Combinatorics)
Formalize, prove from first principles (`Init`-only Lean 4.37.1, ZERO Mathlib, ZERO `sorry`/`axiom`/`admit`/`unsafe`/`implemented_by`/`extern`/`native_decide`), and pair with an independent exact Python stdlib certificate validator + mutation test suite across six tightly connected pillars of discrete coding theory and homological algebra over $\mathbb{F}_2$:

1. **Binary Linear Codes, Orthogonality & Exact Dualities ($\mathbb{F}_2^n$):**
   - Exact binary vector spaces, parity-check matrices, generator matrices, syndrome maps, minimum Hamming distance, dual code orthogonality ($G H^\top = 0$), self-dual and self-orthogonal codes (e.g., extended Hamming `[8,4,4]`, Golay-type / Reed-Muller building blocks, simplex vs Hamming duality).
   - **Exact MacWilliams Weight-Enumerator Identity** for binary linear codes (proved algebraically over $\mathbb{Z}$ / $\mathbb{Q}$ via Krawtchouk / character orthogonality on $\mathbb{F}_2^n$, plus exact verified instances including `[7,4,3]` Hamming $\leftrightarrow$ `[7,3,4]` simplex and `[8,4,4]` self-duality!).
2. **Exact Classical Coding Bounds & Sharpness / Falsification Witnesses:**
   - **Singleton Bound** ($k + d \le n + 1$), with exact MDS witnesses and proof that binary nontrivial MDS codes only exist at $d \in \{1, 2, n\}$ (no binary `[4,2,3]` MDS code — exact impossibility!).
   - **Hamming (Sphere-Packing) Bound** ($\sum_{i=0}^{t} \binom{n}{i} \cdot |C| \le 2^n$ for $d \ge 2t+1$), exact tightness at perfect `[7,4,3]` Hamming and `[23,12,7]` / odd-repetition codes, and strict slack witnesses.
   - **Plotkin Bound** ($|C| \le 2 \lfloor d / (2d - n) \rfloor$ for $2d > n$), exact tightness on simplex `[7,3,4]` and Hadamard codes, and falsification of naive linear-rate survival past $d > n/2$.
   - **Gilbert-Varshamov Constructive Existence Bound** (exact greedy sphere-covering counting proof showing a code of size $\ge \lceil 2^n / V_2(n, d-1) \rceil$ exists) contrasted against Singleton/Plotkin ceilings.
3. **$\mathbb{F}_2$ Chain Complexes & CSS Homology ($H_X H_Z^\top = 0$):**
   - Exact 3-term binary chain complexes $C_2 \xrightarrow{\partial_2} C_1 \xrightarrow{\partial_1} C_0$ with exact boundary condition $\partial_1 \circ \partial_2 = 0$ ($H_X H_Z^\top = 0$ over $\mathbb{F}_2$).
   - Exact homology dimension formula: $k = \dim(\ker \partial_1 / \operatorname{im} \partial_2) = n - \operatorname{rank}(H_X) - \operatorname{rank}(H_Z)$, cohomology duality ($H^1 \cong H_1$ on finite binary complexes), and exact logical-operator coset non-triviality ($z \in \ker H_X \setminus \operatorname{im} H_Z^\top$).
   - **Exact Verified Families & Obstructions:**
     - Exact `[7,4,3]` Steane CSS complex (`[[7,1,3]]`: $H_X = H_Z = H_{\mathrm{Ham}(7)}$, $H_X H_Z^\top = 0$, $k = 1$, exact minimum homology distance $d_X = d_Z = 3$);
     - Exact Shor `[[9,1,3]]` complex ($k=1$, $d_X=3, d_Z=3$);
     - Exact 2D Toric lattice chain complexes on $\mathbb{Z}_L \times \mathbb{Z}_L$ (`L=2`: `[[8,2,2]]` and `L=3`: `[[18,2,3]]`), proving $H_X H_Z^\top = 0$, exact homology dimension $k = 2$, exact non-contractible cycle basis, and exact distance $d = L$;
     - **Exact Non-Commuting Obstruction Witnesses:** concrete parity-check pairs where $H_X H_Z^\top \ne 0$ fails the chain-complex condition, and exact homologically trivial ("fake logical") vectors $v \in \operatorname{im} H_Z^\top$ rejected by the quotient test!
4. **Hypergraph Product of Classical Codes (Tillich-Zémor Algebraic Construction):**
   - Exact binary tensor/Kronecker chain-complex product of two classical parity-check matrices $(H_1, H_2)$ yielding $H_X = [H_1 \otimes I_{n_2} \mid I_{r_1} \otimes H_2^\top]$ and $H_Z = [I_{n_1} \otimes H_2 \mid H_1^\top \otimes I_{r_2}]$.
   - **General Theorem:** Prove algebraically for ALL matrices $H_1, H_2$ over $\mathbb{F}_2$ that $H_X H_Z^\top = 0$ identically!
   - Prove exact blocklength, check-weight preservation (bounded LDPC row/column degree from classical factors!), and exact Künneth-style homology dimension witness on concrete products (e.g., repetition $\times$ repetition recovering toric complexes, and Hamming $\times$ repetition!).
5. **Exact Cycle-Space, Tanner-Graph Girth & Trapping-Set Obstructions:**
   - Prove the exact relation between Tanner-graph 4-cycles (pair of checks overlapping in $\ge 2$ bits, i.e., $(H H^\top)_{ij} \ge 2$ over $\mathbb{Z}$) and greedy/message-passing bit-flipping stalling on exact minimal trapping sets (exact witness where a weight-2 error inside a 4-cycle / stopping set stalls greedy majority bit-flipping despite distance $d \ge 3$, vs exact recovery when girth $\ge 6$ or exact syndrome lookup!).
6. **Matroid Representability & Regular-Matroid Coding Obstructions ($\mathbb{F}_2$ vs $\mathbb{F}_3$ vs $\mathbb{Q}$):**
   - Formalize exact matroid independence / circuit axioms on finite ground sets and prove:
     - Uniform matroid $U_{2,4}$ is NOT binary-representable over $\mathbb{F}_2$ (connecting directly to the binary `[4,2,3]` MDS impossibility above!), yet IS representable over $\mathbb{F}_3$;
     - The Fano matroid $F_7$ (the exact `[7,4,3]` Hamming column matroid!) IS representable over $\mathbb{F}_2$ and NOT representable over $\mathbb{F}_3$ or $\mathbb{Q}$ (exact determinant obstruction $2 = 0$ in $\mathbb{F}_2$ vs $2 \ne 0$ in $\mathbb{F}_3, \mathbb{Q}$!);
     - The non-Fano matroid $F_7^-$ is NOT representable over $\mathbb{F}_2$ yet IS representable over $\mathbb{F}_3$ and $\mathbb{Q}$ — proving the exact three-way separation (`regular` $\subsetneq$ `binary` $\cap$ `ternary`, and neither `binary` nor `ternary` contains the other!).
     - Connect exact totally unimodular (TU) / regular-matroid subdeterminants ($\det \in \{-1, 0, +1\}$) to binary/rational lifting obstructions (where a binary linear-code parity check fails integer Walsh/TU lifting because an odd-cycle / Fano minor forces determinant `2`!).

## Strict Reference Style & Packaging Requirements
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, `FINDINGS.md`, and `REPORT.md`.
2. Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/v20_control_stability_waterbed/deliverable/` (`README.md`, `FINDINGS.md`, `lean/check.sh`, `SHA256SUMS`) to mirror the exact `[REDACTED_SECRET:private_org_ref]` study layout, certificate-corpus / fault-tag / random-mutant Lean==Python parity testing, and `Init`-only rigor!
3. Build deliverable cleanly in `$HOME/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/deliverable/`:
   - `lean/`: modular `Init`-only Lean 4.37.1 library (`lakefile.lean`, `lean-toolchain` matching `v4.37.1`, root module + well-structured submodules + exact certificate/verdict modules + executable `lean/check.sh` running `lake build --wfail`, `$HOME/.local/bin/leanchecker --fresh`, and `#print axioms` verification over EVERY theorem, reporting total theorem count & axiom-free count!).
   - **Remove `.lake/` completely before sealing `SHA256SUMS`** (test `lean/check.sh` in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/v21_build_test/` or remove `.lake/` and re-verify `0` `.lake/` remains in `deliverable/`!).
   - `python/`: pure Python stdlib exact verifier & certificate corpus checker (`0` bare `assert`s, AST-verified!), passing identically across all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) into `mode_checks.json`, including `>= 1,000` deterministic random mutation trials verified for 100% Lean==Python verdict parity!
   - `README.md`, `FINDINGS.md`, `REPORT.md`: honest scope (`N0`/`N1`, exact finite-field/combinatorial scope), ZERO internal tracking IDs (`V21`, `V20`, `LPI-`, `SOP-`, `Track S`, `CS-`, `K-06`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), ZERO `/home/` paths, ZERO em-dashes (`—`), ZERO model/vendor/CLI names.
   - Verify ALL THREE markdown docs pass:
     ```bash
     python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict
     ```
     with **`0 failure(s), 0 warning(s)`**!
   - Seal `SHA256SUMS` covering every file in `deliverable/` except `SHA256SUMS`, verify `sha256sum -c SHA256SUMS` `100% OK`, confirm `0` `.lake/`, `__pycache__/`, `.pyc`, `.html`, and remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/v21_build_test/`.
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/v21_coding_homology_bounds/OPUS_V21_RECEIPT.md` summarizing total theorem count, module count, axiom-free count, `leanchecker --fresh` + `#print axioms` verdict, certificate/mutant parity counts, 3-mode Python determinism, `apros 0/0`, and `SHA256SUMS` count.
   - **Do NOT push or open a PR.** A blinded independent auditor will inspect `deliverable/` first.
- **No Unbounded Processes:** Cap `OMP_NUM_THREADS=4`, `CUDA_VISIBLE_DEVICES=""`, never run `pkill -f`, `killall`, or `leanchecker --help`.
