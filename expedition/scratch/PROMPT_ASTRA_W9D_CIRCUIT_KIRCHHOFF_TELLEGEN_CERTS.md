# Build & Self-Publish `aska-physical/circuit-kirchhoff-tellegen-certs` (Exact KCL/KVL, Topological Tellegen's Theorem, Thomson Minimum Power, Rayleigh Monotonicity vs Braess Obstruction & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/circuit-kirchhoff-tellegen-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/circuit-kirchhoff-tellegen-certs`.

## Mathematical & Electrical-Network Core (Zero-Shared-Code Exact Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and physical obstructions for **electrical networks, Kirchhoff laws, Tellegen's theorem, and effective resistance**:
1. **Exact KCL, KVL, Tellegen's Topological Conservation & Thomson Minimum-Power Certificates:**
   - For finite connected electrical graphs $G = (V, E)$ with exact signed vertex-edge incidence matrix $B \in \{-1, 0, +1\}^{|V|\times |E|}$ and exact rational edge conductances $g_e = 1/r_e \in \mathbb{Q}_{>0}$ (Wheatstone bridges, ladders, cubes $Q_3$, Petersen network, $K_4$, $K_{3,3}$, and multi-port networks!):
     - Certify exact Modified Nodal Analysis / weighted graph Laplacian solve $L u = B G B^\top u = I_{\mathrm{ext}}$ in exact $\mathbb{Q}$, verifying exact **KCL** ($B i = I_{\mathrm{ext}}$), exact **KVL** ($v = B^\top u$), exact **Ohm's law** ($i_e = g_e v_e$), and exact **Tellegen's topological identity** $v^\top i = u^\top (B i) = u^\top I_{\mathrm{ext}}$ — PLUS exact **cross-network Tellegen orthogonality** $v^{(1)\top} i^{(2)} = 0$ for ANY KVL potential difference $v^{(1)}$ and ANY cycle current $i^{(2)} \in \ker B$ belonging to completely different nonlinear/time-varying element constitutive laws on the same graph!
     - Certify **Thomson's Minimum Power Dissipation Principle**: for EVERY circulation perturbation $\delta i \in \ker B$ ($\delta i \neq 0$), prove exact algebraic surplus identity
       $$\mathcal{P}(i^* + \delta i) - \mathcal{P}(i^*) = \sum_{e \in E} r_e (\delta i_e)^2 > 0$$
       with `0` cross-term residual!
2. **Exact Effective Resistance, Y-$\Delta$ Star-Mesh Equivalence & Foster's First Theorem:**
   - Certify exact **Y-$\Delta$ (Kennelly star-triangle) impedance transformation** preserving ALL external port effective resistances with `0` rational residual!
   - Certify **Foster's First Theorem** on every connected resistor network: $\sum_{e \in E} g_e R_{\mathrm{eff}}(e) = |V| - 1$ identically in exact $\mathbb{Q}$ (`0` residual — exact spanning-tree Kirchhoff trace identity!) and exact **Kirchhoff Matrix-Tree equivalence** ($\tau(G) = \det L_{\text{reduced}}$ on unit-conductance graphs)!
3. **Exact Rayleigh Monotonicity vs Nonlinear Braess's Paradox Obstruction & Binary32 MNA Drift:**
   - Certify **Rayleigh's Monotonicity Law**: increasing any edge resistance $r_e \mapsto r_e + \Delta r$ ($\Delta r > 0$) strictly increases (or leaves unchanged) effective resistance $R_{\mathrm{eff}}(s, t)$ via the exact Sherman–Morrison rank-1 formula!
   - Construct the exact **Braess's Paradox nonlinear-latency obstruction** on the 4-node Wheatstone diamond ($s \to a \to t$, $s \to b \to t$, adding zero-cost shortcut $a \to b$): prove constructively in exact $\mathbb{Q}$ that at Wardrop equilibrium, adding the zero-resistance shortcut **strictly increases user travel latency from `3/2` to `2` (`+33.3%` degradation!)**, contrasting sharply with linear ohmic resistor networks where Rayleigh monotonicity forbids Braess's paradox!
   - Exhibit explicit **binary32 / binary64 ill-conditioned MNA stiffness witnesses** ($r_{\mathrm{short}} = 10^{-8}, r_{\mathrm{open}} = 10^{+8}$) where floating-point nodal solve breaks KCL / Tellegen power conservation while exact $\mathbb{Q}$ preserves $v^\top i - u^\top I_{\mathrm{ext}} = 0$!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched KCL divergence ($B i$), KVL drop ($B^\top u$), Tellegen inner product ($v^\top i$), and Thomson quadratic power ($\sum r_e i_e^2$) verification (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched weighted Laplacian $L u$ residual evaluation across multi-network circuits (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/circuit-kirchhoff-tellegen-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/circuit-kirchhoff-tellegen-certs` (`gh repo create aska-physical/circuit-kirchhoff-tellegen-certs --public --description "Exact rational, KCL/KVL, Tellegen, Thomson minimum-power, Foster, Braess obstruction, and AVX-512F circuit certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9D_CIRCUIT_KIRCHHOFF_TELLEGEN_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
