You are working on a 100% pure mathematics and formal verification frontier research strike (combinatorics, extremal hypergraph theory, finite-field linear algebra, and Init-only Lean 4.37.1).

Working directory for all artifacts (scripts, Lean proofs, JSON certificates, report):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm/`

Create that directory and save your final comprehensive report at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm/OPUS56_V24_REPORT.md`

### Strict Hygiene & Verification Discipline
- Pure mathematics only: combinatorics, graph/hypergraph Ramsey theory, finite-field bilinear tensor rank, and Lean 4.37.1 (`Init`-only — NO Mathlib!).
- Verify every Lean file with `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` AND check `#print axioms` confirms zero custom/sorry axioms.
- Use exact integer / `fractions.Fraction` / `GF(2)` arithmetic (`python3 -I -B`, `OMP_NUM_THREADS=2`). Never claim a lower bound without a 100% independent brute-force or exact verifier confirming zero monochromatic cliques!
- Honest Law-4 novelty tags (`N0`/`N1`/`N2`): check existing published bounds before claiming any new record.
- Generate `SHA256SUMS` for all output files in the working directory and verify `sha256sum -c SHA256SUMS`.

### Track A — Breaking Transitivity in Graph & Hypergraph Ramsey Constructions
1. Inspect two public GitHub repositories (`gh repo clone` into `/tmp/heht_ramsey_v24` and clean up `/tmp/heht_ramsey_v24` when done, OR fetch key files via `gh api`):
   - `heht24-cyber/hypergraph-ramsey-bounds` (reportedly `R(4,4,4;3) >= 102`, `R(6,6;5) >= 87`, and any other witnesses/bounds)
   - `heht24-cyber/ramsey-witness-audit`
2. Also read the pure-math sections (Sections 1-3 ONLY) of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/CLOUD26_HIDDEN_ASSUMPTIONS_4WALLS_OUT.md`:
   - Notice the exact obstruction discovered for graph Ramsey: every abelian Cayley graph on 17 vertices fails $R(3,6)$, yet a 4-orbit graph with 1 fixed vertex (`17` vertices, `42` edges, degree sequence $5^{16}, 4^1$) succeeds because the degree deficit is arithmetically forced by $17 \cdot 5 = 85$ being odd!
   - Also notice abelian Cayley colorings were exhausted with 0 feasible witnesses at $R(3,6)$ ($n=17$), $R(4,6)$ ($n=35$), $R(3,10)$ ($n=39$), and $R(5,5)$ ($n=43$).
3. **Frontier Mathematical Questions to Attack:**
   - **(A1) Independent Exact Verification & Structural Dissection:** Independently audit the witnesses in `heht24-cyber/hypergraph-ramsey-bounds` (confirm exact clique-freeness or identify any discrepancy/gap!) and extract the exact symmetry group / orbit structure of their best constructions.
   - **(A2) Parity / Degree-Deficit Obstruction Theorem (Lean 4.37.1):** Formulate and prove in zero-axiom `Init`-only Lean 4.37.1 the general **Transitivity Parity-Deficit Theorem** (including the exact $n=17$, $R(3,6)$ case and its generalization to $r$-uniform hypergraphs: when vertex-transitivity forces $\binom{n}{r} \cdot \text{density}$ or vertex-degree $d_v$ to fail divisibility $n \mid \sum d_v$ / Turan-Zarankiewicz extremal bounds, forcing strictly asymmetric / apex+orbit constructions).
   - **(A3) Constructive Non-Transitive Search (`R(3,10)`, `R(4,6)`, `R(5,5)`, or Hypergraph `R(4,4,4;3)` / `R(6,6;5)`):** Apply broken-transitivity symmetry ansatzes (1-apex + cyclic/dihedral/generalized-Paley orbits, 2-orbit blowups, or algebraic permutation-group lifts from `heht24-cyber`) using fast compiled C++17 (`g++ -O3`) or exact Python search to:
     - First, independently construct & verify the $(17, 42)$ $R(3,6)$ witness and verify exact non-existence of abelian Cayley $R(3,6)$ at $n=17$.
     - Second, hunt for either a **strictly stronger witness** (e.g. pushing `R(4,4,4;3)` above 102, `R(6,6;5)` above 87, or finding a new structured witness for $R(3,10)$ at $n \ge 39$ / $R(4,6)$ at $n \ge 35$ / $R(5,5)$ at $n=42$ or $43$) OR proving a **new exact structural exclusion theorem** (e.g., excluding non-abelian dihedral/dicyclic/2-orbit Cayley families at the frontier order, with exact counts and Lean-verified counting certificates).

### Track B — General Mod-4 Lifting & Minimum-Flattening-Rank Obstruction for Bilinear Tensors
1. Inspect Section 1 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/CLOUD26_HIDDEN_ASSUMPTIONS_4WALLS_OUT.md` and the binary-to-integer mod-4 obstruction results in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local49_fast_ultra_fmm_oblique_cross/` (read `README.md` or the obstruction report `<=120L` slices).
2. **Prove & Formalize the General Rank-Deficit Lifting Lower Bound Theorem (Lean 4.37.1, zero axioms):**
   - Given a bilinear tensor $T \in \mathbb{Z}^{a \times b \times c}$ and a mod-2 rank-$R$ decomposition $D = \sum_{r=1}^R u_r \otimes v_r \otimes w_r \equiv T \pmod 2$, define the exact mod-4 parity defect tensor $b(D) = \frac{1}{2}(D - T) \bmod 2 \in \mathbb{F}_2^{a \times b \times c}$ and the first-order lifting Jacobian $J_D$ over $\mathbb{F}_2$ induced by perturbations $u_r \mapsto u_r + 2\delta u_r$ etc.
   - Prove cleanly that if a lifted integer decomposition of rank $R + \Delta$ exists whose first $R$ terms reduce to $D \pmod 2$ and whose $\Delta$ extra terms reduce to $0 \pmod 2$ (or cancel in pairs mod 2 with parity contribution of tensor rank $\le \Delta'$), then:
     $$\Delta' \ge \max_{i \in \{1,2,3\}} \mu_i(D), \qquad \mu_i(D) := \min_{X} \operatorname{rank}_{\mathbb{F}_2}\!\left(\operatorname{flatten}_i(b(D) + J_D X)\right).$$
   - Derive the **exact dual certificate criterion** via the left kernel $\ker(J_D^\top)$: how a single dual functional (or subspace of dual tensors) certifies $\mu_i(D) \ge k$ without searching over $X$!
   - Compute exact $\mu_1(D), \mu_2(D), \mu_3(D)$ over $\mathbb{F}_2$ for **at least 3 concrete binary matrix-multiplication decompositions** from `local49_fast_ultra_fmm_oblique_cross` (and Strassen / $4\times 4$ rank 47 if present on disk), checking whether any of them have $\mu_i(D) \ge 2$ or $\ge 3$ (excluding not just rank $R$ lifting, but rank $R+1$ or $R+2$ lifting!).
   - Formalize the algebraic core of this theorem (the mod-4 parity expansion identity, affine subspace reduction, and flattening-rank lower bound) in `Init`-only Lean 4.37.1 and pass `leanchecker --fresh` with 0 axioms!

### Output Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm/OPUS56_V24_REPORT.md` with:
- Executive Summary with exact numbers, Lean theorem counts, and Law-4 novelty tags (`N0`/`N1`/`N2`).
- Track A exact audit of `heht24-cyber`, Parity-Deficit Lean theorems, and constructive/exclusion search results.
- Track B exact General Rank-Deficit Lifting Lower Bound Theorem, dual-certificate criterion, exact $\mathbb{F}_2$ computations on concrete FMM tensors, and Lean `leanchecker --fresh` proof verification log.
- SOP-27 Why-Peel (T1-T4) of the underlying obstructions discovered across Tracks A & B.
- Full `SHA256SUMS` verification receipt.
