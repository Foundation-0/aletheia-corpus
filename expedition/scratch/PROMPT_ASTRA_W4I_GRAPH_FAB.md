# Wave 4I — `aska-physical/graph-fab` Exact-$\mathbb{Q}$ Graphene Chirality, Tight-Binding Bandgap & Defect Mechanics Certifier

You are an autonomous frontier materials-physics & exact-verification engineer (Aletheia Method Laws 1–5, R1–R5, SOP-9, SOP-27).

## Mission
Clone `https://github.com/aska-physical/graph-fab.git` into `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4i-graph-fab` (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, ZERO pushes/PRs, ZERO Lean/Lake builds, peak RSS `<250 MiB`).

1. **Full Excavation (`SOP-9`):**
   - Inspect ALL branches, open issues (`gh issue list -R aska-physical/graph-fab`), open PRs (`gh pr list -R aska-physical/graph-fab`), and all existing files/calcs/notes in `graph-fab`.
2. **Exact-$\mathbb{Q}$ (`Fraction`/`int`) Graphene Lattice, Chirality & Defect Mechanics Certifier (`feat/exact-graphene-chirality-cert` off `main`, orthogonal to any open PR!):**
   - Build a zero-floating-point exact algebraic & mechanical certification package advancing `graph-fab` (honestly separating verified tight-binding / continuum-elastic / defect-topology theorems from untested fabrication/synthesis claims!):
     - **(a) Exact Chiral Vector $(n, m)$ Geometry & Metallic vs. Semiconducting Classification:** Prove and certify in exact integer/quadratic arithmetic the chiral diameter squared $d_t^2 = \frac{a^2}{\pi^2}(n^2 + nm + m^2)$, chiral angle $\cos^2\theta = \frac{(2n+m)^2}{4(n^2+nm+m^2)}$, translational repeat count $N_{\text{hex}} = \frac{2(n^2+nm+m^2)}{d_R}$, and the exact Brillouin-zone quantization rule **$n - m \equiv 0 \pmod 3 \iff$ zero-gap metallic** (plus exact curvature-induced secondary gap scaling $\propto 1/d_t^2$ for chiral $(n,m)$ with $n-m \equiv 0 \pmod 3, n \neq m$ vs exact symmetry-protected zero gap for armchair $(n,n)$!).
     - **(b) Exact Honeycomb Signless-Laplacian / Bipartite Sublattice & Stone–Wales `(5-7-7-5)` Defect Frustration Bridge (`incentre-lattices#118` Law-5 Transfer!):** Prove in exact integer arithmetic that pristine honeycomb graphene is **bipartite** ($\lambda_{\min}(Q(G)) = 0$, chiral sublattice symmetry $\sigma_z H \sigma_z = -H$ protecting the Dirac cones!), whereas introducing a **Stone–Wales `5-7-7-5` bond rotation** creates odd-length `5`- and `7`-rings that **destroy bipartiteness** ($\lambda_{\min}(Q(G)) > 0$, certified via exact integer rank/Sturm bounds!), breaking particle-hole symmetry and lowering exact Griffith fracture threshold!
     - **(c) Exact Continuum/Anisotropic Membrane Buckling, Rippling & Griffith Fracture Switchover Brackets:** Exact rational critical strain / stress brackets for armchair vs zigzag uniaxial loading, Föppl–von Kármán sheet wrinkling onset, and Stone–Wales vs pristine brittle cleavage counterexamples!
3. **`SOP-27` Recursive "Why?" Peeling:**
   - Peel Layer 1 → Bedrock on WHY pristine honeycomb bipartiteness simultaneously causes BOTH the zero-bandgap Dirac cones (and $n-m \equiv 0 \pmod 3$ metallic rule) AND the zero signless-Laplacian mode $\lambda_{\min}(Q)=0$, and why a single `90°` C–C bond rotation (`5-7-7-5` Stone–Wales) is the minimal topology-preserving (zero-atom-loss, Euler-characteristic $\chi$-preserving!) bipartiteness breaker!
4. **Independent Standalone C11 `__int128` Verifier & `>=80`-Mutant R5 Suite:**
   - Independent zero-shared-code standalone C11 verifier (`gcc -O3 -Wall -Wextra -Werror`, overflow-checked, `ASan+UBSan` clean!).
   - Both Python and C11 accept all valid certificates and reject `>=80` (`100%`) distinct chirality/metallic/bipartiteness/Stone–Wales/fracture mutants across `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s!), `3×` byte-identical stdout, and `sha256sum -c SHA256SUMS`.

## Clean Public Hygiene
- Commit cleanly on `feat/exact-graphene-chirality-cert` off `main` (NO pushes or remote PRs).
- ZERO internal IDs (`Wave 4*`, `Track S*`, `SOP-*`, `CS-*`, `LPI-*`, `#7xxx`), ZERO `[REDACTED_SECRET:unix_home_path]` paths in tracked files, ZERO model/vendor names, ZERO secrets.
- Write a concise (`<=28`-line) executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4I_GRAPH_FAB_DEC11.md` with checkout path, branch, commit SHA, exact chirality/Stone–Wales/fracture theorems & counterexamples, Python+C11 mutant counts, `ASan/UBSan`, `3×` determinism, peak RSS, and `SHA256SUMS` digest.
