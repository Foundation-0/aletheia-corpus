You are a frontier pure-mathematics formalizer building a landmark, 100% self-contained **Lean 4.37.1 (`Init`-only, ZERO Mathlib, ZERO external dependencies)** + exact Python bilateral verification monument for **`Foundation-0/math0`**:

**Study:** *Exact Simplicial Topology, Euler–Poincaré Homology over $\mathbb{Z}$ and $\mathbb{F}_2$, Full 2D Sperner's Lemma, Surface Orientability / Torsion Separation ($S^2, T^2, \mathbb{R}P^2, K^2$), and Kuratowski Non-Planarity Obstructions*
**Target deliverable directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/deliverable/`
**Target final receipt:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/OPUS56_V40_REPORT.md`

---

### MANDATORY RULES (ZERO EXCEPTIONS)
1. **CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`).** NEVER touch the GPU!
2. **Lean `v4.37.1` (`Init`-only):**
   - `lean/lean-toolchain` MUST be `leanprover/lean4:v4.37.1`.
   - `lean/lakefile.toml` MUST have ZERO external packages/dependencies.
   - ZERO `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, or `partial` in any theorem/proof!
   - Build MUST pass `lake build --wfail` (`0` warnings) AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v SimplicialTopology` (`exit 0`)!
   - Generate `lean/PrintAxioms.lean` printing `#print axioms` for EVERY single public `theorem`/`lemma`, save output to `data/lean_axioms_receipt.txt`, and confirm ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, or empty `[]`) — ZERO `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`!
   - **CRITICAL:** DELETE `deliverable/lean/.lake/` completely BEFORE generating `deliverable/SHA256SUMS`!
3. **Python Exactness & CodeQL Hygiene:**
   - Exact integer arithmetic ONLY (`0` floats anywhere!).
   - `0` bare `assert` statements, `0` shadowed nested loop variables, `0` `shell=True`/`pickle`/`eval`/`exec`/`yaml.load`, `0` `__pycache__`/`*.pyc`.
   - Must run identically in all 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) with byte-identical stdout!
4. **Prose (`apros`) & Clean-Room Hygiene:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Write `deliverable/README.md` and `deliverable/FINDINGS.md` in clean Raz prose (`verify_apros_gate.py <file> --dupes --strict` MUST report `0` errors and `0` warnings on BOTH!).
   - ZERO `/home/` host paths, ZERO internal IDs (`OPUS56*`, `V40`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`), ZERO model/vendor/CLI/agent names, ZERO em dashes (`—`), ZERO `.log` files in `SHA256SUMS` (save receipts under `data/*.txt` or `data/*.json`!).

---

### FIVE UNIFIED MATHEMATICAL PILLARS (PROVE EVERYTHING FROM FIRST PRINCIPLES!)

#### Pillar 1 — Abstract Simplicial Complexes, Oriented Boundary $\partial^2 = 0$ over $\mathbb{Z}$ & $\mathbb{F}_2$, and Exact Euler–Poincaré Formula (`ChainComplex.lean`)
- Define finite abstract simplicial complexes (`0`-simplices vertices, `1`-simplices edges, `2`-simplices triangles, `3`-simplices tetrahedra, with downward closure!).
- Define exact oriented boundary operators $\partial_1 : C_1 \to C_0$, $\partial_2 : C_2 \to C_1$, $\partial_3 : C_3 \to C_2$ over **$\mathbb{Z}$** (with exact alternating signs!) AND their mod-2 reductions over **$\mathbb{F}_2$**.
- **PROVE UNIVERSALLY (for ALL finite complexes):**
  1. **$\partial_1 \circ \partial_2 = 0$ over $\mathbb{Z}$** and **$\partial_2 \circ \partial_3 = 0$ over $\mathbb{Z}$** (and over $\mathbb{F}_2$)!
  2. Exact finite-dimensional rank-nullity over $\mathbb{F}_2$ (and exact rational/Smith rank over $\mathbb{Q}$ / $\mathbb{Z}$!), proving the **Exact Euler–Poincaré Theorem**:
     $$\chi(K) = f_0 - f_1 + f_2 - f_3 = \beta_0 - \beta_1 + \beta_2 - \beta_3$$
     for EVERY finite simplicial complex!
  3. Prove that $\chi$ is invariant under **1D edge subdivision** and **2D stellar triangle subdivision** (barycentric face split: $f_0 \mapsto f_0+1, f_1 \mapsto f_1+3, f_2 \mapsto f_2+2$, $\Delta \chi = 0$!) and **barycentric edge flip**!

#### Pillar 2 — Full 1D & 2D Sperner's Lemma and Combinatorial Brouwer No-Retraction Obstruction (`SpernerBrouwer.lean`)
- **1D Sperner's Lemma (ALL $n \ge 1$):** Any 2-coloring $c : \{0, \dots, n\} \to \{0, 1\}$ with $c(0) = 0, c(n) = 1$ has an **ODD number** (hence $\ge 1$) of `{0,1}`-colored edges!
- **FULL 2D Sperner's Lemma (GENERAL FINITE 2D TRIANGULATIONS, NOT JUST ONE GRID!):**
  - Formalize a general finite 2D simplicial disk/triangulation with boundary edges (appearing in exactly 1 triangle) and interior edges (appearing in exactly 2 triangles), plus any Sperner 3-coloring $c : V \to \{0, 1, 2\}$ (corners colored `0, 1, 2`; boundary side `i-j` uses only colors `{i, j}`).
  - Prove the **Exact Double-Counting Parity Lemma**:
    $$\sum_{T \in \mathcal{F}} (\text{count of } \{0,1\}\text{-doors in } T) \equiv (\text{boundary } \{0,1\}\text{-edges}) \pmod 2$$
    Notice a rainbow triangle `{0,1,2}` has `1` `{0,1}`-door (ODD!), whereas EVERY non-rainbow triangle has `0` or `2` `{0,1}`-doors (EVEN!)!
  - Combine with 1D Sperner on the `0-1` boundary side to **PROVE UNIVERSALLY**:
    **Every Sperner-colored triangulation has an ODD number of rainbow `{0,1,2}` triangles, and therefore AT LEAST ONE rainbow triangle!!**
  - **Combinatorial No-Retraction / Discrete Brouwer Fixed-Point Theorem:** Deduce immediately that **NO simplicial map** $r : V(T) \to \{0, 1, 2\}$ fixing the three boundary sides (keeping side `i-j` inside `{i, j}`) can avoid hitting all 3 vertices on some triangle (i.e., NO simplicial retraction of the subdivided 2-simplex onto its boundary $\partial \Delta^2$ exists!!), AND state/prove the exact discrete Brouwer fixed-point corollary for displacement labelings on the $N$-grid triangulation $T_N$ (for ALL $N \ge 1$)!

#### Pillar 3 — Closed Triangulated Surfaces, Exact Orientability & $\mathbb{Z}$ vs $\mathbb{F}_2$ Homology Separation of $S^2, T^2, \mathbb{R}P^2, K^2$ (`Surfaces.lean`)
- Define a **closed 2-pseudomanifold / triangulated surface** (every edge lies in **exactly 2 triangles** — prove $3 f_2 = 2 f_1$ universally, hence $f_2$ is even and $f_1$ is divisible by 3!).
- Define **exact integer orientability**: existence of a nonzero $\mathbb{Z}$-2-cycle (`ker ∂_2(Z) ≠ 0`, equivalently consistent signs $\epsilon_T \in \{+1, -1\}$ canceling every shared edge over $\mathbb{Z}$!), vs **$\mathbb{F}_2$-fundamental class** (`1_F` always lies in `ker ∂_2(F_2)` for EVERY closed surface!).
- **PROVE IN THE LEAN KERNEL THE EXACT HOMOLOGY & ORIENTABILITY SEPARATION OF FOUR CLASSIC CLOSED SURFACES:**
  1. **2-Sphere $S^2$** (4-vertex tetrahedron boundary `f = (4, 6, 4)` AND 6-vertex octahedron `f = (6, 12, 8)`): $\chi = 2$, $\beta_{\mathbb{F}_2} = (1, 0, 1)$, $\beta_{\mathbb{Q}} = (1, 0, 1)$, **ORIENTABLE** (explicit $\mathbb{Z}$-2-cycle witnessed!).
  2. **7-Vertex Császár / Möbius Torus $T^2$** (`f = (7, 21, 14)` — the minimal vertex-transitive triangulation of $T^2$, where the 1-skeleton is $K_7$!!): $\chi = 0$, $\beta_{\mathbb{F}_2} = (1, 2, 1)$, $\beta_{\mathbb{Q}} = (1, 2, 1)$, **ORIENTABLE** (explicit $\mathbb{Z}$-2-cycle witnessed!).
  3. **6-Vertex Hemi-Icosahedron Real Projective Plane $\mathbb{R}P^2$** (`f = (6, 15, 10)` — minimal triangulation of $\mathbb{R}P^2$, 1-skeleton $K_6$!!): $\chi = 1$, $\beta_{\mathbb{F}_2} = (1, 1, 1)$, $\beta_{\mathbb{Q}} = (1, 0, 0)$ (Wait: $\beta_0 = 1, \beta_1 = 0, \beta_2 = 0$ over $\mathbb{Q}$!), **PROVED NON-ORIENTABLE OVER $\mathbb{Z}$ (`ker ∂_2(Z) = {0}`!!)** AND **PROVED EXACT $\mathbb{Z}/2\mathbb{Z}$ TORSION IN $H_1(\mathbb{R}P^2; \mathbb{Z})$** (explicit 1-cycle $z$ such that $z \notin \operatorname{im}_{\mathbb{Z}}(\partial_2)$ YET $2 z \in \operatorname{im}_{\mathbb{Z}}(\partial_2)$!!)!
  4. **Minimal Triangulated Klein Bottle $K^2$** (e.g. classic 8-vertex or 9-vertex triangulation with $\chi = 0$): **EXACT SAME Euler characteristic ($\chi = 0$) AND EXACT SAME $\mathbb{F}_2$ Betti numbers ($\beta_{\mathbb{F}_2} = (1, 2, 1)$) as Torus $T^2$**, YET **PROVED NON-ORIENTABLE OVER $\mathbb{Z}$ (`ker ∂_2(Z) = {0}`, $\beta_{\mathbb{Q}} = (1, 1, 0)$) with explicit $\mathbb{Z}/2\mathbb{Z}$ torsion 1-cycle**!!
  - **HEADLINE SEPARATION THEOREM:** Formally prove that **$\chi$ and $\beta_{\mathbb{F}_2}$ CANNOT distinguish $T^2$ from $K^2$**, whereas **$\mathbb{Z}$-orientability (`ker ∂_2(Z)`) and $\mathbb{Q}$-Betti numbers / $\mathbb{Z}/2\mathbb{Z}$ torsion STRICTLY SEPARATE all four surfaces $\{S^2, T^2, \mathbb{R}P^2, K^2\}$ pairwise!!**

#### Pillar 4 — Graph Cycle Space, Euler's Planar Bound & Kuratowski $K_5 / K_{3,3}$ Non-Planarity Obstructions (`Planarity.lean`)
- Prove exact 1D graph homology: for every connected finite simple graph, $\beta_1 = E - V + 1$ (cyclomatic number) and $f_0 - f_1 = \beta_0 - \beta_1$.
- Prove the **Exact Combinatorial Euler Planar Obstructions**: for any abstract planar map satisfying $V - E + F = 2$ and face-degree lower bound $g \cdot F \le 2 E$ (with $g \ge 3$ for simple graphs with $V \ge 3$, and $g \ge 4$ for triangle-free graphs):
  1. Simple planar bound: **$E \le 3 V - 6$** (hence **$K_5$** with $V=5, E=10 > 9$ is **NON-PLANAR**!).
  2. Triangle-free planar bound: **$E \le 2 V - 4$** (hence **$K_{3,3}$** with $V=6, E=9 > 8$ and zero triangles is **NON-PLANAR**!).
  3. **Average-Degree & 5-Degeneracy Theorem:** Every simple planar graph has a vertex of degree $\le 5$, immediately giving constructive **6-Colorability** (and proving $K_7$ embeds on $T^2$ while failing planarity: $E = 21 > 15$!).

#### Pillar 5 — Bilateral Exact Certificate Verifier + `>= 1,000` Random Mutant Lean==Python Parity (`Certificates.lean` + `src/verify.py`)
- Implement a tagged exact integer certificate verifier identically in Lean 4.37.1 (`Certificates.lean`, with `check_sound` linking accepted verdicts back to Pillars 1–4!) AND pure stdlib integer Python (`src/verify.py`):
  - Certificate kinds covering all 4 pillars: `chain_d2_zero`, `euler_poincare_f2`, `sperner_2d_parity`, `surface_orientable_witness`, `surface_nonorientable_torsion`, `planar_obstruction_k5_k33`!
  - Typed fault codes for tampered/malformed certificates!
- Include `>= 80` stored certificates (`data/certificates.json`) AND run **`>= 1,000` random mutations** cross-checked for **100% Lean kernel == Python verdict parity INCLUDING exact fault code** (`data/mutation_parity.json`)!

---

### PACKAGING & FINAL CHECKS
1. Run `lake build --wfail`, `lake env "$HOME/.local/bin/leanchecker" --fresh -v SimplicialTopology`, and `lake env lean PrintAxioms.lean > ../data/lean_axioms_receipt.txt`.
2. Run `src/verify.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical stdout!
3. Run `verify_apros_gate.py --dupes --strict` on `deliverable/README.md` and `deliverable/FINDINGS.md` (`0/0` on both).
4. DELETE `deliverable/lean/.lake/` completely, verify `0` `__pycache__`, `0` `/home/` paths, `0` internal IDs, `0` em dashes, `0` `.log` files in manifest, generate `deliverable/SHA256SUMS` and verify `sha256sum -c --status SHA256SUMS`!
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/OPUS56_V40_REPORT.md` (`<= 45` lines) summarizing theorem counts, axiom audit, mutant parity, 3-mode stdout SHA-256, `SHA256SUMS` count & digest, and `apros` results!
