Living tracker for discoveries, formal certificates, falsified hypotheses, and cross-pillar obstructions in `Moissanite-Labs/hone`.

Both promoted results and killed hypotheses are recorded here alongside exact SHA-256 digests, reproduction commands, and hardware telemetry.

---

### Sealed Pre-Registration Anchor
- **Document:** `docs/PREREGISTRATION.md` (PR #2)
- **Original Base Seal (`H1–H14`, 2026-12-11):** `9c006412158d58d0b05be96062cd007c85626c25ac2d5c96cd1e267e650d4c41`
- **Addendum A Seal (`H1–H23` + 4 Hard Bedrock Walls + Layer-6 Stop Sign, 2026-12-11):** `5d2dd1b886daf349f674a689e7c87aea8af093605dce8e85440a7a7a5c66fee7`
- **Scope:** 23 falsifiable hypotheses across five buildable strata (`H1–H7` Layer-1 Compact Refinement Core; `H8–H14` Layer-2 Asymptotic Ceiling Removals; `H15–H19` Layer-3 Mixed Geometry, Set-Valued State, Pareto, Active Probes & Analog/Digital Split; `H20–H22` Layer-4 Reflexive Basis, Blackwell Compression & Dyadic Codebooks; `H23` Layer-5 Landauer-Optimal Reversible Refinement), bounded by **Four Hard Physical/Mathematical Walls** (Kolmogorov/Rice, Shannon $R(D)$/NFL, Second Law/Landauer $k_B T \ln 2$, Gödel/Lawvere) and closed at **Layer 6 (`0` buildable primitives — STOP PEELING)**. Every hypothesis pairs an iso-resource baseline with a mechanism-specific null control, Holm–Bonferroni multiple-testing control ($\alpha_{\mathrm{FWER}} = 0.05$), and an explicit kill gate.

---

### Scale-0 Formal Core (Complete — `103 / 103` Literal `[]` Axioms)
Machine-checked Pure-`Init` Lean `4.36.0` certificates (`lean/HoneCore/`, zero Mathlib, `-DwarningAsError=true`, `leanchecker --fresh HoneCore RC=0`, GitHub Actions CI `1/1 GREEN`):

| Module | Hypotheses | Theorems (`[]` Axioms) | Status |
| :--- | :---: | :---: | :--- |
| `HoneCore.GaugeInvariance` | `H2` | `14 / 14` | Verified (`[]` axioms) |
| `HoneCore.ContractiveRefinement` | `H3`, `H5` | `11 / 11` | Verified (`[]` axioms) |
| `HoneCore.WishartPullback` | `H7` | `9 / 9` | Verified (`[]` axioms) |
| `HoneCore.SphericalQuantization` | `H2`, `H6` | `9 / 9` | Verified (`[]` axioms) |
| `HoneCore.Layer2Operators` | `H8–H14` | `25 / 25` | Verified (`[]` axioms) |
| `HoneCore.BedrockHorizon` | `H15–H23` + Layer 6 | `35 / 35` | Verified (`[]` axioms) |
| **Total** | **`H1–H23` + Layer 6** | **`103 / 103`** | **Zero `sorry`, literally `[]` axioms, `leanchecker --fresh RC=0`** |

---

### Six-Stratum Peeling Summary & Layer-6 Stop Sign
| Layer | Question Turned On | Hypotheses | Buildable Primitives | Dominant Limit Hit | Status |
| :---: | :--- | :---: | :---: | :--- | :--- |
| **Layer 1** | 2026 dense Transformer defaults | `H1–H7` | `7` | Bandwidth, radial gauge, uniform depth | **Build now (Scale-1/2)** |
| **Layer 2** | Hone's own Layer-1 fresh defaults | `H8–H14` | `7` | $O(T^2)$, $O(N^2)$, $O(d^2)$, $O(L)$, bolted tools | **Build now (Scale-1/2)** |
| **Layer 3** | Layer-2 manifold, point-state & CMOS defaults | `H15–H19` | `5` | Fixed curvature/point state, passive loop, CMOS | **Horizon (Scale-3/4)** |
| **Layer 4** | Layer-3 static basis, raw input & frozen codec | `H20–H22` | `3` | Basis stall, sensory nuisance, static grammar | **Horizon (Scale-4)** |
| **Layer 5** | Irreversible bit erasure in computation | `H23` + 4 Walls | `1` | Landauer $k_B T \ln 2$, Rice, Shannon $R(D)$, Gödel/Lawvere | **Physical floor** |
| **Layer 6** | The four physical & mathematical walls | `None` | `0` | Tautology / unfalsifiable metaphysics | **STOP PEELING** |

---

### Live Milestone Checklist
- [x] **Scale-0A:** Seal `docs/PREREGISTRATION.md` (`H1–H14` base + Addendum A `H15–H23` to bedrock), `docs/ARCHITECTURE.md`, and `docs/COMPUTE_ROADMAP.md` (PR #2)
- [x] **Scale-0B:** Pure-`Init` Lean `4.36.0` formal core covering `H1–H23` + Layer-6 stop predicate (`103/103` literal `[]` axioms, `leanchecker --fresh HoneCore RC=0`, CI green)
- [ ] **Scale-0C:** Reference Python/C11 engine & AVX2/NEON ternary/Voronoi kernel bit-exact oracle verification
- [ ] **Scale-1A:** `15M–30M` multi-seed controlled ablation ladder for Layer-1 (`H1–H7`) vs matched baselines & nulls
- [ ] **Scale-1B:** `15M–30M` multi-seed controlled ablation ladder for Layer-2 (`H8–H14`) vs matched baselines & nulls
- [ ] **Scale-1C:** Pairwise braiding & destructive-interference seam audit (`Quant × Contraction`, `Butterfly × Delta`, `Proximal × Implicit`, `Woodbury × Wishart`)
- [ ] **Scale-2:** Full-stack `Hone-0` (`125M–350M`) survivor build + live laptop CPU SRAM latency, DRAM traffic, and power/energy telemetry
- [ ] **Scale-3:** Open weights, standalone zero-dependency C11 edge runtime, proof-carrying operator patch registry, and gated Layer-3 horizon probes (`H15–H19`)
- [ ] **Scale-4:** Gated Layer-4/5 horizon probes (`H20–H23`, exact bit-erasure accounting in `J / bit collapsed`)

---

### Hypothesis Ledger (`H1–H23`)
| ID | Stratum | Mechanism | Formal Core | Scale-1/2 Status | Horizon Status |
| :---: | :---: | :--- | :---: | :--- | :--- |
| `H1` | L1 | Decoupled addressable memory vs compact core | Blueprint | Pending | — |
| `H2` | L1 | Canonical $S^{d-1}$ gauge + `0-bpw` RoPE key-bias & Poisson init | Certified (`14+9` thms) | Pending | — |
| `H3` | L1 | Adaptive-depth contractive iteration & residual halting | Certified (`4` thms) | Pending | — |
| `H4` | L1 | Continuous latent refinement buffer + discrete codec | Blueprint | Pending | — |
| `H5` | L1 | Failure-boundary unit-mean MDL objective | Certified (`7` thms) | Pending | — |
| `H6` | L1 | Native spherical Voronoi / ternary SRAM C11 arithmetic | Certified (`9` thms) | Pending | — |
| `H7` | L1 | Wishart-pullback ($g_a = J^\top J + aI$) orthogonal adapters | Certified (`9` thms) | Pending | — |
| `H8` | L2 | Algebraic fast-weight compilation (Woodbury rank-$r$) | Certified (`6` thms) | Pending | — |
| `H9` | L2 | Multigrid coarse-to-fine V-cycle refinement | Certified (`2` thms) | Pending | — |
| `H10` | L2 | Data-gauge quotient training (canonical normal forms) | Certified (`3` thms) | Pending | — |
| `H11` | L2 | Structured orthogonal butterfly / Cayley / Householder blocks | Certified (`6` thms) | Pending | — |
| `H12` | L2 | Delta-sparse event-driven predictive refinement | Certified (`3` thms) | Pending | — |
| `H13` | L2 | Alternating neuro-algebraic proximal splitting | Certified (`2` thms) | Pending | — |
| `H14` | L2 | $O(1)$-memory implicit adjoints & proof-carrying patches | Certified (`3` thms) | Pending | — |
| `H15` | L3 | Dynamic-rank mixed-curvature fibre bundles ($\mathbb{H}^k \times S^m \times \mathcal{S}_{\mathrm{symp}} \times \mathcal{D}$) | Certified (`6` thms) | — | Gated on Scale-1/2 |
| `H16` | L3 | Set-valued / multi-modal distributional refinement | Certified (`4` thms) | — | Gated on Scale-1/2 |
| `H17` | L3 | Runtime Pareto-front conditioning $(\beta_{\mathrm{compute}}, \beta_{\mathrm{bits}}, \beta_{\mathrm{risk}})$ | Certified (`3` thms) | — | Gated on Scale-1/2 |
| `H18` | L3 | Closed-loop active experimental refinement ($O(\log(1/\varepsilon))$ bisection) | Certified (`3` thms) | — | Gated on Scale-1/2 |
| `H19` | L3 | Thermodynamics-native analog/photonic $T_\theta$ + crisp digital $\Pi_{\mathcal{C}}$ | Certified (`2` thms) | — | Gated on Scale-1/2 |
| `H20` | L4 | Stall-triggered reflexive basis/symmetry discovery (bounded Levin search) | Certified (`4` thms) | — | Gated on Scale-3 |
| `H21` | L4 | Decision-quotient / Blackwell-sufficient sensory compression | Certified (`2` thms) | — | Gated on Scale-3 |
| `H22` | L4 | Dyadic co-evolving operator/concept codebooks (lossless MDL) | Certified (`3` thms) | — | Gated on Scale-3 |
| `H23` | L5 | Landauer-optimal reversible refinement (`J / bit collapsed`) + 4 Hard Walls | Certified (`4+4` thms) | — | Physical floor / Scale-4 |
