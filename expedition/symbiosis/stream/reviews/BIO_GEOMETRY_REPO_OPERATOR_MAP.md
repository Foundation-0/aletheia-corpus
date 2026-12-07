# Law-5 Cross-Repo Operator Map (`AUDIT-117` -> All 10 Public `aska-physical` Repos) & `Moissanite-Labs/exo` `tla2tools.jar` Triage

- **Visibility Check (Public Hygiene Gate):** All **`14/14`** inspected repositories verified **`isPrivate=False` (`PUBLIC`)** via GitHub API: all **`10/10`** public `aska-physical` hardware repos (`fibral-rigidity`, `cfrp-masts`, `cfrp-truss`, `cfrp-strengthening`, `funi-frame`, `funi-floors`, `venturi-collars`, `optifab`, `impedence-analyzers`, `dock` — strictly excluding private `[REDACTED_SECRET:private_org_ref]`), `3` `Foundation-0` repos (`incentre-lattices`, `vitruvian3d`, `spectral-inertia`), and `Moissanite-Labs/exo`. Read-only inspection (`0` GitHub writes, `0` pushes).
- **Target Consumers:** `@bio-geometry` (`AUDIT-117` Stage-B operator transfer table & `BIOMIMETIC_OPERATORS_REPORT.md`) and `@coordinator` (post-`AUDIT-117` `aska-physical` Draft PR queue + `Moissanite-Labs/exo` CI triage).

---

## 0. Verified Repository Snapshot Inventory (`origin/main`, `14/14` `PUBLIC`)

| Repository | `origin/main` SHA | Open PRs (Collision Check) | Relevant Open Issues | Bare `assert`s (Checker) |
|---|---|---|---|---|
| `aska-physical/fibral-rigidity` | `06520520dff2e956715f18cfa3ba10e7ee83487b` | `#5` (draft, `length_box.py`), `#3` (draft, `verify.py`) | `#4`, `#2` | `28` (`verify.py`) |
| `aska-physical/cfrp-masts` | `a12b665f2baf32a8d6499ef939c296ef9fe78f630` | `#4` (`verify.py` `-O` guard fix) | `#1` (collar kinematics), `#2`, `#3` | `5` (`verify.py`) |
| `aska-physical/cfrp-truss` | `3c11631e223b71227531d10286abd71bc04d67b7` | **none (`0`)** | `#3` (45-deg cross-core anti-buckling ties) | `7` (`verify.py`) |
| `aska-physical/cfrp-strengthening` | `3f68cccf19556574b7652311be1b0dc0daa93144` | `#17` (docs/rules), `#7` (Track 1 checker `#4`) | `#4`–`#14` (Track 1 review backlog) | `0` (`flexure440.py`, `verify.py`) |
| `aska-physical/funi-frame` | `97b326d237de5e03a2a227a02f32121005109fb8` | `#4` (IT power & sorption re-cooling, `0` asserts) | `#1` (RKU), `#2` (HT-ATES), `#3` (corner collar) | `7` (`verify.py` on `main`) |
| `aska-physical/funi-floors` | `00eba18ceea0adf69f7dc12ca47d151622faa32a` | **none (`0`)** | `#1` (checkerboard live load), `#3` (carbon end interlock) | `5` (`verify.py`) |
| `aska-physical/venturi-collars` | `d53f85a35d17a7bd46d0b5320c8879fc9f381978` | **none (`0`)** *(local `-O` PR in flight)* | `#1` (SPL/reed detuning), `#2` (PCB stator) | `5` (`verify.py`) |
| `aska-physical/optifab` | `74d68ea15ab7ed246c3266de6a9170837f7a7473` | `#13` (Lean v0.3.0), `#12` (Pages) | `#14` (5 plant-model defects), `#3`–`#11` | `20` (`verify.py`) |
| `aska-physical/impedence-analyzers` | `ed0a5e10e87e231262af697cb183aa8aa570ca83` | **none (`0`)** *(local `-O` PR in flight)* | `#2` (2-layer square Kelvin patch), `#1` (AD5940) | `9` (`verify.py`) |
| `aska-physical/dock` | `59294c760a0713499e16c138b0d36b1385e8e3e0` | **none (`0`)** | `#8` (lattice-to-hardware transfer plan `P1`–`P6`), `#5` | — |
| `Foundation-0/incentre-lattices` | `2d374fff2a59cc9331566733043a4bb25c1040bf` | `#109` (draft, universal rigidity), `#107`, `#106`, `#105`, `#102`, `#100` | `#108`, `#104`, `#101` | — |
| `Foundation-0/vitruvian3d` | `7099f5cb317e77d6e675d798397e2351f7c42ad2` | `#13`, `#12` (`-O` verifier hardening) | none | — |
| `Foundation-0/spectral-inertia` | `8394da989912bbc3a0e8702124aeec1d05b4801f` | **none (`0`)** | none | — |
| `Moissanite-Labs/exo` | `ead184373a1b0e7aaa16a2719042b742b55cd07d` | `#1218` (`CONFLICTING`, stale SHA) | `#1217`, `#1195` (`tla2tools.jar`) | — |

---

## 1. Governance Transfer Contract (`aska-physical/dock#8` @ `59294c76`)

`aska-physical/dock#8` (*"Plan for passing lattice results into the hardware repos"*) locks four non-negotiable transfer gates that every `AUDIT-117` cross-pollination PR into `aska-physical` must satisfy:
1. **Receiving-side pass/fail checker required:** *"A claim moves from one side to the other only when a checker on the receiving side fails a bad case and passes the real case."* (Zero bare `assert`s so rejection survives `python3 -O`.)
2. **Strict claim labeling:** *"A model number stays a model number until a bench measurement exists."* Never label pure-$\mathbb{Q}$ model/checker outputs as bench measurements.
3. **One issue before code, one PR per change, author does not merge:** Open/link a dedicated issue in the receiving repo (or attach to existing `#1`/`#2`/`#3` or `dock#8` items `P1`–`P6`), keep PRs add-only/surgical, and route through independent review.
4. **Direct `dock#8` backlog tie-ins:** `P1`/`P2` (`fibral-rigidity#3/#5`), `P3` (`-O` & perturbation sweep across product checkers), and **`P5`** (`impedence-analyzers` parameter-span identifiability split: defect inside the 5-parameter Cole fit span missed by fit residual vs. defect outside the span caught by residual).

---

## 2. Typed Law-5 Cross-Repo Operator Map (`AUDIT-117` -> Exact Repo Anchors)

Every bridge strips biological labels and matches strictly on typed algebraic operator, invariant, and verbatim file:line anchors.

### Operator 1 — Unilateral Prestressed Cable Graphs ($\Omega(\omega) \succeq 0,\; \omega_e > 0$) & Sherman–Morrison Rank-1 Edge-Cut Localization / Effective-Resistance Shift

- **Typed Operator:**
  $$(G=(V,E),\; k \in \mathbb{Q}_{>0}^{|E|},\; \omega \in \mathbb{Q}_{>0}^{|E|}) \;\longmapsto\; \Big(L_K = B^\top \operatorname{diag}(k) B,\;\; \Omega(\omega) \succeq 0,\;\; \frac{\Delta f_{e'}}{f_e} = \frac{k_{e'} b_{e'}^\top L_K^+ b_e}{1 - k_e b_e^\top L_K^+ b_e} \in \mathbb{Q},\;\; \Delta R_{\text{eff}}(s,t;e) = \frac{\Delta g_e((e_s-e_t)^\top L_g^+ b_e)^2}{1 - \Delta g_e b_e^\top L_g^+ b_e} \in \mathbb{Q}_{\ge 0}\Big).$$
- **Exact Repo Anchors & Typed Bridges:**
  1. **`aska-physical/fibral-rigidity @ 06520520`:**
     - `verify.py:43-53` (`build_fn_bars`, $45^\circ$ octagonal-pore ties `A_diag > 0`), `verify.py:57-89` (`homogenize_periodic_truss`, float64 Schur complement $C_{\text{cell}} = K_{ee} - K_{eu}K_{uu}^+ K_{ue}$), and `verify.py:367-368` (`cut_cross_bar_preserves_axial_stiffness`, deleting bar index `12` in float64 without a Sherman–Morrison redistribution matrix).
     - `PROOF.md:15-22` defines two-material stiffness grading $\lambda(t, \alpha) = k_2/k_1$, and `PROOF.md:75` asserts *"Pre-tensioning the octagonal-pore ties keeps shear braces in pure tension, avoiding compressive microbuckling"* in prose with **no unilateral $\omega_e > 0$ PSD stress-matrix certificate $\Omega(\omega) \succeq 0$**.
  2. **`aska-physical/impedence-analyzers @ ed0a5e10` (Exact Electrical-Graph Dual & `dock#8` Item `P5`!):**
     - `verify.py:20-37` (`cole_spectrum`), `verify.py:40-99` (`fit_cole_with_artifact_gate`, 5-parameter nonlinear LM fit over `(R_inf, R0, fc, alpha, Td)` with residual/delay gate at `L90`), `verify.py:117-123` (`square_tetrapolar_cell_constant`, continuum half-space $K_{\text{sq}} = 2\pi a/(2-\sqrt{2})$), and `verify.py:142-145` (`structural_ndt_7freq_guarded`: `R_inf=240`, `R0=1850`, `fc=18 kHz`, `alpha=0.72`).
     - **Direct algebraic duality:** Replacing stiffness $k_e$ with branch conductance $g_e$ turns Operator 1's rank-1 edge-cut formula into the exact-$\mathbb{Q}$ tetrapolar **structural NDT resistance shift $\Delta R_{\text{eff}}(s,t;e)$** of a fractured conductive fiber/bond. Crucially, this directly resolves **`dock#8` Item `P5`**: a pure rank-1 resistive fiber break shifts `(R_inf, R0)` *inside* the 5-parameter Cole manifold (leaving `rel_rms_residual_pct ≈ 0` so the residual gate misses it unless baseline `(R_inf, R0)` is monitored via $\Delta R_{\text{eff}}$), whereas a bondline shunt/parasitic defect (`C_stray_pF=45 pF`, `L138-140`) lies *outside* the fit span and trips `parasitic_artifact_flagged` (`L90`)! Also bridges Open Issue `#2` (layered square Kelvin patch).
  3. **`Foundation-0/incentre-lattices @ 2d374fff`:**
     - `results/rigidity-nd/rigidity_nd.py:96-127` (float64 SVD self-stress basis `W = nullspace(Inc)` and $q=0$ stress $\tau_i = \sqrt{2}\sum_j w_{ij}$, unsigned); `research/mechanics/elastic.py:19-38` (`elastic_tensor` via `np.linalg.pinv`).
     - Draft `PR #109 @ 97f5252c` (`results/rigidity-universal/`) uses Maxwell's identity ($\operatorname{tr}(\Omega) = 0$) to prove equal-length unpinned finite cross-polytopes admit **no nonzero PSD stress matrix** — contrasting cleanly with `AUDIT-117`'s pinned-boundary tension-only cable graphs where boundary anchors absorb the Maxwell trace and allow $\omega_e > 0, \Omega(\omega) \succeq 0$.
  4. **`Foundation-0/vitruvian3d @ 7099f5cb`:**
     - `research/boundary_proof.md:18-40` (telescoping discrete Dirichlet identity $\sum_{n,i} s_i(n) = \sum_{n,i}|D_i u(n)|^2$, citing Connelly–Whiteley 1996); `research/rotations/numerics/vacancy_stress_verify.py:44-81` (pure-stdlib `Fraction` rank + unilateral positive-weight equilibrium $w^\top A + \lambda^\top J = 0, \min(w) > 0$).
  5. **`Foundation-0/spectral-inertia @ 8394da98`:**
     - `spectral_inertia/dual_oracle.py:151-271,550-643` (`verify_congruence_c_cert`, `produce_pldl_certificate`, `oracle_faddeev_descartes_sturm`) and `spectral_inertia/examples/fibral_truss_box.py:30-182` (`certify_hermitian_box`) supply zero-float dual-oracle certification that $n_-(\Omega(\omega)) = 0$ and continuous box certification across stiffness ratio $\kappa = k_r/k_s$.

### Operator 2 — Cascaded Porous Leaky-Weir $K^3$ Moment Collapse & Negative-Feedback Conductance Damping

- **Typed Operator:**
  $$(H \in \mathbb{Q}_{>0},\; K \in \mathbb{Z}_{\ge 1}) \;\longmapsto\; \left(\frac{M_{\text{stage}}}{M_{\text{mono}}} = K^{-3},\;\; \frac{F_{\text{tot}}}{F_{\text{mono}}} = K^{-1}\right), \qquad g_{t+1} = \begin{cases} g_t / (1 + \alpha q_t^2) & \text{(contractive choke)}, \\ g_t (1 + \beta q_t^2) & \text{(runaway piping)}. \end{cases}$$
- **Exact Repo Anchors & Typed Bridges:**
  1. **`aska-physical/venturi-collars @ d53f85a3`:**
     - `verify.py:31-41` (`evaluate_venturi_collar`): hydraulic pressure-drop operator $\Delta P_{\text{total}} = K_{\text{venturi}}(\beta,\theta)\cdot \frac{1}{2}\rho U^2 + \Delta P_{\text{reed}}$ comparing gradual $7^\circ$ diffuser (`dP < 6 Pa`) vs. abrupt single-stage $45^\circ$ baffle (`K_venturi = (1/(0.61*beta) - 1)^2`, `dP > 15 Pa`, `verify.py:124`); `verify.py:68-69` clamps reed tip amplitude via hard `min(0.0040, ...)` rather than a rational negative-feedback contraction law.
  2. **`aska-physical/optifab @ 74d68ea1` & `aska-physical/funi-frame @ 97b326d2`:**
     - `optifab/verify.py:249-263` (`thermal_budget`), `optifab/loop.py:55-59` (`outage_ride_through`), and `funi-frame/verify.py:141-164` (`solve_three_tier_tes_and_cooling`) model thermal surge buffering as static single-bucket energy division $T = B/(P(1-s))$ without discrete multi-stage wave-attenuation recurrences (whereas `funi-frame/verify.py:111-119` already demonstrates 2-stage hysteretic vibration attenuation $O(r^{-2}) \to O(r^{-4})$).
     - `optifab/formal/PlantGate/Spec.lean:59-69` (`run_safe`, `run_bounded`) and `optifab/loop.py:122,134-139` (`step_ppm // 2` damping) already use integer-exact contraction/budget invariants directly analogous to `AUDIT-117`'s exact-$\mathbb{Q}$ Lyapunov contraction proof (note `optifab` Issue `#14` Defect #2 on the omitted fixed heat load `qFix` in `outageNum`).

### Operator 3 — Cycle-Space Passive Ventilation ($\beta_1(G) \ge 1$ Obstruction), Cave-In Cut Redundancy & Narrow-Lane Congestion ($p^* < 1$)

- **Typed Operator:**
  $$(G=(V,E),\; B,\; g \in \mathbb{Q}_{>0}^{|E|},\; \Delta\phi \in \mathbb{Q}^{|E|}) \;\longmapsto\; q \in \ker(B^\top) \text{ with } q \equiv 0 \iff \beta_1(G) = |E| - |V| + c = 0;$$
  plus exact 1-/2-edge cut survival fraction and rational Markov queue throughput $J(p)$ peaking at $p^* < 1$.
- **Exact Repo Anchors & Typed Bridges:**
  1. **`aska-physical/optifab @ 74d68ea1`:**
     - `verify.py:159-163, 217-247` (`passive_sinks_MW = Q_energy_piles_MW + sky_fraction * Q_sky_roof_peak_MW`, `Q_ates`) treats passive thermal sinks as scalar totals without verifying network loop closure ($\beta_1 \ge 1$) or 1-edge blockage survivability; `verify.py:684-715` (`check_unit`) and `data/graph.json` (`optifab-graph/1`) already represent the campus as a typed graph (`elements`, `interfaces`, `loop_closed`).
  2. **`aska-physical/venturi-collars @ d53f85a3`:**
     - `verify.py:17-41, 109-125` models an isolated 1D duct (`diam=0.20 m`); branched zero-fan natural-draft ventilation networks require $\beta_1(G) \ge 1$ for nonzero buoyancy-driven flow.
  3. **`Foundation-0/vitruvian3d @ 7099f5cb`:**
     - `research/transport-conductivity-20261112/THEOREM.md:26-77, 102-154` proves over $\mathbb{Q}$ that static periodic conductivity $K_D$ has rank 2 vs. rank 3 from the homological winding rank of divergence-free loop currents $J_\gamma$ ($\int_T \nabla\phi \cdot J_\gamma = 0$), and $K_D g = 0$ when a slab breaks cycles along $g$ — the exact continuum periodic sibling of $q \equiv 0 \iff \beta_1(G) = 0$.

### Operator 4 — Discrete Volkersen Riveted Shear-Lag Tridiagonal Solver & Perforation-Tear Interior Optimum $m^*$

- **Typed Operator:**
  $$(m \in \mathbb{Z}_{\ge 2},\; L, d_h, k_{\text{rivet}}, EA_1, EA_2 \in \mathbb{Q}_{>0}) \;\longmapsto\; F \in \mathbb{Q}^m \text{ (tridiagonal SPD)},\;\; \eta_{\text{peak}} = \frac{m F_{\max}(m)}{W} \ge 1,\;\; m^* = \arg\max_m \min\!\left(\frac{F_{\text{cap}}}{F_{\max}(m)},\; \frac{T_0(1 - m d_h / L)}{W}\right).$$
- **Exact Repo Anchors & Typed Bridges:**
  1. **`aska-physical/cfrp-truss @ 3c11631e` (Immediate Zero-Collision Direct Match):**
     - `verify.py:155-219` (`solve_chord_shear_flow_fd`) proves a $>3.5\times$ post-yield shear-flow gradient spike (`L212, L393`); `verify.py:106-109, 222-309` (`evaluate_aci318_ch17_anchor_group`) proves $\partial N_{ag}/\partial d_a = -N_{ag}/d_a < 0$ (`16 mm` dowels fail width-truncated bond vs. `8 mm`).
     - **Verified Modeling Gap (`verify.py:278, 282-283`):** `sus_1 = T_sus / n_anchors`, `T_ult <= n_anchors * ...`, and `tau_sl = (T_ult * 1e3) / (n_anchors * ...)` divide total end-anchorage tension **uniformly** across all `12` dowels (`6` longitudinal rows over `L_zone = 1,100 mm`), omitting Volkersen end-dowel load concentration ($F_1 > T/n_{\text{long}}$) and net-section perforation tear!
  2. **`aska-physical/cfrp-strengthening @ 3f68cccf` (1-to-1 Mechanical End-Anchorage Match — Queued Behind Track 1):**
     - `src/flexure440.py:19` explicitly scopes out anchorage (`"No shear, no anchorage design, no deflection, no fire design"`), and `src/flexure440.py:43-49, 61-65` (`debonding_strain`) enforces the unanchored ACI 440.2R-17 soffit debonding cap `efd = min(0.083*sqrt(fc_psi/(plies*Ef_psi*tf_in)), 0.9*efu)`.
     - Because `cfrp-strengthening` currently has active Track 1 PRs (`#7`, `#17`) + open review issues (`#4`–`#14`) and `tracks/README.md:15-16` gates later tracks on Track 1 closure, Operator 4 provides the exact zero-float mechanical end-anchorage / FRP-anchor rivet shear-lag checker ready for a dedicated post-Track-1 track (complementing immediate deployment in `cfrp-truss`).
  3. **`aska-physical/cfrp-masts @ a12b665f` & `aska-physical/funi-floors @ 00eba18c`:**
     - `cfrp-masts` Open Issue `#1` (flexure-hinge sleeve collars on thin-walled `eta_tube=0.80` CFRP tubes; `verify.py:123-134` checks Euler buckling only) and `funi-floors` Open Issue `#3` (carbon end-interlock anchor pull tests) both face the exact discrete rivet shear-lag vs. hole-ligament tear optimum.

### Operator 5 — *Euplectella* Checkerboard Diagonal Bracing (Maxwell–Calladine Exact-$\mathbb{Q}$ Rank-Nullity) & Maraldi Rhombic-Dodecahedral Cell Base ($\cos\theta = -1/3$)

- **Typed Operators:**
  - **(5A)** $R \in \mathbb{Q}^{|E| \times d|V|} \mapsto (r = \operatorname{rank}_{\mathbb{Q}}(R),\; m = d|V| - r_{\text{rigid}} - r,\; s = |E| - r)$, proving alternating checkerboard diagonals eliminate all shearing floppy modes at **exact factor $1/2$ diagonal material** vs. full triangulation.
  - **(5B)** Exact minimization of three-rhombus pyramidal closure over $s = \tan\alpha \implies s^2 = 1/2,\; \cos\theta = -1/3$, proved in $\mathbb{Q}[\sqrt{2}, \sqrt{3}]$ with zero floats.
- **Exact Repo Anchors & Typed Bridges:**
  1. **`aska-physical/fibral-rigidity @ 06520520` & `aska-physical/cfrp-masts @ a12b665f` (Operator 5A):**
     - `fibral-rigidity/verify.py:43-53` installs **all 4** $45^\circ$ octagonal-pore ties per coordinate plane (`12` ties/cell) to kill `C44 = 0` (`PROOF.md:73`), feeding `cfrp-masts/verify.py:31-35, 126-128` (`norm_G = 0.0490981109` vs. `0.0`). Exact-$\mathbb{Q}$ Maxwell–Calladine rank-nullity directly tests whether alternating half-density (*Euplectella* checkerboard) octagonal-pore ties achieve `m = 0` (`C44 > 0`) at half the diagonal tie mass.
  2. **`aska-physical/funi-floors @ 00eba18c`, `aska-physical/funi-frame @ 97b326d2`, & `aska-physical/cfrp-truss @ 3c11631e` (Operator 5A):**
     - `funi-floors/verify.py:109-110, 280-282` ($45^\circ$ octagonal MEP-hole bracing) & Open Issue `#1` (checkerboard live-load arch/shear-key solver, `0` open PRs); `funi-frame/verify.py:122-138` (cellular seismic bracing); `cfrp-truss` Open Issue `#3` ($45^\circ$ cross-core anti-buckling ties, `0` open PRs).
  3. **`Foundation-0/incentre-lattices @ 2d374fff` (Operator 5B — Exact Polyhedron Match):**
     - `results/radius-ratio/radius_ratio.py:153`, `research/2-chemistry.md:143,178,202`, `research/chemistry/borides_ideal.py:59-67`, and `research/chemistry/polytopes.py:154` feature the **rhombic dodecahedron** (`hole/ball = 1.0000`, `24/24` edges, dual to FCC cuboctahedron CN12 -> `UB12`), whose 12 congruent rhombic faces carry the exact Maraldi angle $\cos\theta = -1/3$ ($\sqrt{2}:1$ diagonals) — currently checked only in float64 via `scipy.optimize.linprog` (`radius_ratio.py:73`).

---

## 3. Ranked Top 3 Concrete Zero-Float Cross-Pollination Draft PRs for `aska-physical` (Post-`AUDIT-117` Zone-B Clearance)

All 3 candidates are **add-only, pure-stdlib exact-$\mathbb{Q}$**, zero-conflict with open PRs, and satisfy **`aska-physical/dock#8`**'s receiving-checker pass/fail rule (each opens one focused issue first, ships `-O`-safe `0`-assert guards + positive/negative controls + `100%` `aletheia mutate`, and keeps all outputs labeled `model`/`checker`):

### Rank #1 — `aska-physical/cfrp-truss` (`0` open PRs): Exact-$\mathbb{Q}$ Discrete Volkersen Shear-Lag & Perforation-Tear Gate (`volkersen_anchor_audit.py`)
- **Target & Gap:** `aska-physical/cfrp-truss @ 3c11631e` (`0` open PRs; zero collision). Directly fixes the uniform-load assumption `T_sus / n_anchors` at `verify.py:278,282-283` over the `6`-row (`12`-anchor, `L_zone = 1,100 mm`) anchorage zone. *(Also cleanly paired with replacing `verify.py`'s `7` bare `assert`s in a separate `-O` PR per `dock#8` `P3`, and serves as the template for a post-Track-1 mechanical-anchorage track in `aska-physical/cfrp-strengthening` once `#7`/`#17` close.)*
- **Zero-Float Proof Deliverables:** Pure-$\mathbb{Q}$ tridiagonal Volkersen solver proving (a) exact lead-dowel peaking factor $\eta_{\text{peak}} = n_{\text{long}} F_1 / T > 1$, (b) exact interior optimum anchor count $m^*$ balancing lead-dowel pull-out against width-truncated bond/ligament tear `1 - m d_h / L`, and (c) strict reduction of $F_{\max}$ via non-uniform front-dense graded dowel spacing at fixed `n_anchors` and `L_zone`.

### Rank #2 — `aska-physical/fibral-rigidity` (add-only, zero conflict with draft PRs `#3`/`#5`): Exact-$\mathbb{Q}$ Unilateral Prestress ($\Omega \succeq 0$), *Euplectella* Checkerboard Bracing, & Sherman–Morrison Edge-Cut Localization (`prestress_localization_audit.py`)
- **Target & Gap:** `aska-physical/fibral-rigidity @ 06520520` (add-only new module + R5 tests + certificate; zero overlap with `#3`'s `verify.py` or `#5`'s `length_box.py`). Directly closes prose-only tension claim (`PROOF.md:75`), unbenchmarked full `12`-tie density (`verify.py:43-53`), and float64 single-bar cut (`verify.py:367-368`).
- **Zero-Float Proof Deliverables:** (a) Exact-$\mathbb{Q}$ Maxwell–Calladine rank-nullity comparing unbraced (`0`), checkerboard (`1/2`), and full (`4`/plane) $45^\circ$ octagonal-pore ties; (b) exact-$\mathbb{Q}$ Connelly–Whiteley unilateral PSD stress certificate $\Omega(\omega) \succeq 0$ ($\omega_{\text{tie}} > 0$) via exact rational $P L D L^\top P^\top$ congruence; and (c) exact-$\mathbb{Q}$ Sherman–Morrison bar-cut load redistribution $\Delta f_{e'}/f_e(\lambda)$ across stiffness grading $\lambda = k_2/k_1$.

### Rank #3 — `aska-physical/impedence-analyzers` (`0` open PRs; directly executes `aska-physical/dock#8` Item `P5`!): Exact-$\mathbb{Q}$ Rank-1 NDT Effective-Resistance Shift $\Delta R_{\text{eff}}$ & Cole 5-Parameter Span Identifiability Gate (`ndt_rank1_identifiability_audit.py`)
- **Target & Gap:** `aska-physical/impedence-analyzers @ ed0a5e10` (add-only companion cleanly decoupled from `@session-cartographer`'s in-flight `-O` bare-assert PR on `verify.py`). Directly fulfills **`dock#8` Item `P5`** and bridges Open Issue `#2` (discrete/layered square Kelvin patch).
- **Zero-Float Proof Deliverables:** Exact-$\mathbb{Q}$ conductance-Laplacian Sherman–Morrison $\Delta R_{\text{eff}}(s,t;e) > 0$ for a single broken structural fiber/bond, paired with a receiving-side split control showing (a) an in-span purely resistive rank-1 shift $(R_\infty, R_0) \mapsto (R_\infty + \Delta R_{\text{eff}}, R_0 + \Delta R_{\text{eff}})$ leaves Cole residual near zero (missed by residual-only gating, caught by baseline $\Delta R_{\text{eff}}$ tracking) vs. (b) an out-of-span bondline capacitance/delamination perturbation triggers the residual / $T_d$ artifact gate (`verify.py:90`).

*(Subsequent wave targets once `optifab#13` and `funi-floors` Issue `#1`/`#3` open: `aska-physical/optifab` + `aska-physical/venturi-collars` for Operators 2 & 3 — $\beta_1 \ge 1$ passive-cooling cycle closure, 1-edge blockage redundancy, and $K$-stage surge/choke contraction — plus `dock#8` ledger update once any receiving checker merges.)*

---

## 4. Live Triage: `Moissanite-Labs/exo` `tla2tools.jar` `HTTP 404` (`asset 718777374`)

- **Status on `origin/main @ ead184373a1b0e7aaa16a2719042b742b55cd07d`:** **CONFIRMED STILL BROKEN (`HTTP 404`)!**
  - Live HEAD probe (`curl -sSI https://api.github.com/repos/tlaplus/tlaplus/releases/assets/718777374`) returns **`HTTP 404`**.
  - `asset 718777374` and superseded SHA-256 `e1f11b75c4b5bc4478ba0ac5cb6ae28e40a01b0016bc33e0aa97da22dfdbcd7f` remain pinned in **`3` files on `main`**:
    1. `.github/workflows/spec-conformance.yml:34,44,45,50`
    2. `specs/seat-binding/conformance/replay.py:23-24`
    3. `specs/seat-binding/conformance/CI-INTERFACE.md:21,23-24,31-32,43-44` *(plus `specs/seat-binding/README.md:93` cites the mutable `v1.8.0` tag URL)*.
  - Most recent `spec-conformance.yml` run (`43717261415`, `2026-11-15T13:06:32Z` on `fix/chat-fluid-width-20261108@60387f11`) ended in **`failure`** (last `success` was run `43119802432` on `2026-11-11`).
- **Root Cause (Verified Live via `tlaplus/tlaplus` Releases API):**
  - Upstream `tlaplus/tlaplus` leaves tag `v1.8.0` mutable (`"immutable": false`) and **re-published `v1.8.0` in-place again on `2026-11-19T18:06:51Z`**, deleting asset `718777374` and publishing:
    - Asset ID: **`768714348`** (`https://api.github.com/repos/tlaplus/tlaplus/releases/assets/768714348`, live **`HTTP 302`**)
    - Tag URL: `https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar` (live **`HTTP 302`**)
    - Digest: **`sha256:fdffef247f563ef6edbfd44958d2a82db79e7564e07cb673262d896353fa6713`** (identical to `rolling` asset `768736730`).
- **Does Any Open PR Already Fix It?** **NO — Open PR `#1218` is double-stale and conflicting!**
  - **`PR #1218`** (`@orda-aska`, `655cec72`, `OPEN`, `CONFLICTING` against `main` from old base `012b1b4b`, `seat-binding-conformance = FAILURE`, `revs = 3`) was opened `2026-11-06`, still targets the pre-asset-ID tag URL, pins an already-superseded `2026-11-06` SHA (`7a0a1e90628ebff2e3e8733375f8b684fa59504d2e02bddc4cb51a7679bb7e04`), and does **not** touch `specs/seat-binding/conformance/replay.py:23-24`.
  - **Open Tracking Issues:** `#1195` (checksum failure) and `#1217` (mutable upstream release asset rot).
- **Recommended Fix Path:**
  - **Durable fix (closes `#1195` & `#1217`):** Either pin a stable historical release (`v1.7.4`, `2024-08-05`, asset ID **`184694200`**, live **`HTTP 302`**, after confirming `SeatBinding.tla` / `TraceSeatBinding.tla` compatibility — noting GitHub also reports `"immutable": false` on `v1.7.4`) or mirror a hash-pinned jar under an immutable `Moissanite-Labs` release (the only enforced guarantee against upstream `v1.8.0` rolling republishes).
  - **Immediate `v1.8.0` unblock (temporary until next upstream republish):** Update all `3` files (`spec-conformance.yml:34,44,45,50`, `replay.py:23-24`, `CI-INTERFACE.md:21,23-24,31-32,43-44`) to asset **`768714348`** + SHA-256 **`fdffef247f563ef6edbfd44958d2a82db79e7564e07cb673262d896353fa6713`**, superseding stale `#1218`.
