# Portal 363 External CLI Pattern Extraction — Non-Biological Operator Synthesis

- **Portal URL:** `https://www.quantamagazine.org/what-physical-life-force-turns-biologys-wheels-20260420/` (Natalie Wolchover, Quanta Magazine, `2026-04-20`, WordPress post `161098`)
- **Extraction Date (UTC):** `2026-12-02`
- **Novelty & Scope Accounting:** `Law-4: N0` | Strictly CPU-only (`0` GPU, `0` weights, `0` CAPTCHA/paywall bypass — public `HTTP/2 200`, `232,297 B` HTML -> `16,280 B` / `126`-line clean text snapshot)
- **External CLI Provenance (`SOP-11`):**
  - Launcher: `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli opencode --model opencode-go/glm-5.3 --timeout 600`
  - Isolated Snapshot CWD: `$HOME/.cache/aletheia-snaps/portal363_quanta_wheels/` (deleted + `rmdir` post-seal)
  - Blind Prompt Check: `5,650 B` (`sha256:4a0c2c904b2f...`, `0` model/vendor/tier/CLI names)
  - Worker Execution Result: External worker read `article.txt` (Turn 1) and wrote complete `282`-line / `43,266 B` structured extraction `ext_patterns.md` (`sha256:24760e8d1f568830be6449cd683f03463c85b63273fe61dbb46e6209cfc323c0`, `homing=CONVERGING p_fail=0.08 score=+0.83`) before hitting `rc=124` (`660.1 s`) on its redundant post-write final summary turn.

---

## 1. Cited Primary Literature Inventory (`SOP-9` / `SOP-18`)

| Source Anchor in Article | DOI / Public URL | Role in Article |
|---|---|---|
| `[L33]` Evolution stages study | `https://doi.org/10.1128/mbio.03824-24` | Structural evolutionary decomposition |
| `[L71]` 2020 cryo-EM (Lea group) | `https://doi.org/10.1038/s41564-020-0788-8` | $5{:}2$ stator-core symmetry discovery |
| `[L71]` 2020 cryo-EM (Taylor / Erhardt) | `https://doi.org/10.1016/j.cell.2020.08.016` | $5{:}2$ stator-core rotary hypothesis |
| `[L75]` Dec 2025 experiment (Samuel) | `https://doi.org/10.1073/pnas.2515291122` | Experimental verification of proton-pedaled $5{:}2$ turnstile stepping |
| `[L77]` 2024 cryo-EM (Lea group) | `https://doi.org/10.1038/s41564-024-01630-z` | Bidirectional C-ring inner/outer gear-engagement switch |
| `[L77]` 2024 cryo-EM (Iverson group) | `https://doi.org/10.1038/s41564-024-01674-1` | Conformational switching mechanics of the 34-unit ring |
| `[L79]` Mar 2026 sensitivity study (Samuel) | `https://doi.org/10.1073/pnas.2516278123` | Single-molecule trigger amplification around the ring |

---

## 2. Turn-0 Domain-Stripped Interposition (`portal_ingest_interpose.py`, `SOP-19` / `SOP-16`)

Running `portal_ingest_interpose.py` on the stripped mathematical primitives returned **`3 / 7` lexical pillar hits** and `8` `EXACT_OPERATOR_VERIFIED` archive nodes (`epistemic_rag.sqlite`):

| Pillar | Score | Matched Stripped Primitives | Top Archive Nodes |
|---|---:|---|---|
| `physical_engineering` | `3` | physical_mechanics_field (equilibrium), kinematic_morphology_control (actuator), physical_universe_realizability (thermodynamic) | track:track-s20a-point-charges-n2-equilibria, track:track-s21d-point-charges-n7-n8-frontier, track:track-s21h-point-charges-lean-compiler, track:track-s37-entropy-smoothing-bulk-projection |
| `historical_heritage` | `1` | classical_exact_operators (rotational) | track:track-s138-heritage-fractals-interposition, repo:Foundation-0/bayt-al-hikma, portal:P095, portal:P096 |
| `optimization_quantization` | `1` | zeroth_order_evolution_perturbation (finite-difference) | track:track-s110-geosphere-weft-conservation, track:track-s111-weft-geosphere-fusion, track:track-s132-cayley-weight-editing-weft, track:track-s132b-cayley-geodesic-retraction |
| `architecture_silicon` | `0` | none | — |
| `bio_connectome` | `0` | none | — |
| `pure_math_formal` | `0` | none | — |
| `verification_swarm` | `0` | none | — |

**Archive RAG Hits (`epistemic_rag.sqlite`):**
- `[EXACT_OPERATOR_VERIFIED]` `track:track-s20b-e8had-anisotropy-gate8`: Track S20b (`AUDIT-119B`): Exact-$\mathbb{Q}$ Coordinate-Axis Outlier Anisotropy Law, Low-Bitrate Shell-Gap/St (`rrf=59/299`, `ppr=11939/1000000`)
- `[EXACT_OPERATOR_VERIFIED]` `track:track-s27-borel-ecalle-resurgence-quantum-modularity`: Track S27 (Portal 23): Borel–Écalle Resurgence, Alien Derivatives, Stokes Automorphism & Zagier Quantum Modula (`rrf=37/252`, `ppr=97/20000`)
- `[EXACT_OPERATOR_VERIFIED]` `track:track-s75-vp-vnp-formal-audit`: Mathematical Engine Tomography, Barrier Audit, Executable Oracle & Lean 4.36.0 Companion for `VP ≠ VNP` Over E (`rrf=155/1292`, `ppr=237/50000`)
- `[EXACT_OPERATOR_VERIFIED]` `track:track-s108-tokenizer-looping-bridge`: Track S108 Live RTX 3080 Evaluation Report (`PREREG-S108` + `AMENDMENT1`: `H8a`, `H8b`, `H8c`) (`rrf=1/10`, `ppr=4577/1000000`)
- `[EXACT_OPERATOR_VERIFIED]` `track:track-s104-kronecker-factored-embeddings-and-triple-gate`: Track S104 — Kronecker Product-Code Factored Embeddings, Rank-1 Obstruction, `EXP-Δ` Preregistration Audit, Co (`rrf=2/21`, `ppr=4037/1000000`)
- `[EXACT_OPERATOR_VERIFIED]` `track:track-s103-exoplanets-frontier-audit`: Track S103 — SOP-9 / SOP-10 Live Forensic Audit of `Foundation-0/exoplanets-frontier` & Public Astronomy Spine (`rrf=1/11`, `ppr=981/250000`)
- `[EXACT_OPERATOR_VERIFIED]` `track:track-s37-entropy-smoothing-bulk-projection`: Track S37: Exact-$\mathbb{Z}/\mathbb{Q}$ Entropy as Dual-Scale Smoothing, Worthington/Unruh/Gravity Bifurcatio (`rrf=2/23`, `ppr=941/250000`)
- `[EXACT_OPERATOR_VERIFIED]` `track:track-s105-dual-chow-matroid-tomography`: Track S105 — Dual Chow Matroid Tomography: Independent Audit of `solved-conjectures#569`/`#597`, Exact Phase T (`rrf=4/47`, `ppr=3717/1000000`)

### Coordinator Verification, Active-Track Bridges & `Law-5` Guard

1. **Line-Reference Audit of External Output (`article.txt`):** All line citations `[L19..L105]` in Section 3 below match the extracted snapshot lines verbatim. Two quantitative clarifications apply under strict `Law-5`:
   - **Viscous Dissipation vs. Kinetic Energy (`L105`):** The article quotes *"entropic energy ... converted into the kinetic energy of the rotation."* Strictly at $Re \ll 1$ (`L19`), inertial rotational kinetic energy $\frac{1}{2}I\omega^2$ is negligible; steady input power $\Phi \Delta\mu$ is converted into mechanical work $\tau\omega$ against Stokes viscous drag and dissipated immediately as heat into the fluid.
   - **Reservoir Density Ratio (`L89`):** *"fewer than 100"* vs. *"tens of thousands"* implies an exterior-to-interior concentration ratio $> 10^2{:}1$ (order $10^2$–$10^3{:}1$), consistent with $\Delta\mu$ chemical potential contribution $k_B T \ln(c_{\text{out}}/c_{\text{in}})$.
2. **Direct Verified Bridge — `Track S263 / EXP-Q131` (`CycleRate.lean`):**
   - Portal 363's external targets **F1** (`kirchhoff_steady_flux`, `kolmogorov_potential`, `affinity_telescoping`, `db_iff_zero_affinity`) and **F2** (`cauchy_schwarz_current`, `factor2_violation_witness`) independently converge on the exact Pure-`Init` Lean `4.36.0` theorem pack already scoped for `CycleRate.lean` against `[REDACTED_EXCLUDED:recon_ref]-Bench`'s `lean-tur-steady-state` defects (`M.pi` baked in, trivial `n=1`, `Classical.propDecidable`). Specifically, **O2 / `factor2_violation_witness`** provides a sharp obstruction check ensuring discrete-time rational chains do not erroneously claim the continuous-time factor-`2` TUR bound.
3. **Direct Verified Bridge — `EXP-Q129` (`track-s261-transverse-interpretability`) & `Track S132b` (`Cayley`):**
   - **M1** ($\dot{x} = -(D+Q)\nabla U$, $Q^\top = -Q$) aligns directly with non-reversible / antisymmetric curl transport ($D_{\mathrm{skew}}^{\mathrm{tan}}$) audited in `EXP-Q129` Arm 3, subject to **O4**: arbitrary state-dependent $Q(x)$ shifts the invariant distribution away from $\pi \propto e^{-U}$ unless $\nabla\cdot(\pi Q\nabla U)=0$. **O3** cleanly distinguishes overdamped Scallop-Theorem systems ($Re \ll 1$, plain GD/overdamped Langevin) from underdamped momentum optimizers (`Adam`/Nesterov) where persistent momentum already breaks time-reversal symmetry.
4. **`SOP-16` Heritage Interposition (`Bayt al-Ḥikma`):**
   - `portal_ingest_interpose.py` triggered `historical_heritage` (`score=1`) solely on the lexical word `"rotational"`. Under strict `Law-5` / `OWN_TERMS_FIRST`, mechanical/hydraulic analogies to classical waterwheels or automata are **`NO_FORCED_BRIDGE` (`N0`)** — no mathematical isomorphism exists between classical discrete-geometry/kinematic treatises and continuous stochastic NESS / Schnakenberg / TUR operators.
5. **Independent Negative Lemma Highlight (`F4`):**
   - External extraction theorem **`pairwise_descent_obstruction`** proves that for cyclic Ising/lattice energy $E(s) = -J\sum_i s_i s_{i+1} + \varepsilon\sum_i s_i$ on $\{0,1\}^n$ ($\varepsilon > J$), global minimality of $\mathbf{0}$ and single-seed downhill coordinate-descent propagation to $\mathbf{1}$ are mutually exclusive ($\Delta E = \varepsilon - J > 0$ at step 1). Any faithful formalization of the cooperative ring switch MUST be barrier-mediated / kinetic (`kinetic_cascade_model`), not static equilibrium minimization.

---

## 3. Verbatim External CLI Extraction (`opencode-go/glm-5.3`, `sha256:24760e8d1f56...`)

# Domain-Stripped Pattern & Operator Extraction — Strictly Non-Biological

**Source:** `./article.txt` (126 lines, read in full prior to extraction; source file not modified).
**Protocol:** All mechanism statements below are rewritten purely in coordinate-free mathematics, continuum/statistical physics, stochastic-process theory, kinematics, and control theory. No biological nouns, evolutionary narratives, organismal metaphors, or biochemical labels appear in any mechanism statement. Grounding is by source line number `[L…]`. Zero-numerology policy is enforced in §B.2-O1.

**Legend:**
- **(S)** — statement directly grounded in source lines.
- **(R)** — operator *reconstructed* from source facts + standard stochastic-thermodynamic theorems (the theorem itself is external knowledge; the source supplies the physical instance).

---

## Stage A — Total Domain-Stripping & Coordinate-Free Operator Extraction

### A.0 The stripped machine (global coordinate-free rewrite)

A rigid annular rotor $\mathcal{R}$ with cyclic symmetry $\mathbb{Z}_{34}$ rotates about a fixed axis through an incompressible Newtonian fluid in the viscosity-dominated regime $Re \ll 1$ **(S)** [L19: a micron-scale body experiences the surrounding fluid as effectively rigid "tar"]. Up to $K \in \{10, 12\}$ identical actuator units surround $\mathcal{R}$ **(S)** [L67]; each unit is a rotary turnstile with composite phase group $\mathbb{Z}_5 \times \mathbb{Z}_2$ — a five-position ring around a two-position core **(S)** [L69–71] — that advances in discrete steps of one tenth of a revolution, $\Delta\theta = 2\pi/10 = \pi/5$ **(S)** [L73]. Each step is triggered by a single charge carrier transiting a gated channel from a high-potential external reservoir $\mathcal{R}^+$ to a low-potential internal reservoir $\mathcal{R}^-$, held apart by an electrochemical potential difference $\Delta\mu > 0$ that is *actively maintained* by a pump loop **(S)** [L73, L87–89]. Each actuator steps in one fixed sense only (fixed chirality) **(S)** [L77]. Mechanical coupling to $\mathcal{R}$ is rolling contact on one of $\mathcal{R}$'s two boundary components; *which* one is selected by a discrete phase $\sigma \in \{A, B\}$ of a bistable, 34-site, nearest-neighbor cooperative latch embedded in $\mathcal{R}$ **(S)** [L79–81]. Phase $B$ is nucleated by a single control particle binding one lattice site, then propagating around the ring as a strain cascade; the control particle later detaches and the latch relaxes back to $A$ **(S)** [L79, L83]. The rotor shaft drives an external viscous load. The whole assembly relocates through an external scalar field $s(x)$ by a run-and-tumble piecewise-deterministic process whose reorientation rate is modulated by the time derivative of $s$ sampled along its own trajectory **(S)** [L47]. The entire loop is powered by an active boundary condition: carriers are cleared from $\mathcal{R}^-$ (pumped back to $\mathcal{R}^+$) at a rate matching influx **(S)** [L89, L101]; if clearance fails below influx, or a shunt opens, $\Delta\mu \to 0$ and every driven operator stalls **(S)** [L103].

**Grounding map (abstract object → source lines):**

| Abstract object | Source lines |
|---|---|
| Viscosity-dominated regime ($Re\ll 1$) | L19 |
| Rotary output, several hundred rev/s, fixed axis | L27, L53 |
| Annular rotor, 34-site cyclic lattice | L63 |
| $K = 10$ or $12$ actuator slots; load-dependent engagement count | L67 |
| 5-around-2 turnstile geometry ($5{:}2$) | L69–71 |
| $1/10$-revolution steps; carrier stream $>2000\,\mathrm{s^{-1}}$ | L73–75 |
| Fixed actuator chirality; outer-edge contact → opposite sense | L77 |
| Single-particle trigger; nearest-neighbor cascade; two stable phases | L79 |
| Inner-edge contact → same sense; latch phase selects boundary | L81 |
| Trigger decay → reversion to original phase | L83 |
| "Unidirectional power → bidirectional rotation" | L85 |
| Pumped reservoir pair, $\Delta\mu$ maintenance | L87–89 |
| Occupancy $\lesssim 100$ vs. throughput $\sim 10^3\,\mathrm{s^{-1}}$; fast clearance | L89, L101 |
| Shunt / pump-starvation collapse of the potential | L103 |
| Entropic potential → kinetic energy of rotation | L105 |
| Run-and-tumble relocation; temporal sensing of scalar field | L27, L47, L55 |

---

### A.1 Overdamped Stokes kinematics and the reciprocity obstruction (Scallop Theorem)

**Mechanism (S).** The machine lives at $Re = \rho v L/\eta \ll 1$ [L19]: inertia is negligible, the drag operator is linear and memoryless, and the dynamics are first-order in time.

**Mathematical structure (R).**
$$ -\nabla p + \eta\,\nabla^2 u = 0, \qquad \nabla\cdot u = 0 $$
The Stokes operator maps boundary/forcing data to flow *instantaneously and linearly*, so reversing the driving protocol in time reverses the flow pointwise. Consequences:

1. **Scallop obstruction.** Any *reciprocal* driving protocol — one whose path in configuration/shape space retraces itself — produces exactly self-cancelling contributions: zero net displacement or rotation per cycle. Coordinate-free form: net locomotion per cycle is proportional to the **winding number** of the closed driving loop; reciprocal loops have winding number $0$.
2. **Escape by chiral non-reciprocal rotation.** A sustained rotor is the canonical escape: $\theta(t)$ monotone ⇒ each cycle carries winding number $\pm 1$ on $S^1$. Rotation is *chiral* (not mapped to itself under spatial reflection), so the reflection-plus-time-reversal symmetry argument that kills reciprocal strokes does not apply **(S)** [a rotary machine, L27, L53, L73].
3. **Chiral resistance coupling.** For a rigid body at $Re\ll 1$: $(F, T)^{\!\top} = R\,(v, \omega)^{\!\top}$ with symmetric positive-definite resistance matrix $R$; chirality makes the translation–rotation block $R_{tr} \neq 0$, so rotation alone generates thrust ($\omega \neq 0 \Rightarrow F \neq 0$). An *array* of co-rotating chiral elements phase-locks into a coherent thrust bundle; a single sense-reversed member decoheres the array and randomizes the net heading **(S)** [L27, L55].

**Invariants:** winding number per cycle (nonzero), chirality sign, $Re \ll 1$. **Parameters:** body length $\sim\mu$m, speed $\sim 10^2\,\mu\mathrm{m/s}$ (setting $Re \sim 10^{-5}$) **(S)** [L19, L27].

---

### A.2 Active boundary-reservoir Non-Equilibrium Steady State (NESS)

**Mechanism (S).** Two carrier reservoirs are held at electrochemical potential difference $\Delta\mu > 0$ by an active pump loop: carriers leak *into* $\mathcal{R}^-$ down the potential at rate $\sim 2000\,\mathrm{s^{-1}}$ per turnstile while a pump clears them back out at thousands per second, keeping the low-potential reservoir's occupancy below $\sim 100$ carriers at all times [L75, L89, L101]. Throughput is large, occupancy is stationary and small ⇒ steady *flux with zero accumulation* [L101: "the equilibria are so incredibly fast"].

**Mathematical structure (R).**
1. **Steady flux, Kirchhoff node law.** Markov description on the state graph: $J_{ij} = \pi_i k_{ij} - \pi_j k_{ji}$; stationarity with circulation:
$$ \mathbf{J} \neq \mathbf{0}, \qquad \nabla\cdot\mathbf{J} = 0 \quad (\text{steady state: influx = outflux at every node}). $$
2. **Broken detailed balance.** The gated transit is effectively one-way **(S)** [L77: carriers pass one way, never the reverse]: $k_{+} \gg k_{-}$ by the factor $e^{\Delta\mu/k_BT}$. Detailed balance ($J_{ij}=0\ \forall i,j$) is broken.
3. **Helmholtz–Hodge decomposition.** $\mathbf{J} = \mathbf{J}_{\mathrm{grad}} + \mathbf{J}_{\mathrm{curl}}$ with $\nabla\cdot\mathbf{J}_{\mathrm{curl}} = 0$, $\nabla\times\mathbf{J}_{\mathrm{grad}} = 0$. The working loop (gate transit + pumped return) is a **circulating, divergence-free cycle**: the motor is a load placed on the rotational component $\mathbf{J}_{\mathrm{curl}}$.
4. **Schnakenberg cycle affinity.** For the closed carrier cycle $\mathcal{C} = (\text{gate transit} \to \text{pump return} \to \text{gate transit} \dots)$:
$$ \mathcal{A}(\mathcal{C}) = \sum_{e \in \mathcal{C}} \ln \frac{k_e^{+}}{k_e^{-}} = \frac{\Delta\mu}{k_BT} \neq 0 . $$
The pump loop is itself driven by a second, independent substrate potential, so the network is a pair of Schnakenberg cycles coupled through the shared reservoir pair: the substrate cycle maintains $\Delta\mu$, the gate cycle dissipates it into mechanical work **(S)** [L87–89, L105: "entropic energy … converted into the kinetic energy of the rotation"].

**Invariants:** $\mathcal{A}(\mathcal{C}) \neq 0$; sign of $\mathbf{J}$; $\nabla\cdot\mathbf{J}=0$. **Parameters:** $\Delta\mu$, throughput $\Phi \approx 2\times10^3\,\mathrm{s^{-1}}$, occupancy $\lesssim 10^2$, exterior/interior density ratio $\sim 10^2{:}1$ **(S)** [L89].

---

### A.3 Discrete-step stochastic rotary turnstile (ratchet rectifier)

**Mechanism (S).** Each actuator is a five-position ring around a two-position core, asymmetrically placed [L69, L75]. A carrier binds weakly to one core site; ambient thermal jostling perturbs the pair; unbinding exerts torque on the ring and rotates it by one tenth of a revolution, exposing the *other* core site for the next carrier; the two sites alternate [L75]. Each pentagonal ring thus "turns like a turnstile, one-tenth of a revolution at a time," driven by the carrier stream [L73].

**Mathematical structure (R).**
1. **Composite phase group.** $\mathbb{Z}_5 \times \mathbb{Z}_2 \cong \mathbb{Z}_{10}$ since $\gcd(5,2)=1$ (Chinese remainder). Full stepping cycle = 10 states ⇒ $\Delta\theta = 2\pi/10 = \pi/5$ per carrier transit, 10 transits per revolution.
2. **Rectification conditions** (all three necessary):
   - *Inversion-symmetry breaking*: the asymmetric placement of the two core sites within the five-fold ring **(S)** [L75] makes the step operator inequivalent under $\theta \mapsto -\theta$;
   - *Broken detailed balance*: carriers transit only down $\Delta\mu$ **(S)** [L77] — the scalar potential drop biases the otherwise symmetric thermal random walk;
   - *Thermal activation*: the "jostling" supplies barrier-crossing noise **(S)** [L75].
   Net effect: scalar potential drop + noise ⇒ **directed torque** (Brownian ratchet).
3. **Per-carrier energy bookkeeping / load line.** Per transit: $\Delta\mu = \tau\,\Delta\theta + q_{\mathrm{diss}}$, with load torque $\tau$. Stall torque and free speed:
$$ \tau_{\mathrm{stall}} = \frac{\Delta\mu}{\Delta\theta} = \frac{5\,\Delta\mu}{\pi}, \qquad \omega_{\mathrm{free}} = \frac{\Phi\,\Delta\theta}{2\pi} = \frac{\Phi}{10}\ \text{rev/s}, $$
with step rate back-pressure: the per-unit stepping rate decreases with $\tau$ (loaded steps dissipate more, transit slower), giving a decreasing load line $\omega(\tau)$ between $(0,\omega_{\mathrm{free}})$ and $(\tau_{\mathrm{stall}}, 0)$.
4. **Single-file arbitration.** The gated section admits at most one carrier per step **(S)** [turnstile, L73]: mutual exclusion without a lock, advanced by arrival events.
5. **Dimensional consistency check (not numerology, see O1).** $\Phi \approx 2000\,\mathrm{s^{-1}}$ ⇒ $\omega \approx 2000/10 = 200$ rev/s, matching the source's "several hundred revolutions per second" **(S)** [L27, L75]. The integers are tied by the operator equation $\omega = \Phi/10$; they are not independent mystical constants.

**Invariants:** $\gcd(5,2)=1$ (full phase coverage, anti-cogging), step quantization $\pi/5$, fixed step chirality **(S)** [L77]. **Parameters:** 5, 2 (geometry counts), $\Phi \approx 2000\,\mathrm{s^{-1}}$ (measured rate).

---

### A.4 Entropy–precision funding (Thermodynamic Uncertainty Relation)

**Mechanism (S/R).** The machine converts a sustained entropy-production stream (carrier flux down $\Delta\mu$, $\sim 10^3$ carriers/s) into a *precise, regular* output current: several hundred rev/s with sub-revolution regularity and millisecond-scale deterministic switching; a source expert states the machine "is working optimally" [L25], i.e., it is claimed to sit near the precision-per-dissipation frontier.

**Mathematical structure (R).** For any integrated current $J_\tau$ in a continuous-time Markov chain in NESS with total entropy production $\Sigma_\tau$:
$$ \boxed{\ \frac{\mathrm{Var}(J_\tau)\,\Sigma_\tau}{\langle J_\tau\rangle^{2}} \ \ge\ 2 k_B\ } $$
- **Consequence 1 (precision floor).** Relative fluctuation of the output current over window $\tau$: $\varepsilon = \sqrt{\mathrm{Var}(J_\tau)}/\langle J_\tau\rangle \ge \sqrt{2k_B/\Sigma_\tau}$. With $\Sigma \sim \Phi\,\Delta\mu/k_BT \sim 10^3\!-\!10^4\, k_BT\,\mathrm{s^{-1}}$, one-second windows admit $\varepsilon \gtrsim 1\!-\!3\%$; sharper timing precision costs entropy *linearly* in $1/\varepsilon^2$.
- **Consequence 2 (no free regularity).** The machine's regularity is not a structural gift; it is *paid for* by the reservoir loop of A.2 **(S)** [L105].
- **Consequence 3 (switch statistics).** The all-or-none switching of A.5 is likewise an entropy-funded precision functional of the same NESS (flagged (R): the source gives the millisecond latency and single-particle sensitivity [L79] but not fluctuation data).

**Obstruction link:** the factor-$2$ form is a *continuous-time* statement — see **O2** before any transfer to clocked systems.

---

### A.5 Unidirectional → bidirectional topological clutch (bistable $\mathbb{Z}_{34}$ latch)

**Mechanism (S).** All actuators step in one fixed sense — the power source is strictly unidirectional [L77]. The output sense is selected by *which boundary of the annular rotor the actuators contact*: outer-edge contact drives the rotor in the opposite sense (external rolling contact, L77); when the latch is in its alternative phase, actuators contact the *inner* edge and the rotor turns in the *same* sense (internal rolling contact, L81). The latch is a 34-site cyclic array with two stable configurations ("snapping into the other of its two stable forms," L79); a *single* control particle binding one site nucleates a phase flip that propagates neighbor-to-neighbor around the whole ring within milliseconds (L79; single-particle sensitivity confirmed by the March 2026 experiment cited at L79). The control particle later detaches ("the unstable tag falls off") and the ring relaxes back to its original phase (L83). Source quote: "a really elegant way of turning a unidirectional power into bidirectional rotation of the large object" (L85).

**Mathematical structure (R).**
1. **Boundary-parity sign map.** The annulus $S^1 \times [r_{\mathrm{in}}, r_{\mathrm{out}}]$ has two boundary components carrying **opposite induced orientations**. Rolling (friction) contact transmits tangential velocity; the sign of the transfer map from actuator sense $\omega_S$ to rotor sense $\omega_R$ is the orientation parity of the contacted boundary:
$$ \omega_R = \epsilon_b\, \frac{r_S}{r_b}\, \omega_S, \qquad \epsilon_{\mathrm{outer}} = -1,\quad \epsilon_{\mathrm{inner}} = +1 . $$
The switch is **topological**: no continuous deformation of contact geometry *within* one boundary component changes the sign; sign changes only at the discrete event of crossing between components. (The drive is rolling friction, not toothed mesh — the source's own "interlocking gears" phrasing [L77] is a loose analogy; the 34 lattice count plays **no** role in the drive ratio, see O1.)
2. **Bistable latch + cooperative cascade.** State $s \in \{0,1\}^{34}$ on the cyclic lattice $\mathbb{Z}_{34}$; phases $A = \mathbf{0}$, $B = \mathbf{1}$. Landscape: per-site double wells with field bias $\varepsilon > 0$ favoring $A$; strain coupling: a flipped neighbor *lowers the flip barrier* of the next site. Kinetic parameters: unstrained barrier $B_0 \gg k_BT$ (no spontaneous flips), strained barrier $B_1 \ll k_BT$ (fast propagation). The control particle's binding energy pays the *first* barrier; the cascade is then barrier-mediated downhill propagation around the ring: latency $\approx 34\,\tau_{\mathrm{flip}}$, ms-scale **(S)** [L79].
3. **Amplifier.** One control particle ⇒ global sign flip of the transfer map ⇒ simultaneous re-coupling of all $K$ parallel actuators. A 1-bit, single-quantum control input steers a $K$-channel power stage.
4. **Metastability & reversion.** With the trigger bound, phase $B$ is locally stabilized; on trigger decay, $A$ is the unique global minimum, so the reversion nucleates and propagates back **(S)** [L83]. The $B$ phase is *metastable memory*: it persists without continuous power input until the trigger decays.
5. **Formal obstruction (proved in §B.1.3-F4):** no *static pairwise Hamiltonian* can simultaneously have $A$ as strict global minimum *and* admit a single-seed downhill energy cascade to $B$. The mechanism must be kinetic (barrier-mediated snap-through), not static-gradient descent — a hard constraint on any formal model of this operator.

**Invariants:** boundary orientation parity ($\pm 1$); two-well bistability; cascade completion (all 34 sites). **Parameters:** lattice size 34, field bias $\varepsilon$, barriers $B_0, B_1$, trigger binding energy.

---

### A.6 Load-adaptive parallel actuator recruitment

**Mechanism (S).** $K \in \{10, 12\}$ actuator slots exist (species-level instantiation); the number *engaged* at a given time, $N_{\mathrm{eng}}(t)$, depends on the external load — the drag (ambient viscosity) and the weight carried [L67].

**Mathematical structure (R).**
1. **Engagement count as control input.** $N_{\mathrm{eng}}(t) \in \{1, \dots, K\}$; available torque scales linearly:
$$ \tau_{\mathrm{stall}}(N_{\mathrm{eng}}) = N_{\mathrm{eng}}\, \frac{\Delta\mu}{\Delta\theta}, \qquad P_{\mathrm{max}} = N_{\mathrm{eng}}\, \Phi_{\mathrm{unit}}\, \Delta\mu . $$
2. **Backpressure feedback law.** Engagement is driven by a load-error signal: engage when $\tau_{\mathrm{load}}$ approaches the current stall margin, disengage on surplus; per-slot hysteresis (Schmitt) prevents chattering. The operating point (speed) is thereby held on the load line of A.3 while the stall ceiling tracks the load.
3. **Granularity property.** Recruitment is per-unit: torque headroom is provisioned in quantized steps without re-architecting the transmission; idle units carry no flux (R — inferred from engagement-as-coupling, "lock into" [L67]).

**Invariants:** linear torque scaling; quantized provisioning. **Parameters:** $K = 10$ or $12$ (instantiation budget), engagement thresholds/hysteresis widths.

---

### A.7 Zero-order temporal-gradient search (run-and-tumble PDMP)

**Mechanism (S).** The assembly alternates between straight ballistic runs and stochastic reorientation events. Default: run. If the sampled scalar field $s$ increases along the trajectory, keep running; if it drops, execute a reorientation (tumble) and resume running in a new, effectively random direction [L47]. Reorientation is actuated hydrodynamically: the thrust array decoheres when one rotary member reverses sense [L55], kicking the heading chaotically. The sensor channel is a *temporal* comparison of the scalar signal along the trajectory — no spatial gradient is measured [L47].

**Mathematical structure (R).** Piecewise Deterministic Markov Process:
1. **Run phase (deterministic flow):** $\dot x = v\, u$, heading $u \in S^{d-1}$ fixed.
2. **Tumble phase (stochastic jump):** at Poisson rate $\lambda$, redraw $u$ isotropically (or with bounded persistence).
3. **Zero-order feedback law:** $\lambda(t) = \lambda_0 \exp\!\big[-\chi\, (s(x(t)) - m(t))\big]$, where $m(t)$ is a finite-memory running average (a comparator with a delay line, (R)-model of the memory implied by [L47]). Improving signal ⇒ $\lambda \downarrow$ (persist); worsening ⇒ $\lambda \uparrow$ (resample heading). The observable is only the 1-bit sign of improvement — a **zero-order** search: no gradient oracle, only a scalar time series at the agent's own position.
4. **Emergent ascent.** The biased random walk drifts up $\nabla s$ *without ever measuring $\nabla s$*; the heading distribution is filtered by rejection (tumbles) — a rejection sampler on $S^{d-1}$ whose acceptance is the temporal signal derivative.

**Invariants:** alternating deterministic/stochastic phases; isotropy of the resampling measure; memory-based (not instantaneous) comparison. **Parameters:** run speed ($\ge 10$ body-lengths/s **(S)** [L27]), $\lambda_0$, $\chi$, memory time constant.

---

### A.8 Reservoir-depletion / sink-saturation collapse

**Mechanism (S).** The driving potential is only as durable as the pump that maintains it. Two failure modes are described: (i) **shunt** — opening a low-resistance carrier channel discharges the reservoir pair and the potential "would be gone instantly" [L103]; (ii) **sink saturation / starvation** — when the pump cannot clear carriers as fast as they arrive (starved), the potential decays to zero and all driven machinery stops [L103].

**Mathematical structure (R).** Reservoir-pair capacitance model:
$$ C\, \frac{d\Delta\mu}{dt} = -\,\Phi_{\mathrm{in}}(\Delta\mu) + \Phi_{\mathrm{pump}}(t) - g_{\mathrm{shunt}}\,\Delta\mu . $$
- **NESS condition:** $\Phi_{\mathrm{pump}} \ge \Phi_{\mathrm{in}}(\Delta\mu)$ and $g_{\mathrm{shunt}} \approx 0$; then $\Delta\mu$ holds and $\mathbf{J} \neq 0$ persists.
- **Shunt mode:** $g_{\mathrm{shunt}}$ large ⇒ $\Delta\mu \to 0$ on the fast time constant $\tau = C/g_{\mathrm{shunt}}$ — effectively instantaneous discharge **(S)** [L103].
- **Saturation mode:** sustained $\Phi_{\mathrm{pump}} < \Phi_{\mathrm{in}}$ ⇒ occupancy accumulates, $\Delta\mu$ decays to its equilibrium value $0$, the flux collapses ($\mathbf{J} \to \mathbf{0}$, detailed balance restored), and every downstream operator (A.3–A.6) stalls. Note the collapse is **not graceful degradation**: the potential is a single scalar whose loss zeroes *all* driven functions at once.
- **Health monitor:** the potential itself (the "voltage," **(S)** [L103]) is the complete diagnostic — its decay time constant is the early-warning signal.

**Invariants:** stall at detailed balance ($\mathbf{J} \to 0$, $\mathcal{A} \to 0$); single-scalar observability. **Parameters:** $C$, $g_{\mathrm{shunt}}$, pump capacity $\Phi_{\mathrm{pump}}^{\max}$, occupancy $\lesssim 100$ **(S)** [L89].

---

## Stage B — Exact Technological Transfers, Verification Targets & Obstructions

### B.1.1 Hardware / microarchitecture / kernels

**H1 — Asynchronous non-blocking turnstile arbitration** *(from A.3)*.
Arbiter with a phase counter on $\mathbb{Z}_{10}$: each granted request advances the phase by one step; transitions are driven by *arrival events*, not a global clock ⇒ fully asynchronous; the gated section admits $\le 1$ in-flight token ⇒ mutual exclusion with no held lock (wait-free progress); the coprime $(5,2)$ class/lane counters give *provable full-cycle fairness* by CRT — every (class, lane) pairing is visited once per period, eliminating systematic bias, wear concentration, and deadlock (phase advance is a group operation; the walk never stalls). Applications: NoC round-robin arbiters, DMA channel scheduling, interrupt coalescing with phase-fair assignment, lock-free ring buffers with phase-separated read/write pointers. Design rule: *derive fairness from coprimality, not from tuned counters.*

**H2 — Load-adaptive parallel lane recruitment under backpressure** *(from A.6)*.
$N_{\mathrm{eng}}(t) \in \{1,\dots,K\}$ worker/lane engagement driven by a backpressure signal (queue depth, stall detection, occupancy shortfall): engage near the stall margin, disengage on surplus, per-slot hysteresis. The decomposition matters: *pacing* (throughput set by flux/token rate) is decoupled from *load-bearing headroom* (set by engagement count) — recruit to hold the operating point, not to redline it. Applications: thread/core pool autoscaling, NIC multiqueue lane gating, GPU occupancy tuning, DB connection pools, power gating under DVFS. Design rule: *quantized recruitment + per-slot Schmitt; the count is a control variable, not a fixed constant.*

**H3 — Single-bit topological polarity / clutch reversal** *(from A.5)*.
Power sources that are expensive or impossible to reverse (unidirectional pumps, irreversible drivers) need never be reversed: route the coupling to one of two boundary surfaces of the output stage and let a 1-bit latch state select the sign of the transfer map. The sign is *topological* (orientation parity of the contacted boundary), hence robust to continuous perturbations of contact geometry — it cannot glitch under metric noise, only under a discrete boundary-crossing event, which the bistable latch makes a controlled, amplified, all-or-none transition. Applications: polarity-selectable signal chains from unidirectional supplies (H-bridge-like sign selection), direction muxing on buses/conveyors, make-before-break commutation, differential clock trees with a mode bit. Design rule: *pay for sign changes with topology, not with source reversal.*

**H4 — TUR-style power-dissipation lower bounds on clock/oscillator jitter and precision** *(from A.4)*.
A timing reference is a periodic output current; its long-window relative timing variance obeys the continuous-time bound $\mathrm{Var}(J_\tau)\Sigma_\tau/\langle J_\tau\rangle^2 \ge 2k_B$. Consequence: a frequency-stability spec $\varepsilon$ imposes a floor on dissipated power scaling as $\varepsilon^{-2}$ — a *thermodynamic jitter floor* for ring oscillators, VCOs, clock-distribution trees, and any precision oscillator bench: reported jitter-vs-power curves cannot be arbitrarily steep. **Caveat (mandatory):** this is the *continuous-time* form; clocked digital implementations are discrete-time and require re-derivation — see **O2**. Relation to Landauer-type bounds: distinct (current precision, not state erasure); both are entropy-priced, neither replaces the other.

### B.1.2 ML / optimization / inference

**M1 — Non-reversible / curl-augmented stochastic samplers** *(from A.2)*.
Replace overdamped sampling dynamics $\dot x = -D\nabla U$ by
$$ \dot x = -(D + Q)\,\nabla U, \qquad Q^{\top} = -Q, $$
adding a rotational flux along level sets of $U$: this injects precisely the NESS curl component of A.2 into an equilibrium sampler. Effect: strictly faster mixing on multimodal $U$ (transverse circulation sweeps basins; the gradient component alone cannot rotate around barriers) with **no change of the invariant Gibbs measure** — *provided* the invariance condition holds; see **O4** for the exact condition and the failure mode of arbitrary $Q(x)$. Applications: non-reversible MCMC, lifted Markov chains, Langevin MC acceleration without adding mass or momentum state, variational inference with rotational perturbations.

**M2 — Run-and-tumble zero-order exploration under noisy 1-bit scalar feedback** *(from A.7)*.
Derivative-free ascent as a PDMP: run ballistically while the (possibly noisy) improvement sign is positive; on regression, resample the search direction isotropically; modulate the resampling rate by the improvement estimate against a running-average memory. Requires: no gradients, no line search, one bit per evaluation — robust to black-box, non-differentiable, or noisy objectives. Applications: (1+1)-style evolution strategies with directional persistence, RL exploration policies with restart-on-regression, swarm search given only improvement sign, hyperparameter/bandit search with 1-bit evaluations. Known behavior: stochastic-approximation ascent on the smoothed objective; drift speed set by the feedback-noise-to-signal ratio. **Caveat:** the achievable *precision* of the induced drift is entropy-bounded (A.4) — no noise-robust free lunch in convergence rate.

**M3 — Bistable discrete mode-switching gates** *(from A.5)*.
Cooperative-latch mode bits with Schmitt-trigger semantics: two stable operating regimes (explore/exploit, temperature schedules, restart policies, router/gate modes, mixture-of-experts phase selection). Properties transferred: single-event set with cascade amplification (latency $\approx n\,\tau_{\mathrm{flip}}$ for an $n$-site latch); non-volatile state (persists without continuous power until an explicit decay/reset event); hysteresis width = the noise-immunity knob (barrier between wells); one control quantum flips *all* coupled channels at once. Design rule: *amplification buys latency, hysteresis buys noise immunity — they are paid from the same barrier budget* (see **O5**).

**M4 — Capacity-collapse diagnostics under sink saturation** *(from A.8)*.
Any subsystem whose inflow is potential-driven and whose outflow is capacity-limited (queues, caches, allocators, thermal budgets, backpressure buses) obeys A.8's collapse law: sustained inflow $>$ clearance ⇒ the potential (queue slack / buffer headroom) decays to equilibrium and throughput does not degrade gracefully — it *stalls*, and everything coupled to the potential stalls with it. Design consequences: (i) monitor the *potential*, not the throughput, as the health scalar (throughput looks healthy until the collapse); (ii) admission control / load shedding must trip *before* saturation (hysteresis again); (iii) "fast equilibria" (clearance $\gg$ residence) is the NESS health signature — measure the residence-time ratio, not just the occupancy. Applications: congestion control, GC/cache-pressure forecasting, inference-server backpressure cascades, thermal throttling, memory-bandwidth-saturating kernels.

### B.1.3 Formal mathematics — Lean 4 / constructive rational targets (zero floats)

**F1 — Kirchhoff flux conservation & cycle-affinity telescoping (from A.2).**
Setup: finite irreducible Markov graph $(V, E)$, rational rates $k_{ij} \in \mathbb{Q}_{>0}$; stationary flux $J_{ij} = \pi_i k_{ij} - \pi_j k_{ji}$. All statements over $\mathbb{Q}_{>0}$, multiplicative — logarithms never computed (affinity handled as a *cycle ratio*), so the entire development is float-free.
- `kirchhoff_steady_flux`: $\sum_j J_{ij} = 0$ at every vertex for the stationary measure.
- `kolmogorov_potential`: *there exists* $p : V \to \mathbb{Q}_{>0}$ with $k_{ij}/k_{ji} = p_i / p_j$ **iff** every simple cycle has ratio $\rho(\mathcal{C}) = \prod_{e \in \mathcal{C}} k_e^{+} / \prod_{e \in \mathcal{C}} k_e^{-} = 1$. Construction: spanning-tree potential assignment (BFS + cycle repair) — fully constructive.
- `affinity_telescoping`: around any closed walk, the potential factors $p_i/p_j$ cancel pairwise, hence $\rho(\mathcal{C})$ is independent of the stationary measure and invariant under reparameterization $p \mapsto c\,p$ (potential-gauge invariance).
- `db_iff_zero_affinity`: detailed balance $\iff$ all cycle ratios $= 1$ $\iff$ Schnakenberg affinities vanish; a single cycle with $\rho(\mathcal{C}) \neq 1$ certifies $\mathbf{J} \neq \mathbf{0}$ (NESS circulation).

**F2 — Discrete TUR / entropy-production lower bounds (from A.4).**
- `cauchy_schwarz_current` (algebraic core, zero-float): for counting currents on finite-horizon discrete-time chains with rational transition matrices, all moments are rational; $\langle J^2 \rangle \ge \langle J \rangle^2$ is exact over $\mathbb{Q}$.
- `factor2_violation_witness` (the obstruction made constructive): exhibit an explicit rational discrete-time chain + counting current with $\mathrm{Var}(J)\,\Sigma / \langle J\rangle^2 < 2$ — a finite, float-free counterexample to naive transfer of the continuous-time bound (see **O2**).
- `dtmc_bound_family`: for parameterized discrete-time families, verify corrected (exponential-in-$\Sigma$-type) bounds exactly by rational moment computation.
- Honest scope note: the *continuous-time* factor-2 theorem is proved via exponential martingales (analysis); the constructive program should target the DTMC skeleton, the rational witness, and the algebraic core.

**F3 — Cyclic mesh sign-inversion kinematics, $\mathbb{Z}_{34}$ boundary parity (from A.5).**
- `mesh_parity`: rolling contact of a driver (angular rate $\omega_S$, effective radius $r_S$) on the outer boundary of an annulus yields $\omega_R = -(r_S/r_{\mathrm{out}})\omega_S$; on the inner boundary, $\omega_R = +(r_S/r_{\mathrm{in}})\omega_S$. Mathematical content: the two boundary components of an annulus carry opposite induced orientations; the sign of the tangential-velocity transfer is the orientation parity of the contacted component. Homotopy invariance: the sign is constant on each component (no continuous contact drift changes it) — the discrete topological fact that makes H3 robust.
- `coprime_full_coverage` (from A.3): $\gcd(5,2) = 1$ ⇒ the step orbit $t \mapsto (t \bmod 5,\ t \bmod 2)$ is surjective on $\mathbb{Z}_5 \times \mathbb{Z}_2$ with period $10$ (CRT); `shared_factor_misses_pairings`: if $\gcd = d > 1$, the orbit visits only $10/d$ of the $10$ pairings — the formal statement of *cogging/deadlock avoidance by coprimality*.
- `step_quantization`: expressed without radians as an order fact: the step map generates $\mathbb{Z}_{10}$; $10$ steps $\equiv$ one revolution, no smaller positive period. (34 appears only as the latch lattice order in F4 — *not* in any drive ratio; the drive is rolling friction.)

**F4 — Bistable ring cascade stability lemmas (from A.5).**
- `pairwise_descent_obstruction` (**negative lemma — sharp**): for the cyclic pairwise energy $E(s) = -J\sum_i s_i s_{i+1} + \varepsilon \sum_i s_i$ on $\{0,1\}^{34}$ with $J, \varepsilon \in \mathbb{Q}_{>0}$, $\varepsilon > J$: (i) $A = \mathbf{0}$ is the unique global minimum, and (ii) every single-site growth step from a one-seed state costs $\Delta E = \varepsilon - J > 0$. Proof: one new bond pays $-J$, the field charges $+\varepsilon$ — identical expressions, hence *bistability-by-pairwise-energy and single-seed downhill cascade are mutually exclusive*. Corollary: any faithful model of the A.5 operator must be **kinetic** (barrier-mediated snap-through), never a static pairwise Hamiltonian with coordinate descent.
- `kinetic_cascade_model`: per-site double wells with bias $\varepsilon$, unstrained barrier $B_0$, strained barrier $B_1$ (one flipped neighbor); axioms $B_0 \gg k_BT \gg B_1$ (rational-order comparisons). Lemmas: (i) cascade completion in $\le 34$ sequential flips from a triggered seed; (ii) no-spontaneous-trigger (noise floor): false-flip rate $\propto e^{-B_0/k_BT}$ per site per unit time — entered as a model axiom, not a theorem; (iii) `reversion_after_trigger_decay`: with the trigger field removed, $A$ is the unique global minimum, so any monotone descent rule reverts the latch; (iv) bistable memory: both phases are locally stable under the axiom set.

---

### B.2 Mandatory false analogies & mathematical obstructions

**O1 — Zero numerology: the integers are instantiation parameters.**
All integers in the source are (i) lattice/group orders, (ii) capacity budgets, or (iii) measured rates/occupancies. Each is *renormalizable*: the operator equations hold for any admissible values; the invariant content is gcd-conditions, inequalities, and rate-matching identities — never the integers themselves.

| Integer | Actual role | Exchangeability |
|---|---|---|
| $34$ | Latch lattice size (number of cooperative sites in the cyclic ring) [L63] | Any $n$ above the cascade/geometry threshold works; since the drive is *rolling friction*, 34 appears in **no** drive ratio (contra the source's loose "interlocking gears" phrasing [L77]) |
| $5$, $2$ | Turnstile geometry counts (five-position ring around two-position core) [L69] | The invariant is $\gcd(5,2)=1$ (coprime ⇒ full phase coverage, anti-cogging, period-10 steps); $7{:}3$, $4{:}3$, $9{:}2$ would all work with different step angles |
| $10$ | Composite period $\mathrm{lcm}(5,2)$ ⇒ step angle $\pi/5$; also one species' actuator slot count $K$ [L73, L67] | Step angle = $2\pi/\mathrm{lcm}$ for any coprime pair; $K$ is a parallelism budget, any $K \ge 1$ |
| $12$ | Second species' actuator slot count $K$ [L67] | Pure instantiation; torque headroom $\propto K$ |
| $2000$ | Measured carrier throughput per second [L75] | A rate, not a constant; tied to other quantities by $\omega = \Phi/10 \approx 200$ rev/s ⇒ matches "several hundred rev/s" [L27] — a **dimensional consistency check**, demonstrating the numbers are coupled by operator equations, not independently meaningful |
| $100$ | Steady occupancy of the low-potential reservoir [L89] | With $\Phi \approx 2000\,\mathrm{s^{-1}}$ ⇒ residence time $\approx 50$ ms; the invariant is the *ratio* (fast clearance ≫ residence), not the count |

**Explicitly forbidden:** Fibonacci/golden-ratio/divinatory readings ("34 is a Fibonacci number," "$5{:}2$ harmony"), and any transfer that hard-codes these integers ("use 34 threads," "recruit 10 workers because the source has 10 slots"). Transfers must carry the *operator equations* — coprimality, flux pacing $\omega = \Phi\,\Delta\theta/2\pi$, capacity inequalities $\Phi_{\mathrm{pump}} \ge \Phi_{\mathrm{in}}$, torque scaling $\tau_{\mathrm{stall}} = N_{\mathrm{eng}}\Delta\mu/\Delta\theta$ — re-instantiated with domain-appropriate parameters.

**O2 — Continuous vs. discrete-time TUR (obstruction on H4, M2, and any clocked transfer).**
The bound $\mathrm{Var}(J)\,\Sigma/\langle J\rangle^2 \ge 2k_B$ is a theorem for *continuous-time* Markov chains in NESS. It **fails** for:
- *Discrete-time Markov chains*: near-deterministic step-correlated processes attain $\langle J\rangle^2/\mathrm{Var}(J)$ beyond $\Sigma/2k_B$; corrected bounds involve exponential entropy terms (e^{$\sigma$}−1-type corrections) and are strictly *weaker* than the factor-2 law;
- *Deterministically periodically driven systems*: precision is supplied by the external drive, not by dissipation, decoupling the bound entirely.
Consequence: clocked digital logic, synchronous pipelines, and discrete-update samplers/training steps **cannot inherit the continuous bound**. Any claim of the form "precision $\varepsilon$ costs at least $2k_B/\varepsilon^2$" for a clocked system is unproven until the discrete bound is re-derived for that update structure. Formal counterexample witness: `factor2_violation_witness` (F2).

**O3 — Overdamped Stokes vs. inertial dynamics (obstruction on transferring A.1).**
The Scallop obstruction is a $Re \ll 1$ statement: first-order, memoryless, linear drag, kinematically reversible. Momentum-based optimizers (heavy-ball, Nesterov, Adam) are *underdamped second-order* systems: a persistent velocity state already breaks the time-reversal structure the obstruction presupposes. Therefore: (i) claiming such optimizers "need" chiral/non-reciprocal augmentation to move is a category error; (ii) the *valid* target of the non-reciprocity transfer is first-order dynamics — plain GD/Langevin (overdamped), where reciprocal (time-symmetric) protocols do cancel and curl augmentation (M1) is the meaningful analogue; (iii) conversely, first-order systems driven by reciprocal schedules (symmetric oscillatory fine-tuning, ping-pong updates) produce exactly zero net progress in symmetric landscapes — the scallop trap is real there.

**O4 — Stationary-measure drift under arbitrary curl (obstruction on M1).**
For $\dot x = -(D+Q(x))\nabla U$ with noise consistent with $D$, the Gibbs measure $\pi \propto e^{-U}$ is invariant **iff**
$$ \nabla\cdot\big(\pi\, Q\, \nabla U\big) = 0 . $$
Sketch of why *constant* skew-symmetric $Q$ passes: the generator adjoint picks up exactly $\nabla\cdot(Q\nabla U\,\pi)$; expanding, the drift-vs-gradient contraction $\nabla U \cdot Q \nabla U = 0$ by antisymmetry, and $\mathrm{tr}(Q\,\nabla^2 U) = 0$ because the trace of an antisymmetric-symmetric product vanishes. For *position-dependent* $Q(x)$, the leftover term $\sum_{ij} (\partial_i Q_{ij})(\partial_j U)$ is generically nonzero: the sampler converges **faster to the wrong measure** — the most dangerous failure mode (silently biased posteriors). Boundary conditions add a second hazard: reflecting boundaries break invariance unless the rotational flux is tangential there. Recipe: deploy constant $Q$ (or verify the divergence condition symbolically per $Q(x)$) and re-check boundaries — there is no universal "add curl ⇒ faster *correct* sampling" theorem.

**O5 — Sensitivity vs. noise floor trade-off (obstruction on A.5/M3).**
Single-quantum cooperative triggering gives ms-scale activation latency and full amplification of one control event — but the same low barrier admits stochastic false triggers: the unstrained barrier $B_0$ is the only thing standing between "sensitive" and "twitchy." Quantitative skeleton: false-switch rate $\sim e^{-B_0/k_BT}$ per site per unit time; raising $B_0$ suppresses false switches but raises the trigger energy (or requires a stronger trigger); introducing hysteresis slows the reverse transition. Sustained low error rates *without* raising barriers must be paid in dissipation (refresh/error-correction — the A.4 funding channel). There is **no free deterministic fault tolerance from amplification**: the latch trades latency, noise immunity, and dissipation against a single barrier budget. (Source grounds single-particle sensitivity and ms latency [L79]; the false-switch vulnerability is the (R) stochastic-process consequence of those same facts.)

---

### B.3 Transfer legality matrix

| Transfer | Enabled by | Constrained by |
|---|---|---|
| H1 turnstile arbiter | A.3 (coprime stepping, single-file gating) | O1 (no hard-coded 5/2/10; carry the gcd condition) |
| H2 lane recruitment | A.6 (torque ∝ $N_{\mathrm{eng}}$, backpressure law) | O5 (hysteresis budget) |
| H3 single-bit polarity clutch | A.5 (boundary-parity sign, bistable latch) | F4 negative lemma (kinetic, not pairwise-static model); O5 |
| H4 clock power floors | A.4 (continuous-time TUR) | **O2 (mandatory re-derivation for clocked systems)** |
| M1 curl-augmented samplers | A.2 (NESS curl component) | **O4 (invariance condition), O3 (overdamped target only)** |
| M2 run-and-tumble zero-order search | A.7 (PDMP + 1-bit temporal feedback) | O2 (discrete-step precision bounds); A.4 entropy funding |
| M3 bistable mode gates | A.5 (two-well latch, cascade) | **O5 (latency vs. false-switch budget)** |
| M4 capacity-collapse diagnostics | A.8 (potential-decay law, single health scalar) | O1 (capacity inequality, not the value 100/2000) |
| F1–F4 Lean targets | A.2, A.4, A.5, A.3 | Zero-float discipline: $\mathbb{Q}_{>0}$ multiplicative cycle ratios; rational DTMC witnesses |

---

### Appendix — Source content excluded by protocol, and one methodological note

Dropped as narrative (not operators): the historical/experimental account of the tracking apparatus [L45–53]; the self-assembly remark [L27]; the evolution-vs-design dispute and "irreducible complexity" claim [L31–39, L107–126]; all "life force" metaphysics [L43, L105]. 

Methodological note (no biological content): the extraction itself is the formal counterpoint to the source's [L31] irreducibility dispute — the machine decomposes compositionally into the eight operators A.1–A.8, each individually constructible and transferable. Nothing in the mathematics requires an unanalyzable whole.
