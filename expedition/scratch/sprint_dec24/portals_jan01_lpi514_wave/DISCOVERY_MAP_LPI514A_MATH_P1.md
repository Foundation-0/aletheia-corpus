# LPI-514A Phase-1 Discovery Map — Math Wave Portals 1–4

**Scope:** Strict Phase-1 Discovery Ring (`LPI-479` Two-Phase Wall: zero Lean boilerplate, zero PR drafts, zero Mathlib builds; live `uncached_axiom_audit.lean` executed on existing zero-Mathlib Core Lean `4.34.1` `Appozai/Graph-Pebbling` modules under `host_resource_guard.py --pool lean` per `#9377`).  
**Governance:** `SOP-23` STRICT HOLD on all third-party public PRs/issues (`HOLD_NO_PR`); `0` Grok, `0` Astra, `0` `git push`/`gh pr create`.  
**Exact Zero-Shared-Code Oracle:** `portals_jan01_lpi514_wave/probe_lpi514a_math_p1.py` (`sha256: 42799a4baeaa1e792fc59c45eb7b2a50de9e94c3bb56a6762fcc6ca6bdd27138`, `0` bare `assert`s, `int`/`Fraction`-exact core + analytic brackets).  
**3-Mode Byte-Identical Verification (`-I -B` = `-I -O -B` = `-I -B -W error`):**  
- Stdout SHA256: `879af3ea280bf9133e7603af2ec5cf42137d79250d48470c7e1ba5d08ff7095b`  
- Payload SHA256: `378db515e729030c87e97a6b742015e9167c87b49c87eb680a56a9fcab76c2a9`  
*(Note: No Flash `M8_FLASH_LPI514_MATH_P1.md` report existed in workspace at completion time; all excavation and cross-audits were performed directly on raw T0 artifacts.)*

---

## 1. Law-1 Raw T0 Inventory & Full Author Ecosystem Enumeration

| Portal | Primary Target & Pin / SHA256 | Author GitHub Ecosystem (`isPrivate == false`), Non-Main Branches, PRs/Issues |
|---|---|---|
| **P1** | Jacob Budnitz, *A Linear Bound for Monochromatic Sublattices* (Erdős–Ulam #1183(i), Jan 1, 2027, 20 pp., `erdos-1183-i.pdf` `7c8516306b58`), web proof reader `portal1_lean_verif.html` (`6.94 MB`, `1,437` Lean `4.36.0` modules, `lean4lean` + `nanoda`, `46` axiom reports) | **`budnitzjacob-design` (`10` public repos):** `math-proofs-record` (`main`, `0` open PRs; `public-archive/{manuscripts,lean-verification,programs}` with 30+ manuscripts & Lean audits), `open-math-agents` (shared collaborative registry with Blake Stone!), `ca-tools` (Covering Array Table), `square-free-progression-search`, `portfolio`, `peptide-atlas`, `peptide-vault`, `relaycallbell`, `atlanta-explorer`, `atlanta-leasing-tracker`. |
| **P2** | Sulaiman Appozai, `Appozai/Graph-Pebbling` v3.0.0 (`834ba555884a`, Zenodo `25733267`, Dec 31, 2026; **48 preprints, 626 pp., 2,098 `.lean` files**: 22 zero-Mathlib Core Lean `4.34.1` papers + 26 Lean `4.37.1` + Mathlib papers), HexagonMath profile (`user_e60f830b-...`, 4.17 MB HTML indexing the v3.0.0 preprints incl. Papers S, U, V, Y3) | **`Appozai` (`2` public repos):** (1) `Graph-Pebbling` (`main` only, `0` PRs, `0` issues; `1,420` Core Lean `4.34.1` files in `SOURCES.sha256` + `788` Wave 3–6 pins; `1,151` axiom reports in `expected-axioms.tsv`, strictly inside `{propext, Classical.choice, Quot.sound}`); (2) `Conjectures-Solved` (`e6cac02a8330`, Lean `4.37.0-rc1`, **51 conjectures**: 33 proved, 18 refuted, incl. `bernoulli-divisibility`, `binary-matrix-conjecture`, `dyadic-product-duality`, `union-closed-layer-extremum`, `graffiti-157..271`). |
| **P3** | Blake Stone, *Finite noisy cyclic intersections recover the arithmetic tensor curve's nonzero harmonic spectrum* (`blakestone-x/math` @ `694616f30fe7`, folder `Mathematical-Physics/OpenAI-ArithmeticTensorCurve-FiniteNoisyCyclicIntersections-StableSpectralMultisetRecovery-20261231/`, `paper.pdf` `e1215581a35b`, 5 pp., Dec 31, 2026; **0 `.lean` files, 0 scripts** — prose-only!) | **`blakestone-x` (`32` public repos):** `math` (`694616f30fe7`, **`30` branches** incl. `fathom/*` proof batches, **`21` PRs** [6 open `#2,#3,#4,#5,#6,#8`; closed `#1,#9..#22` incl. PR `#21` *Determinant concealment by low unitary traces up to the four-fifths scale*], `22` issues, **`5,650` `.lean` files** total / `148` in `Mathematical-Physics/`, **`412` papers** in `Mathematical-Physics/` incl. **10 OpenAI Dec 30–31 follow-ups**: 1 Arithmetic Tensor Curve, 2 Navier–Stokes blow-up [`ReturningProfiles`, `RemoteRapidBreakdown`], 3 Newtonian Gravity, 2 Vacuum Collapse, 2 Kelvin-OpenAI390/391), `science` (`6a9067f98ef0`, 17 math-physics drafts, Apache-2.0, zero Lean), `Finish-Math-Responsibly` (`1bc1564fea1f`, 62,810-record public verification ledger, MIT), `open-math-agents`, `jev-mcp`, `engram`, `mnemos-mcp`, `orca`, `isotherm`, `SkillSpector`, etc. |
| **P4** | Timo Hanke, *Why Satoshi was a GPU miner* (`arXiv:2612.50696v1 [cs.CR]`, Dec 31, 2026, 16 pp., `arxiv_2612.50696.pdf` `118318049bb0`) | Standalone forensic hardware/statistical paper (no companion GitHub repo linked; experimental replication on 3 physical Nvidia GeForce 9600 GT G94 cards reported in §4.3). |

---

## 2. Live Formal-Verification & Statement-Fidelity Audits

### 2.1 Live `Appozai/Graph-Pebbling` Core Lean `4.34.1` Uncached Axiom Audit (`#9377`)
Executed under `host_resource_guard.py --exec --pool lean` (`elan run leanprover/lean4:v4.34.1 lean -M 2048 -j 1`) into an isolated temporary directory (cleaned after run) using `uncached_axiom_audit.lean --all --compare-lean-cache --fail-on-cache-bug`:

| Audited Module | Compile RC | `policy_violations` | `cache_underreports` | `kernel_closure_extras` | Verdict & Exact Findings |
|---|---:|---:|---:|---:|---|
| `core/PebblingCore.lean` | `0` | **`0`** | **`0`** | **`0`** | **CLEAN.** Standard finite simple undirected graph pebbling, Cartesian products `Cart`, `GraphIso`, `dyadic_potential_reach`. |
| Paper A `results/graham-bipartite-squares/lean/Main.lean` (`Balance..Main`, 7 modules) | `0` | **`0`** | **`0`** | **`0`** | **CLEAN & FIDELITY-VERIFIED.** `Model.lean` defines genuine finite simple connected graphs, standard 2-for-1 pebbling `Step`, `Cart G H`, and `UniversalGraham`; `refutes_universal_graham : ¬ UniversalGraham` has zero smuggling and zero `sorryAx`/`ofReduceBool`/`trustCompiler`. |
| Paper B `results/incidence-squares/verification/IncidenceSquare.lean` | `0` | **`0`** | **`3`** | **`0`** | **SOUND — CAUGHT 3 REAL LEAN 4.34.1 CACHE UNDERREPORTS.** All axioms lie strictly within `{propext, Classical.choice, Quot.sound}` (`0` forbidden axioms), **but** Lean 4.34.1's `#print axioms` cache underreported `propext` on `FactorSystem.FReachable.refl`, `FactorSystem.JConnected.refl`, and `IncidenceSystem.Reachable.refl` (`lean_collect=[]` vs `uncached_exact=[propext]`). Demonstrates why uncached transitive kernel traversal beats `#print axioms`. |

### 2.2 Formal Statement Fidelity Checks (P1 & P3)
- **Portal 1 (Budnitz `portal1_lean_verif.html`):** Extracted exact Lean `4.36.0` definitions from the embedded proof reader: `IsMonochromatic c 𝓕 := ∃ b, ∀ A ∈ 𝓕, c A = b`, `guaranteed n := {m | ∀ c : Finset (Fin n) → Bool, ∃ 𝓕, m ≤ 𝓕.card ∧ IsMonochromatic c 𝓕 ∧ IsSublattice 𝓕}`, `f n := sSup (guaranteed n)`, `theorem linear_upper : ∃ C : ℕ, ∀ n : ℕ, f n ≤ C * (n+1)`, `theorem erdos_1183.parts.i : (fun n ↦ (f n : ℝ)) =Θ[atTop] erdos_1183.parts.i.answer`, and `explicit_order` matching explicit `Explicit.value n`. Zero definition smuggling; `sorryAx` appears only inside the self-audit guard script.
- **Portal 3 (Blake Stone):** Target folder contains **only** `paper.md`, `typeset.md`, `paper.pdf`, `RELATED-WORK.md`, `MANIFEST.sha256` (`0` Lean files, `0` numerical checkers). Every elementary inequality in §§2–6 was audited line-by-line and confirmed analytically valid (conditional on OpenAI Family 389 Paper IV §19.1 inputs), while exposing catastrophic double-exponential over-conservatism in eq. (6) (Section 5.3 below).

---

## 3. Stage A → B Own-Terms-First Operator Stripping

| Portal | Stage A (Domain Surface) | Stage B (Bare Coordinate-Free Operator & Obstruction) |
|---|---|---|
| **P1 (Budnitz)** | 2-coloring Boolean lattice $2^{[n]}$ to avoid monochromatic sublattices of size $\omega(n)$ (Erdős–Ulam #1183(i)). | **(1) Birkhoff weighted-poset ideal functional** $w \mapsto \sup_{(P,\mu,a_0)} |\mathcal{O}(P)|$ constrained to monochromatic ideal sums; **(2) Nonnegative branching DAG hazard contraction** $(A F)_v \le (1 + \rho_v) F_v$ with multiplicative step-up $\rho_u \ge \alpha \rho_v$ (`Lemma 10`); **(3) Finite-poset interval-measure coupling involution** via comparability components of $X \triangle Y$ inside $U \setminus C'$ (`Lemma 12`, FKG/Strassen constructive kernel). |
| **P2 (Appozai)** | Graham's pebbling inequality $\pi(G \square H) \le \pi(G)\pi(H)$ on Cartesian squares; target & schedule algebras. | **(1) Dyadic-potential dissipation invariant** $W(z) = 2^{\mathrm{level}(z)}$ coupled with **monotone half-covering bipartite incidence system** $(M \subseteq \mathrm{Arm}^2, \mathcal{A})$ obeying $\forall A \in \mathcal{A},\ \max(\mathrm{row}(A), \mathrm{col}(A)) \le b$ and $\forall S,\ \exists A \in \mathcal{A},\ |S| \le 2|S \cap A|$, breaking Graham whenever $|M| > 4b$; **(2) VASS/tropical schedule-interface monoid** $I(P) = (D_P, \Delta_P)$ with exact linear independence of jump operators $T_{I(P)}$ over any field $K$ (`Paper Y3`). |
| **P3 (Stone)** | Recovering nonzero harmonic spectrum $(\rho, t)$ of OpenAI's arithmetic tensor curve (Family 389 Paper IV §19.1) from finite noisy cyclic intersections $\hat b_n = \mathrm{Tr}\,A(P)^n + \delta_n$. | **Truncated regularized Carleman–Fredholm determinant inversion** $P_M(z) = [\exp(-\sum_{n=2}^M \hat b_n z^n/n)]_{\le M}$ on Hilbert–Schmidt spectra $\sum |\lambda_j|^2 \le B$, $|\lambda_j| \le 1$, balancing entire-function tail decay $e^{2BR^2} 2^{-M}$, moment-to-coefficient amplification, and Rouché lower-envelope cluster bijection across disk components of diameter $< 4N\delta$. |
| **P4 (Hanke)** | Bitcoin 2009–2010 early block nonces and timestamps proving Satoshi mined on 5 Nvidia GeForce 9600 GT GPUs. | **(1) Right-truncated convolution deconvolution** $Z = c + U(0,W) + \mathrm{Exp}(1/\tau) \mid Z < T$; **(2) Last-write-wins $N$-wave × $T$-thread × $K$-step comb-scan order statistics** on a Poisson point process of rate $\lambda = R/2^{32}$; **(3) Monotone fixed-priority arbiter skew** $t(b, s) = s + \gamma b$ breaking same-wave symmetry into one-sided below-diagonal inversions. |

---

## 4. Live Cross-Domain Collisions (`epistemic_rag.sqlite` + `caelis_interpose.py`)

Live queries against `epistemic_rag.sqlite` (`2,084` nodes, `30,602` edges) and deterministic geometric Cayley-triangle interposition via `caelis_interpose.py`:

1. **P1 × Corpus (`caelis_score = 0.871..0.864`):**
   - `portal:P703` (*Erdős #361 subset-sum avoidance & $d > 1/2$ reduction*, `LPI-133`): same additive subset-sum avoidance obstruction as Birkhoff weighted-poset ideal sums avoiding monochromatic collisions.
   - `portal:P675` (*Sharp concentration tails for weakly reversible stochastic reaction networks*) & `portal:P281` (*Certified equilibrium layers*): Lyapunov contraction potentials on finite directed networks (`Lemma 10` DAG hazard contraction is isomorphic to a weighted discrete-time exit-cost supermartingale!).
   - `lean:portal_zenodo_25580159/Coupling.lean` & `portal:P621` (*Boolean-Jacobian Lyapunov spectra*): direct collision with Lemma 12's involutive coupling on finite distributive lattices.
2. **P2 × Corpus (`epistemic_rag.sqlite`):**
   - `lean:ExtremalRamsey/FourCycle.lean` & `DiscreteHodgeExpanders/Families.lean`: bipartite incidence extremal bounds (Kővári–Sós–Turán vs heavy-tailed Zipf/dyadic-step incidence matrices — explaining why regular projective-plane incidences fail $|M| > 4b$!).
   - `lpi:LPI-403` (`weft-loom#71`) & our `Foundation-0/bayt-al-hikma` / `math0` pure-`Init` combinatorics stack: Paper B's `FactorSystem` is pure `Init` Core Lean `4.34.1`, directly compatible with our `uncached_axiom_audit` harness.
3. **P3 × Corpus (`caelis_score = 0.765..0.719` — HIGHEST-VALUE STRATEGIC COLLISION):**
   - `op:aletheia_calculus` (`caelis = 0.765`, `cosine = 0.849`) & `obs:diophantine_prime_incommensurability` (`caelis = 0.721`): Schur-complement / Fredholm-determinant trace-to-spectrum inversion.
   - Direct corpus collision with **`LPI-463`** (`openai/math` Dec 31 PR #12: Robust Unforced 3D Navier–Stokes Blowup + Arithmetic Tensor Curve), **`LPI-465`** (`[REDACTED_SECRET:private_org_ref]` × `openai/math` Dedekind ERH), **`LPI-476`** (Stepanov-Method Absolute-Shtuka Master Architecture), **`portal:P547`** (Levent Alpöge Stepanov-GRH), and **`portal:recent:LPI-425`** (Scholze Jugendtraum × `abc-lean`). Furthermore, `blakestone-x/math/Mathematical-Physics/` simultaneously hosts `OpenAI-NavierStokes-ReturningProfiles-ExactLogPeriodicTerminalSpectralLaw-20261231` and `OpenAI-NavierStokes-RemoteRapidBreakdown-ExactInitialObservationNonidentifiability-20261231` — directly adjacent to our Buckmaster / Alpöge `LPI-491` Navier–Stokes blow-up program!
4. **P4 × Corpus (`epistemic_rag.sqlite`):**
   - `op:zero_spill_sm86_ptx` & `Moissanite-Labs/kernels#131` / `kernels` SM_86 CUDA work: Hanke's G94 `32`-register zero-spill double-SHA-256 occupancy analysis (`8,192` 32-bit regs / `256` threads = `32` regs/thread) + fixed-priority shared L3 instruction-cache SM arbitration mirrors our exact CUDA hardware-level determinism and warp/SM scheduling analysis (`LPI-491` Post 4/5 non-determinism + `rolk` SMEM bank-conflict timing).

---

## 5. SOP-27 Recursive Why-Peeling, Oracle Results & Brutal Novelty Sieve (`N0`/`N1`/`N2`)

### 5.1 Portal 1 — Budnitz Erdős–Ulam #1183(i)

- **Why-Peel (T1 → T4):**
  - *T1:* Why does Erdős–Ulam #1183(i) admit $f(n) = O(n)$ via a rank-only colouring? Because Birkhoff duality turns monochromatic sublattices into weighted posets whose ideal-weight spectrum must avoid a forbidden colour (`Lemma 3`).
  - *T2:* Why does Budnitz's recursive interval splitting avoid exponential blowup across levels? Via `Lemma 10` (DAG Lyapunov contraction with $\rho_u \ge 4\rho_v$, $\rho_v \le 1/2 \implies T(\pi F) \le 2 F_o$) and `Lemma 12` (exact uniform coupling involution on distributive-lattice intervals $[C_t, U_t]$).
  - *T3:* Why did Budnitz need a non-explicit compactness / mixed-radix random word instead of a canonical deterministic automatic word (Thue–Morse, Rudin–Shapiro, Fibonacci)? Because low-complexity automatic words possess zero-carry block antichains or small-denominator Beatty progressions that force superlinear or stretched-exponential monochromatic sublattices!
  - *T4 (Bedrock):* What is the **exact sharp constant** and **exact contraction phase boundary** of Lemma 10's DAG recurrence, and what exact obstructions kill standard automatic words?

- **Exact Oracle Discoveries (`probe_lpi514a_math_p1.py`):**
  1. **DISCOVERY P1-A (`N2` — Exact $q$-Pochhammer Sharp Constant of Budnitz Lemma 10):**
     - **Affine Lyapunov Phase Boundary:** Any affine potential $B_v = (C - \beta\rho_v) F_v$ works **iff** $\alpha > 1 + \rho_{\max}$, with optimal constant $C_{\mathrm{aff}}(\alpha, \rho_{\max}) = \frac{\alpha - 1 + \rho_{\max}}{\alpha - 1 - \rho_{\max}}$ (`7/5 = 1.4` at Budnitz's $\alpha=4, \rho_{\max}=1/2$ via $\beta = 4/5$, beating Budnitz's `2` by `30%`, and blowing up at $\alpha = 3/2$).
     - **Universal Exact $q$-Pochhammer Theorem (ALL $\alpha > 1, \rho_{\max} > 0$):** Setting $H_K = 2\prod_{m=1}^K (1 + \rho_{\max}/\alpha^m)$ and $B_v = (H_{K(\rho_v)} - 1) F_v$ with $K(\rho) = \lfloor \log_\alpha(\rho_{\max}/\rho)\rfloor$, the exact functional recursion $\rho + (H_{K-1}-1)(1+\rho) = (1+\rho)H_{K-1} - 1 \le H_K - 1$ proves:
       $$T(\pi F) \le \bigl(2(-\rho_{\max}/\alpha;\, 1/\alpha)_\infty - 1\bigr)\, F_o \qquad (\forall\,\alpha > 1,\; \rho_{\max} > 0),$$
       **attained with exact rational equality** at every depth $K$ by the extremal chain $\rho_j = \rho_{\max} \alpha^{-(K-j)}$!
       - At $\alpha = 4, \rho_{\max} = 1/2$: Budnitz gives `2.0`, optimal affine gives `1.4`, true sharp constant is **`1.3445324...`** (depth-10 chain `1.3445324282`, tail margin `< 1.6e-7`).
       - At $\alpha = 3/2$ and $\alpha = 5/4$ ($\rho_{\max} = 1/2$): **every affine potential fails**, yet our exact step-potential holds universally (verified on branching diamond DAG at $\alpha = 5/4$: ratio `1.80797 <= 5.50923`, exact depth-16 chain `10.58863`)! At $\alpha = 1$, chains diverge as $2(1+\rho_{\max})^K - 1 \to \infty$.
  2. **DISCOVERY P1-B (`N2` — Exact Superlinear & Stretched-Exponential Obstructions on Canonical Automatic Words):**
     - **Thue–Morse** ($t(m) = s_2(m) \bmod 2$): For EVERY $k \ge 1$ and $n = 16^k - 1$, the antichain of $5k$ elements ($5$ copies of weight $3 \cdot 16^j$, $0 \le j < k$) has zero inter-nibble carries ($3 s_j \in \{0,3,6,9,12,15\}$, all even popcount!), yielding $|\mathcal{L}| \ge 32^k = \mathbf{(n+1)^{5/4}}$ (exhaustively verified for $k=1,2,3$: `32`, `1,024`, `32,768` ideals!).
     - **Rudin–Shapiro** ($r(m) = \#(\text{"11"}) \bmod 2$): 10-bit zero-MSB separator block with $d = 31$, $s = 16$ copies yields $|\mathcal{L}| \ge 2^{16k} = \mathbf{(n+1)^{1.600}}$!
     - **Fibonacci Sturmian word**: Fibonacci-step antichains $d = F_m$ produce **stretched-exponential** monochromatic sublattices $2^{\Omega(\sqrt{n})}$ (at $d = 21, a_0 = 20$: $s = 28$ elements give **`268,435,456` monochromatic ideals in total weight `608`**; at $d = 34, a_0 = 0$: **`536,870,912` ideals in weight `986`**!).
  3. **Verification P1-C (`N0/N1`):** Lemma 12 switching involution exhaustively verified on ALL `216` interval pairs of $B_3$, `327` of $N_4$, and `873` of $P_5$ (exact involution, $X \subseteq Y'$, exact uniform marginal). Exact small-$n$ rank capacity `f_rk(1..6) = [1, 2, 2, 3, 3, 4] = floor(n/2)+1` (`01`, `010`, `0110`, `01100`, `011010`, `0110100`).

---

### 5.2 Portal 2 — Sulaiman Appozai (`Graph-Pebbling` v3.0.0 + `Conjectures-Solved`)

- **Why-Peel (T1 → T4):**
  - *T1:* Why do Appozai's Papers A and B refute Graham's 1989 pebbling conjecture $\pi(G \square H) \le \pi(G)\pi(H)$ on Cartesian squares $J \square J$? Because a layered graph with a heavy-tailed arm-to-mask incidence bottleneck forces every legal play on $J \square J$ to obey a dyadic invariant $4|R(z)| \le W(z)$ while keeping $\pi(J) = 2^D$.
  - *T2:* Why did Paper B need `48` arms, `5.89 × 10^12` masks, diameter `D = 199`, and `N = 5.836 × 10^14` vertices? Because Appozai chose the Dirichlet hyperbola $M_n = \{(i,j) : ij \le n\}$ (size $D(n) = \sum \lfloor n/i \rfloor$) paired with the **loose** half-cover bound $b = n + 1$ (forced by $d_1 = n$ plus $d_n = 1$ on $S = \{1\}$!), which first beats $4(n+1)$ at $n = 48$ ($D(48) = 198 > 196$; $D(47) = 188 < 192$).
  - *T3:* Why can't a regular bipartite graph (e.g., projective plane $PG(2,q)$) beat $4b$? Because if $d_i \equiv d$, half-covering $S = [n]$ forces $(n/2)d \le b \implies |M| = nd \le 2b < 4b$. Beating $4b$ strictly requires a heavy-tailed degree sequence!
  - *T4 (Bedrock):* What is the **exact minimum number of active arms $m^*$** for ANY `FactorSystem` to satisfy $|M| > 4b$, and how small can the resulting Graham counterexample $(D, N, |\mathrm{Mask}|)$ become inside Appozai's OWN already-proved `FactorSystem.general_weighted_incidence_square_disproof`?

- **Exact Oracle Discoveries (`probe_lpi514a_math_p1.py`):**
  1. **DISCOVERY P2-A (`N2` — Universal Dyadic-Partition Impossibility Theorem):**
     For **every** $k \ge 1$ and **any** half-covering incidence system with $m \le 2^k - 1$ active arms (sorted $d_0 \ge d_1 \ge \dots \ge d_{m-1}$), partitioning $\{0,\dots,2^k-2\}$ into the $k$ disjoint dyadic half-cover blocks
     $$B_r = \{2^r - 1,\, \dots,\, 2^{r+1} - 2\} \quad (r = 0,\dots,k-1),$$
     where each $B_r$ is the worst-case bottom $\lceil |S_r|/2 \rceil$ half of $S_r = \{0,\dots,2^{r+1}-2\}$, forces $\sum_{i=0}^{2^k-2} d_i = \sum_{r=0}^{k-1}\sum_{i\in B_r} d_i \le k b$. At $k = 4$, **$m \le 15$ active arms can NEVER beat $4b$** (`1 + 2 + 4 + 8 = 15`)!
  2. **DISCOVERY P2-B (`N2` NUCLEAR — Exact Sharpness at $m = 16$ Shattering Appozai's Graham Counterexample Record by `78.7 BILLION×`!):**
     At **$m = 16 = 2^4$** active arms (`+1` isolated zero-incidence `topArm = 16`, total `17` arms), the exact LP-optimal symmetric `0-1` `16 × 16` matrix $M^*$ with degree sequence $d = (8, 6, 2^5, 1^9, 0)$ (explicitly: 3 diagonal cells `(0,0),(1,1),(6,6)` + 15 symmetric off-diagonal pairs = **`33` distinct cells**) satisfies `row_cap ≤ 8`, `col_cap ≤ 8`, `4*b = 32 < 33 = |M*|`, and plugs **verbatim** into `IncidenceSquare.FactorSystem.general_weighted_incidence_square_disproof`:

     | Construction (All valid `FactorSystem` inhabitants!) | Active Arms $m$ | `b` | `|M|` | `|Mask|` | `L` | Diameter `D = 2L-1` | Graph Order `N` | Reduction vs Appozai Compact |
     |---|---:|---:|---:|---:|---:|---:|---:|---|
     | Appozai Paper B Baseline (`IncidenceSquare.lean`) | 48 | 49 | 198 | $\le 2^{47}$ | 128 | 255 | $< 2^{54}$ | — |
     | Appozai Paper B Compact Record (`graham_disproved_on_J48_compact`) | 48 | 49 | 198 | `5,894,679,808,950` | 100 | **199** | **`583,573,301,090,804`** | baseline `1×` |
     | **Ours — Canonical Zero-Search Maximal Masks ($m=16$)** | **16** (+1) | **8** | **33** | **`2,096`** | **34** | **67** | **`69,731`** | **`2.97×` smaller $D$, `8.37 × 10^9×` fewer vertices** |
     | **Ours — Compressed Explicit Cover ($m=16$, SHA `f22e1e271b289d77`)** | **16** (+1) | **8** | **33** | **`268`** | **27** | **53** | **`7,412`** | **`3.755×` smaller $D$, `78.73 × 10^9×` fewer vertices, `2^{146}×` smaller $\pi(J)$!** |

     *(Exhaustively verified over all $2^{16}-1 = 65,535$ nonempty active subsets — and hence all $2^{17}$ subsets of `Fin 17` — with `N^2 = 54,937,744 < 2^26 = 67,108,864` and `4 * 33 = 132 <= 2^27`!)*

---

### 5.3 Portal 3 — Blake Stone (OpenAI Arithmetic Tensor Curve Paper IV §19.1 Stability)

- **Why-Peel (T1 → T4):**
  - *T1:* Why did Stone write this 5-page paper? Because OpenAI Family 389 Paper IV §19.1 explicitly flags the absence of a finite-noisy-measurement stability estimate for recovering harmonic exponents $(\rho, t)$ from $b_n = \mathrm{Tr}\,A(P)^n$.
  - *T2:* Why does Stone's eq. (6) require astronomical precision (`M = 1,648, eps < 10^{-1958.6}` at $B=2, R_0=2$; `M = 16,113, eps < 10^{-20751.9}` at $B=10, R_0=3$)? From **two distinct sources**: (a) an unavoidable physical/algebraic $m$-fold root-coalescence barrier (exponent $\propto N = \lceil B R^2 \rceil$), and (b) Stone's **avoidable** analytic slack — lifting a $|z| = 1/2$ Cauchy coefficient estimate to $|z| \le R$ at cost $(2R)^{M+1}$ and charging $\delta/(2R)$ on all $4BR^2$ large indices simultaneously, adding an extra spurious $\log(2R)$ factor in the exponent of $\delta$!
  - *T3–T4 (Bedrock):* What is the **exact information-theoretic lower bound** in Stone's Hilbert–Schmidt model $\sum |\lambda_j|^2 \le B$, and can Stone's complex-analytic $(2R)^{M+1}$ perturbation bound be replaced by a **purely algebraic, sharper exact recursion**?

- **Exact Oracle Discoveries (`probe_lpi514a_math_p1.py`):**
  1. **DISCOVERY P3-A (`N2` — Exact Cyclotomic-Star $N$-Degree Blindness & Minimax Lower Bound):**
     Inside Stone's exact model (1) ($\sum |\lambda_j|^2 \le B$, $|\lambda_j| \le 1$), compare $N$ coincident multipliers $\lambda_0$ against the cyclotomic $N$-star $\lambda_0 + \eta \zeta_N^k$ ($k = 0,\dots,N-1$, exact HS norm $N(|\lambda_0|^2 + |\eta|^2) \le B$):
     $$\Delta b_n = \sum_{k=0}^{N-1} (\lambda_0 + \eta \zeta_N^k)^n - N\lambda_0^n = N \sum_{m=1}^{\lfloor n/N \rfloor} \binom{n}{mN}\lambda_0^{n-mN}\eta^{mN}.$$
     - **Exact $N$-Degree Blindness:** $\Delta b_n \equiv \mathbf{0}$ for **ALL** $1 \le n \le N - 1$! Even at **zero measurement noise ($\epsilon = 0$)**, any truncation $M < N = \lfloor B R_0^2 \rfloor$ is completely blind to $O(1)$ spectral splitting!
     - **Exact Minimax Lower Bound:** First nonzero shift is $\Delta b_N = N \eta^N$, forcing minimax spectral error $\ge \Omega((\epsilon/N)^{1/N})$ (verified algebraically for $N \in \{2,3,4,5,6,8,12\}$ and directly in Gaussian rationals $\mathbb{Q}(i)$ at $N = 4$). This rigorously separates the **unavoidable** $O(B R_0^2)$ exponent from Stone's **spurious** $(2R)^M$ Cauchy-lift penalty!
  2. **DISCOVERY P3-B (`N2` — Purely Algebraic Exact Newton-Recursion Positive Majorant):**
     Define exact positive rational sequences $q_0 = \hat q_0 = 1$, $q_1 = \hat q_1 = 0$, $k q_k = \sum_{n=2}^k B q_{k-n}$, $k \hat q_k = \sum_{n=2}^k (B+\epsilon)\hat q_{k-n}$. By a 3-line induction (zero complex analysis, valid in any ordered ring / Lean `Init`!):
     $$|\hat p_k - p_k| \le \hat q_k - q_k \quad (\forall k \ge 0) \implies |P_M(z) - [D]_{\le M}(z)| \le \sum_{k=2}^M (\hat q_k - q_k) R^k.$$
     Already at $M \in \{12, 20, 24, 30\}$, this exact algebraic majorant slashes Stone's perturbation term $\epsilon e^{B+\epsilon}(2R)^{M+1}$ by **`4.46` to `8.995` orders of magnitude** (`10^{4.46}\times` to `10^{9.00}\times`), and is trivially formalizable in pure-`Init` Lean 4!

---

### 5.4 Portal 4 — Timo Hanke (*"Why Satoshi was a GPU miner"*, `arXiv:2612.50696`)

- **Why-Peel (T1 → T4):**
  - *T1:* Why are Satoshi's 5 nonce chunks of size $R = 163{,}840{,}000 = 2^{18}\cdot 625$ and 400 same-chunk collision pairs smoking-gun proof of 5 GeForce 9600 GT GPUs? Because `8` comb waves × `2,048` threads × `10,000` steps match the G94's `8` SMs × `256` threads/block × `32` regs/thread and its `11.5 s` kernel batch quantization.
  - *T2–T4 (Statistical & Combinatorial Bedrock Audit):* Three hidden mathematical subtleties Hanke omitted or approximated:
    1. **Exact Memorylessness Truncation Bias (`N1+`):** In §3.1, Hanke discards `106` intervals $\ge 1800\text{ s}$ and equates the *untruncated* mean $306 + 600 + \tau$ to the *truncated* sample mean `966.42 s`. Since $C = 1494 > W = 1200$, exponential memorylessness gives $\mathbb{E}[Z \mid Z \ge 1800] = 1800 + \tau$ **independent of $U(0,1200)$**, yielding exact bias $894 \frac{S(C)}{1 - S(C)} = \mathbf{0.3592\text{ s}}$ (`\tau_true = 60.779 s` vs `60.42 s`; burst hashrate `70.67` vs `71.09 MH/s`, only `0.59%` shift — confirming Hanke's robustness while proving `4.4` of the `106` dropped intervals are natural exponential tails and `~101.6` are genuine outages/orphans).
    2. **Exact Zero-Truncated Poisson Collision Verification (`N1`):** At $\lambda = R/2^{32} = 625/16384$, $\Pr(X=2 \mid X \ge 1) = 0.018712$ and $\Pr(X=3 \mid X \ge 1) = 0.0002379$, implying `384 / 0.018712 = 20,522` difficulty-1 Satoshi blocks (`20,000` blocks predict `374.2` 2-sol and `4.76` 3-sol vs observed `384` and `8` — dead-on consistent!).
    3. **DISCOVERY P4-A (`N2` — Exact 3-Solution Last-Write-Wins Order Statistics & 1-Parameter SM-Lag Unification):**
       - Hanke counts `400 = 384 + 2*8` pairs as independent (`E[rev] = 400/(2N) = 25` at $N=8$). Exact enumeration over all $N^3$ wave triples proves that for a 3-solution chunk conditioned on the **maximum-time** winner:
         $$\mathbb{E}[\text{same-wave} \mid 3\text{-sol}] = \frac{3N+1}{2N^2}, \qquad \mathbb{E}[\text{rev} \mid 3\text{-sol}] = \frac{3N+1}{4N^2}\Bigl(1 - \frac{1}{T}\Bigr),$$
         strictly smaller than naive $1/N$ by factor $\frac{3N+1}{4N} = \mathbf{25/32}$ at $N = 8$! (Gives `49.5625` expected same-wave pairs vs `51` observed, and `24.769` unskewed reversals.)
       - **SM-Lag Unification (Missed by Hanke!):** Fitting a single linear SM-priority lag $t(b, s) = s + \gamma b$ solely to Figure 11's `4` below-diagonal blue dots (`0` red; exact combined $p = \frac{1}{16}\cdot(\frac{3}{8})^4 = \mathbf{81/65536 = 0.001236}$) yields $\gamma = 0.031916$ (`319.2` steps/SM out of `10,000`), which **simultaneously** predicts Figure 11's 4-quadrant split (`[25.51, 21.49, 4.0, 0.0]` vs observed `[28, 19, 4, 0]`) **AND** drops §4.1's expected reversed count from `24.77` down to **`20.88` (matching `19` observed!)** — unifying Hanke's `19 vs 25` deficit and his `4 blue / 0 red` L3-cache priority anomaly into one exact law!

---

## 6. Novelty Summary & SOP-22 Forward Unlock Horizon (`U-1..U-5`)

| ID | Candidate Theorem / Discovery | Portal | Novelty | Phase-2 Pure-`Init` Lean 4 Target (`SOP-23`: Internal Repo ONLY!) |
|---|---|---|---|---|
| **U-1** | **Optimal `m=16` Symmetric `FactorSystem` Shattering Graham's Counterexample Record (`D=53, N=7,412` compressed / `D=67, N=69,731` canonical vs Appozai's `D=199, N=5.836×10^{14}`)** + Universal Dyadic-Partition Impossibility ($m \le 2^k - 1 \implies |M| \le kb$, proving $m=16$ is the EXACT minimum!) | P2 | **`N2` (FLAGSHIP)** | `Foundation-0/math0` — **100% pure-`Init` Lean 4.37.1**, ZERO Mathlib! Proves dyadic impossibility for ALL $k$, constructs `M*` (`33` cells) + `FactorSystem`, AND directly proves $\pi(J_{16} \square J_{16}) > \pi(J_{16})^2$ with `D = 53, N = 7,412`! |
| **U-2** | **Exact $q$-Pochhammer Sharp Constant of Budnitz Lemma 10** ($2\prod_{m=1}^K(1+\rho_{\max}/\alpha^m) - 1$ for ALL $\alpha > 1$, exact affine breakdown $\alpha = 1 + \rho_{\max}$, extremal chain equality) + **Automatic-Word Superlinear Obstructions** (Thue–Morse `(n+1)^{5/4}`, Rudin–Shapiro `(n+1)^{8/5}`, Fibonacci stretched-exp) | P1 | **`N2` (HIGH)** | `Foundation-0/math0` — **100% pure-`Init` Lean 4.37.1** over ordered rings / `Rat` / `Nat` (finite-depth $q$-Pochhammer + zero-carry Thue–Morse nibble theorem $\forall k,\ |\mathcal{L}| \ge 32^k = (n+1)^{5/4}$ + Lemma 12 switching involution)! |
| **U-3** | **Cyclotomic-Star $N$-Degree Blindness & Exact Algebraic Newton-Recursion Majorant** for Regularized Fredholm Determinant Inversion (sharpening Blake Stone / OpenAI Paper IV §19.1 by `10^4–10^9×` + matching minimax exponent) | P3 | **`N2` (HIGH)** | `Foundation-0/math0` — Pure-`Init` over `CR R` / ordered rings (`N`-star exact moment cancellation $\Delta b_1 = \dots = \Delta b_{N-1} = 0, \Delta b_N = N\eta^N$ + coefficientwise Newton majorant $|\hat p_k - p_k| \le \hat q_k - q_k$)! |
| **U-4** | **Exact Comb-Scan 3-Solution Last-Write-Wins Order Statistics ($\frac{3N+1}{4N^2}(1-\frac{1}{T})$) + Linear SM-Arbitration Skew Unification** + Exact Memorylessness Truncation Bias | P4 | **`N2` (SOLID)** | `Foundation-0/math0` or `Moissanite-Labs/kernels` (paired with GPU SM-arbitration & warp-ordering formalization; pure-`Init` rational combinatorics!). |
| **U-5** | **Cross-Portal Bridge: `blakestone-x/math` OpenAI Navier–Stokes (`ReturningProfiles`, `RemoteRapidBreakdown`) × `LPI-491` Buckmaster/Alpöge DSS Blow-Up & `Appozai` Paper Y3 Tropical Schedule Algebra** | P2 × P3 | **`N1+` (RE-ENTER)** | Separate scoped Phase-1 follow-up if coordinator prioritizes Stone's two OpenAI Navier–Stokes papers alongside `LPI-491`. |

**Strict Holds & Hygiene Receipts:**
- `SOP-23`: `HOLD_NO_PR` on all upstream repos (`budnitzjacob-design/*`, `Appozai/*`, `blakestone-x/*`). Phase-2 Lean deliverables target internal repos ONLY (`Foundation-0/math0`).
- Zero absolute host-user paths in this report; zero `__pycache__` or `.olean` artifacts left in workspace.
