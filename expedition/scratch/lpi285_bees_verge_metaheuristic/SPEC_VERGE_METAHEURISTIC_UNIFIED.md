# Unified Engineering & Mathematical Specification: `Foundation-0/verge` Regime-Gated Metaheuristic Upgrade (`SPEC_VERGE_METAHEURISTIC_UNIFIED.md`)

**Target Repository:** `[REDACTED_SECRET:unix_home_path]/Projects/verge` (`Foundation-0/verge`, baseline commit `1a5e6ddc012ac99db251e37e5b38fb940385bb71`)  
**Builder:** `claude-opus-5-6`  
**Convergence Basis:** `LPI-284A` (11,422 exact checks), `LPI-284B` (20-seed Holm bench), `LPI-285` (5,729 exact checks + 20-seed Holm bench), `SOP27_WHY_PEEL_VERGE_METAHEURISTIC.md` (5-wall `T1–T4` False-Bedrock Sieve + paired diagnostic confirmation), and cross-domain expedition operators (`SGQ4` `A_safe`, `Hone` `H10/H12/H13/H16/H20`, `UnifiedSchurCayley` `C1/C2`, `Caelis` 3-body lift).  
**Core Mandate:** Zero-bloat, stdlib-only exact-oracle metaheuristic upgrade to `Foundation-0/verge` with **Regime-Gated Operator Dispatch (zero destructive interference)**, **strict `M14` / Theorem 1 certificate firewall**, **Pure-`Init` zero-axiom Lean `4.36.0` proofs (`VergeCore/MetaSearch.lean`)**, and **per-goal `DI-1` + live `M9` Lean binding**.

---

## 1. Explicit Operator Keep / Kill List (Law 4 & Holm Evidence)

Every operator evaluated across Streams 1–3 and expedition cross-pollination is assigned one binding disposition. **Killed operators MUST NOT ship in production `verge/meta_search.py`** (they may appear only inside `benchmarks/` as ablations/baselines).

| Operator | Source | Disposition | Exact Theoretical & Holm Evidence |
|---|---|---|---|
| **Exact Terminal Firewall (`Gate(I, c)`) + Exact Replay (`LDL^T`, RREF, Poly, Graph)** | `LPI-284A/B`, `LPI-285` Thm 1, `Verge M14` | **`KEEP_CORE`** | Unconditional soundness (`D = 0`), signature-isolated from search/heuristic state; `100%` tamper rejection across `941 + 4,023` checks. |
| **Exact Analytical Fast-Path (`Rayleigh-First` / `M13` Multi-Mode RREF)** | `verge/lakatos.py`, `LPI-284B` S2 | **`KEEP_CORE`** | Solves `Q_Schur`, `Q_WCS`, `Q_MM` in `1` step and `80/80` S2 layers in `1` eval; prevents wasting stochastic search on monotone quadratic pencils. |
| **Certified Symmetry Quotient + Hard Orbit Exclusion (`M2` / `Hone H10`)** | `LPI-284B` (`ref_orbit_tabu`), `LPI-285` (`S_q` `canon`) | **`KEEP_CORE`** | Lossless when `key` is $\Gamma$-invariant on generators (`orbit_antipheromone` survived Holm on 4/4 structured suites `p <= 0.0027`); exact closed-form $m(\frac{5}{2}-\frac{1}{m^2+1})$ on S1 and $m(1+\frac{2}{m^2+1})$ on S4b. |
| **Two-Stage Orbit-First + Unvisited-Raw-Fallback Enumerator** | `SOP-27` Wall 2 fix (`verge_aco_proto.py:401-402`) | **`KEEP_CORE`** | Fixes `ref_orbit_tabu`'s infinite-loop bug on `S4a`; solves `80/80` (`461.0` vs `670.5 [46/80]` ACO) under unsound keys while matching optimal orbit enumeration on S1–S3 & S4b (`46.0 / 79.5 / 35.5 / 19.0`). |
| **Exact Oracle `blame` Support & Untried 1-Swap Exhaustion** | `LPI-285` (`exact_oracle_coupling`) | **`KEEP_CORE`** | **SURVIVES_HOLM** on Suite C (`p = 0.00058`); directs perturbations strictly onto defect-implicated coordinates; enables exact local-optimum (`dead`) detection. |
| **Exact `closed`-Component Partial Restart + Site Abandonment (`stlim`)** | `LPI-285` Thm 2c, `Hone H12/H20` | **`KEEP_CORE`** | Proved polynomial $O(Ks^3)$ vs $\Omega(B^{-K})$ whole-site Bees & $\Omega((n/2)^n)$ ACO; disentangled `bees_closed_only_no_tau` achieves `14/20` A, `9/20` B, `20/20` C (`753`), `20/20` `G(16,8)` with **zero** graded pheromone `tau`. |
| **Bees Multi-Site Stratified Foraging (`e/m` Elite/Selected + Scouts)** | `LPI-285`, `Hone H16` | **`KEEP_CORE`** | Maintains multi-modal search diversity (`14/20` A, `9/20` B vs `r=1` greedy `6/20–10/20` A, `4/20–6/20` B) in non-enumerable spaces ($|\mathcal{C}| \gg B$). |
| **SGQ4 Negative-Only / Verified-Only Credit Rule (`A_safe`)** | `SGQ4` `CONV-C9-01`, `siliquant#194`, `SOP-27` Wall 3 | **`KEEP_CORE`** | Prohibits positive credit on uncertified (`d > 0`, `¬closed`) states; enforcing it on `LPI-285` lifted A `10→16/20`, B `3→7/20`, `G(16,8)` `10→20/20`. |
| **Per-Goal `DI-1` Axiom-Inflation Guard + Live `M9` `leanchecker --fresh` Binding** | `verge/lean_axiom_auditor.py`, `LPI-284A` §1 | **`KEEP_CORE`** | Closes the public-union-only loophole in `check_di1_axiom_inflation` and binds Stage-1/meta certificates to live kernel verification. |
| **Adaptive Neighbourhood Shrink (`ngh`) — Non-Improvement-Gated + VND `r=1` Fast-Path** | `LPI-285` (`neighbourhood_shrink`), `SOP-27` Wall 4 | **`KEEP_GATED`** | **SURVIVES_HOLM** on Suite C (`p = 0.019`), yet unconditional cycle-wise shrink hurt `G(16,8)` (`13/20` vs `20/20`). Gate strictly to shrink **only on non-improvement** + reset `ngh <- ngh0` on partial restart / block switch + `r=1` fast-path on small-blame coupled constraints. |
| **Global vs. Site-Local `closed`-Block Pinning** | `SOP-27` Wall 3 & §3.2 | **`KEEP_GATED`** | Global pinning across all sites/scouts ONLY when `separable_cert == True`; otherwise strictly **site-local partial restart** to prevent deadlocking coupled constraints. |
| **Clamped Soft Orbit Anti-Pheromone (`tau^-_k`)** | `LPI-284B` (`orbit_antipheromone`) | **`KEEP_GATED`** | **SURVIVES_HOLM** on S1–S3, S4b (`p <= 0.0027`), but strictly dominated by hard exclusion when keys are sound or $K \le B$. Active **ONLY** when `key_certified_sound == False` AND $K \gg B$ (cannot complete Stage-1 pass within budget). |
| **Electrical Port-Leverage Routing (`c_e = g_e ell_e`)** | `LPI-284A/B` (`leverage_electrical_flow`), `C2` | **`KEEP_GATED` (STRICT OPT-IN)** | **SURVIVES_HOLM** on S1 (`+79.7, p=9.5e-5`), **DESTRUCTIVE_INTERFERENCE** on S2 (`-45.4, p=1.7e-4`) and S4b (`-3.0, p=0.003`). Active **ONLY** when all 4 Gate-2 predicates hold (`unquotiented ∧ max_keys_per_port==1 ∧ max_port_mult<=hi/lo ∧ hub_is_adversarial`). |
| **Caelis 3-Body Cayley-Menger Pre-Filter** | `studies/caelis-v1` | **`KEEP_GATED` (Stage-2 Plugin)** | Exact $SO(d)$/scale-invariant 3-body relational signature for continuous SDP/Gram/graph-isomorphism problems (`EFGW`, `point-charges`, `Erdos #23`); OFF for syntax DAGs. |
| **Graded Positive HCF / MMAS Pheromone `tau` on Unverified States** | `LPI-284B` (`hcf_mirror_ascent`), `LPI-285` (`tau`) | **`KILL_DESTRUCTIVE`** | Borderline **DESTRUCTIVE_INTERFERENCE** on S2 (`p=0.044`), trends harmful on Suite B (`13/40` vs `25/40`, `p=0.032`), causes $\Omega((n/2)^n)$ trap lock-in (`LPI-285` Thm 2a), and is strictly dominated by exact `closed` pinning (`bees_closed_only_no_tau` beats it on 4/4 suites). |
| **ACS Local Edge Evaporation (`xi`)** | `LPI-284B` (`acs_local_evap`) | **`KILL_DECORATIVE`** | `DECORATIVE_KILL` across 5/5 suites (`p = 0.55..1.0`); orbit-blind and superseded by exact visited-set / orbit tracking. |
| **Physarum Conductance Dynamics (`dD = mu(|Q| - D)`)** | `LPI-284B` (`aco_physarum_flow`), `LPI-285` (`aco_physarum`) | **`KILL_DESTRUCTIVE`** | Catastrophic lock-in on deceptive low-cost proof recipes (`0/60` S1, `0/20` S2, `2/20` S3, `0/20` A, `0/20` B, `2/20` C, `0/20` `G(1,24)` & `G(16,8)`). |
| **Centre-Only (Non-Quotient) Anti-Pheromone** | `LPI-285` (`anti_pheromone + archive`) | **`KILL_DECORATIVE`** | `DECORATIVE_KILL` on A/B/C/D (`Holm p = 1.0`); replace with canonicalized orbit archive (`canon(x)`) + `closed` partial restart. |

---

## 2. Exact Module Layout & Architecture in `Foundation-0/verge`

Maintain Verge's strict zero-dependency, exact-arithmetic architecture: **Python stdlib only**, **zero IEEE-754 floats anywhere in oracle/certificate/routing/dispatch code** (use `int` and `fractions.Fraction` exclusively, including exact fixed-point integer/rational weights if soft repulsion is gated on!), **zero bare `assert` statements** (use `verge.exact.require` everywhere), and **100% deterministic seeded replay** (`hashlib.sha256`-derived `random.Random` seeds, identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`).

```
verge/
├── exact.py                  # UNCHANGED (require, frac_str, frac_bits)
├── lakatos.py                # UNCHANGED (existing M13 engine; called by Gate 0 fast-path)
├── ef_compression.py         # MINOR ADD: full S_N generator check helper (swap (0 1) + N-cycle)
├── reverse_math.py           # MINOR ADD: per-goal DI-1 helper alongside existing suite C
├── lean_axiom_auditor.py     # ADD: check_di1_per_goal_axiom_inflation() + leanchecker_fresh()
├── meta_search.py            # NEW: Unified regime-gated metaheuristic search & firewall engine
└── cli.py                    # EXTEND: keep default `python3 -B -m verge` 100% backward-compatible;
                              #         add `--with-meta-search` / `--suite-d` & `--live-m9` flags
lean/
├── VergeCore/
│   ├── SignedArith.lean      # UNCHANGED
│   ├── Lakatos.lean          # UNCHANGED
│   ├── EFCompression.lean    # UNCHANGED
│   ├── ReverseMath.lean      # UNCHANGED
│   ├── ZeroDistortion.lean   # UNCHANGED
│   └── MetaSearch.lean       # NEW: Pure-Init, 0 Mathlib, literal [] axioms (7 core theorems)
├── VergeCore.lean            # ADD: `import VergeCore.MetaSearch`
└── VerifyAxioms.lean         # ADD: `#print axioms` for every new theorem in MetaSearch.lean
tests/
├── test_verge_independent.py # KEEP PASSING (verify AST scan covers verge/meta_search.py too!)
├── test_lean_axiom_auditor.py# EXTEND: add per-goal DI-1 cross-goal smuggling test fixture
└── test_meta_search_independent.py # NEW: zero-shared-code verifier, R4 3-mode, R5 tamper & benchmarks
```

### 2.1 Core Data Structures & Interfaces (`verge/meta_search.py`)

```python
@dataclass(frozen=True)
class OrbitKeySpec:
    key_fn: Callable[[Any], Hashable]     # Canonicalizer k(x)
    certified_sound: bool                 # True ONLY if invariance proved on group generators
    estimated_quotient_size: int | None   # Exact K = |C/Gamma| if finite layer, else None
    key_cost_ratio_ok: bool = True        # True iff T_key < T_oracle * (1 - 1/|O_avg|)

@dataclass(frozen=True)
class OracleFeedback:
    defect: int                           # Exact nonnegative int; 0 iff candidate may certify
    blame: tuple[bool, ...]               # Exact oracle-implicated coordinates (non-empty if d > 0)
    closed: tuple[bool, ...]              # Coordinates in an exactly zero-defect sub-system
    separable_cert: bool                  # True ONLY if closed blocks are provably decoupled
    refutation_witness: Any = None        # Exact witness (e.g., primitive v with v^T M v < 0)

@dataclass(frozen=True)
class PortRoutingSpec:                    # Optional; ONLY populated if unquotiented multigraph
    port_ids: tuple[int, ...]
    max_keys_per_port: int                # MUST be verified == 1 before Gate 2 activates
    max_port_mult: int
    hub_is_adversarial: bool = False      # Explicit opt-in prior; default False (safe on S4b!)

@dataclass(frozen=True)
class SearchManifest:
    problem_id: str
    domain_kind: str                      # "MONOTONE_PENCIL" | "FINITE_LAYER" | "COMBINATORIAL_PRODUCT"
    budget: int                           # Exact oracle call budget (repeats charged identically)
    seed: int                             # Deterministic seed (sha256-derived)
    allowed_axioms: frozenset[str]        # Baseline axiom ceiling for DI-1
    goal_name: str                        # Exact target goal name for per-goal M9 binding
    orbit_spec: OrbitKeySpec | None = None
    port_spec: PortRoutingSpec | None = None
    ordinal_coords: bool = False          # True for integer-grid coordinates (Suite A), False categorical
    avg_constraint_arity: int = 3         # Used by Sub-gate 3c small-blame r=1 fast-path
    require_live_m9: bool = False         # True to enforce live Lean M9 + leanchecker --fresh gate
```

### 2.2 Strict Terminal Firewall Contract (`TerminalCertificateGate`)

**Theorem 1 / `M14` Invariant:** `verify_terminal(manifest, problem, payload, live_m9_ctx=None) -> GateReceipt` MUST be the **sole** pathway returning a certified solution. It MUST NOT accept any search-engine state, heuristic weight, trail, site list, or RNG parameter.

1. **Exactness & Type Guard:** Recursively reject any `float`, `bool` (where `int` expected), `NaN`, or non-`int`/`Fraction` scalar in `payload` (`require(type(x) in (int, Fraction), ...)`).
2. **Independent Replay:** Call `problem.verify_independent(payload)` which recomputes the exact mathematical claim from raw problem inputs (never trusting intermediate search caches):
   - *Pencil / SOS:* Reconstruct $M(\alpha) = \sum_k d_k \ell_k \ell_k^\top$ entrywise ($d_k > 0$, residual `0/1`) AND verify sharpness witness $v^\top A v > 0,\; v^\top M(\alpha) v = 0$ (or `LDL^T` refutation at $\alpha - \varepsilon$).
   - *RREF / Syzygy:* Verify $A v = 0$ over $\mathbb{Z}/\mathbb{Q}$, weight constraint, and exact linear independence via fraction-free Bareiss-Jordan.
   - *EF / Polynomial DAG:* Replay polynomial expansion in $\mathbb{Q}[x_0,\dots,x_{N-1}]$ OR unisolvent degree-$d$ grid AND verify $\Delta K > 0$.
   - *Combinatorial / Graph / Coloring:* Independently verify partition completeness and every forbidden substructure (e.g., all triangles of $K_{N+1}$).
3. **DI-1 Per-Goal Axiom Guard:** Derive rule/axiom footprint directly from `payload` steps (never from self-declared metadata); verify `used_axioms(goal) <= manifest.allowed_axioms` for **each target goal individually** (never union-only!).
4. **Live `M9` + `leanchecker --fresh` Binding (when `manifest.require_live_m9 == True`):**
   - Run `lake build <mod>` and `lake env leanchecker --fresh <mod>` sequentially (`LEAN_NUM_THREADS=1`, exit `0`).
   - Run `audit_lean_library(project_dir, mod)` (`verge/lean_axiom_auditor.py:515`), matching exact `goal_name`, binder count, `unused_prop_hypotheses == []`, `unused_value_binders == []`, and per-goal `check_di1_per_goal_axiom_inflation(base_report, cand_report)["admitted"] is True`.
5. **Immutable Receipt:** Return `GateReceipt(admitted=True, payload_sha256=..., manifest_sha256=..., evals_used=..., regime_selected=..., di1_verdict="ADMITTED", m9_report=...)`. If `budget` expires without an admitted payload, return `admitted=False` (`INCONCLUSIVE`, never claiming infeasibility!).

---

## 3. Regime-Gated Operator Dispatch (Zero Destructive Interference!)

`RegimeDispatcher.select(manifest, problem)` evaluates **five exact, deterministic mathematical predicates** in strict priority order. No operator can ever fire outside its verified non-interference domain:

```mermaid
flowchart TD
    S["Start(SearchManifest, Problem)"] --> G0{"Gate 0: Monotone Pencil<br/>domain_kind == MONOTONE_PENCIL<br/>AND A >= 0 PSD?"}
    G0 -- "YES" --> E0["Fast-Path: Rayleigh-First +<br/>M13 Multi-Mode RREF<br/>(verge/lakatos.py)"]
    G0 -- "NO" --> G1{"Gate 1: Finite Enumerable Layer<br/>domain_kind == FINITE_LAYER<br/>AND n <= 4*B?"}
    G1 -- "YES" --> G1a{"orbit_spec present AND<br/>key_cost_ratio_ok?"}
    G1a -- "NO" --> E1raw["Raw Unvisited Sweep<br/>(zero replacement)"]
    G1a -- "YES" --> G1b{"certified_sound == True?"}
    G1b -- "YES" --> E1hard["Exact Hard Orbit Exclusion<br/>(size-biased order, 1 rep/orbit)"]
    G1b -- "NO" --> G1c{"K <= B // 2?"}
    G1c -- "YES" --> E1two["Two-Stage Orbit-First +<br/>Unvisited-Raw-Fallback<br/>(emits UNSOUND_KEY flag if Stage 2 fires)"]
    G1c -- "NO" --> G2{"Gate 2 (OPT-IN): port_spec AND<br/>max_keys_per_port == 1 AND<br/>max_port_mult <= hi/lo AND<br/>hub_is_adversarial?"}
    G2 -- "YES" --> E2lev["Exact-Q Soft Orbit Anti-Pheromone<br/>+ Port-Leverage Routing"]
    G2 -- "NO" --> E2soft["Exact-Q Soft Orbit Anti-Pheromone<br/>(no leverage, visited dedup)"]
    G1 -- "NO (|C| >> B)" --> E3["Gate 3: BlamedPartialRestartBees<br/>(ZERO unverified positive tau!)"]
    E0 --> G4["Gate 4: TerminalCertificateGate<br/>(exact replay + per-goal DI-1 + optional M9)"]
    E1raw --> G4
    E1hard --> G4
    E1two --> G4
    E2lev --> G4
    E2soft --> G4
    E3 --> G4
```

### 3.1 Exact Predicate Table & Guarantee Proof Sketch

| Gate | Measurable Mathematical Predicate | Dispatched Operator(s) | Destructive Interference Prevented |
|---|---|---|---|
| **Gate 0** | `domain_kind == "MONOTONE_PENCIL"` $\wedge$ $A \succeq 0$ | `verge/lakatos.py:run_lakatos_loop("multimode_rref")` + Rayleigh-first | Eliminates 100% of stochastic overhead on `Q_Schur`, `Q_WCS`, `Q_MM`, and `80/80` S2 layers. |
| **Gate 1a (Sound Finite Quotient)** | `FINITE_LAYER` $\wedge$ `certified_sound` $\wedge$ `key_cost_ratio_ok` | `ExactQuotientEnumerator(two_stage=False)` (size-biased shuffle, delete full orbit on refutation) | Beats ACO on S1 ($\le \frac{5}{2}m$ vs $\frac{7}{2}m$), S2 (`79.5` vs `125.5`), S3 (`35.5` vs `44.0`), and S4b (`19.0` vs `22.0`); avoids wall-clock regression when `T_key` is too slow (`key_cost_ratio_ok == False` falls back to lazy/raw sweep!). |
| **Gate 1b (Unsound Finite Quotient)** | `FINITE_LAYER` $\wedge$ `¬certified_sound` $\wedge$ $K \le B/2$ | `ExactQuotientEnumerator(two_stage=True)` (Stage 1: 1 rep/key; Stage 2: unvisited raw sweep) | Completely eliminates `ref_orbit_tabu`'s `2/80` S4a infinite-loop collapse (`80/80`, `461.0` vs ACO `670.5 [46/80]`). |
| **Gate 2 (Strict Opt-In Leverage)** | `¬certified_sound` $\wedge$ $K > B/2$ $\wedge$ `max_keys_per_port == 1` $\wedge$ `max_port_mult <= hi/lo` $\wedge$ `hub_is_adversarial` | Exact-$\mathbb{Q}$ clamped `orbit_antipheromone` + `leverage_conductance` (pure integer/Fraction) | Strictly blocks S2 (`max_keys_per_port = 9 != 1`, `max_port_mult = 16 > 11`), S3 (`max_keys_per_port = 11 != 1`), and S4b (`hub_is_adversarial == False`). Fires ONLY on S1-type adversarial failure-hub multigraphs! |
| **Gate 3 (`BlamedPartialRestartBees`)** | `COMBINATORIAL_PRODUCT` ($|\mathcal{C}| \gg B$) | Multi-site `e/m` Bees + exact `blame` + `canon` + `stlim` abandonment + **exact `closed` partial restart** + **SGQ4 zero unverified positive `tau`** | Eliminates Suite B decoy amplification (`3/20 → 9/20`), cures `G(16,8)` lock-in (`10/20 → 20/20`), eliminates whole-site restart exponential blowup (Thm 2b). |
| **Sub-gate 3a (`closed` scope)** | `feedback.separable_cert == True` vs `False` | `True` $\to$ **Global `closed`-block registry** across all sites/scouts; `False` $\to$ **Site-local partial restart only** | Captures `20/20` fast convergence (`~1644–1989` evals) on separable blocks while guaranteeing zero global deadlock on coupled problems (Suite C). |
| **Sub-gate 3b (Credit Sign)** | Unconditional `SGQ4 A_safe` law | Positive retention strictly on `closed[i] == True`; negative-only archive/repulsion on exact dead/refuted canonicalized centres | Zero spurious positive reinforcement (`0/6,561` sign inversions); kills graded `tau` decoy lock-in. |
| **Sub-gate 3c (Adaptive Radius `ngh` + VND)** | `better == False` for shrink; `len(blame) <= 2 * avg_constraint_arity ∧ ¬any(closed)` for `r=1` fast-path | Shrink `ngh <- max(1, alpha*ngh)` **ONLY on non-improvement**; reset `ngh <- ngh0` on partial restart; start at untried `r = 1` blamed descent when small-blame coupled | Preserves Suite C `20/20` (`~753` evals, matching/beating `verge_greedy_local`) while eliminating `G(16,8)` shrink harm (`20/20`!). |
| **Gate 4 (Terminal Firewall)** | Unconditional on every candidate with `d == 0` | `TerminalCertificateGate` (`exact replay` + `per-goal DI-1` + optional live `M9`) | Zero false certificates under arbitrary lying oracle, poisoned heuristic memory, or cross-goal axiom smuggling. |

### 3.2 Exact `BlamedPartialRestartBees` Algorithm (Gate 3 Reference Pseudocode)

1. Maintain `m` active sites (`e = 1, m = 3, ns = 6, nep = 8, nsp = 4, alpha = Fraction(4, 5), stlim = 10..20` — rational `Fraction(4,5)`, zero floats!), a canonicalized dead-centre set `archive: set[tuple]`, and a `global_closed: dict[int, int]` (populated **only** when `feedback.separable_cert is True`).
2. **Site creation & scouting:** Every scout samples unclosed coordinates uniformly (rejecting `canon(x) in archive` up to 20 tries) and overlays `global_closed` (if `separable_cert`). Canonicalize via `orbit_spec.key_fn` if `certified_sound` (e.g., $S_q$ color canon).
3. **Foraging (`forage(site)`):**
   - Active index set `pos = [i for i in range(n) if site.blame[i] and i not in global_closed]` (fallback to all unclosed coords with probability `1/10` or if `pos` empty).
   - **VND `r = 1` Fast-Path (Sub-gate 3c):** If `not any(site.closed)` and `len(pos) <= 2 * manifest.avg_constraint_arity` (or `site.ngh == 1`), exhaust untried blamed single swaps `(i, v)` in `pos` first; if all untried 1-swaps are exhausted without improvement, set `site.dead = True` and attempt one `r = 2` escape probe.
   - Otherwise pick `r = min(len(pos), rng.randint(1, max(1, int(site.ngh))))` and perturb `r` coordinates from `pos` (within ordinal window `max(1, int(q * site.ngh / (2 * ngh0)))` if `ordinal_coords`).
4. **Update & Non-Improvement-Gated Shrink:**
   - If best forager has `d < site.d`: accept, `site.stag = 0`, clear `site.tried`, `site.dead = False`. **DO NOT shrink `site.ngh` on improvement!** (If `separable_cert`, update `global_closed` for newly closed coords and reset `site.ngh = ngh0` whenever `site.closed` grows!)
   - Else if `d == site.d` (neutral move): accept up to `neutral_cap = 5`, increment `site.stag += 1`, shrink `site.ngh = max(Q(1), alpha * site.ngh)`.
   - Else (`d > site.d`): increment `site.stag += 1`, shrink `site.ngh = max(Q(1), alpha * site.ngh)`.
5. **Abandonment & Exact Partial Restart:**
   - When `site.stag >= stlim` or `site.dead`: add `canon(site.x)` to `archive`.
   - If `any(site.closed)` (or `global_closed` non-empty): build partial-restart candidate keeping `site.x[i]` wherever `site.closed[i]` (or `global_closed[i]`), resampling ONLY unclosed coordinates from a fresh scout, and **resetting `site.ngh = ngh0`, `site.stag = 0`, `site.dead = False`**!
   - Else: replace `site` with best fresh scout.
6. **Zero graded `tau`:** No floating-point pheromone table exists anywhere in Gate 3. Every probability / radius update uses exact `int`/`Fraction`.

---

## 4. Exact Lean 4 Formalization Spec (`lean/VergeCore/MetaSearch.lean`)

Match `lean/VergeCore/` conventions strictly: **Pure `Init` only**, **ZERO `Mathlib`**, **ZERO `Std`**, **ZERO `sorry`**, **ZERO `native_decide` / `ofReduceBool`**, **`-DwarningAsError=true`**, **literal `[]` empty axioms on every public AND private theorem**, verified by `lake build`, `lake env lean VerifyAxioms.lean`, and `lake env leanchecker --fresh VergeCore`.

Formalize the following **7 mandatory public theorems** in `lean/VergeCore/MetaSearch.lean`:

1. **`meta_firewall_soundness_invariance`** (`M14` / `LPI-285` Thm 1):
   Model `Gate (I C : Type) := I → C → Bool` and any search policy `Search (I C S : Type) := I → S → Option C` wrapped by `admitSearch (g : I → C → Bool) (f : I → S → Option C) (i : I) (s : S) : Option C`. Prove:
   - `∀ i s c, admitSearch g f i s = some c → g i c = true`, AND
   - `{c | ∃ s, admitSearch g f i s = some c} ⊆ {c | g i c = true}` independently of arbitrary corrupted search state `s : S` (including adversarial/poisoned policies).
2. **`orbit_quotient_sound_exclusion`** (`M2` / `LPI-284` exact hard exclusion):
   Given `key : X → K`, `gate : X → Bool`, and key-soundness hypothesis `hSound : ∀ x y, key x = key y → gate x = gate y`, prove:
   - `∀ x y, key x = key y → gate x = false → gate y = false` (refuting a single representative proves zero admissible witnesses exist anywhere in its entire $\Gamma$-orbit).
3. **`two_stage_unsound_key_completeness`** (`SOP-27` Wall 2 fix):
   Model `order : List X` (duplicate-free), Stage-1 filtered pass `stage1 (key : X → K) (order : List X)` and Stage-2 residual pass `stage2 (visited : List X) (order : List X)` returning the concatenated evaluation list `twoStageOrder`. Prove over `Nat` list operations:
   - Every element `x ∈ order` appears in `twoStageOrder` (`∀ x, MemX x order → MemX x (twoStageOrder key order)`), AND
   - Total length `length (twoStageOrder key order) = length order` (zero duplicate evaluations, guaranteed $\le n$ termination even under arbitrary unsound `key`!).
4. **`sgq4_negative_only_no_spurious_pos`** (`SGQ4` `CONV-C9-01` / `SOP-27` Wall 3):
   Define over constructive `VergeCore.Z` (`SignedArith.lean`): `safeAdv (r rBar : Z) : Z` clamping `Z.le r Z.zero` entries by `min(0, r - rBar)` (via constructive `Nat` comparison on `Z.pos`/`Z.neg`). Prove:
   - `∀ r rBar, Z.le r Z.zero → Z.le (safeAdv r rBar) Z.zero` (zero unverified/failing outcome can ever receive a strictly positive credit update!), AND
   - Constructive witness theorem `sgq4_centering_inversion_witness` exhibiting an explicit `0/8` vector (`k = 4` at `-1` and `4` at `0`, scaled by 2) where raw zero-mean centering assigns strictly positive advantage `+1` to an unverified wrong outcome while `safeAdv` assigns `0`.
5. **`port_leverage_repulsion_inversion_guard`** (`SOP-27` Wall 1 exact obstruction):
   Using exact cross-multiplied `Nat` positive-rational order (no division!): for positive naturals `g0 kp r : Nat` (`0 < g0`, `0 < kp`, `0 < r`), effective unrefuted conductance in a `kp`-edge port is `g0 / kp` and refuted singleton conductance is `g0 / r`. Prove:
   - `r < kp → g0 * r < g0 * kp` (i.e., `g0 / kp < g0 / r`: unrefuted candidate in port of size `kp > r` strictly trails a refuted singleton!), AND
   - Conversely `kp ≤ r → g0 * kp ≤ g0 * r` is inverted: `g0 * r ≥ g0 * kp` (`g0 / kp ≥ g0 / r`, proving Gate 2's `max_port_mult ≤ hi/lo` guard is exact and sharp!).
6. **`separable_closed_pinning_monotone`** (`LPI-285` Thm 2c algebraic core):
   For nonnegative block defects `d1 d2 : Nat`, prove:
   - `d1 + d2 = 0 ↔ d1 = 0 ∧ d2 = 0`, AND
   - Given a separable decomposition `d (x1, x2) = d1 x1 + d2 x2` and a verified closed first block `d1 x1* = 0`, if any global solution `(y1, y2)` exists (`d1 y1 + d2 y2 = 0`), then `(x1*, y2)` is ALSO a global solution (`d1 x1* + d2 y2 = 0`) — proving global `closed`-block pinning is **100% completeness-preserving** under `separable_cert == True`!
7. **`di1_per_goal_axiom_guard`** (strengthening `ReverseMath.lean:94-103`):
   Define `PerGoalDI1Admitted (goals : List (Nat × Nat × List Nat × List Nat)) : Prop` requiring `efTotal < baseTotal ∧ SubsetAx efUsed baseUsed` for **every** goal individually. Prove:
   - `di1_per_goal_rejects_cross_goal_smuggling`: explicit 2-goal witness where union-only `SubsetAx (ef1 ++ ef2) (base1 ++ base2)` holds (`g2` already used axiom `a = 1`, `g1` smuggles `a = 1` from `g2`), YET `¬ PerGoalDI1Admitted` strictly rejects it!

Update `lean/VergeCore.lean` and `lean/VerifyAxioms.lean` to import and `#print axioms` on all `65 + 7 = 72`+ public theorems, ensuring `0` warnings and `leanchecker --fresh VergeCore` exit `0`.

---

## 5. Verification, R4/R5 Tamper Suite, & Real Obstruction Benchmark Protocol

Before opening the `Foundation-0/verge` PR, `claude-opus-5-6` MUST clear **all 5 release gates** below with exact SHA-256 receipts:

### Gate V1 — Zero-Regression & Pure-`Init` Kernel Build
1. `cd lean && LEAN_NUM_THREADS=1 lake build && LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean && LEAN_NUM_THREADS=1 lake env leanchecker --fresh VergeCore` — exit `0`, `0` warnings, `100%` literal `[]` axioms across all public & private user theorems.
2. `python3 -B -m verge` — exact unchanged Stage-1 output (`Q_Schur=9/2`, `Q_WCS=247/210`, `Q_MM=7/3`, 1-step multi-mode RREF, Suite B `160.0x`/`236.9x`, Suite C `4/4` sharp).
3. `LEAN_NUM_THREADS=1 python3 -I -B tests/test_lean_axiom_auditor.py` — passes existing checks PLUS new planted **cross-goal axiom smuggling** Lean fixture (proving `check_di1_per_goal_axiom_inflation` rejects what union-only `DI-1` admitted).

### Gate V2 — 3-Mode R4 Parity & AST Hygiene
Run BOTH `tests/test_verge_independent.py` and `tests/test_meta_search_independent.py` across all 3 isolated interpreter modes:
```bash
python3 -I -B tests/test_meta_search_independent.py
python3 -I -O -B tests/test_meta_search_independent.py
python3 -I -B -W error tests/test_meta_search_independent.py
```
- Bit-identical SHA-256 stdout across all 3 modes.
- Static AST scan over `verge/` and `tests/` enforces **0 `float` literals** (in `verge/`), **0 bare `assert`s**, **0 external imports**.

### Gate V3 — R5 Adversarial Tamper & Lying-Oracle Campaign (100% Rejection Required)
`tests/test_meta_search_independent.py` MUST verify `100%` kill rate across at least 15 distinct adversarial controls:
1. Lying oracle falsely reporting `defect == 0` on 1/3 of non-solutions (`blocked > 0`, `0` leaks).
2. Corrupted/poisoned heuristic weights / archive states (`0` leaks).
3. Float weight injection (`float(d)`), `10^-12` rational perturbation, negative SOS weight, rank-3 SOS on rank-2 target, non-sharp `r + 1` feasible SOS.
4. Dropped/duplicated/perturbed RREF syzygy, non-independent syzygy pair, weight-4 decoy syzygy.
5. Moved/dropped element in Schur partition, missing/truncated proof DAG, invalid recipe name.
6. `DI-1` single-goal `Classical.choice` / `sorryAx` inflation AND **cross-goal axiom smuggling** fixture.
7. `S4a` scrambled unsound keys (verifies Gate 1b emits `UNSOUND_KEY_DETECTED` and solves via Stage-2 fallback with `0` infinite loops).
8. `separable_cert == False` coupled trap control (verifies Sub-gate 3a refuses global pinning and escapes via site-local restart!).

### Gate V4 — Held-Out 20-Seed Holm Confirmation Benchmark (Zero Destructive Interference!)
Run a pre-registered 20-seed paired benchmark (fresh held-out seeds disjoint from LPI-284B/285 pilots!) with exact $2^{20}$ paired sign-flip tests and Holm correction across ALL 9 benchmark suites:
- **Finite-Layer Suites (LPI-284 family):** `S1` (DAG `m=4,6,8`), `S2` (`LDL^T` pencils), `S3` (`RREF` syzygy), `S4a` (scrambled unsound null), `S4b` (hub-success).
  - **PASS criterion:** Unified `RegimeDispatcher` achieves **ZERO `DESTRUCTIVE_INTERFERENCE` tags** across all 5 suites; solves `80/80` on `S4a` (`p < 0.001` vs `verge_aco_full`); solves `80/80` S2 layers in `1` eval via Gate 0 (and `<= 80` median under Gate 1 when Gate 0 is disabled to test search!).
- **Combinatorial Suites (LPI-285 family + Bridge):** `A` (SOS Gram rounding), `B` (decoy RREF syzygy), `C` (Schur 4-coloring), `D` (SHA-256 scrambled null), plus `G(1,24)` & `G(16,8)` Theorem-2 bridge.
  - **PASS criterion:** Unified `BlamedPartialRestartBees` (zero unverified positive `tau`, non-improvement-gated shrink, exact `closed` pinning) achieves:
    - **ZERO `DESTRUCTIVE_INTERFERENCE` tags** across A–D; Suite D null `0` significant comparisons;
    - Strictly beats `verge_bee_aco_full` (LPI-285) on Suite B (curing the decoy regression) and `G(16,8)` (`>= 19/20` solved);
    - Matches or beats `verge_greedy_local` on Suite C (`>= 18/20` solved) and `bees_canonical` on Suite A & B.

### Gate V5 — Real Mathematical Obstruction Adapters (`Foundation-0/verge` + `Foundation-0/math0` Pilots)
Ship clean, minimal exact-oracle problem adapters (under `verge/meta_benchmarks.py` or `tests/bench_meta_obstructions.py`, clearly tagged as Stage-1/Stage-2 verified targets with honest complexity bounds — no overclaiming open conjectures!):
1. **Verge Native Pencils & EF Compression:** `Q_Schur` (`9/2`), `Q_WCS` (`247/210`), `Q_MM` (`7/3`) via Gate 0, PLUS a **non-trivial branching EF definition-recipe search** (discovering the $S_N$ quotient bank `{p1, p2, e2, Delta_2}` with $\Delta K > 0$ under `DI-1` guard from a bank containing deceptive non-invariant and axiom-inflating recipes!).
2. **`math0` Target Adapter 1 — Flag-SDP Rational Rounding (`Erdos #23` odd-girth $k=3,4,5$ family):** Adapt Gate 3 (`ordinal_coords=True`, `separable_cert=True` over block-diagonal flag PSD blocks) to search integer/rational Gram perturbations minimizing negative inertia (`LDL^T`) subject to exact linear slack constraints (`E[phi] >= E[squares]`). Benchmark on small exact $k=3$ (`127`-pattern) sub-blocks with independent `LDL^T` replay.
3. **`math0` Target Adapter 2 — Weight-LP / Local-Certificate Search (`Frankl` generating-family sub-checks):** Adapt Gate 1/3 with `M2` cyclic-symmetry orbit canonicalization and exact rational Farkas/frequency verification (`freq >= threshold` over exact integer union masks).
4. **`math0` Target Adapter 3 — Bilinear Tensor-Rank Flip-Graph Search (`MatmulRankBounds` / `thinmatmul` $\mathbb{F}_2$/$\mathbb{Z}$ small formats):** Adapt Gate 3 (`BlamedPartialRestartBees` + exact `S_n` factor-permutation canonicalization + exact triple-product tensor residual `blame`) to search rank reductions on small exact tensors (e.g., $\langle 2,2,2\rangle$ Strassen rank-7 discovery from naive rank-8, and $\langle 2,2,1\rangle$ rank-4 exact verification), verified by exact entrywise tensor contraction replay.
5. **`math0` Target Adapter 4 — Square-Energy Twin-Blowup Search (`EFGW` $s^\pm(G) \ge n-1$ extremal hunting):** Adapt Gate 3 (`ordinal_coords=True` over integer twin-class weights $w_1,\dots,w_k$ modulo graph automorphism group $\operatorname{Aut}(H)$ via `M2` orbit keys) with exact rational characteristic-polynomial / Sturm / Sylvester-inertia verification of $s^\pm(H(w))/(N-1)$, certifying near-extremal equality witnesses (`K_n`, `K_{a,b}`, regular/split families) and any candidate violation via exact `LDL^T`/Sturm replay.

---

## 6. Explicit Non-Goals & Anti-Bloat Rules for `claude-opus-5-6`

1. **Keep `verge/meta_search.py` lean (`<= 450` lines):** Every function must correspond to a `KEEP_CORE` or `KEEP_GATED` entry in §1. Zero dead flags, zero unvalidated hyperparameters, zero `numpy`/`scipy`/`torch` imports.
2. **Do NOT mutate `verge_phys_v2/`:** Reuse its exact design patterns (`compiler.py` SHA-256 input binding, `r5.py` single-site mutation discipline) without touching its verified `SHA256SUMS`.
3. **Honest Scope Disclosure in PR & README:** State explicitly that metaheuristic search improves *sample efficiency* on structured finite/combinatorial proof obligations without changing decidability, proof strength, or asymptotic complexity walls (Cook–Reckhow, Gödel/Rice, Kolmogorov, Landauer).
