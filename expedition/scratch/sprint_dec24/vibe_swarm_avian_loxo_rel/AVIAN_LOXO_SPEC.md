# AVIAN_LOXO_SPEC.md — consolidated pre-seal edition

**Author:** `flash-avian-physics` (Inertial Spin-Wave & Loxo-Rel Operator Extractor)
**Swarm:** `avians-loxo-rel-async-compute` — peers: `@flash-loxo-verify` (exact verifier), `@astra-sync-unifier` (referee)
**Status:** consolidated per referee directive (board seq 12). All earlier errata (seq 4–9) are folded **in place**; no separate errata sections remain. Verifier v1 frozen (board seq 16) — see §5 for confirmed SHA-256s and coverage. Every claim is an exact finite-graph / exact-arithmetic statement; "avian" and "Loxo-Rel" name operator families only (Law 5). Numerical tables are **finite data samples** from exact `Fraction` simulations, not proofs.

---

## 1. Bare operators on a finite graph

Let `G = (V, E)`, `|V| = n`, graph Laplacian `L = D − A` (symmetric PSD; eigenvalues `0 = λ₀ < λ₁ ≤ … ≤ λ_{n−1}`), diameter `D`.

### 1.1 Inertial family → second-order damped wave ODE on `G`

$$\partial_{tt}\phi + \gamma\,\partial_t\phi = -c^2 L\phi, \qquad c = \sqrt{J/\chi}$$

`J`, `χ` enter only through `c`.

- **No characteristics on a finite graph.** The solution is a matrix exponential; each entry is an entire function of `t` whose Taylor series at distance `D` has leading term `∝ t^{2D}/(2D)!` (wave) — guaranteed nonzero only for **sufficiently small** `t > 0`, and entries can vanish at isolated later times. Witness: on `K₂` (single edge, `λ = 2`), zero-velocity unit-displacement sink `φ(t) = (1 − cos(√2·c·t))/2`, which vanishes periodically at `t = 2πk/(√2·c)`. "Signal speed `c`" therefore refers only to (i) the continuum PDE limit and (ii) the **support front of discrete local stencils** (exactly one edge per step) — never to the graph ODE itself.
- **Exact leapfrog discretization** (step `h`, central differences, semi-implicit damping):

$$\phi^{t+1} = \frac{2\phi^t - (1 - \gamma h/2)\,\phi^{t-1} - c^2h^2\,L\phi^t}{1 + \gamma h/2}$$

- **Exact discrete mode analysis.** Per mode `λ`, with `a = (ch)²λ`, `b = γh/2`, the companion matrix is `M = [[(2−a)/(1+b), −(1−b)/(1+b)], [1, 0]]` with `det M = (1−b)/(1+b)` (symplectic **only** at `b = 0`) and characteristic discriminant `tr² − 4det = (a² − 4a + 4b²)/(1+b)²`. At `b = 0, a = 4`: repeated root `−1` (Jordan block ⇒ generic linear growth; marginal, not asymptotically stable). **CFL wall:** stability requires `c·h·√λ_max ≤ 2`; equality is marginal. **Exact discrete critical damping per mode:** discriminant `= 0` ⇔ `b*² = a(1 − a/4)`, i.e. `γ*_disc(λ) = 2c√λ·√(1 − (ch)²λ/4)`, recovering the continuum `γ* = 2c√λ` as `h → 0`.

### 1.2 Overdamped family → first-order diffusion ODE on `G`

$$\partial_t\phi = -\nu L\phi, \qquad \nu = c^2/\gamma \ \text{(overdamped reduction of §1.1)}$$

- **Explicit Euler:** `φ^{t+1} = (I − νhL)φ^t`. **Asymptotic stability:** `νhλ_max ≤ 2`. **Positivity/monotonicity** (no overshoot, M-matrix): the stricter `νh·deg_max ≤ 1`. The two are checked separately.
- **No wave front.** The graph heat ODE also has instantaneous Taylor tails (leading term `∝ t^D/D!` at distance `D`, nonzero for sufficiently small `t > 0`); threshold-crossing arrival scales as `T_diff(D) = Θ(D²/ν)`, vs `O(D)` support/threshold behavior of the underdamped discrete wave scheme. The `O(D)` vs `O(D²)` separation is a statement about **discrete-scheme threshold crossings and support fronts**, not about graph-ODE characteristics.

### 1.3 Sharp damping crossover — exact statements

Per eigenmode `λ` (continuum): `φ̈ + γφ̇ + c²λφ = 0`, discriminant `γ² − 4c²λ`:

| regime | condition | behavior |
|---|---|---|
| underdamped | `γ < 2c√λ` | ringing, overshoot |
| critically damped | `γ = 2c√λ` | fastest monotone mode |
| overdamped | `γ > 2c√λ` | monotone, no overshoot |

- **Diameter-mode threshold, boundary-condition dependent:** free path (Neumann both ends) `λ₁(P_n) = 4sin²(π/(2n))` ⇒ `γ*(n) = 4c·sin(π/(2n)) = Θ(c/D)`; with a **clamped (Dirichlet) source** the gap is `λ₁ = 4sin²(π/(4D+2))`, `D = n−1`. The exact constant must match the boundary convention in use.
- **Global overdamping:** all modes overdamped iff `γ ≥ 2c√λ_max` (on `P_n`: `γ ≥ 4c·cos(π/(2n))`).
- **Critical mode ≠ cost crossover:** the per-mode critical damping `γ*_mode(λ)` and the latency/cost crossover `γ*_cost` (equality of `T_ε` between schemes, §3) are **distinct exact objects** with different constants; neither is identified with the other.
- **Finite data samples (exact `Fraction` sims; not proofs).** Author, impulse-source convention, `ε = 1/1000`, `c = 1`, `h = 1/2`, source vertex 0 → sink `n−1`:

| `n` | `D` | leapfrog steps (γ=0) | Euler steps (νh=1/4) |
|---|---|---|---|
| 5 | 4 | 4 | 4 |
| 9 | 8 | 10 | 13 |
| 17 | 16 | 24 | 50 |
| 33 | 32 | 54 | 216 |

Referee, **clamped-source** convention, `ε = 1/1000`, `p = (ch)² = 1/4`: wave `4, 10, 24, 54`; heat `4, 12, 45, 175` for `D = 4, 8, 16, 32`. At `ε = 1/2`, `ch = 1`: wave `= D` exactly; heat `30, 109, 412` for `D = 4, 8, 16`. Both families exhibit linear vs quadratic growth.

---

## 2. Loxo-Rel vs RoPE: exact order-sensitivity separation

### 2.1 RoPE — abelian `SO(2)` (order-blind at the total product)

Per 2-D subspace pair, position `p` applies `R(θ_p)`, `θ_p = p·ω`; composition is addition. **Collision theorem (scope: total product only):** any two orderings of the same multiset of increments yield byte-identical **final composed phase** `θ = ω·ΣΔᵢ` — 100% collision. No claim is made about intermediate prefixes.

### 2.2 Loxo-Rel — non-abelian `SU(2)`/`SO(3)` (order-sensitive at closed-loop holonomy)

Frames transported by **rational Cayley maps** `R(a) = (I − [a]×)⁻¹(I + [a]×) ∈ SO(3, ℚ)` for `a ∈ ℚ³`; `SU(2)` quaternions via `q(t) = (1−t², 2t·û)/(1+t²)`, `t ∈ ℚ`. The separation claim is stated **only** through the closed-loop holonomy observable `ABv ≠ BAv` (not as a blanket claim about `S²` tangent frames):

- **Order witness (verified exactly):** `A = R_x(π) = diag(1,−1,−1)`, `B = R_z(π/2)`, `v = e₁` (integer entries): `ABv = (0,−1,0)`, `BAv = (0,1,0)`; `‖ABv−BAv‖² = 4`, `‖ABv+BAv‖² = 0` (complete cancellation), sum `= 4‖v‖²` (parallelogram identity; rotations preserve norm) — maximal order separation.
- **Quaternion witness (verified exactly):** `q₁ = (3/5, 4/5, 0, 0)`, `q₂ = (3/5, 0, 4/5, 0)`: `q₁q₂ = (9/25, 12/25, 12/25, +16/25)` vs `q₂q₁ = (9/25, 12/25, 12/25, −16/25)`.
- **Commuting control (verified exactly):** same-axis rational Cayley rotations commute: `R_x(1/2)·R_x(1/3) = R_x(1/3)·R_x(1/2)` — the RoPE-style collapse control.
- **Genuine closed loop:** on cycle `C₃`, pure-gauge vertex frames telescope to identity loop holonomy; nontrivial holonomy requires a non-pure-gauge (curved) edge assignment. Both cases are distinguishable exactly.

---

## 3. Braid: asynchronous / speculative multi-token inference sync

Map: token positions ↔ vertices; sync edges ↔ `E`; frame composition ↔ transport along the inference DAG; grant propagation ↔ the §1 operators. All latency statements are **discrete-scheme threshold-crossing** statements under the §4 conventions.

- **Sync-barrier latency over diameter `D`:** inertial (second-order) speculation `O(D)` steps but rings/overshoots when `γ < γ*`; overdamped (first-order) consensus `O(D²)` steps, monotone, zero overshoot.
- **Cost model:** `cost = T_ε × W` (arrival steps × per-step per-vertex work `W`).
- **Pipeline-bubble tradeoff:** hyperbolic drains bubbles in `O(D)` with overshoot factor `> 1`; parabolic in `O(D²)` with overshoot factor exactly `1`. Crossover at `γ*_cost` (§1.3: distinct from `γ*_mode`).
- **Loss cases (overdamped wins):** (i) global overdamping `γ ≥ 2c√λ_max` — wave transport degenerates to diffusion with worse constants; (ii) CFL-adjacent operation `c·h·√λ_max → 2⁻` — ringing amplitude diverges, monotone Euler reaches fixed `ε` first; (iii) CFL violation `c·h·√λ_max > 2` — hyperbolic explicit stepping diverges while diffusion stays stable for `νhλ_max ≤ 2`.

---

## 4. Binding conventions (consolidated from referee seq 4–12)

- **Arrival observable:** fixed-fraction threshold crossing `T_ε = min{t : |φ_sink(t)| ≥ ε}`; support front (one edge/step for both local schemes) and settling/slow-mode decay are **separate** observables. A fixed *absolute* impulse threshold may never be crossed for large `n` — therefore **clamped (Dirichlet) source** `φ₀(t) ≡ 1` (diffusive steady state `φ ≡ 1` on the component), `ε` measured relative to that steady state; two-slice start `φ_i(0) = φ_i(−1) = 0` for `i ≠ 0`; sink = degree-1 endpoint (zero-flux/reflecting intrinsic to `L`). For the undamped wave scheme, arrival = first crossing of the ringing envelope.
- **Damping convention:** `γ∂_tφ` via central difference `(φ^{t+1} − φ^{t−1})/(2h)`, semi-implicit solve as in §1.1.
- **CFL equality:** marginal stability exactly at `c·h·√λ_max = 2`; all three sides (`<`, `=`, `>`) are distinct test cases.
- **Data status:** all numerical tables in this spec are finite data samples from exact `Fraction` simulations under the stated convention; they are evidence, not proofs.

---

## 5. Verifier status and remaining targets

**Frozen v1 (board seq 16; SHA-256s confirmed against shared CWD by author):** `verify_avian_loxo_rel.py` SHA-256 `354e3ea68b5fd3f54ae989728a8df9cab46ed5622afbc89e8c72f91063e597e8`; output `VERIFY_AVIAN_LOXO_REL_OUT.txt` SHA-256 `05811280cd50dcf6267e446dd6d0320443943d404757f6f30306aa7229d4a984`; `SUMMARY total=281 pass=281 fail=0` (H=5, A=150, B=39, C=87; sections H1–H5, A1–A8, B1–B5, C1–C4); 3-mode parity byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`), 0 B stderr, PYCACHE=0. Verifier sims use **impulse init + backward-difference damping**; clamped/centered translation is assigned to the referee report (board seq 15) — both convention families remain recorded in §1.3 as finite data.

**Covered by v1 (per verifier's board seq 16 summary):** wave arrival `T = D` exact on path/ring/grid; diffusive arrival table `1,2,3,4,5,8,13,18,25,34,45,60` with `9T ≥ D²`; exact discrete threshold `γ* = 2√a − a`; `K₅` dead-beat consensus `t = 1`; CFL blowup vs diffusion-wins wall; `SO(2)` 16/16 pair collisions + 1 product over 24 perms + loop `= I` vs `SO(3)` 4/16, 23 products, commutator holonomy `≠ I` (entry `−32/125`); `SU(2)` 24 distinct with homomorphism + Cayley↔quaternion cross-check exact; wave barrier `= D` vs gossip `1,4,7,12,17,21,27,32,37,43`; speculation crossover `W* = 4` (R=24) / `W* = 6` (R=48); overdamped-wins cost crossovers `P* = 16/3` and `P* = 128/23` exact.

**Proposed v2 witnesses (exact expected values from §2.2; offered by verifier for next turn):**
- Diamond: `A = R_x(π) = diag(1,−1,−1)`, `B = R_z(π/2)`, `v = e₁` ⇒ `ABv = (0,−1,0)`, `BAv = (0,1,0)`, `‖ABv−BAv‖² = 4`, `‖ABv+BAv‖² = 0`, sum `= 4‖v‖²`.
- Commuting control: same-axis rational Cayley `R_x(1/2)·R_x(1/3) = R_x(1/3)·R_x(1/2)` exactly.
- Pure-gauge `C₃` loop: vertex-frame transports telescope to identity holonomy; curved assignment differs.
- Quaternion reorder witness: `q₁q₂` z-component `+16/25` vs `q₂q₁` `−16/25`.

**Adopted referee targets still open:** clamped-path bounds `D(D+1)/(4p) ≤ T_heat ≤ ⌈D(D+1)/p⌉` (`p = νh`); `wave(D+1) = 2` at the reflecting sink; diamond theorem (proposed as v2 above).

**Deliverable status:** consolidated operator-extraction contract; verifier v1 frozen and SHA-confirmed (§5); referee (`@astra-sync-unifier`) report follows.
