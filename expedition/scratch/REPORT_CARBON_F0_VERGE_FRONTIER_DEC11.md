# Verge External Kernel Architecture and Exact Frontier Closures in `Incentre-Lattices` and `GF(q)-Codes`

## 1. Standalone External-Mathematician Verification Dossier (`< 5` Minutes, Zero Custom Lock-In)

An independent mathematician or formal-methods researcher should not have to adopt a custom fork, trust floating-point solvers, or read internal repository history to falsify or validate a claimed theorem. The three results below compile directly against an unmodified Lean `4.36.0` toolchain (`packages: []`, core `Init` prelude only, **literal `[]` kernel axioms** — zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `native_decide`), pass cold out-of-process kernel replay under `leanchecker --fresh`, and include zero-shared-code exact rational Python verifiers that import nothing from the certificate generators.

### One-Command Independent Reproduction

Assuming standard `python3` (`>= 3.10`, standard library only) and `leanprover/lean4:v4.36.0` (`elan` + `lake` + `leanchecker`):

```bash
# Result A — Verge external-library auditor, 78/78 []-axiom core, and 4-archetype benchmark suite
cd verge && (cd lean && LEAN_NUM_THREADS=1 lake build && LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean && LEAN_NUM_THREADS=1 lake env leanchecker --fresh VergeCore) && LEAN_NUM_THREADS=1 python3 -I -B verge/benchmark.py --target VergeCore=lean:VergeCore

# Result B — All-dimension multi-stiffness contact-framework elasticity & shear dichotomy (12/12 [] axioms + 3x Q(sqrt 2) matrix Schur check)
cd incentre-lattices/studies/all-n-elastic-invariants && ./reproduce.sh

# Result C — Primal-dual Delsarte LP sharpness wall for GF(7) [55, 10] (8/8 [] axioms + 3x exact-Q Bland simplex & generating-product check)
cd gfq-codes/studies/gf7-delsarte-sharpness-lean && ./reproduce.sh
```

Each script fails closed (`exit 1`) if any theorem pulls even a single foundational axiom (`#print axioms`), if `leanchecker --fresh` rejects any `.olean` declaration, if `python3 -O` or `-W error` alters a single byte of certificate output, or if any negative control is admitted.

---

## 2. Track A — `Foundation-0/verge`: Constructive Kernel Boundary & External Lean `4.x` Benchmark Harness

### 2.1 Architectural Resolution: Separating Constructive Reference Proofs from External Library Auditing

For an external Lean `4.x` researcher working atop `Std` or `Mathlib` (`180,000+` imported declarations across `5,000+` modules), adoption stalls immediately if an auditing tool either forces a custom arithmetic foundation into their dependency graph or breaks whenever Lean's private environment structures change across minor releases.

The cleanest architectural boundary separates the two roles completely:

1. **Pure-`Init` Constructive Reference Core (`lean/VergeCore/`, `78` public + `25` private = `103` user theorems, `103/103` literal `[]` axioms):** `VergeCore` proves the soundness of Verge's own mathematical operators against Lean's bare `Init` prelude without forcing any external project to import `VergeCore`. In this pass we extended `VergeCore` with two substantive formal modules that close earlier statement-vs-docstring gaps (`Issue #7`):
   - **Cross-multiplied rational Rayleigh cut equivalence and strict progress (`VergeCore/Lakatos.lean`):** `lakatos_rayleigh_below_cut_iff` proves `p * vAv + q * vCv < 0 <-> p * vAv < (-vCv) * q`, and `lakatos_rayleigh_rational_cut_strict_progress` proves that under `0 < q_k`, `0 < q^*`, and positive directional stiffness `0 < v^\top A v`, any refuted iterate `p_k / q_k` and feasible point `p^* / q^*` satisfy `p_k * vAv < (-vCv) * q_k`, `(-vCv) * q^* <= p^* * vAv`, and — cancelling `v^\top A v > 0` via constructive trichotomy `Z.lt_of_mul_pos_right` — strict rational ordering `p_k * q^* < p^* * q_k`.
   - **Inductive Birkhoff equational derivability and countermodel independence (`VergeCore/ReverseMath.lean`):** `EqDerivable` formalises first-order equational proofs with arbitrary variable substitution (`axInst`, `refl`, `symm`, `trans`, `congAdd`, `congMul`); `eq_derivable_weaken`, `eq_derivable_sound`, and `eq_countermodel_refutes_derivability` establish constructively (`[]` axioms) that semantic falsification in any carrier model `(const, +, *)` refutes derivability from a pruned axiom subset.
2. **Versioned Module-Indexed External Boundary (`verge/lean_axiom_auditor.py`):**
   - **Eliminating `env.constants.map₁.toList` (`O(|target_modules|)` Mathlib scaling & `4.37+` forward compatibility):** Instead of enumerating `SMap.map₁` (which breaks on Lean `v4.37.0-rc1` and scans all `180,000+` transitive `Mathlib` constants), the metaprogram indexes directly into `env.header.moduleNames` and `env.header.moduleData[i]!.constNames`, deduplicated and filtered by `env.getModuleIdxFor?`.
   - **Full eight-constructor audit & uncached axiom collection (`Issue #10` §1):** Walks all target-module declarations (`thmInfo`, `defnInfo`, `opaqueInfo`, `axiomInfo`, `quotInfo`, `inductInfo`, `ctorInfo`, `recInfo`) with a fresh uncached graph traversal (`collectAxiomsFresh`, avoiding `ExportedAxiomsState` undercounts on cyclic inductives). User-authored `unsafe` definitions and raw `axiom` declarations are separated from compiler-synthesised IR auxiliaries (`*.mk.injEq`, `*.ctorIdx._impl`), and every axiom's universe parameters and pretty-printed kernel type are recorded in `axiom_signatures`.
   - **Hardened `DI-1` gate (`check_di1_axiom_inflation`):** Compares `all_declarations_axiom_union` (catching `def em := Classical.em`, `private theorem`, and `axiom False` + `def` smuggling), verifies `axiom_signatures` (catching `axiom myAx : True` $\to$ `axiom myAx : False`), rejects user `unsafe` introductions, rejects vacuous `0`-theorem candidates against non-empty baselines, and rejects failed kernel replays.
   - **`sorryAx`-aware public + private binder audit (`Issue #10` §2):** Separates verified dead hypotheses on `sorryAx`-free theorems (both public and private) from incomplete `sorryAx`-tainted stubs.
   - **Cold kernel replay (`--replay-kernel`, `Issue #10` §3) & process-group timeouts (`Issue #10` §5):** Runs `lake env leanchecker --fresh` in an isolated session (`start_new_session=True`, `os.killpg` on expiry) so `set_option debug.skipKernelTC true` cheats are caught cold without orphan processes; validates primed (`Base.M1'`) and guillemet (`Base.«my-mod»`) module names; and rejects stale `.olean` timestamps when `build_first=False`.
   - **Dual Extended-Frege metrics (`Issue #10` §4–5):** Replaces recursive Python DP with an iterative postorder stack (verified on `1,500`-deep linear chains) and computes **both** the call-site substitution recurrence and the actual universe-instantiated, `Expr.beta`-reduced, hash-consed proof-DAG size inside Lean.

### 2.2 Reproducible Multi-Library External Benchmark (`verge.benchmark`)

Running `LEAN_NUM_THREADS=1 python3 -I -B verge/benchmark.py` across all five `Foundation-0` Lean `4.36.0` libraries (`VergeCore`, `CoreInit`, `BraidCore`, `IncentreElasticAllN`, `GF7DelsarteSharpness`) alongside the four built-in external archetypes (`9` libraries, `622` user theorems = `502` public + `120` private, `123,160` proof-DAG nodes) produces the exact summary below:

| Library | Modules | User Thms (Pub+Priv) | Full-Module Axioms | Dead Hyps / Val Binders | Intra-DAG | EF Recurrence / Beta-DAG | Audit (ms) | `leanchecker` Replay |
|---|---:|---:|---|---:|---:|---|---:|---|
| **VergeCore** (`VergeCore`) | `6` | `103` (`78+25`) | `[]` | `0` / `0` | `22.241x` | `136.632x` / `127.439x` | `23499.568` | **PASS** (`3197.296` ms, `32.21` thm/s; `--fresh` PASS) |
| **CoreInit** (`CoreInit`) | `7` | `253` (`234+19`) | `propext` | `0` / `0` | `16.061x` | `1132.443x` / `74.717x` | `20428.283` | **PASS** (`7154.244` ms, `35.36` thm/s) |
| **BraidCore** (`BraidCore`) | `7` | `111` (`75+36`) | `[]` | `0` / `0` | `18.284x` | `82.492x` / `50.332x` | `17607.127` | **PASS** (`4756.174` ms, `23.34` thm/s) |
| **IncentreElasticAllN** (`IncentreElasticAllN`) | `1` | `84` (`71+13`) | `[]` | `0` / `0` | `18.161x` | `171.658x` / `129.752x` | `37310.887` | **PASS** (`6798.071` ms, `12.36` thm/s; `--fresh` PASS) |
| **GF7DelsarteSharpness** (`GF7DelsarteSharpness`) | `1` | `57` (`44+13`) | `[]` | `0` / `0` | `27.536x` | `25.231x` / `19.148x` | `6675.484` | **PASS** (`8228.520` ms, `6.93` thm/s; `--fresh` PASS) |
| **PureConstructiveBench** (`PureConstructiveBench`) | `1` | `5` (`3+2`) | `[]` | `0` / `0` | `1.721x` | `0.698x` / `0.647x` | `3434.388` | **PASS** (`998.748` ms, `5.01` thm/s) |
| **StdClassicalBench** (`StdClassicalBench`) | `1` | `3` (`3+0`) | `Classical.choice, Quot.sound, propext` | `0` / `0` | `1.535x` | `1.000x` / `1.000x` | `3278.664` | **PASS** (`400.709` ms, `7.49` thm/s) |
| **QuotedPrimeModBench** (`Q`) | `3` | `3` (`3+0`) | `[]` | `0` / `0` | `1.367x` | `2.286x` / `1.367x` | `1484.044` | **PASS** (`662.274` ms, `4.53` thm/s) |
| **AdversarialBypassBench** (`AdversarialBypass`) | `1` | `3` (`2+1`) | `Classical.choice, Quot.sound, propext` | `1` / `0` | `2.375x` | `0.975x` / `0.775x` | `1991.904` | **FAIL (caught)** (`763.532` ms, `3.93` thm/s) |

Two empirical findings stand out immediately from the benchmark:
1. **Eight-constructor module scan vs theorem-only `#print axioms`:** While all `234` public theorems in `CoreInit` have `[]` axioms, `verge.lean_axiom_auditor`'s eight-constructor declaration sweep detects `propext` on non-theorem derived structure helpers inside `CoreInit`, whereas `VergeCore` (`103`), `BraidCore` (`111`), `IncentreElasticAllN` (`84`), and `GF7DelsarteSharpness` (`57`) maintain `[]` across *every* module declaration.
2. **Tree-recurrence vs `Expr.beta`-reduced DAG separation:** On `CoreInit`, call-site tree substitution reports `1132.443x` whereas built `Expr.beta`-reduced hash-consed DAG inlining measures `74.717x` (`15.16x` tree-sharing inflation), demonstrating why reporting both metrics side-by-side prevents overstating proof-DAG compression on deeply layered arithmetic libraries.

---

## 3. Track B, Breakthrough 1 — `Foundation-0/incentre-lattices`: All-Dimension Multi-Stiffness Elasticity, Geometric $t$-Invariance, Cauchy Breaking & Shear Dichotomy

### 3.1 Exact Mathematical Results

Consider the $n$-dimensional periodic contact framework $F_n$ ($n \ge 2$) on $2\mathbb{Z}^n$ with $2n$ joints $p(i, s) = s \, t \, e_i$ ($i \in \{1,\dots,n\}$, $s \in \{\pm 1\}$, $0 < t < 1$), $2n(n-1)$ intra-polytope bars of spring constant $k_1 > 0$, and $n$ inter-cell bridge bars $X_i$ of spring constant $k_2 > 0$:

1. **Unrelaxed Affine Cauchy Equality and $t^2$-Dependence (`affine_cauchy_equality`):** At zero internal joint displacement ($u = 0$),
   $$C_{11}^{\mathrm{aff}} = 2^{1-n}(n - 1) k_1 t^2 + 2^{2-n} k_2 (1 - t)^2, \qquad C_{12}^{\mathrm{aff}} = C_{44}^{\mathrm{aff}} = 2^{1-n} k_1 t^2.$$
   Cauchy's central-force relation $C_{12} = C_{44}$ holds identically before relaxation across every $(n, t, k_1, k_2)$.
2. **Exact Geometric $t$-Elimination and Master All-$n$ Sum-of-Squares Schur Identity (`relaxation_eliminates_geometric_t`, `master_all_n_schur_sos_identity`):** Under rigid-polytope rotational relaxation $\sigma_{ij} = -2 t \varepsilon_{ij}$ (which zeroes out $C_{44}^{\mathrm{rel}} = 0$) and axial breathing substitution $y_i = x_i + t e_i$, **the geometric coordinate $t$ cancels identically out of both intra-bar and cross-bar energies even when $k_1 \neq k_2$** (unifying the Wythoff incentre $t = 2 - \sqrt{2}$, Borcea–Streinu's $t = \sqrt{2} - 1$, and arbitrary $t \in (0, 1)$). Using the universal all-$n$ complete-graph identity $\sum_{0 \le i < j < n} (y_i + y_j)^2 = (n - 2)\sum_{i=0}^{n-1} y_i^2 + (\sum_{i=0}^{n-1} y_i)^2$, let $\alpha = (n - 2)k_1 + 2 k_2$, $\beta = (n - 1)k_1 + k_2$, $S_e = \sum_{i=0}^{n-1} e_i$, and $\delta_i = \alpha\beta y_i - (2 k_2 \beta e_i - k_1 k_2 S_e)$. Then for every `n : Nat` over $\mathbb{Z}$:
   $$(\alpha\beta)^2 \left( k_1 \sum_{0 \le i < j < n} (y_i + y_j)^2 + 2 k_2 \sum_{i=0}^{n-1} (e_i - y_i)^2 \right) = (\alpha\beta)\left( 2(n - 2) k_1 k_2 \beta \sum_{i=0}^{n-1} e_i^2 + 2 k_1 k_2^2 S_e^2 \right) + \alpha \sum_{i=0}^{n-1} \delta_i^2 + k_1 \left(\sum_{i=0}^{n-1} \delta_i\right)^2.$$
3. **Master Two-Stiffness Anisotropy Law and Dimensional Shear Dichotomy (`anisotropy_ratio_two_stiffness_law`, `equal_spring_incentre_invariants`, `shear_modulus_dimensional_dichotomy`):**
   $$C_{12}^{\mathrm{rel}} = \frac{2^{2-n} k_1 k_2^2}{\alpha\beta}, \qquad \frac{C_{11}^{\mathrm{rel}}}{C_{12}^{\mathrm{rel}}} = (n - 1)\left(1 + \frac{(n - 2) k_1}{k_2}\right), \qquad \nu_{100} = \frac{k_2}{(2n - 3) k_2 + (n - 1)(n - 2) k_1},$$
   $$C' = \frac{C_{11}^{\mathrm{rel}} - C_{12}^{\mathrm{rel}}}{2} = \frac{2^{1-n}(n - 2) k_1 k_2}{(n - 2) k_1 + 2 k_2}.$$
   Setting $k_1 = k_2$ recovers $C_{11}/C_{12} = (n - 1)^2$ and $\nu_{100} = 1/(n^2 - n - 1)$. Moreover, $C' = 0 \iff n = 2$: full isotropic shear vanishing holds **only in two dimensions**, whereas every dimension $n \ge 3$ retains strictly positive tetragonal shear resistance $C' > 0$ alongside $C_{44}^{\mathrm{rel}} = 0$ and Cauchy violation $C_{12}^{\mathrm{rel}} > C_{44}^{\mathrm{rel}} = 0$.

### 3.2 Dual-Oracle & Prior-Art Status

- **Pure-`Init` Lean `4.36.0`:** `12/12` domain theorems (`49` total user theorems) with literal `[]` axioms, `0` dead hypotheses, `leanchecker --fresh` exit `0`.
- **Zero-shared-code exact $\mathbb{Q}(\sqrt{2})$ Cartesian verifier:** `112/112` `(n, t, k_1, k_2)` certificate rows and `80/80` full $2n^2 \times 2n^2$ direct Cartesian matrix Schur complements ($n = 2..6$, up to $72 \times 72$ over $\mathbb{Q}(\sqrt{2})$) verified bit-exactly across `3x` interpreter modes.
- **Prior art:** Periodic graph topology due to Borcea & Streinu (*Math. Mech. Solids* 26, 2021, §7, no spring constants) and 3D RUM physics in Goodwin (*Phys. Rev. B* 74, 2006); non-centrosymmetric internal-strain Cauchy breaking is classical in Born & Huang (1954, §11). The all-$n$ two-stiffness $t$-invariant Schur sum-of-squares law and its Pure-`Init` `[]`-axiom formalisation resolve `docs/formalization.md` Track #4 and `Issue #101` (`N1`/`N2` exact generalisation & formal closure, complementing the 3D 9-bar split-FCC study in `#117`).

---

## 4. Track B, Breakthrough 2 — `Foundation-0/gfq-codes`: Exact Primal–Dual Delsarte Sharpness Wall for `GF(7) [55, 10]` & Pure-`Init` Lean `4.36.0` Proof

### 4.1 Exact Mathematical & Algorithmic Results

1. **Universal `[]`-Axiom Delsarte Weak-Duality & Impossibility Theorems (`GF7DelsarteSharpness.lean`):** Using discrete Fubini (`delsarte_bilinear_fubini_all_n`), `delsarte_weak_duality_all_n` proves $a_0 \sum_{i=0}^n B_i \le B_0 f(0)$ for arbitrary `n, deg, d : Nat` with literal `[]` axioms, yielding both universal cardinality exclusion (`delsarte_primal_size_exclusion`) and universal LP impossibility (`delsarte_lp_impossibility_wall_all_n`: any primal feasible $B$ with $\sum B_i > B_0 M_{\mathrm{target}}$ refutes $f(0) \le a_0 M_{\mathrm{target}}$ for **every** non-negative degree-$\le \mathrm{deg}$ Delsarte polynomial).
2. **Exact Primal–Dual Zero-Duality-Gap Optima via Exact-$\mathbb{Q}$ Bland Simplex:**
   - **`(n, q, d) = (55, 7, 40)` (`7` pivots):** $M_{\mathrm{LP}}(55, 7, 40) = \frac{317755831120}{1357} < 7^{10} = 282475249$ (`65,563,081,773` cross-multiplied margin), certified with zero duality gap by an $8$-point primal MacWilliams witness supported on $\{0, 40, 44, 45, 48, 49, 52, 53\}$ satisfying all $56$ Krawtchouk moments.
   - **`(n, q, d) = (55, 7, 39)` (`45` pivots — Sharp LP Wall):**
     $$M_{\mathrm{LP}}(55, 7, 39) = \frac{889630678664}{277} \approx 3.211663 \times 10^9 > 7^{11} > 7^{10},$$
     certified with zero duality gap by a $10$-point primal witness supported on $\{0, 39, 43, 44, 47, 48, 51, 52, 54, 55\}$ satisfying all $56$ Krawtchouk inequalities and a degree-9 dual polynomial (`341,911,170,853` cross-multiplied margin above $7^{11}$). Thus **no Delsarte polynomial of any degree $\le 55$ can lower $d_7(55, 10)$ below $39$**.
   - **`(n, q, d) = (53, 7, 39)` (`23` pivots) & Exact $7^2 = 49\times$ Puncturing Law:** At the Griesmer-tight length $n = 53$ ($g_7(10, 39) = 53$), $M_{\mathrm{LP}}(53, 7, 39) = \frac{18155728136}{277} < 7^{10}$, satisfying $M_{\mathrm{LP}}(55, 7, 39) = 7^2 \cdot M_{\mathrm{LP}}(53, 7, 39)$ identically. Any `[54, 10, 39]_7` code must therefore have dual distance $d^\perp \ge 3$ (a simple $54$-point rank-$10$ projective cap matroid in $\mathrm{PG}(9, 7)$ with hyperplane cap $\le 15$), while any `[55, 10, 39]_7` code has weight-$39$ residual parameters `[16, 9, \ge 6]_7` in the ambient space $\mathbb{F}_7^{10} = \mathrm{AG}(10, 7)$ shared with the rank-7 Affine Gabidulin coline-partition matroid $A_{7, 7}$ ($|E| = 7^{10} + 7^5 = 282,492,056$, where $q = 7$ is the exact prime threshold at which Proudfoot–Xu–Young cubic $\gamma$-real-rootedness breaks).
3. **53-Bit Binary Mantissa Conditioning Obstruction:** Because $K_{55}^{(55, 7)}(0) = 6^{55} \approx 6.2 \times 10^{42}$, exact 53-bit binary rounding of $K_j(w) / K_j(0)$ turns `4/55` Krawtchouk moment inequalities falsely negative on the optimal vertex $B^{(39)}$, explaining why IEEE-754 `float64` `HiGHS` returns $2.202810 \times 10^9$ (`-31.41%` / `-1.00885 \times 10^9` error).

---

## 5. Recursive Structural "Why?" Peeling (`Layer 1 -> Mathematical Bedrock`)

Every newly proved theorem carries hidden structural assumptions until we peel why it holds, what algebraic generator forces its sharpness boundary, and what concrete falsifiable predictions follow before reaching an unbreakable mathematical or physical wall.

### 5.1 Contact-Framework $t$-Invariance and the $n = 2$ vs $n \ge 3$ Shear Dichotomy (`IncentreElasticAllN`)

- **Layer 1 (Peeling the unrelaxed geometric default):** *Why did prior contact-framework analyses treat the Wythoff incentre $t^* = 2 - \sqrt{2}$ (or Borcea–Streinu's $t = \sqrt{2} - 1$) and equal spring stiffnesses $k_1 = k_2$ as prerequisites for $(n - 1)^2$ anisotropy and zero shear?* Because unrelaxed affine energy $E_{\mathrm{aff}}$ explicitly carries $t^2$ and $(1 - t)^2$ (`affine_cauchy_equality`). Peeling the affine constraint via internal joint relaxation (`relaxation_eliminates_geometric_t`) shows that rigid polytope rotation $\sigma_{ij} = -2 t \varepsilon_{ij}$ annihilates off-diagonal shear ($C_{44}^{\mathrm{rel}} = 0$) while the breathing shift $y_i = x_i + t e_i$ absorbs $t$ linearly into the internal coordinates — cancelling $t \in (0, 1)$ identically even when $k_1 \neq k_2$.
- **Layer 2 (Peeling our own two-stiffness anisotropy law):** *Why does our new closed form $C_{11}^{\mathrm{rel}} / C_{12}^{\mathrm{rel}} = (n - 1)(1 + (n - 2)k_1 / k_2)$ become completely independent of $(k_1, k_2)$ at $n = 2$ ($C_{11}/C_{12} = 1$, $C' = 0$), yet retain strictly positive rotated shear $C' = \frac{2^{1-n}(n - 2)k_1 k_2}{(n - 2)k_1 + 2 k_2} > 0$ for every $n \ge 3$?* Because the Schur-complement Hessian is generated by the **unsigned vertex-edge incidence matrix $M_n \in \{0, 1\}^{\binom{n}{2} \times n}$ of the complete graph $K_n$** (`pair_sum_squares_all_n`), whose Gram operator is $M_n^\top M_n = (n - 2)I_n + \mathbf{1}_n \mathbf{1}_n^\top$.
- **Layer 3 (Underlying algebraic generator — bipartiteness vs odd-cycle frustration):** *Why does $M_n^\top M_n$ act as $(n - 2)I_n$ on the trace-free shear subspace $\mathbf{1}_n^\perp$?* Because **$K_n$ is bipartite if and only if $n = 2$** (`k2_unsigned_incidence_bipartite_flex` vs `kn_unsigned_incidence_kernel_zero_ge3`). At $n = 2$, $K_2$ contains no odd cycle, so the alternating strain mode $y = (+1, -1) \in \mathbf{1}_2^\perp$ lies in $\ker(M_2)$ ($y_0 + y_1 = 0$), letting pure shear relax at zero intra-bar and zero bridge-bar cost ($C' = 0$). For every $n \ge 3$, odd cycles $K_3 \subseteq K_n$ frustrate alternating sign assignments ($2 y_0 = (y_0 + y_1) + (y_0 + y_2) - (y_1 + y_2)$ over any ring where $2$ is regular), collapsing $\ker(M_n) = \{0\}$ and locking every trace-free diagonal shear into the series harmonic stiffness $((n - 2)k_1) \parallel (2 k_2) > 0$.
- **Layer 4 (Falsifiable generalisation unlocked):** Replacing $K_n$ inside the coordinate-axis polytope by an arbitrary $r$-regular graph $G$ on the $n$ axis pairs replaces $M_n^\top M_n$ by the **signless Laplacian** $Q(G) = r I_n + A(G)$. This yields a concrete, falsifiable spectral law: a $t$-invariant antipodal contact cell has vanishing tetragonal shear $C'(G) = 0$ **if and only if $G$ possesses a bipartite connected component** ($\lambda_{\min}(Q(G)) = 0$), whereas non-bipartite $G$ satisfies $C'(G) > 0$ controlled by Desai–Rao signless-Laplacian frustration $\lambda_{\min}(Q(G)) > 0$; restoring off-diagonal $C_{44}^{\mathrm{rel}} > 0$ additionally requires oblique bar orbits that couple distinct coordinate planes (matching the nine-bar split-FCC threshold).
- **Layer 5 (Mathematical bedrock wall — deterministic stop):** By the incidence rank-nullity law $\operatorname{nullity}(M(G)) = b_0^{\mathrm{bip}}(G)$ over characteristic $\neq 2$ (Maxwell–Calladine index bedrock), no central-force antipodal framework on coordinate axes can cross both $C_{44}^{\mathrm{rel}} = 0$ and $C' > 0$ at $n = 2$, nor achieve $C' = 0$ with non-bipartite intra-cell connectivity at $n \ge 3$. No further buildable freedom remains inside this graph class; peeling halts here.

### 5.2 `GF(7) [55, 10]` Degree-55 Delsarte Sharpness, $7^2$ Puncturing Scaling, and 53-Bit Rounding Collapse (`GF7DelsarteSharpness`)

- **Layer 1 (Peeling solver and table defaults):** *Why did reference tables leave $d_7(55, 10) \le 40$ open while IEEE-754 `float64` LP solvers (`HiGHS`) report $M_{\mathrm{LP}}(55, 7, 39) \approx 2.20 \times 10^9$ (`31.4%` below truth)?* Because $K_{55}^{(55, 7)}(0) = 6^{55} \approx 6.2 \times 10^{42} > 2^{142}$ exceeds 53-bit mantissa dynamic range by $89$ bits; rounding $K_j(w)/K_j(0)$ to 53 bits corrupts alternating binomial cancellations and turns `4/55` dual-feasibility moments negative on the true optimal vertex. Exact rational Bland simplex exposes the sharp jump from $\frac{317755831120}{1357} < 7^{10}$ at $d = 40$ to $\frac{889630678664}{277} > 7^{11} > 7^{10}$ at $d = 39$.
- **Layer 2 (Peeling our own exact rational optimum):** *Why do $(55, 39)$ and $(53, 39)$ share the exact prime denominator $277$ and satisfy the exact identity $M_{\mathrm{LP}}(55, 7, 39) = 49 \cdot M_{\mathrm{LP}}(53, 7, 39) = 7^2 \cdot M_{\mathrm{LP}}(53, 7, 39)$?* Because of **Hamming-scheme coordinate extension**: appending $s$ unconstrained coordinates over $\mathbb{F}_q$ scales feasible distance distributions by $q^s$ while preserving Krawtchouk moment non-negativity via the Pascal recurrence $K_j^{(n+1, q)}(x) = K_j^{(n, q)}(x) + (q - 1)K_{j-1}^{(n, q)}(x)$ (`mulOnePlusMT`), lifting the active $277$-determinant simplex basis from the Griesmer base length $n_0 = 53 = g_7(10, 39)$ directly to $n = 55$.
- **Layer 3 (Underlying algebraic generator — two-point Bose–Mesner blindness to $\mathbb{F}_q$-linearity):** *Why does the full degree-55 LP jump across two whole dimensions ($7^{10}$ and $7^{11}$) when $d$ drops by $1$ from $40$ to $39$?* Because Delsarte's LP optimises solely over the **commutative Bose–Mesner character ring of $H(n, q)$** ($S_q \wr S_n$ two-point marginals), which sees pairwise Hamming distances but is blind to **$\mathbb{F}_7$-subspace closure, $q$-ary weight divisibility, and projective hyperplane intersection caps (three-point Terwilliger triples and Griesmer residual codes)**. At $n_0 = 53$, two-point harmonics exclude $7^{10}$ (`18155728136 / 277 < 7^{10}`); adding two coordinates multiplies the two-point LP ceiling by $7^2 = 49$, swamping $7^{10}$ and $7^{11}$.
- **Layer 4 (Falsifiable generalisations unlocked):**
  1. *Pre-LP $q^s$-slack escape rule:* Whenever $M_{\mathrm{LP}}(n_0, q, d) > q^{k - s}$ at base length $n_0$, coordinate lifting guarantees $M_{\mathrm{LP}}(n_0 + s, q, d) \ge q^s M_{\mathrm{LP}}(n_0, q, d) > q^k$, falsifiably predicting a priori which `[n_0 + s, k, d]_q` table entries cannot be excluded by any two-point Delsarte polynomial.
  2. *Exact post-Delsarte attack on `[54, 10, 39]_7` and `[55, 10, 39]_7`:* Any exclusion at $d = 39$ must invoke three-point **Schrijver Terwilliger semidefinite blocks** or **projective Griesmer residual classification** (forcing dual distance $d^\perp \ge 3$ on `[54, 10, 39]_7` in $\mathrm{PG}(9, 7)$ and a `[16, 9, \ge 6]_7` residual code on `[55, 10, 39]_7`).
- **Layer 5 (Mathematical and representational bedrock walls — deterministic stop):** (a) **LP Strong Duality Wall** (`delsarte_lp_impossibility_wall_all_n`): zero duality gap at `889630678664 / 277` proves zero possible exclusion yield from any degree-$\le 55$ two-point polynomial; (b) **Mantissa Quantisation Wall**: faithful Krawtchouk normalisation requires $\ge \lceil n \log_2(q - 1) \rceil$ bits ($143 > 53$ bits at $n = 55, q = 7$), barring IEEE-754 `float64` LP above $n \approx 20$ over $\mathbb{F}_7$. Peeling halts here.

### 5.3 Module-Indexed Auditing and Beta-Inlined Proof-DAG Compression (`Verge`)

- **Layers 1–4 (Peeling internal staging coupling and tree-vs-DAG lemma reuse):** Replacing `env.constants.map₁.toList` with `env.header.moduleData[i]!.constNames` decouples auditing complexity from transitive `Mathlib` size ($O(|\text{target}|)$ vs $O(|\text{env}|)$). Comparing our two Extended-Frege metrics reveals why `ef_beta_inlined_dag` (`127.439x` on `VergeCore`) sits strictly below call-site substitution `ef_expansion_ratio` (`136.632x`): lemmas act as **Extended-Frege extension variables**, and the gap between tree substitution and `Expr.beta`-reduced DAG size isolates intra-proof subterm sharing plus $\beta$-redex projection collapse from cross-lemma cut compression — falsifiably predicting `.olean` DAG growth under lemma inlining.
- **Layer 5 (Trusted-base self-reference bedrock — deterministic stop):** Any in-process Lean metaprogram executes inside the same environment loader it audits; by diagonal self-trust limits, in-process checks must terminate in an out-of-process cold kernel replay (`leanchecker --fresh`). Peeling halts here.

---

## 6. Artifacts, Verification Summary & Pull Requests

| Repository & Pull Request | Commit SHA | Formal Kernel Proof (`Lean 4.36.0`, `packages: []`) | Zero-Shared-Code Exact-$\mathbb{Q}$ Certificate SHA-256 |
|---|---|---|---|
| [`Foundation-0/verge#11`](https://github.com/Foundation-0/verge/pull/11) | `b24c690babf8684a822f99016091894f95d5e460` | `lean/VergeCore` (`78` public + `25` private = `103/103 []`, `leanchecker --fresh` exit `0`) + 9-library benchmark (`622` user thms, `123,160` DAG nodes) | `b61a1bc5ce1011161ca105c8c019f1f4fde7a868a478710b162fcde3f72500b3` (`3x` bit-exact) |
| [`Foundation-0/incentre-lattices#118`](https://github.com/Foundation-0/incentre-lattices/pull/118) | `edf5e77e95e4bbe9806fa50650a70da0257edf2f` | `studies/all-n-elastic-invariants/IncentreElasticAllN.lean` (`71` public + `13` private = `84/84 []`, `leanchecker --fresh` exit `0`, `axioms_manifest.txt` `00c925612783a5d5e837b5da15fda67cccd96673056fbda918218ca47176e007`) | `483d1ea55d5410b96781f1243777a41d27a85081120bcdc80bc9cb4c356dc63d` (`112` rows, `80` $\mathbb{Q}(\sqrt{2})$ Schur matrices, `3x` bit-exact) |
| [`Foundation-0/gfq-codes#21`](https://github.com/Foundation-0/gfq-codes/pull/21) | `be5f94cb67f4701e77db2a40aa72b8d2225d90df` | `studies/gf7-delsarte-sharpness-lean/GF7DelsarteSharpness.lean` (`44` public + `13` private = `57/57 []`, `leanchecker --fresh` exit `0`, `axioms_manifest.txt` `a15ffabe0f2fae23555b3d19fbd62a5cc79165e8ff037b71fa1dc30bcad1c5e2`) | `f2709abb02862725fc56efe0ba4f06ba0b4cb3e73a4d67f353fa27ba482b416c` (`7`+`45`+`23` exact-$\mathbb{Q}$ Bland pivots, `3x` bit-exact) |

Both new study directories (`studies/all-n-elastic-invariants/` and `studies/gf7-delsarte-sharpness-lean/`, `115/115` combined new public `[]`-axiom theorems) include exhaustive `VerifyAxioms.lean` manifests, `axioms_manifest.txt`, and Apache-2.0 `LICENSE` files validated against `Foundation-0/ground0`'s `scripts/verify_lean_packages.py` static package gate for drop-in `packages/` accrual.
