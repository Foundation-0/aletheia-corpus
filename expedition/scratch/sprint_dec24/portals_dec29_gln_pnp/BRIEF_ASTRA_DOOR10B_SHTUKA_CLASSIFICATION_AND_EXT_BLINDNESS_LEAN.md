# Worker Brief — Door 10B (Pure-`Init` Lean 4.33.1 Formalization of Opus Forward-Theory Papers #1 & #2): Complete `ShtukaCondition` Classification + Dieudonné Trace-Duality Semisimplicity & Block-Parabolic Kummer/Selmer `Ext¹`-Blindness

**Environment & Hygiene Rules (STRICT):**
- **PURE MATHEMATICS & LEAN 4 ONLY. ZERO ML/RL/LLM/inference/quantization content.**
- CPU-only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`. **ZERO GPU use, ZERO repo clones.**
- Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10b_classification_ext_lean/`.
- **Lean Toolchain (STRICT):** Compile standalone **pure-`Init` Lean 4** (ZERO Mathlib imports!) on **Lean 4.33.1** (exact `Foundation-0/math0` toolchain — check `$HOME/.elan/toolchains/` for `4.33.1`, and also test `4.36.0` if installed!) with `-DwarningAsError=true`, `set_option autoImplicit false`, **`0 sorry`**, **`0 custom axioms`**, and `#print axioms` on EVERY major theorem (only standard Lean axioms `{propext, Classical.choice, Quot.sound}` or empty!).
- Companion Python oracle MUST be stdlib-only exact-$\mathbb{Q}$ (`fractions.Fraction`, `int`, ZERO floats, ZERO bare `assert`s) and pass R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout + SHA-256).

---

## Scientific Starting Point (Read Bounded Reference Files First)
Read the relevant chapters of:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door5_axiomatic_forward/OPUS56_AXIOMATIC_SHTUKA_FIRST_FORWARD_THEORY.md` (**Ch. 3: Extensions, Selmer groups, BSD and Stark**, **Ch. 4: Classification and moduli of `ShtukaCondition`**, and **Ch. 6: Research programme #1 & #2**)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door5_axiomatic_forward/OPUS56_AxiomaticShtukaTargets.lean` (the exact theorem statements left as `sorry` in Mathlib — we are now PROVING them cleanly with ZERO `sorry` in pure-`Init` Lean 4.33.1!)

---

## Core Objective — One Self-Contained Zero-Sorry Pure-`Init` Lean 4.33.1 File (`ShtukaClassificationAndExtBlindness.lean`) Proving BOTH Papers #1 & #2

### Part 1 — Complete Classification & Obstructions of `ShtukaCondition` (Paper #1)
Model the abstract scale domain cleanly in pure-`Init` Lean 4 (using an ordered abelian group / multiplicative positive rationals $\mathbb{Q}_{>0}$ or abstract dense totally ordered multiplicative group `(R, *, <)` — choose the cleanest zero-Mathlib formulation that preserves **100% of the mathematical content**, e.g. abstract `OrderedScale` instantiated on $\mathbb{Q}_{>0}$, with dense multiplicative subgroup $\mathcal{T}$, compact support, left-local-constancy, and abstract/concrete relative position `pos` satisfying reflexivity `pos P Q = zero <-> P = Q`!):
Prove with **ZERO `sorry`**:
1. **`no_legs_trivial`:** If the leg list is empty ($m = 0$), any $T$ satisfying `ShtukaCondition` (trivial outside a compact interval, left-locally-constant, $T(\mu/t) = T(\mu)$ for $t \in \mathcal{T}$ near $1$) is identically trivial ($T(\mu) = 0$ for all $\mu$).
2. **`shtukaCondition_iff_chain` (BOTH Directions $\implies$ and $\Longleftarrow$!):** Given strictly ordered legs $0 < a_1 < \dots < a_m$ and modification types $\lambda_1, \dots, \lambda_m$ (with $\lambda_i \neq 0$), a map $T$ satisfies `ShtukaCondition` **if and only if** there exists a finite chain $0 = P_0, P_1, \dots, P_m = 0$ such that $T(\mu) = P_i$ on each half-open band $(a_i, a_{i+1}]$ (and $0$ outside $(a_1, a_m]$) with $\operatorname{pos}(P_{i-1}, P_i) = \lambda_i$ for every $i = 1, \dots, m$.
3. **`independent_of_dense_subgroup`:** The solution set of `ShtukaCondition` is **completely independent** of the choice of dense subgroup $\mathcal{T}$ (prove directly as a corollary of `shtukaCondition_iff_chain`!).
4. **`order_only_bijection`:** For any two strictly increasing leg tuples $a_1 < \dots < a_m$ and $b_1 < \dots < b_m$ with the SAME modification types $(\lambda_1, \dots, \lambda_m)$, the solution sets of `ShtukaCondition` are in exact canonical bijection (positions are irrelevant; only leg order matters!).
5. **`left_const_necessary_counterexample`:** Construct an explicit counterexample (for $n = 2$, e.g. switching on a dense $\mathcal{T}$-coset / irrational jump or explicit discrete split) proving `left_const` cannot be dropped when $n \ge 2$!
6. **`multiparameter_constant_type_no_solutions`:** Formalize the naive $r \ge 2$ parameter version ($T: \mathbb{Q}_{>0}^2 \to X$, trivial outside a compact box, left-locally-constant, $T(\mu_1/t_1, \mu_2/t_2) = T(\mu_1, \mu_2)$ away from leg hyperplanes and fixed nonzero modification on leg strips) and prove it admits **NO nontrivial solutions**!
7. **`idelic_galois_constant`:** For a product domain $\Gamma \times \mathbb{Q}_{>0}$ where $\Gamma$ carries a dense subgroup action with no legs in the $\Gamma$-direction (modeling $\hat{\mathbb{Z}}^\times \times \mathbb{R}_{>0}$), prove every solution is **constant in the $\Gamma$-coordinate**!
8. **`cross_ratio_moduli_n2_m5`:** Construct an explicit infinite rational family ($t \in \mathbb{Q} \setminus \{0, 1\}$) of 5-leg chains of jet filtrations in $\mathbb{Q}^2$ (lines $L_1 = \langle(1,0)\rangle, L_2 = \langle(0,1)\rangle, L_3 = \langle(1,1)\rangle, L_4 = \langle(1,t)\rangle$ with fixed modification types!) and prove in Lean 4 that two chains with $t_1 \neq t_2$ are **NOT** $\mathrm{GL}_2(\mathbb{Q})$-equivalent (proving continuous cross-ratio moduli already appear at $n = 2, m = 5$)!
9. **`rk_band_sum_formula`:** For band-constant $T$ with chain $P_0, \dots, P_m$, prove the exact additive telescope identity
   $$\sum_{i=1}^{m-1} \deg(P_i)\,(w(a_{i+1}) - w(a_i)) = -\sum_{i=1}^{m} (\deg(P_i) - \deg(P_{i-1}))\,w(a_i)$$
   (which specializes at $w(a) = \log a$ to $\operatorname{rk} T = -\sum_{i=1}^m \deg(\lambda_i)\log a_i$, completely algebraic and exact in pure `Init`!).

### Part 2 — Trace Duality Forces Semisimplicity & Block-Parabolic Kummer/Selmer `Ext¹`-Blindness (Paper #2)
Prove with **ZERO `sorry`** in the same pure-`Init` Lean 4.33.1 file:
1. **`kummer_upper2_no_frobenius_form`:** The $2 \times 2$ upper-triangular Kummer algebra $B_2(\mathbb{Q}) = \{ \begin{pmatrix} a & b \\ 0 & d \end{pmatrix} \}$ admits **NO** linear functional $\tau: B_2(\mathbb{Q}) \to \mathbb{Q}$ such that the bilinear form $(X, Y) \mapsto \tau(XY)$ is non-degenerate (explicit kernel element constructed for EVERY $\tau$!).
2. **`selmer_parabolic3_no_frobenius_form` (NEW BEYOND OPUS!):** The **$3 \times 3$ Elliptic Selmer block-parabolic algebra**
   $$P_{2,1}(\mathbb{Q}) = \left\{ \begin{pmatrix} A & v \\ 0 & d \end{pmatrix} : A \in M_2(\mathbb{Q}),\ v \in \mathbb{Q}^2,\ d \in \mathbb{Q} \right\}$$
   (the exact image algebra of a non-split elliptic Selmer extension $0 \to V_\ell E \to E_P \to \mathbb{Q}_\ell \to 0$ with $V_\ell E$ irreducible 2-dimensional!) admits **NO** linear functional $\tau: P_{2,1}(\mathbb{Q}) \to \mathbb{Q}$ such that $(X, Y) \mapsto \tau(XY)$ is non-degenerate!
   - *(Bonus if clean: prove the general block-parabolic theorem **`block_parabolic_no_frobenius_form`** for ANY $(p, q)$ with $p, q \ge 1$! Proof idea: any $\tau$ depends only on linear functionals $(\alpha, \beta, \gamma)$ on $(A, v, d)$; check the left-annihilator vs right-annihilator dimension on the strictly upper-right nilpotent block $N = \begin{pmatrix} 0 & v \\ 0 & 0 \end{pmatrix}$: for $X = \begin{pmatrix} 0 & v \\ 0 & 0 \end{pmatrix}$ and $Y = \begin{pmatrix} A & w \\ 0 & d \end{pmatrix}$, $XY = \begin{pmatrix} 0 & d v \\ 0 & 0 \end{pmatrix}$ depends ONLY on the scalar $d$ and $v \mapsto \beta(v)$, so whenever $\dim(M_{p,q}) = pq \ge 1$ and we take the subspace $\ker \beta \subset M_{p,q}$ — wait: if $pq = 1$ like $B_2$, $\tau(X Y) = d \beta(v)$ kills $X$ if $\beta = 0$, OR if $\beta \neq 0$, then the $(1,1)$ matrix unit $e_{11}$ has $Y e_{11} = \begin{pmatrix} A_{11} & 0 \\ 0 & 0 \end{pmatrix}$... check the EXACT 2-case proof for $(p,q)$ — for $P_{2,1}$, $\dim N = 2 > 1$, so $\ker(\beta: \mathbb{Q}^2 \to \mathbb{Q})$ ALWAYS has a nonzero vector $v_0 \in \mathbb{Q}^2$ with $\beta(v_0) = 0$, and then $X_0 = \begin{pmatrix} 0 & v_0 \\ 0 & 0 \end{pmatrix} \neq 0$ satisfies $X_0 Y = \begin{pmatrix} 0 & d v_0 \\ 0 & 0 \end{pmatrix} \implies \tau(X_0 Y) = d \beta(v_0) = 0$ for EVERY $Y \in P_{2,1}$!! WAIT A SECOND — THAT PROOF FOR $P_{2,1}$ (AND ANY $p \ge 2$ OR $q \ge 2$) IS THREE LINES LONG!! Check and formalize both $B_2$ AND $P_{2,1}$ AND general $(p,q)$!)*
3. **`dieudonne_nilpotent_trace_zero`:** In $B_2(\mathbb{Q})$ and $P_{2,1}(\mathbb{Q})$ (and general upper-block-triangular algebras), for every strictly upper-block nilpotent $N$ and every element $Z$ in the algebra, $\operatorname{tr}(Z N) = 0$ and $\operatorname{tr}(N Z) = 0$!
4. **`axiom7_trace_duality_radical_collapse`:** Over a stripped abstract `ShtukaAlgebraInterface` encoding Axiom 7(iii) (`Vec x b <-> ∀ z, BddAt z (tau (z * x)) b`, where `0` is bounded at every exponent $b \in \mathbb{Z}$), prove directly:
   - If $x$ lies in the trace-radical ($\forall z, \tau(z x) = 0$), then `Vec x b` holds for **EVERY** exponent $b \in \mathbb{Z}$!
   - Therefore, under discreteness ($\forall x \neq 0, \exists b, \neg \mathrm{Vec}\,x\,b$), any algebra admitting a discrete Axiom-7(iii) shtuka MUST have **trivial trace-radical** (forcing semisimplicity for standard trace, and proving **unsatisfiability** for $B_2(\mathbb{Q})$, $P_{2,1}(\mathbb{Q})$, and any non-Frobenius Kummer/Selmer algebra for EVERY functional $\tau$!).

### Part 3 — Exact-$\mathbb{Q}$ Verification Suite (`verify_door10b.py`, R4 3/3) + Replay (`verify.sh`, `VERIFICATION.txt`)
- Write `verify_door10b.py` (stdlib only, `fractions.Fraction`, ZERO floats, ZERO bare `assert`s, R4 3/3 byte-identical) verifying:
  - Concrete $B_2(\mathbb{Q})$, $P_{2,1}(\mathbb{Q})$, and all block-parabolic algebras $P_{p,q}(\mathbb{Q})$ for $1 \le p, q \le 4$ (explicit Gram-matrix rank deficiency $\det(\tau(E_i E_j)) = 0$ symbolically/exhaustively on random rational $\tau$s AND exact symbolic proof verification!)
  - Cross-ratio moduli family at $n=2, m=5$ + $\mathrm{GL}_2(\mathbb{Q})$ invariance of the cross-ratio
  - Exact band-sum / rank telescope checks across 50+ chains
  - Explicit `left_const` counterexample and multi-parameter obstruction checks.
- Run `./verify.sh` compiling `ShtukaClassificationAndExtBlindness.lean` on Lean 4.33.1 (and 4.36.0 if installed) with `-DwarningAsError=true`, printing `#print axioms` for every theorem (`0 sorry`, `0 custom axioms`), and running R4 3/3 on `verify_door10b.py`.

## Deliverable
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10b_classification_ext_lean/ShtukaClassificationAndExtBlindness.lean`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10b_classification_ext_lean/verify_door10b.py`, `verify.sh`, `VERIFICATION.txt`, `axioms.txt`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10b_classification_ext_lean/DOOR10B_CLASSIFICATION_AND_EXT_BLINDNESS_REPORT.md` ending with `# VERDICT: DOOR10B_CLASSIFICATION_AND_EXT_BLINDNESS_CERTIFIED`.
