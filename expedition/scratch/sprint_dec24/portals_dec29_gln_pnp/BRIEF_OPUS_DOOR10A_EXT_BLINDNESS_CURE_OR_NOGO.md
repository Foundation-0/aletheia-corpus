# Worker Brief — Door 10A (Pure Math / Derived Arithmetic Geometry, `--scope pure-lean`): Breaking the Trace-Duality `Ext¹`/Selmer/BSD Blindness of `ShtukaOf` — Minimal Repaired Axiom 7(iii') vs Sharp Derived-Category No-Go Theorem

**Environment & Hygiene Rules (STRICT):**
- **PURE MATHEMATICS ONLY (`--scope pure-lean`). ZERO ML/RL/LLM/inference/quantization content.**
- CPU-only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`. **ZERO GPU use, ZERO `lake build` or Lean compilation** (other parallel workers currently hold the Lean build pool; verify all finite-dimensional algebra, homology, and counterexamples using exact Python/SymPy rational arithmetic `fractions.Fraction` / `sympy.Rational`, ZERO floats, ZERO bare `assert`s, R4 3/3 byte-identical!).
- Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10a_ext_blindness_cure/`.

---

## Starting Breakthrough (Read Bounded Reference Files First)
Read the relevant chapters of our just-completed forward-theory report:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door5_axiomatic_forward/OPUS56_AXIOMATIC_SHTUKA_FIRST_FORWARD_THEORY.md` (especially **Ch. 3: Extensions, Selmer groups, BSD and Stark**, **Ch. 5.1: Bruhat–Tits building model**, and **Ch. 7: Scholze's `Jugendtraum.pdf` Cartier duality row 5 & Gestalten row 6**)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door6_scholze_bridge/DOOR6_SCHOLZE_BRIDGE_AND_KRAMERS_REPORT.md` (Section 7 on Expectation 8.1 derived Cartier duality $R\underline{\mathrm{Hom}}(R\Gamma_c E, \mathbb{G}_m) \simeq R\Gamma(E^\vee \otimes L)[1]$ vs flat trace duality)

**What Ch. 3 Just Proved (T4 Bedrock):**
In Alpöge's `ShtukaOf`, Axiom 7(iii) (`algebra` trace duality: $x \in_b Y \iff (z \mapsto \tau(zx)) : Y \to \beta$ is bounded at $b$) interacts catastrophically with any non-semisimple representation $\rho$:
1. By Dieudonné's theorem, the radical of $\operatorname{tr}$ on a finite-dimensional char-0 algebra $A = \mathbb{Z}_\ell[\rho(G_K)]$ is its Jacobson radical $J(A)$. Hence every nilpotent $x \in J(A)$ becomes a vector of **every** exponent $b$, collapsing `ShtukaOf` under discreteness.
2. Worse, for **Kummer extensions** ($0 \to \mathbb{Q}_\ell(1) \to E_a \to \mathbb{Q}_\ell \to 0$) and **Selmer/BSD extensions** ($0 \to V_\ell E \to E_P \to \mathbb{Q}_\ell \to 0$), the image algebras (2x2 upper triangular / block parabolic) are **not Frobenius algebras**: NO linear functional $\tau: A \to \mathbb{Q}_\ell$ makes $(z, x) \mapsto \tau(zx)$ non-degenerate!
3. Since the algebraic BSD rank is $\dim \operatorname{Ext}^1_g(\mathbb{Q}_\ell, V_\ell E)$, `ShtukaOf` is **structurally blind to Selmer, Stark, and BSD rank**.

---

## Core Scientific Question (Law 2b Transformational Steelman + SOP-27 Future-Back Inversion)
Stand in the solved future where an axiomatic shtuka framework over $\operatorname{Spec}\mathbb{Z}$ **CAN** detect non-trivial Selmer / Kummer / BSD extension classes $[c] \in \operatorname{Ext}^1_g(\mathbb{Q}_\ell, V)$ (distinguishing split $0 \in \operatorname{Ext}^1$ from non-split $c \neq 0$!).

**Attack this dichotomy ruthlessly until you hit certified T4 mathematical bedrock:**

### Direction 1 — Steelman EVERY Minimal Repair to Axiom 7(iii) Within Single-Lattice / Filtered-Lattice Axiomatics
Test (and prove or falsify with explicit exact-$\mathbb{Q}$ algebraic counterexamples!) the four sharpest candidate repairs to `ShtukaOf(ρ)` when $\rho$ is a non-split extension $0 \to V_1 \to V \to V_2 \to 0$ (e.g., Kummer $E_a$ and elliptic Selmer $E_P$):
1. **Repair R1 (Module-Level vs Algebra-Level Duality):** Instead of working on the non-Frobenius matrix algebra $A = \mathbb{Z}_\ell[\rho(G_K)] \subset \operatorname{End}(V)$ with trace $\tau(zx)$, replace the carrier space $A$ by the **representation module $V$** (or $V \oplus V^\vee$) equipped with the **tautological evaluation pairing** $\langle \cdot, \cdot \rangle: V \times V^\vee \to \mathbb{Q}_\ell$ (which IS non-degenerate even when $\rho$ is non-semisimple!).
   - *Sharp test:* Does module-level duality $\langle V, V^\vee \rangle$ survive Axioms 1 (`low`), 4 (`frobenius`), 5 (`short`), and 6 (`unique`) on the Bruhat–Tits / $\mathbb{Z}_\ell$-lattice model of a non-split Kummer extension $0 \to \mathbb{Q}_\ell(1) \to E_a \to \mathbb{Q}_\ell \to 0$?
   - **CRITICAL CHECK (Extension Scaling Obstruction!):** For ANY non-split extension $0 \to V_1 \to V \to V_2 \to 0$, there is a 1-parameter family of diagonal rescalings $\operatorname{diag}(1, \lambda)$ on $V_1 \oplus V_2$ (or $\operatorname{diag}(\lambda^{-1}, \lambda)$) that scales the extension class $c \mapsto \lambda c$ while acting trivially on $V_1$ and $V_2$! On the **Bruhat–Tits building of $\mathrm{GL}_2(\mathbb{Q}_\ell)$**, what is the exact set of $\rho(G_K)$-stable (or Frobenius-short + low-height) lattices in $E_a$? Does Axiom 6 (`unique`) **FAIL** on $E_a$ because of the ray of lattices scaling the extension class (the **unipotent / parabolic flat** in the Bruhat–Tits building!), OR does the non-split Galois cocycle $c \in H^1(G_K, \mathbb{Q}_\ell(1))$ pin down a **bounded ray / finite diameter wall** in the Bruhat–Tits tree whose **length / apex height = the $\ell$-adic valuation $v_\ell(c)$ / Kummer/Selmer regulator**?!
   - **STOP AND COMPUTE THIS EXACTLY!!** On a non-split 2x2 upper-triangular unipotent subgroup $U_c = \{ \begin{pmatrix} 1 & t c \\ 0 & 1 \end{pmatrix} \}$ acting on lattices $L \subset \mathbb{Q}_\ell^2$, a lattice $L = \mathbb{Z}_\ell e_1 + \mathbb{Z}_\ell (\ell^k e_2)$ is stable iff $\ell^k t c \in \mathbb{Z}_\ell$ for all $t$, i.e. $k \ge -v_\ell(c)$!! That gives a **HALF-RAY** $[k_0, \infty)$ of stable lattices (NEVER a unique lattice, and NEVER bounded above!), whereas the **split** extension ($c = 0$) gives the **FULL LINE** $(-\infty, \infty)$!!
   - **WAIT A SECOND!!** What does `low` (Axiom 1: minimum height) + `short` (Axiom 5) do on a HALF-RAY $[k_0, \infty)$ vs a FULL LINE $(-\infty, \infty)$?! Does the **extremal endpoint $k_0 = -v_\ell(c)$** of the half-ray EXIST AND BECOME UNIQUE precisely when $c \neq 0$, while FAILING TO EXIST (unbounded below!) when $c = 0$?! **TEST THIS EXACTLY FOR BOTH KUMMER ($E_a$) AND ELLIPTIC SELMER ($E_P$) — THIS COULD BE AN EARTH-SHATTERING DISCOVERY OR A SHARP OBSTRUCTION!**
2. **Repair R2 (Filtered / Graded Frobenius–Nakayama Duality on $A$):** Replace flat trace duality by a graded/filtered duality on $\operatorname{gr}_J(A) = A/J \oplus J/J^2 \oplus \dots$ or on the minimal Frobenius hull $\tilde{A} = A \oplus A^*$ (trivial extension algebra, which IS canonically symmetric Frobenius!). Does passing to the trivial extension $A \ltimes A^*$ preserve extension data or lose the distinction between split and non-split?
3. **Repair R3 (Derived / 2-Term Complex Shtuka — Bridges Directly to Scholze Expectation 8.1!):** Upgrade from a single lattice $Y$ to a **2-term perfect complex of lattices** $[Y^0 \xrightarrow{d} Y^1]$ equipped with shifted duality $Y^\vee[1]$ (matching Scholze's $R\underline{\mathrm{Hom}}(R\Gamma_c E, \mathbb{G}_m) \simeq R\Gamma(E^\vee \otimes L)[1]$!). Compute explicitly for $E_a$ and $E_P$ how the cone $\operatorname{Cone}(V_2[-1] \xrightarrow{c} V_1)$ behaves under shifted duality and whether Axiom 6 becomes **derived-category rigidity** (unique up to quasi-isomorphism, not isomorphism of single lattices!).
4. **Repair R4 (Exact Boundary Theorem — Where Single-Lattice Rigidity Dies and Derived Gestalten Become Mandatory):**
   - Formulate and prove the sharpest possible **Dichotomy / Threshold Theorem**:
     - Exactly WHICH invariant of $\operatorname{Ext}^1_g$ can be seen by a **half-ray endpoint / minimal-height module lattice** (Repair R1, if it survives global height + Frobenius!), vs
     - Exactly WHICH arithmetic invariants (higher `Ext²`, Tate–Shafarevich $\Sha$, regulator pairings, archimedean height pairings, $L'(E,1)$) **PROVABLY REQUIRE** derived duality / `Cone` / Scholze's $\infty$-categorical Gestalten (with a clean, self-contained No-Go theorem!).

### Direction 2 — Exact-$\mathbb{Q}$ / Exact-$\mathbb{Z}_\ell$-Truncated Verification Script (`verify_door10a_ext_shtuka.py`, R4 3/3)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10a_ext_blindness_cure/verify_door10a_ext_shtuka.py` (stdlib / exact `fractions.Fraction` / `sympy.Rational`, ZERO floats, ZERO bare `assert`s, R4 3/3 byte-identical stdout + SHA-256):
1. Verify explicitly on finite-level $\mathbb{Z}/\ell^N\mathbb{Z}$ and Bruhat–Tits tree lattices for concrete **Kummer extensions** ($a = 2, 3, 6, 12$, varying primes $\ell = 2, 3, 5, 7$ and $p \neq \ell$): compute the exact stable-lattice locus (half-ray vs full line), exact endpoint $k_0 = -v_\ell(\text{Kummer cocycle})$, exact behavior under $\operatorname{diag}(1, \lambda)$ rescaling, and exact global height functional across finite sets of places!
2. Verify explicitly for concrete **2-step and 3-step block-parabolic algebras** (Kummer $2\times 2$, Selmer $3\times 3$ modeling $0 \to V_\ell E \to E_P \to \mathbb{Q}_\ell \to 0$ with $V_\ell E$ irreducible 2-dimensional!): verify exact non-Frobeniusness of $A$, exact Frobeniusness of trivial extension $A \ltimes A^*$, and whether $A \ltimes A^*$ separates split vs non-split extensions (test isomorphism invariants!).
3. Verify the **2-term complex / shifted-duality model** (Repair R3) on exact rational chain complexes: verify `Cone(c)` self-duality under $C \mapsto C^\vee[1]$ and exact separation of $c = 0$ vs $c \neq 0$ in `H^0` / `H^1`!
4. Verify the **Exact Connection to Door 4/5 LogDet Barrier (`Axiom-6`):** Show what happens to the LogDet variational barrier $F_A(H) = \operatorname{Tr}(AH) - \log\det H$ when restricted to upper-triangular/parabolic actions ($U_c^\top H U_c$): compute the exact infimum of $\operatorname{Tr}(U_c^\top H U_c)$ over $\det H = 1$ — does the infimum fail to be attained on $U_c$ (Kempf–Ness instability of unipotent orbits!!), proving a **Kempf–Ness Theorem for Axiomatic Shtukas** ($A_\rho$ semisimple $\iff$ orbit closed $\iff$ LogDet/Axiom-6 attains a unique minimizer)!!

---

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10a_ext_blindness_cure/DOOR10A_EXT_BLINDNESS_CURE_OR_NOGO_REPORT.md` ending with `# VERDICT: EXT_BLINDNESS_THRESHOLD_CERTIFIED` (or explicit `REPAIR_CONSTRUCTED` / `NOGO_PROVED`). Include:
- Truth-class table (T4 / T3 / T2 / T1) for every claim across Repairs R1, R2, R3, R4
- Complete analysis of the **Bruhat–Tits Half-Ray Endpoint vs Global Scaling** test for Kummer ($E_a$) & Elliptic Selmer ($E_P$)
- Complete **Kempf–Ness Closed-Orbit / Axiom-6 Dichotomy** theorem connecting non-semisimple extensions to unipotent orbit instability (and exact comparison with Scholze Expectation 8.1 derived Cartier duality)
- Exact Lean 4 theorem blueprint (ready for our next Lean build slot!)
- R4 3/3 checksum receipt for `verify_door10a_ext_shtuka.py`.
