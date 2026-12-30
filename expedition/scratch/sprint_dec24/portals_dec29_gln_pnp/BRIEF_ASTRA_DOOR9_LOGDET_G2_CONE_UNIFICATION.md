# Worker Brief — Door 9 (Unlock #1 · Smith Rank 1 · Tier 1): Unified LogDet Equivariance (`Axiom-6` × `continuum#103` `L_aux`), Lorentzian Obstruction, & Exceptional $G_2$ 3-Form Extremal Rigidity in Pure-`Init` Lean 4

**Environment & Hygiene Rules (STRICT):**
- CPU-only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`. **ZERO GPU use, ZERO repo clones.**
- Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door9_logdet_g2_unification/`.
- Lean toolchain: compile standalone pure-`Init` Lean 4 (ZERO Mathlib imports!) using the `Foundation-0/math0` toolchain (`4.33.1` or `4.36.0` — check which installed elan toolchains exist under `$HOME/.elan/toolchains/` and compile cleanly on **both** `4.33.1` if installed and `4.36.0` with `-DwarningAsError=true`, `set_option autoImplicit false`, `0 sorry`, `0 custom axioms`, printing `#print axioms` for every main theorem!).
- Python verification script MUST be stdlib-only exact-$\mathbb{Q}$ (`fractions.Fraction`, `int`, ZERO floats, ZERO bare `assert`s) and pass R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout + SHA-256).

---

## Scientific Context (Read Bounded Reference Files First)
Read the relevant sections of:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/NEON_ROUND3B_BEDROCK_PEEL_AND_PROFOUND_UNLOCKS.md` (Section 3 Law-5 Bridge & Section 4 Unlock #1 & Unlock #5 Stage-1 kill gate)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door4_extremal_rigidity/ExtremalRigidityShtuka.lean` (Door 4's zero-axiom `fixed_iff_feasible` & `Family.rigidity` interface)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door5_axiomatic_forward/DOOR5_AXIOMATIC_SHTUKA_FIRST_REPORT.md` (Section 5B LogDet exact-$\mathbb{Q}$ metric solver)
- If needed, read the exact `L_aux` definition from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/` (use `rg -n "L_aux"` bounded!).

## Core Objective (3 Interlocking Theorems + Exact-$\mathbb{Q}$ $G_2$ Oracle)

### Part A — Unified LogDet Variational Equivariance (`Axiom-6` $\leftrightarrow$ `continuum#103` `L_aux`) & Sharp Lorentzian Obstruction (Pure-`Init` Lean 4)
1. **Algebraic / Rational-Cone LogDet Rigidity Theorem (Zero-Axiom Pure-`Init` Lean 4):**
   - Formulate over an ordered field / $\mathbb{Q}$ (without requiring transcendental `Real.log` if avoiding Mathlib — use the exact **AM-GM / determinant-trace inequality** $\frac{1}{n}\operatorname{Tr}(X) \ge (\det X)^{1/n}$ equivalently $\operatorname{Tr}(X)^n \ge n^n \det X$ on $\mathrm{Sym}_+^n$, or equivalently the **exact algebraic LogDet barrier surrogate** $\Psi_A(H) = \operatorname{Tr}(AH)^n / \det(H)$ (or $\operatorname{Tr}(AH) - n \cdot (\det(AH))^{1/n}$ / convex-conjugate inequality on $\det(H) = 1$ / normalized trace-determinant duality)! State clearly the exact relationship to $F_A(H) = \operatorname{Tr}(AH) - \log\det H$ (`L_aux(H)` Legendre dual) and prove rigorously in pure-`Init` Lean 4:
     - For any symmetric positive-definite $A \succ 0$ (explicitly proved for $2\times 2$, $3\times 3$, and general diagonal/congruence-reduced $n \times n$ or explicit Cholesky-factored $A = L^\top L$!), the unique minimizer of the trace-determinant / LogDet barrier $F_A(H)$ (with exact strict-inequality proof via Cauchy–Schwarz / sum of squares of $(x_i - 1)^2$ / Schur complement!) is $H^* = A^{-1}$.
     - **Legendre-Dual Equivalence with `continuum#103` `L_aux`:** Prove the exact structural bijection / duality between Door 4/5's `Axiom-6` uniqueness (`fixed_iff_feasible`) and `continuum#103`'s `L_aux` variational metric selection, showing congruence symmetries $P^\top A P = A$ are automatically inherited by $H^*$ (`P H^* P^\top = H^*`).
2. **Sharp Lorentzian Obstruction Theorem (Pure-`Init` Lean 4):**
   - Prove explicitly on $2 \times 2$ symmetric matrices that $\det(A) > 0$ WITHOUT positive-definiteness fails catastrophically: exhibit $A = -I_2$ ($\det(-I_2) = +1 > 0$) and explicit families $H_t \in \mathrm{Sym}_+^2$ with $\det(H_t) = 1$ (or general $H_t \succ 0$) along which $\operatorname{Tr}(A H_t) \to -\infty$ (so $F_A(H)$ is unbounded below and has NO minimizer!), AND exhibit indefinite Lorentzian $A = \operatorname{diag}(1, -1)$ ($\det A = -1$) where $\operatorname{Tr}(A H_t)$ is unbounded below on $\det(H_t) = 1$.

### Part B — Exceptional-Group Tannakian $G_2$ 3-Form Extremal Rigidity (Pure-`Init` Lean 4 + Exact-$\mathbb{Q}$ Oracle)
This turns Alpöge's $\mathrm{GL}_n$-only `Axiom-6` into an **exceptional-group ($G_2$) symmetry forcer**:
1. **Explicit Octonionic Fano-Plane 3-Form $\varphi \in \Lambda^3((\mathbb{Q}^7)^*)$ in Pure-`Init` Lean 4:**
   - Define the canonical alternating 3-form on $\mathbb{Q}^7$ associated to the 7 Fano-plane associative triples:
     $$\varphi = e^{123} + e^{145} + e^{167} + e^{246} - e^{257} - e^{347} - e^{356}$$
     (verify sign convention carefully so that the Hitchin / Bryant symmetric bilinear form $B_\varphi(u, v) \in \Lambda^7((\mathbb{Q}^7)^*) \cong \mathbb{Q}$ defined by
     $$\iota_u \varphi \wedge \iota_v \varphi \wedge \varphi = 6 \, B_\varphi(u, v) \, e^{1234567}$$
     is **strictly positive definite**, i.e. $B_\varphi = c \cdot I_7$ with exact $c > 0$ — prove the exact nonzero constant $c$ by exact computation in Lean 4!).
2. **Prove Exact $G_2$-Equivariance & Bryant–Hitchin Inclusion $G_2 = \operatorname{Stab}_{\mathrm{GL}_7}(\varphi) \subset \mathrm{SO}(7)$ in Pure-`Init` Lean 4:**
   - Prove the general naturality identity for ANY linear map $P \in M_7(\mathbb{Q})$:
     $$(P^*\varphi)(u,v,w) = \varphi(Pu, Pv, Pw) \implies B_{P^*\varphi}(u, v) = (\det P) \cdot B_\varphi(Pu, Pv)$$
     (wait — check the exact factor $\det P$ vs $(\det P)^{-1}$ carefully! Since $\iota_u(P^*\varphi) \wedge \iota_v(P^*\varphi) \wedge (P^*\varphi) = P^*(\iota_{Pu}\varphi \wedge \iota_{Pv}\varphi \wedge \varphi)$ and $P^*(e^{1\dots 7}) = (\det P) e^{1\dots 7}$, we get $B_{P^*\varphi}(u, v) = (\det P) \cdot B_\varphi(Pu, Pv)$! Verify sign & exponent with zero handwaving!).
   - Deduce cleanly: if $P \in \mathrm{GL}_7(\mathbb{Q})$ stabilizes $\varphi$ ($P^*\varphi = \varphi$), then $P^\top B_\varphi P = (\det P)^{-1} B_\varphi$ (check exponent!). Taking determinants on both sides: $(\det P)^2 \det B_\varphi = (\det P)^{-7} \det B_\varphi \implies (\det P)^9 = 1 \implies \det P = 1$ (over $\mathbb{Q}$ and $\mathbb{R}$!), hence **$P^\top B_\varphi P = B_\varphi$** ($G_2 \subset \mathrm{SO}(B_\varphi) = \mathrm{SO}(7)$!!).
   - Chain with Part A (`Axiom-6` / Door 4 `fixed_iff_feasible`): **Theorem (`G2_LogDet_Rigidity`)** — the canonical $G_2$-invariant metric $g_\varphi$ (built purely from $\varphi$ via $B_\varphi$) is the UNIQUE LogDet-minimal metric on $\mathbb{Q}^7$ compatible with $\varphi$, forcing every stabilizer $P \in G_2$ to act isometrically!
3. **Stage-1 Kill-Gate Test for Unlock #5 ($G_2$ Scale-Dilation Compatibility with `ShtukaOf` Axiom 4):**
   - Test explicitly (in both Lean 4 and exact-$\mathbb{Q}$ Python!) what happens under scalar / diagonal scale dilation $D_\lambda = \lambda I_7$ ($\lambda \in \mathbb{Q}^\times$) and non-scalar diagonal leg modifications $D = \operatorname{diag}(d_1, \dots, d_7)$:
     - Scalar dilation $D_\lambda$: $D_\lambda^*\varphi = \lambda^3\varphi$, $B_{D_\lambda^*\varphi} = \lambda^9 B_\varphi$, so the normalized metric $g_{D_\lambda^*\varphi} = (\det B)^{-1/9} B$ (or exact projective ray $[B_\varphi]$) is **EXACTLY invariant** (`PASS` for scalar scale dilation)!
     - Non-scalar leg modifications $D = \operatorname{diag}(d_1,\dots,d_7)$: classify EXACTLY which diagonal leg-modification tuples $(d_1,\dots,d_7) \in (\mathbb{Q}^\times)^7$ preserve $\varphi$ up to scalar (the **maximal torus $T_{G_2} \subset G_2$ of rank 2**! Solve the 7 Fano-triple monomial equations $d_i d_j d_k = c$ exactly in $\mathbb{Z}$ / $\mathbb{Q}^\times$, determining the exact 2-dimensional cocharacter lattice $X_*(T_{G_2})$ of admissible $G_2$ shtuka legs!!).

### Part C — Exact-$\mathbb{Q}$ Verification Engine (`verify_door9_logdet_g2.py`, R4 3/3)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door9_logdet_g2_unification/verify_door9_logdet_g2.py` (stdlib only, `fractions.Fraction`, ZERO floats, ZERO bare `assert`s, R4 3/3 byte-identical):
1. Verify Fano 3-form $\varphi$ and exact Hitchin form $B_\varphi = c \cdot I_7$ ($c > 0$) over $\mathbb{Q}^7$.
2. Generate **20 deterministic unimodular det-1 basis scrambles** $P_k \in \mathrm{SL}_7(\mathbb{Z})$ (built from products of integer shear matrices, verifying $\det P_k = 1$ in exact `int`), transform $\varphi_k = P_k^* \varphi$, compute $B_{\varphi_k}$ purely from $\varphi_k$ without knowing $P_k$, invert to solve the exact-$\mathbb{Q}$ LogDet dual $H^*_k = B_{\varphi_k}^{-1}$, and verify `0` recovery error ($B_{\varphi_k} = P_k^\top B_\varphi P_k$ and $H^*_k = P_k^{-1} B_\varphi^{-1} P_k^{-\top}$) on **20/20** scrambles!
3. Generate explicit non-trivial rational $G_2$ automorphisms (including finite-order signed Fano-automorphism subgroup of order $2^3 \cdot 168 = 1344$ or explicit `PSL(2,7)` signed permutations + continuous Cayley-transform rational elements of $G_2(\mathbb{Q})$ if cleanly constructible!) and verify $P^*\varphi = \varphi \implies \det P = 1$ and $P^\top P = I_7$.
4. Verify the **exact cocharacter lattice $X_*(T_{G_2})$** of admissible diagonal leg modifications $(k_1,\dots,k_7) \in \mathbb{Z}^7$ satisfying $k_i + k_j + k_\ell = 0$ on all 7 Fano triples (confirm rank = 2, compute exact basis, verify zero spurious solutions, and test a concrete non-$G_2$ leg modification breaking $\varphi$!).
5. Verify the Lorentzian $\det(-I_2) = +1$ and $\operatorname{diag}(1,-1)$ unboundedness witnesses + `continuum#103` `L_aux` Legendre-dual identity on rational SPD $2\times 2$ and $3\times 3$ matrices.

## Deliverable
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door9_logdet_g2_unification/LogDetG2ConeUnification.lean` (compiled cleanly with `-DwarningAsError=true`, pure `Init`, `0 sorry`, axiom audit logged)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door9_logdet_g2_unification/verify_door9_logdet_g2.py` + `check_door9.sh` + `VERIFICATION.txt` (R4 3/3 byte-identical SHA-256 + Lean toolchain outputs)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door9_logdet_g2_unification/DOOR9_LOGDET_G2_UNIFICATION_REPORT.md` ending with `# VERDICT: DOOR9_LOGDET_G2_UNIFICATION_CERTIFIED` (or explicit partial/falsification verdict).
