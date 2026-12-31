# CLAUDE-OPUS-63: Exact Global Supremum of the Glennie Degree-8 Obstruction $G_8$ on Spin-1 Triples in $J_3(\mathbb{O})$

ALETHEIA-SCOPE: pure-lean (CPU-only pure Python, ZERO Lean builds) · Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus63_glennie_g8_j3o_global/`

## 1. Mathematical Problem & Provenance

In our clean-room algebraic verifier (`../lpi432_grqc_audit/verify_glennie_j3o.py`), we certified over $\mathbb{Q}$ and $\mathbb{Q}(\sqrt{2}, \sqrt{3})$ that for the exceptional 27-dimensional Euclidean Jordan algebra $J_3(\mathbb{O})$ (Hermitian $3\times 3$ matrices over the octonions $\mathbb{O}$ with Jordan product $X \circ Y = \tfrac{1}{2}(XY + YX)$, triple product $\{X,Y,Z\}$, McCrimmon $H_8$, and Glennie identity $G_8(A,B,C) = H_8(A,B,C) - H_8(B,A,C)$):

- The scalar functional $Q(A,B,C) = \tfrac{1}{3}\langle G_8(A,B,C), C\rangle$ (normalized to $Q_n(A,B,C) = Q(A,B,C)/(\lambda_A \lambda_B \lambda_C)^3$ for spin-1 elements $X \in \mathcal{M}_{\mathrm{spin\text{-}1}} \subset J_3(\mathbb{O})$ with spectrum $\{-\lambda_X, 0, +\lambda_X\}$, i.e. $\operatorname{tr}(X)=0$, $X^3 = \lambda_X^2 X$, $\lambda_X > 0$) vanishes identically on all special Jordan algebras ($H_3(\mathbb{R}), H_3(\mathbb{C}), H_3(\mathbb{H}), H_4(\mathbb{R}), H_4(\mathbb{H}), H_2(\mathbb{O})$), is totally $S_3$-antisymmetric, shift-invariant in each slot, and $F_4$-invariant under simultaneous automorphisms $g \in F_4 = \operatorname{Aut}(J_3(\mathbb{O}))$.
- On a restricted 7-parameter zero-diagonal family, $|Q_n| \le 4/27$ holds with equality attained at an exact witness $(A^*, B^*, C^*)$ over $\mathbb{Q}(\sqrt{2}, \sqrt{3})$.
- Prior non-certifying float exploration (`../lpi432_grqc_audit/EXPLORE_GLOBAL_MAX_SUMMARY.json`) ONLY searched zero-diagonal spin-1 elements plus real $SO(3)$ rotations (`+9` parameters out of the `52`-dimensional automorphism group $F_4$). It **never** searched the full $F_4$-orbit manifold $\mathcal{M}_{\mathrm{spin\text{-}1}}^3$ (where $\mathcal{M}_{\mathrm{spin\text{-}1}} \cong F_4 / \operatorname{Spin}(8)$ has real dimension $52 - 28 = 24$, and modulo diagonal $F_4$-invariance a general triple $(A, B, C)$ with $C$ fixed at $\operatorname{diag}(1, 0, -1)$ has $48$ parameters and $48 - 28 = 20$ genuine $\operatorname{Spin}(8)$-moduli!).

**Goal:** Resolve the open `N2` conjecture:
$$\sup_{(A,B,C) \in \mathcal{M}_{\mathrm{spin\text{-}1}}^3} |Q_n(A, B, C)| \stackrel{?}{=} \frac{4}{27}.$$
Either **refute it** with a certified exact algebraic counterexample $(A, B, C)$ over $\mathbb{Q}$ or a finite algebraic number field attaining $|Q_n(A, B, C)| > 4/27$ (and characterize the true supremum), **OR prove it** (first exact local maximality via full $\mathfrak{f}_4$ exact Hessian at $(A^*, B^*, C^*)$, then global full-$F_4$ search + exact $\operatorname{Spin}(8)$-invariant Peirce reduction & rational SOS / Positivstellensatz / algebraic upper-bound proof).

## 2. Clean-Room & Scope Constraints (STRICT)

1. **Clean-room only:** You may read our own clean-room verifier `../lpi432_grqc_audit/verify_glennie_j3o.py` and `../lpi432_grqc_audit/OPUS59_GRQC_AUDIT_REPORT.md` to confirm exact sign/normalization conventions. Do **NOT** read or copy any third-party repository or upstream text. Write all new code from first principles in this working directory.
2. **CPU-only pure Python, ZERO Lean builds:** Do NOT invoke `lake`, `lean`, or GPU tooling. Use standard Python 3 (and if needed for non-certifying exploration only, `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `numpy`/`scipy` on CPU — keeping the final verifier 100% pure stdlib `int`/`Fraction`/exact algebraic numbers with ZERO floats).
3. **Zero bare `assert` statements** anywhere in authored Python files. Use explicit `if not cond: raise RuntimeError(...)` or structured check records.
4. **Honest Law-4 accounting:** Clearly separate exact certified theorems (zero-float) from non-certifying numerical exploration. Never claim a global proof from numerical optimization alone.

## 3. Mandatory Execution Plan

### Phase 1: Exact $\mathfrak{f}_4 = \operatorname{Der}(J_3(\mathbb{O}))$ Basis & Full-Manifold Exact Gradient + Hessian at $(A^*, B^*, C^*)$
1. Construct an explicit $\mathbb{Q}$-basis $\{D_1, \dots, D_{52}\}$ of the 52-dimensional derivation Lie algebra $\mathfrak{f}_4 = \operatorname{Der}(J_3(\mathbb{O}))$ (e.g., via the span of inner derivations $D_{X,Y} = [L_X, L_Y]$ for basis elements $X, Y \in J_3(\mathbb{O})$, reduced by exact Gaussian elimination over $\mathbb{Q}$ to 52 linearly independent derivations, decomposing cleanly into the 28-dim $\mathfrak{so}(8)$ triality subalgebra fixing the diagonal idempotents $E_1, E_2, E_3$ plus 24 off-diagonal Peirce derivations).
2. Certify **exactly over $\mathbb{Q}$** that:
   - every $D_k$ satisfies $D_k(X \circ Y) = (D_k X)\circ Y + X \circ (D_k Y)$ on a spanning basis of $J_3(\mathbb{O})$;
   - $\dim_{\mathbb{Q}} \operatorname{span}\{D_1, \dots, D_{52}\} = 52$;
   - at $C_0 = \operatorname{diag}(1, 0, -1)$, the tangent space $\{D C_0 : D \in \mathfrak{f}_4\}$ has exact dimension `24` (and the kernel is the exact `28`-dim $\mathfrak{so}(8)$ stabilizer).
3. **Exact First & Second Variation at $(A^*, B^*, C^*)$ (the exact $\mathbb{Q}(\sqrt{2},\sqrt{3})$ witness with $Q_n = 4/27$):**
   - For any derivation triple $(D_A, D_B, D_C) \in \mathfrak{f}_4^3$, the curve $(e^{t D_A} A^*, e^{t D_B} B^*, e^{t D_C} C^*)$ stays **strictly** inside $\mathcal{M}_{\mathrm{spin\text{-}1}}^3$ with $\lambda_A = \lambda_B = \lambda_C = 1$ for all $t$!
   - Compute the **exact** first variation $dQ(D_A, D_B, D_C)$ AND **exact** quadratic second variation $d^2 Q\big((D_A, D_B, D_C), (D'_A, D'_B, D'_C)\big)$ over $\mathbb{Q}(\sqrt{2}, \sqrt{3})$ on a full $72$-dimensional basis of $T_{A^*} \mathcal{M} \oplus T_{B^*} \mathcal{M} \oplus T_{C^*} \mathcal{M}$ (or equivalently, using $F_4$-invariance, on the $48$-dimensional basis fixing $C^*$, and verify consistency with the full $72$-dim calculation whose nullspace must contain the `52`-dim diagonal $\mathfrak{f}_4$ action!).
   - **DECISION GATE 1 (EXACT):**
     - If **any** gradient component is nonzero OR the exact Hessian matrix $H$ has **any positive eigenvalue** (detectable exactly via Sylvester's criterion / exact rational Sturm / LDL^T inertia over $\mathbb{Q}(\sqrt{2}, \sqrt{3})$!):
       -> **INSTANT RIGOROUS DISPROOF** of local (hence global) maximality of $4/27$! Proceed immediately to **Branch A**!
     - If the exact gradient is identically `0` AND the exact Hessian $H$ is **negative semidefinite** on the full $72$-dim tangent space:
       -> Certify exact $LDL^\top$ / congruence inertia of $-H \succeq 0$ over $\mathbb{Q}(\sqrt{2}, \sqrt{3})$ (exact rank, exact nullity, exact decomposition of nullspace into `52`-dim diagonal $\mathfrak{f}_4$ plus any extra flat directions, and exact strictly negative inertia on the normal bundle!), then proceed to **Branch B**!

### Phase 2A (Branch A — If $4/27$ Is Beaten, Either via Phase 1 Instability or Phase 2B Global Search)
1. Optimize $Q_n$ along the full $48$-dimensional $F_4$-orbit (fixing $C = \operatorname{diag}(1, 0, -1)$) starting from the exact instability direction and from >= 40 random full-$F_4$ starts until reaching the apparent global maximum $Q_{\max} > 4/27$.
2. Lift BOTH a clean **rational counterexample** $(A, B, C) \in J_3(\mathbb{O}_{\mathbb{Q}})^3$ strictly beating $4/27$ (if attainable arbitrarily close to the optimum!) AND the **exact algebraic global maximizer** over a number field $\mathbb{Q}(\alpha)$ (if algebraic), verifying exact spin-1 spectra and exact $Q_n > 4/27$ in zero-float arithmetic.
3. Re-run exact gradient & Hessian inertia at the new maximizer and peel the algebraic reason why the restricted 7-parameter family missed it!

### Phase 2B (Branch B — If $(A^*, B^*, C^*)$ Is an Exact Local Maximum on the Full $F_4$-Orbit)
1. **Full-$F_4$-Orbit Global Adversarial Search (Non-Certifying Exploration in `explore_f4_global.py`):**
   - Fix $C = \operatorname{diag}(1, 0, -1)$ (valid WLOG by $F_4$-transitivity on $\mathcal{M}_{\mathrm{spin\text{-}1}}$, which you should also verify!).
   - Optimize over **ALL** pairs $(A, B) \in \mathcal{M}_{\mathrm{spin\text{-}1}}^2$ via exact matrix exponentials $\exp(\sum c_i D_i)$ in $\mathfrak{f}_4$ (using >= 60 diverse multi-starts: Haar-like random $F_4$ chains, non-zero-diagonal Peirce-mixed starts, perturbations from the 7-param family, quaternion/associative boundary escapes, and basin-hopping with Riemannian L-BFGS / conjugate gradient).
   - If ANY point beats $4/27$ (even by $10^{-6}$!), verify at high precision, refine, and immediately switch to **Branch A** to lift a certified exact counterexample!
2. **Exact Peirce + $\operatorname{Spin}(8)$-Invariant Reduction & Global Upper-Bound Proof Attempt:**
   - With $C = E_1 - E_3 = \operatorname{diag}(1, 0, -1)$, write the Peirce decomposition of general spin-1 elements $A, B \in \mathcal{M}_{\mathrm{spin\text{-}1}}$ explicitly!
   - Crucial algebraic simplification: since $Q(A, B, C)$ is linear/quadratic/cubic in the Peirce components of $A, B$ relative to $C = E_1 - E_3$, compute the **exact symbolic formula** for $G_8(A, B, E_1 - E_3)$ and $Q(A, B, E_1 - E_3)$ as a $\operatorname{Spin}(8)$-invariant polynomial in the diagonal entries $(a_1, a_2, a_3), (b_1, b_2, b_3)$ and the off-diagonal octonions $(x_1, x_2, x_3), (y_1, y_2, y_3)$ (where $x_1 \in \mathbb{O}_{23}, x_2 \in \mathbb{O}_{31}, x_3 \in \mathbb{O}_{12}$, etc.)!
   - Notice: because $C = E_1 - E_3$, check whether $Q(A, B, E_1 - E_3)$ dramatically simplifies! Use $\operatorname{Spin}(8)$ triality and $G_2$ stabilizers to put $(A, B)$ into a **minimal canonical form** (reducing the 20 moduli to as few canonical parameters as possible, proving every orbit hits this canonical slice!).
   - Attempt to prove $|Q(A, B, E_1 - E_3)| \le 4/27$ globally on the canonical slice via exact Cauchy–Schwarz / norm / associator bounds + exact rational SOS / Lagrange / Positivstellensatz certificate!
   - If you achieve a complete, gap-free exact global proof -> **HUGE `N2` THEOREM!** Certify every step with zero floats!
   - If a specific algebraic gap remains after reducing to the minimal canonical slice -> state the exact reduced polynomial, exact remaining inequality, exact obstruction, and all proved sub-cases (e.g. exact proof for all zero-diagonal triples, exact proof for all triples with one zero-diagonal or diagonal-aligned element, exact local maximality on full $\mathcal{M}_{\mathrm{spin\text{-}1}}^3$) honestly under Law 4!

### Phase 3: SOP-27 "Why?" Peel to Algebraic Bedrock
- Peel the answer (`4/27` OR the new exact supremum $Q_{\max}$) to bare invariants: Peirce decomposition of $J_3(\mathbb{O})$, $\operatorname{Spin}(8)$ triality, octonionic associator / Moufang structure, and $S_3$-antisymmetric degree-(3,3,3) invariants.

### Phase 4: Mandatory Verification Gates
1. `verify_glennie_global_j3o.py`: 100% zero-float pure-stdlib exact verifier (static AST/tokenize hygiene check banning `float`, float literals, `math`/`numpy`/`scipy`/`random`, and bare `assert`s), outputting `verify_report.json` and crisp pass/fail counts.
2. `mutate_glennie_global_j3o.py`: >= 25 mathematical core mutations targeting octonion multiplication, $\mathfrak{f}_4$ derivation basis, triality signs, $G_8$/$Q$ formulas, witness/Hessian/SOS certificates, and bounds; **100% kill rate required** (`0` survivors, `0` invalid, `0` crashes).
3. **3× R4 Parity (`R4_PARITY.json`):** Run both `verify_glennie_global_j3o.py` and `mutate_glennie_global_j3o.py` under:
   - `python3 -I -B`
   - `python3 -I -O -B`
   - `python3 -I -B -W error`
   Verify `RC=0`, empty stderr, and byte-identical stdout & JSON reports across all three modes!
4. `SHA256SUMS.txt`: seal all source scripts, JSON reports, and `OPUS63_GLENNIE_G8_J3O_REPORT.md` (`sha256sum -c SHA256SUMS.txt` `RC=0`).
5. Write `OPUS63_GLENNIE_G8_J3O_REPORT.md` summarizing:
   - Executive verdict & honest Law-4 novelty/scope tag;
   - Exact $\mathfrak{f}_4$ derivation basis verification (`dim = 52`, orbit `dim = 24`, stabilizer `dim = 28`);
   - Exact gradient & Hessian spectrum/inertia at $(A^*, B^*, C^*)$;
   - Full-$F_4$ global search results (or exact counterexample witness over $\mathbb{Q}$ / $\mathbb{Q}(\alpha)$);
   - Exact Peirce + $\operatorname{Spin}(8)$ canonical form reduction and global bound certificate (or exact reduced inequality + remaining obstruction);
   - SOP-27 algebraic bedrock peel;
   - Verifier, mutation, and 3× R4 parity tables + SHA-256 manifest.
