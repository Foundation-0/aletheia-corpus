# CLAUDE-OPUS-64: Neighbor Excavation of Exceptional Jordan $J_3(\mathbb{O})$ — Glennie $G_9$, Coordinate-Free $Q_8$, and Octonionic Mutually Unbiased Frames (`MUBs`)

ALETHEIA-SCOPE: pure-lean (CPU-only pure Python, ZERO Lean builds) · Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus64_j3o_g9_octonionic_mubs/`

## 1. Provenance & Core Mathematical Questions

In our clean-room study `../opus63_glennie_g8_j3o_global/verify_glennie_global_j3o.py`, we proved the master factorization for Glennie's degree-8 $s$-identity $G_8$ on $J_3(\mathbb{O})$:
- On the canonical slice $C = \operatorname{diag}(c_1, c_2, c_3)$, $A \in H_3(\mathbb{C}) \subset J_3(\mathbb{O})$, $B \in J_3(\mathbb{O}) = H_3(\mathbb{C}) \oplus M_3(\mathbb{C})$:
  $$Q_8(A, B, C) = \tfrac{1}{3}\langle G_8(A, B, C), C\rangle = \operatorname{Im}\det[A, C]\cdot \operatorname{Im}\det M_B,$$
  yielding $|Q_8(A,B,C)| \le \tfrac{4}{27}\prod(\operatorname{tr} X_0^2/2)^{3/2}$, $|Q_8(A,B,C)| \le |V(A)V(B)V(C)|/54$, and a **unique free 52-dim $F_4$-orbit of maximizers** whose three spectral Jordan frames $(F_A^*, F_B^*, F_C^*)$ are **pairwise mutually unbiased** (all 27 primitive-idempotent inner products $\langle p_i, q_j\rangle = 1/3$).
- In particular, $Q_8(A, B, C) = V(A)\,V(B)\,V(C)\cdot \Phi_8(F_A, F_B, F_C)$ defines an eigenvalue-independent **exceptional Jordan frame invariant** $\Phi_8 : \mathcal{F}(J_3(\mathbb{O}))^3 \to [-1/54, +1/54]$.

**Goal:** Execute an exact, zero-float mathematical neighbor excavation across three deeply connected open questions in $J_3(\mathbb{O})$:

### Question 1: Octonionic Mutually Unbiased Jordan Frames (`MUBs`) Extending $(F_A^*, F_B^*, F_C^*)$
Two Jordan frames $F = (p_1, p_2, p_3)$ and $F' = (q_1, q_2, q_3)$ in $J_3(\mathbb{O})$ (triples of orthogonal primitive idempotents summing to $I$) are **mutually unbiased (MUB)** iff $\langle p_i, q_j \rangle = 1/3$ for all $1 \le i, j \le 3$.
- In $H_3(\mathbb{C})$, the maximum MUB set has size $4$, and every triple has $\Phi_8 = 0$.
- In $J_3(\mathbb{O})$:
  1. **Extension of the Maximal-Glennie Triple:** Starting from the canonical maximal-Glennie MUB triple $(F_A^*, F_B^*, F_C^*)$ (`|\Phi_8| = 1/54`), **does a 4th Jordan frame $F_D$ exist that is mutually unbiased to ALL THREE of $(F_A^*, F_B^*, F_C^*)$?**
  2. If YES: classify the exact moduli space of 4th MUB frames $F_D$ extending $(F_A^*, F_B^*, F_C^*)$ (exact equations in $J_3(\mathbb{O})$, dimension, and exact values of the 4 triple invariants $\Phi_8(F_A^*, F_B^*, F_C^*), \Phi_8(F_A^*, F_B^*, F_D), \Phi_8(F_A^*, F_C^*, F_D), \Phi_8(F_B^*, F_C^*, F_D)$)! Can ALL 4 triples attain $|\Phi_8| = 1/54$ simultaneously, or is there an exact **tetrahedral sum/obstruction bound** on $\sum |\Phi_8|$ across 4 MUBs?!
  3. **Maximum MUB Size $M_{\max}(J_3(\mathbb{O}))$:** Push as far as exact algebra + numerical exploration allow: how many pairwise MUB Jordan frames can coexist in $J_3(\mathbb{O})$ (`4`? `5`? `6`? `9`? `10`? Compare with $H_2(\mathbb{O}) = J\mathrm{Spin}_9$ where $M_{\max} = 10$ vs $H_3(\mathbb{C})$ where $M_{\max} = 4$ and $H_3(\mathbb{H})$ where $M_{\max}$ is also known!). Construct an **EXACT zero-float algebraic witness** (over $\mathbb{Q}$ or a finite number field $\mathbb{Q}(\sqrt{d}, \dots)$) for the largest strictly octonionic (nonzero $\Phi_8$) MUB family you find, OR prove an **EXACT algebraic obstruction** capping extensions of $(F_A^*, F_B^*, F_C^*)$!

### Question 2: Glennie's Degree-9 $s$-Identity $G_9(A, B, C)$ & Higher Degree-(4,3,3)/(3,3,3) $F_4$-Invariants
1. Implement Glennie's classical **degree-9 $s$-identity** $G_9(A, B, C)$ (1963 / McCrimmon's formulation — FIRST certify over $\mathbb{Q}$ that $G_9 \equiv 0$ identically on special Jordan algebras $H_3(\mathbb{R}), H_3(\mathbb{C}), H_3(\mathbb{H}), H_4(\mathbb{H})$ and $G_9 \not\equiv 0$ on $J_3(\mathbb{O})$!).
2. Compute ALL independent $F_4$-invariant scalar pairings built from $G_9(A, B, C)$ (e.g. $\langle G_9(A, B, C), I\rangle$, $\langle G_9(A, B, C), A\rangle$, $\langle G_9(A, B, C), B\rangle$, $\langle G_9(A, B, C), C\rangle$, and $\|G_9(A, B, C)\|^2$) on the canonical $C$-diagonal / $A \in H_3(\mathbb{C})$ / $B \in H_3(\mathbb{C}) \oplus M_3(\mathbb{C})$ slice!
3. **Key Test:** Does $\langle G_9, X\rangle$ factorize into the **SAME** factor $\operatorname{Im}\det M_B$ (or $\operatorname{Re}\det M_B$!), OR does it produce a genuinely **NEW** independent $SU(3)$-invariant / $F_4$-invariant? Specifically:
   - What is the **EXACT global supremum** of the normalized $G_9$ scalar invariant(s) over $\mathcal{M}_{\mathrm{spin\text{-}1}}^3$ (and general traceless triples)?
   - Is the maximizer orbit of $G_9$ **identical** to $(F_A^*, F_B^*, F_C^*)$ or a **distinct** $F_4$-orbit?!

### Question 3: Coordinate-Free Global $F_4$-Invariant Expression for $Q_8(A, B, C)$
- Using the Freudenthal cubic norm $N(X) = \det X$, Freudenthal cross product $X \times Y$, Jordan product $X \circ Y$, and trace inner product $\langle X, Y \rangle$, determine whether $Q_8(A, B, C)$ admits a minimal coordinate-free expression (or minimal basis of $F_4$-invariant degree-(3,3,3) alternating polynomials on $J_3(\mathbb{O})^3$ — checking $\dim \operatorname{Inv}_{F_4}(\Lambda^3 S^3 J_3(\mathbb{O})_0)$ or the exact relation between $Q_8$, $\langle [A,B,C], \dots\rangle$, and Freudenthal products!).

## 2. Hard Constraints & Verification Gates (Laws 3, 4, R4)

1. **Clean-room, CPU-only pure Python, ZERO Lean builds:** You may read `../opus63_glennie_g8_j3o_global/verify_glennie_global_j3o.py` and `OPUS63_GLENNIE_G8_J3O_REPORT.md` for conventions. Do NOT invoke `lake`, `lean`, or GPU tooling. Do NOT modify files outside this working directory.
2. **Zero bare `assert` statements** anywhere in authored Python files.
3. **Strict Separation of Exact vs Exploratory:**
   - Any numerical optimization / search for MUBs or $G_9$ maxima goes in `explore_j3o_mubs_g9.py` (clearly labeled NON-CERTIFYING exploration).
   - Every claimed theorem, algebraic MUB witness, exact $G_9$ factorization, exact global bound, or algebraic obstruction MUST be certified in `verify_j3o_g9_mubs.py` using **100% stdlib zero-float exact arithmetic** (`int`, `Fraction`, exact number field arithmetic — static AST/token check banning `float`, float literals, true division `/`, `math`/`numpy`/`scipy`, and bare `assert`s!).
4. **Adversarial Mutation Suite (`mutate_j3o_g9_mubs.py`) & `3x R4` Parity (`R4_PARITY.json`):**
   - `>= 35` mathematical core mutations (`100%` killed, `0` survivors, `0` invalid, `0` crashes).
   - `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on both `verify_j3o_g9_mubs.py` and `mutate_j3o_g9_mubs.py`: `RC=0`, empty stderr, byte-identical stdout & JSON.
5. **Sealing & Report:** Seal all scripts, JSON reports, and `OPUS64_J3O_G9_MUBS_REPORT.md` in `SHA256SUMS.txt` (`sha256sum -c` `RC=0`), with honest Law-4 novelty/scope tags (`N0` until prior-art check, exact vs written vs exploratory split).
