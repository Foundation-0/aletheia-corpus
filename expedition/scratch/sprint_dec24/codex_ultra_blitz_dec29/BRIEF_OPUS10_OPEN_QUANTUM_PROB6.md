ALETHEIA-SCOPE: pure-lean

# Frontier Quantum Information & Representation Theory Strike: First Machine-Checked Proof of Open Quantum Problem #6 (Non-Monomial Nice Error Basis, `google-deepmind/formal-conjectures#11887`) in Exact Arithmetic + Pure-`Init` Lean 4.37.1

## Mission
Construct an **explicit, exact, zero-float counterexample** proving that **not every nice unitary error basis is unitarily equivalent to a monomial basis** (and hence not shift-and-multiply), settling BOTH `sorry` theorems of `google-deepmind/formal-conjectures#11887` (`FormalConjectures/OpenQuantumProblems/6.lean`, Klappenecker–Rötteler 2003 / Open Quantum Problem #6), and formally certify **the entire proof end-to-end in pure-`Init` Lean 4.37.1 (`lake build` + `leanchecker --fresh RC=0`, zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`)**!

## Exact Mathematical Definitions (Matching `FormalConjectures/OpenQuantumProblems/6.lean`)
For a finite dimension $d > 0$ and a finite index group $G$ of order $|G| = d^2$:
1. **Unitary Error Basis (`IsUnitaryErrorBasis`):** A map $U : G \to U(d)$ (unitary $d \times d$ complex matrices) such that:
   $$\mathrm{Tr}(U_g^\dagger U_h) = \begin{cases} d & g = h, \\ 0 & g \neq h. \end{cases}$$
2. **Nice Error Basis (`IsNiceErrorBasis`):** $U$ is a unitary error basis with $U_1 = I_d$ and for all $g, h \in G$, there exists a unit-modulus scalar $\omega(g, h) \in \mathbb{C}$ ($|\omega(g, h)| = 1$) such that:
   $$U_g U_h = \omega(g, h) \, U_{gh}.$$
3. **Monomial Basis (`IsMonomialBasis`):** There exists a unitary matrix $V \in U(d)$ such that for every $g \in G$, the matrix $V U_g V^\dagger$ is a **monomial matrix** (generalized permutation matrix: every row and every column has exactly one nonzero entry).
4. **Shift-and-Multiply Basis:** Every shift-and-multiply basis is automatically a monomial basis (so $\neg \mathrm{IsMonomialBasis}(U) \implies \neg \mathrm{IsShiftAndMultiplyBasis}(U)$).

## Clean Elementary Proof Architecture (Zero Heavy Representation Theory Needed!)
1. **Find the Smallest / Cleanest Exact Non-Monomial Nice Error Basis $U : G \to U(d)$:**
   - Recall Klappenecker–Rötteler (2003, *On the Monomiality of Nice Error Bases*, `arXiv:quant-ph/0301078` / IEEE Trans. IT 2005):
     - For all $d \le 11$ (except $d=6$ where no nice error basis exists? Verify honestly!), every nice error basis is monomial — wait: check the exact minimal dimension! Klappenecker–Rötteler constructed an explicit non-monomial nice error basis at **$d = 12$** (`|G| = 144`) or **$d = 16$** (`|G| = 256`) or **$d = 24$** (`|G| = 576`).
     - Specifically, check the exact small groups of central type of order $144 = 12^2$ (e.g., `SmallGroup(144, ...)` / `SL(2,3)`-related or `A_4`-related extensions) or order $256 = 16^2$ or $64 = 8^2$ or $36 = 6^2$!
     - **WAIT — CHECK `d = 12` FIRST:** Remember `SL(2,3)` has order 24 (central extension of `A_4`, order 12) and has an irreducible 2D representation over $\mathbb{Q}(\zeta_3, i)$ or $\mathbb{Q}(\sqrt{-1}, \sqrt{3})$ — wait: `2D` is primitive (non-monomial over $\mathrm{SL}(2,3)$)! Taking the tensor product or central-type group of order $144 = 12^2$ (or checking `SmallGroup` in GAP/Python) gives a **completely explicit $12 \times 12$ (or smallest possible $d \times d$) unitary matrix representation** with entries in a small exact cyclotomic / quadratic field (e.g. $\mathbb{Q}(i, \sqrt{2}, \sqrt{3})$ or $\mathbb{Q}(\zeta_{12})$ or $\mathbb{Q}(\zeta_{24})$ or $\mathbb{Q}(\zeta_8)$)!
     - **IMPORTANT:** Check if GAP is installed on the machine (`which gap`) or construct $G$ and $U$ directly in exact Python (`int`, `fractions.Fraction`, exact cyclotomic arithmetic)! Verify EVERY axiom by direct exact computation!
2. **Prove the Elementary Monomiality Obstruction Lemma (Pure Linear Algebra — 100% Formalizable in Pure `Init`!):**
   Let $U : G \to U(d)$ be a nice error basis over an exact subfield $K \subset \mathbb{C}$ (closed under complex conjugation with positive-definite Hermitian inner product, e.g., $K = \mathbb{Q}(\zeta_m)$ or $\mathbb{Q}(i, \sqrt{2}, \sqrt{3})$).
   Prove cleanly:
   - **Lemma 1 (Irreducibility / No Proper Invariant Coordinate Subset):** Because $\{U_g : g \in G\}$ has $|G| = d^2$ trace-orthogonal matrices in $M_d(\mathbb{C})$ ($\mathrm{Tr}(U_g^\dagger U_h) = d \delta_{gh}$), $\{U_g\}$ is a basis of $M_d(\mathbb{C})$. Hence if $V U_g V^\dagger$ is monomial for every $g \in G$, the induced permutation action $\pi : G \to S_d$ on the $d$ coordinate lines MUST be **transitive** (otherwise an orbit $O \subsetneq \{1,\dots,d\}$ defines a block-zero projection $P_O$ commuting with all $V U_g V^\dagger$, contradicting that $\{V U_g V^\dagger\}$ spans $M_d(\mathbb{C})$ — explicitly, the elementary matrix $E_{ij}$ with $i \in O, j \notin O$ would be trace-orthogonal to every $V U_g V^\dagger$, impossible!).
   - **Lemma 2 (Stabilizer Order $d$ & Trivial Restricted 2-Cocycle):** By Orbit-Stabilizer, $H := \mathrm{Stab}_G(1) \le G$ has order $|H| = |G|/d = d$. For every $h \in H$, $(V U_h V^\dagger) e_1 = \chi(h) e_1$ for a nonzero scalar $\chi(h) \in \mathbb{C}^\times$ ($|\chi(h)| = 1$). Therefore, for ALL $h_1, h_2 \in H$:
     $$\omega(h_1, h_2) \, \chi(h_1 h_2) = \chi(h_1) \chi(h_2).$$
     This immediately implies **TWO elementary, completely checkable necessary conditions on $H$**:
     - **(C1 — Commutator-Factor Obstruction):** For every commuting pair $h_1, h_2 \in H$ ($h_1 h_2 = h_2 h_1$), $\omega(h_1, h_2) = \omega(h_2, h_1)$ (equivalently $U_{h_1} U_{h_2} = U_{h_2} U_{h_1}$!).
     - **(C2 — Coboundary / Cycle-Product Obstruction):** For EVERY closed relation / word product $h_1 h_2 \cdots h_r = 1$ in $H$ where each generator appears with net exponent $0$ in the abelianization $H/[H,H]$ (in particular, for every commutator $h_1 h_2 h_1^{-1} h_2^{-1}$ or every element of $[H,H]$, or every cyclic power $h^k = 1$ in $H$ paired with another relation), the projective factor product $\prod \omega$ is uniquely forced — even simpler: if we look at the exact **commutator / projective-character equations** on $H$ (or the **even stronger** necessary condition that the subgroup $H$ must admit a **1-dimensional projective representation $\chi : H \to \mathbb{C}^\times$ with cocycle $\omega|_{H \times H}$**, which fails whenever either:
       - $G$ has **NO subgroup $H$ of order $d$** at all, OR
       - every subgroup $H \le G$ of order $d$ has a commuting pair $(h_1, h_2)$ with $\omega(h_1, h_2) \neq \omega(h_2, h_1)$, OR
       - every subgroup $H \le G$ of order $d$ has an explicit **cycle-obstruction witness** in $H$ — e.g., a pair of expressions for the same product in $H^{\mathrm{ab}}$ whose $\omega$-scalars differ, proving NO function $\chi : H \to \mathbb{C}^\times$ can satisfy $\chi(h_1)\chi(h_2) = \omega(h_1, h_2) \chi(h_1 h_2)$!!)!
   - **WAIT — CHECK THIS SUPER-CLEAN NECESSARY CONDITION (C3 — ZERO COMPLEX ANALYSIS!):**
     Notice that $\chi(h_1)\chi(h_2) = \omega(h_1, h_2)\chi(h_1 h_2)$ implies that on any tuple $(a_1, \dots, a_m)$ of elements of $H$, multiplying the $m$ equations along ANY formal identity where the multiset of factors cancels (for instance, **commutators** $[h_1, h_2] = h_1 h_2 h_1^{-1} h_2^{-1}$ give $\chi([h_1, h_2])$ as a FIXED explicit scalar $\alpha(h_1, h_2) \in K^\times$ independent of $\chi$!!):
     - Specifically, from $\chi(x)\chi(y) = \omega(x,y)\chi(xy)$, if $z = x y x^{-1} y^{-1} \in [H,H]$, then **$\chi(z)$ is UNIQUELY DETERMINED by $\omega$ alone** (independent of $\chi$!)!
     - If ANY commutator $z \in [H,H]$ has two representations giving different forced values of $\chi(z)$, OR if a commutator $z$ has order $r$ in $H$ and the forced $\chi(z)$ violates $\chi(z)^r = \prod_{j=1}^{r-1} \omega(z, z^j) \cdot \chi(1)$ (note $\chi(1) = \omega(1,1) = 1$!!), **THAT IMMEDIATELY PROVES NO SUCH $\chi : H \to \mathbb{C}^\times$ EXISTS, WITH A 3-LINE ALGEBRAIC WITNESS IN $K^\times$!!**
     - **THAT WORKS EVEN WHEN $\mathbb{C}$ IS ABSTRACT!** You don't need ANY Mathlib `Complex` library — you prove the theorem for **ANY field $F$ with conjugation (an abstract `StarField` with positive-definite Hermitian trace $\mathrm{Tr}(A^\dagger A) = 0 \implies A = 0$, satisfied by $\mathbb{C}$!)** AND verify the concrete counterexample in an exact subring $K \hookrightarrow F$ (e.g. $\mathbb{Q}(\zeta_m)$)!

## CRITICAL HOST & LEAN SAFETY RULES (MUST OBEY)
1. **CPU ONLY:** `CUDA_VISIBLE_DEVICES=""` is set.
2. **NEVER run `leanchecker --help` or `leanchecker --version`!** Lean 4.37.1 hangs indefinitely and leaks 10–16 GiB RAM on `--help`/`--version`. Always run `timeout 300 $HOME/.local/bin/leanchecker --fresh <ModuleName>` directly!
3. **Host Guard (`K-06`):** Before running `lake build` or `leanchecker --fresh`, verify `MemAvailable >= 12 GiB` and GPU memory `< 200 MiB`, and serialize with `flock "$HOME/.cache/aletheia-pools/lean.lock"`.

## Deliverables (All inside `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus10_open_quantum_prob6`)
1. **Exact Counterexample Construction & Independent Zero-Float Verifier (`verify_nonmonomial_neb.py`):**
   - Pure Python stdlib only (`int`, `fractions.Fraction`, `json`, `hashlib`), ZERO floats, ZERO bare `assert`s (`require()` raising `RuntimeError`).
   - Exhaustively verifies:
     (a) Group axioms for $G$ (`|G| = d^2`),
     (b) Exact entries of all $d^2$ matrices $U_g$ in exact cyclotomic/algebraic number ring $K$,
     (c) Exact unitarity $U_g^\dagger U_g = I_d$, $U_1 = I_d$,
     (d) Exact Hilbert-Schmidt orthogonality $\mathrm{Tr}(U_g^\dagger U_h) = d \delta_{gh}$ for all $g, h \in G$,
     (e) Exact projective multiplication $U_g U_h = \omega(g, h) U_{gh}$ with $|\omega(g, h)|^2 = 1$ for all $g, h \in G$,
     (f) Exhaustive enumeration of ALL subgroups $H \le G$ of order $d$ (or direct structural proof), AND for EVERY single order-$d$ subgroup $H$, an explicit short algebraic obstruction certificate proving no $\chi : H \to F^\times$ satisfies $\chi(h_1)\chi(h_2) = \omega(h_1,h_2)\chi(h_1 h_2)$ (proving $\neg \mathrm{IsMonomialBasis}(U)$ and $\neg \mathrm{IsShiftAndMultiplyBasis}(U)$!),
     (g) Adversarial mutation test confirming a known monomial nice error basis (e.g., Pauli / Weyl-Heisenberg basis) PASSES monomiality and tampered $U_g$ / cocycles are REJECTED!
   - Pass **3× R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with byte-identical deterministic SHA-256!
2. **Pure-`Init` Lean 4.37.1 Formal Proof (`lean/`):**
   - Pinned `lean-toolchain` (`leanprover/lean4:v4.37.1`), `lakefile.toml`, pure `import Init` ONLY (zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`, zero `unsafe`/`partial`).
   - Proves BOTH:
     - The general abstract theorem (`nice_monomial_implies_trivial_cocycle_subgroup`): for ANY field with conjugation $F$ with $\mathrm{char}(F) = 0$ (or `d ≠ 0` in `F`) and positive-definite Hermitian trace (satisfied by $\mathbb{C}$), if $U : G \to U_d(F)$ is a nice error basis and is unitarily equivalent to a monomial basis over $F$, then there exists a subgroup $H \le G$ of order $d$ and a map $\chi : H \to F^\times$ with $\forall h_1 h_2 \in H, \chi(h_1)\chi(h_2) = \omega(h_1, h_2) \chi(h_1 h_2)$.
     - The concrete certified counterexample (`exists_non_monomial_nice_error_basis` AND `not_every_nice_error_basis_shift_and_multiply`): instantiates $G, d, U, \omega$ over the exact cyclotomic/algebraic ring $K$ embedded into any such $F$ containing the required root(s) of unity (e.g., $\mathbb{C}$!), kernel-verifies all group/unitarity/orthogonality/cocycle axioms AND kernel-verifies the exhaustive subgroup obstruction across ALL order-$d$ subgroups of $G$!
   - Pass `lake build` (`RC=0`), `timeout 300 $HOME/.local/bin/leanchecker --fresh <MainModule>` (`RC=0`), and `#print axioms` (standard axioms only!).
3. **Honest Report (`OPUS10_OPEN_QUANTUM_PROB6_REPORT.md`):**
   - Full mathematical exposition, exact group ID & dimension $d$, prior-art attribution (Klappenecker–Rötteler 2003/2005, `FormalConjectures/OpenQuantumProblems/6.lean`, honest `N0` math / `N1` first machine-checked formalization & explicit algebraic obstruction certificates!), 3× R4 SHA-256, `lake build` + `leanchecker --fresh` receipts, `#print axioms`, `SHA256SUMS`, and mapping to `google-deepmind/formal-conjectures#11887`.
   - Do **NOT** push to GitHub yourself (a dedicated shipper will handle `apros` and PR staging).
