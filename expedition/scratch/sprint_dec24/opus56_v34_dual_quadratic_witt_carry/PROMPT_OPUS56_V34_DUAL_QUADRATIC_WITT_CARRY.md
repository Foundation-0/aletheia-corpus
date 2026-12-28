# OPUS56_V34 — Dual Singular-Locus Quadratic-Form Sieve for Witt-Carry Separation vs Universal Collapse (`Init`-Only Lean 4.37.1)

You are building an independent, self-contained, zero-Mathlib (`Init`-only Lean 4.37.1) pure-mathematics research and formalization study for `Foundation-0/math0` (`studies/witt-carry-dual-quadratic-sieve/`), directly extending the exact Witt-carry framework in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v32_witt_carry_vs_border_rank/deliverable/` (you may inspect it read-only; do NOT modify it).

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry`
**Primary deliverable report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/OPUS56_V34_REPORT.md`

---

## Core Mathematical Problem & The Dual Inversion Insight

For a prime `p` and a cancelling tuple `U = ((u_1, v_1, w_1), ..., (u_Δ, v_Δ, w_Δ))` of rank-1 tensors over $\mathbb{F}_p$ ($\sum_s u_s \otimes v_s \otimes w_s = 0 \pmod p$), the Witt arithmetic carry class $[\kappa(U)] \in \mathbb{F}_p^{n_1 \times n_2 \times n_3} / T(U)$ is independent of the integer lifts, and:
- $L_\Delta(p) = \bigcup_U (\kappa(U) + T(U))$ (mod-$p^2$ lifting locus)
- $B_\Delta^{(1)}(p) = \bigcup_U T(U)$ (degree-1 dual-number border rank locus).

Brute-force search up to `3×3×3 Δ=6` (`590,602` multisets over $\mathbb{F}_2$) found ZERO nonzero carry classes — largely because at `3×3×3`, `dim = 27` and each rank-1 term imposes `3+3+3-2 = 7` linear constraints on $T(U)^\perp$, causing $T(U)^\perp = \{0\}$ generically for $\Delta \ge 4$!

### The Dual Singular-Locus Quadratic-Form Sieve (Test ALL $\Delta$ Simultaneously!)
Instead of searching forward over $\Delta$-tuples $U$, **invert the problem**:
1. Fix a dual tensor $\Lambda \in \mathbb{F}_2^{n_1 \times n_2 \times n_3}$ (or order-$k$ tensor $\Lambda \in \mathbb{F}_2^{n_1 \times \dots \times n_k}$).
2. Compute its **singular locus**
   $$\Sigma(\Lambda) = \{ (u, v, w) \in (\mathbb{F}_2^{n_1}\setminus 0) \times (\mathbb{F}_2^{n_2}\setminus 0) \times (\mathbb{F}_2^{n_3}\setminus 0) : \Lambda(\cdot, v, w) = 0,\ \Lambda(u, \cdot, w) = 0,\ \Lambda(u, v, \cdot) = 0 \}.$$
   By definition, for EVERY subset $U \subseteq \Sigma(\Lambda)$, $\Lambda \in T(U)^\perp$ automatically!
3. Index points $a \in \Sigma(\Lambda)$ with indicator variables $x_a \in \mathbb{F}_2$ (choosing $0/1$ integer lifts in $\mathbb{Z}$).
   - The cancelling condition $\sum_a x_a (u_a \otimes v_a \otimes w_a) = 0 \pmod 2$ defines a **linear subspace** $K(\Lambda) = \ker(M_\Lambda) \subseteq \mathbb{F}_2^{|\Sigma(\Lambda)|}$.
   - For any $x \in K(\Lambda)$, the entrywise carry is $\kappa(x)_{i,j,k} = \binom{\sum_a x_a (u_a)_i (v_a)_j (w_a)_k}{2} \pmod 2 = \sum_{a < b} x_a x_b (u_a)_i (u_b)_i (v_a)_j (v_b)_j (w_a)_k (w_b)_k \pmod 2$.
   - Therefore the Witt carry pairing with $\Lambda$ is an **exact quadratic form over $\mathbb{F}_2$** on the linear space $K(\Lambda)$:
     $$Q_\Lambda(x) := \langle \Lambda, \kappa(x) \rangle = \sum_{a < b} Q_{a,b}\, x_a x_b \pmod 2, \qquad Q_{a,b} = \langle \Lambda,\, (u_a \odot u_b) \otimes (v_a \odot v_b) \otimes (w_a \odot w_b) \rangle.$$
   - **Exact $O(m^2)$ Decision Criterion (`m = dim K(Λ)`):** A quadratic form $Q_\Lambda$ over $\mathbb{F}_2$ is identically zero on $K(\Lambda) = \operatorname{span}(b_1, \dots, b_m)$ **if and only if** $Q_\Lambda(b_r) = 0$ for all $r$ AND $Q_\Lambda(b_r \oplus b_s) = 0$ for all $r < s$!
   - Wait: also remember **repeated terms (multisets)**! Adding a repeated pair $(a, a)$ with $0/1$ lifts contributes $u_a \otimes v_a \otimes w_a$ to $\kappa$ (whose pairing with $\Lambda$ is $\Lambda(u_a, v_a, w_a) = 0$ since $a \in \Sigma(\Lambda)$!!). Double-check this! Because $\Lambda(u_a, v_a, w_a) = 0$ on $\Sigma(\Lambda)$ (it's even stronger: $\Lambda(\cdot, v_a, w_a) = 0$), duplicating a term in $U$ changes $\langle \Lambda, \kappa(U) \rangle$ by $0$ (verify algebraically: for $N + 2$, $\binom{N+2}{2} - \binom{N}{2} = 2N + 1 \equiv 1 \pmod 2$, so duplicating $(u_a, v_a, w_a)$ adds $(u_a \otimes v_a \otimes w_a)$ to $\kappa$, and $\langle \Lambda, u_a \otimes v_a \otimes w_a \rangle = 0$!!). Therefore, **subsets without repetition ALREADY cover ALL multisets over $\mathbb{F}_2$!** (Prove this exact **Multiset Reduction Lemma** in Lean too!)

---

## Research Mission (Execute Computation FIRST, Then Formalize the Sharpest Truth in Lean 4.37.1!)

### Phase 1 — Exact Python Exploration via the Dual Quadratic-Form Sieve (Fast, Exact, Stdlib-Only)
Write an exact Python stdlib script (`src/dual_sieve.py`, zero floats, zero bare `assert`s) that runs the $Q_\Lambda|_{K(\Lambda)}$ test systematically across:
1. **Order-3 tensors over $\mathbb{F}_2$:**
   - Exhaustive / representative orbits for `2×2×2`, `2×2×3`, `2×3×3`, `3×3×3` (confirming $Q_\Lambda|_{K} \equiv 0$ or finding a hit!).
   - **`4×4×4` (and `3×4×4`, `4×4×5`, `5×5×5`)**: test structured high-singular-locus dual tensors $\Lambda$ (sparse tensors, rank-2/3/4 tensors, skew-like / incidence / Cayley / Fano / block-structured / random low-weight and dense tensors — e.g. thousands of $\Lambda$'s!). For each $\Lambda$, compute $\Sigma(\Lambda)$, basis of $K(\Lambda)$, and check $Q_\Lambda(b_r)$ and $Q_\Lambda(b_r \oplus b_s)$ in milliseconds!
2. **Order-4 tensors over $\mathbb{F}_2$ (`2×2×2×2`, `2×2×2×3`, `2×2×3×3`, `3×3×3×3`):**
   - Exact same sieve on 4-tensors! Notice `2×2×2×2` has `dim = 16`, only `3^4 = 81` projective points `(u,v,w,z)`, so $\Sigma(\Lambda)$ and $K(\Lambda)$ take microseconds per $\Lambda$!
   - **CRITICAL CHECK:** Does order-4 (`2×2×2×2`) ALREADY separate $[\kappa(U)] \neq 0$, OR does order-3 (`4×4×4`) ALREADY separate?!
3. **Odd prime $p = 3$ check:** Test `2×2×2`, `2×2×3`, `3×3×3`, and `2×2×2×2` over $\mathbb{F}_3$ via the dual singular locus $\Sigma(\Lambda)$ and small kernel vectors $x \in K(\Lambda)$ (evaluating exact integer carry $\kappa(x) = (\sum \tilde{x}_a \tilde{t}_a)/3 \pmod 3$ paired with $\Lambda$)!

### Phase 2 — Branch According to What Phase 1 Discovers (BOTH Branches Are Major Publishable Theorems!)

- **BRANCH 1 (IF ANY NONZERO WITT-CARRY WITNESS `(U, Λ)` IS FOUND — AT ORDER 3 OR ORDER 4 OR `p = 3`!):**
  1. **Minimize the witness** (`Δ` minimal, dimensions `(n_1, ..., n_d)` minimal, prime `p` minimal) by searching subsets / coordinate projections / basis changes!
  2. **Check BOTH Fiberwise (`Question 1`) AND Global (`Question 2`) Separation:**
     - Fiberwise: machine-prove in `Init`-only Lean 4.37.1 that $U$ is cancelling ($\sum u_s \otimes \dots \equiv 0 \pmod p$), $\Lambda \in T(U)^\perp$, and $\langle \Lambda, \kappa(U) \rangle \not\equiv 0 \pmod p$ — **CERTIFYING $[\kappa(U)] \neq 0$ FOR THE FIRST TIME!**
     - Global: check whether the explicit tensor $E = \kappa(U) \in L_\Delta(p)$ (or some $E' \in \kappa(U) + T(U)$) actually lies **OUTSIDE** $B_\Delta^{(1)}(p)$ (i.e. $L_\Delta(p) \neq B_\Delta^{(1)}(p)$ globally!), OR whether every point of $\kappa(U) + T(U)$ is absorbed by some *different* cancelling tuple's tangent fiber $T(U')$! Report the exact global status honestly (and prove it in Lean if computationally/algebraically tractable!).
  3. **Also prove the exact positive boundary theorems in Lean 4.37.1:**
     - **Order-2 Universal Collapse Theorem:** For EVERY matrix shape $n_1 \times n_2$, EVERY prime $p$, and EVERY $\Delta$, $[\kappa(U)] = 0$ universally (hence $L_\Delta^{(2)}(p) = B_\Delta^{(1,2)}(p)$ for ALL matrices!).
     - **Dual Quadratic-Form Soundness & Multiset Reduction Theorem** over $\mathbb{F}_2$ (proving $Q_\Lambda(x) = \langle \Lambda, \kappa(x) \rangle$ on $K(\Lambda)$ and proving that repeating a point in $\Sigma(\Lambda)$ adds $0$ to the pairing!).
     - **Exact `Δ = 2` (and `Δ = 3` if time permits) Universal Carry-Triviality Theorem** for order-3 tensors in arbitrary dimensions (closing the gap noted in `V32`!).

- **BRANCH 2 (IF ZERO SEPARATIONS APPEAR EVEN ACROSS `4×4×4`, `5×5×5`, AND `2×2×2×2`!):**
  1. **Diagnose WHY $Q_\Lambda|_{K(\Lambda)} \equiv 0$ algebraically!** Check whether $Q_\Lambda(x)$ is an algebraic identity on $K(\Lambda)$ — WAIT: check whether the **symmetric bilinear polarization** $B_\Lambda(x, y) = Q_\Lambda(x \oplus y) \oplus Q_\Lambda(x) \oplus Q_\Lambda(y)$ vanishes identically on $K(\Lambda)$ or ONLY $Q_\Lambda$ itself! Investigate the exact algebraic obstruction (is there a universal proof for ALL order-3 tensors, or does separation live at a specific higher dimension/order? Try constructing a symbolic/adversarial counterexample directly by solving the algebraic constraints on $\Lambda$ and $U$!).
  2. **Prove in `Init`-only Lean 4.37.1:**
     - **Order-2 Universal Collapse Theorem** (ALL primes $p$, ALL $\Delta$, ALL matrix shapes $n_1 \times n_2$): `matrix_witt_carry_trivial` & `matrix_reach_iff_border`!
     - **Order-3 `Δ = 2` AND `Δ = 3` Universal Witt-Carry Triviality Theorems** for ALL primes $p$ and ALL shapes $(n_1, n_2, n_3)$ (closing the exact open gap from `V32` — proving $L_2(p) = B_2^{(1)}(p)$ and $L_3(p) = B_3^{(1)}(p)$ universally in Lean!).
     - **Dual Quadratic-Form Reduction Theorem & Multiset Reduction Lemma** over $\mathbb{F}_2$ (exact Lean formalization of $Q_\Lambda(x) = \langle \Lambda, \kappa(x) \rangle$, the $O(m^2)$ basis-vanishing biconditional, and the multiset invariance $\langle \Lambda, \kappa(U \cup \{a, a\}) \rangle = \langle \Lambda, \kappa(U) \rangle$).
     - **Full Exact Sieve Receipt** across `2×2×2..5×5×5` (order 3) and `2×2×2×2..3×3×3×3` (order 4) + `p = 3`!

---

## Hard Engineering & Verification Constraints (ZERO EXCEPTIONS)
1. **Pure `Init`-only Lean 4.37.1** (`lean-toolchain` = `leanprover/lean4:v4.37.1`, `packages = []`, ZERO Mathlib).
2. **ZERO** `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`; every theorem axiom set `⊆ {propext, Classical.choice, Quot.sound}`.
3. Verify BOTH `lake build --wfail` (exit 0, zero warnings) AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v WittCarryDualSieve` (exit 0), plus full `#print axioms` check on every declared theorem.
4. **Independent Python stdlib verifier** (`deliverable/src/verify.py`, 0 floats, 0 bare `assert`s) running byte-identically under `-I -B`, `-I -O -B`, and `-I -B -W error`.
5. **Packaging & Hygiene:**
   - Put final PR-ready study inside `deliverable/` (with study-local `.gitignore`, NO `.lake/`, NO `__pycache__/`, NO binaries, `SHA256SUMS` 100% OK covering every file except `SHA256SUMS` itself).
   - Zero internal IDs (`OPUS56`, `V34`, `V32`, `V31`, `V29`, `LPI-`, `SOP-`, `AUDIT-`, `EXP-Q`, `CS-`, `#45xx`), zero `/home/` paths, zero agent/vendor names, zero em dashes (`—`) inside `deliverable/`.
   - Verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` -> `0/0` PASS!
   - Write executive summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/OPUS56_V34_REPORT.md`.
