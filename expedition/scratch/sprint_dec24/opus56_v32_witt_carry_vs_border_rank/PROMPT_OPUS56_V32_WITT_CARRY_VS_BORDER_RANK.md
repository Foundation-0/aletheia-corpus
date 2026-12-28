# Pure-Math Frontier Strike: Exact Comparison of Mod-`p²` Tensor Lifting (`W_2(𝔽_p)`) vs Degree-1 Border Rank (`𝔽_p[ε]/(ε²)`) — The Witt-Carry Cohomology Theorem (`WittCarryBorderRank`, `Init`-Only Lean 4.37.1)

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v32_witt_carry_vs_border_rank`
**Domain:** Pure multilinear algebra, Witt vectors / arithmetic degeneration vs equicharacteristic border rank, finite-field algebraic geometry, and `Init`-only Lean 4.37.1 (`packages = []`, zero Mathlib).

### Mathematical Context (Prior Verified Lean Libraries — Read-Only!)
You may inspect our prior verified `Init`-only Lean 4.37.1 libraries read-only:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v28_prime_p_and_grassmann_mu3/deliverable/lean/` (`PrimeModP2Lifting`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/deliverable/lean/` (`Delta2SegreTangent`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v31_delta3_mod_p2_obstruction/deliverable/lean/` (`Delta3Lifting`: proved `L_3(p) = σ_3 ∪ (Tan + σ_1) ∪ C_1 ∪ C_2 ∪ C_3`, `ALG = F[x,y]/(x,y)^2 ∈ C_3 \ (σ_3 ∪ B)`, Strassen adjugate commutator obstruction `K(E) = 0` on `L_3(p)` catching `STR`)

### The Deep Frontier Question
Fix a prime $p$ and dimensions $(n_1, n_2, n_3)$, and fix an integer budget $\Delta \ge 1$. Compare TWO fundamental loci of 3-tensors $E \in \mathbb{F}_p^{n_1 \times n_2 \times n_3}$:

1. **Mod-$p^2$ Unrestricted Lift Locus $\mathcal{L}_\Delta(p)$ (mixed-characteristic / Witt-vector degeneration over $\mathbb{Z}/p^2\mathbb{Z} = W_2(\mathbb{F}_p)$):**
   $E \in \mathcal{L}_\Delta(p)$ iff there exist integer vectors $a_s \in \mathbb{Z}^{n_1}, b_s \in \mathbb{Z}^{n_2}, c_s \in \mathbb{Z}^{n_3}$ ($s = 1, \dots, \Delta$) such that
   $$\sum_{s=1}^\Delta a_s \otimes b_s \otimes c_s \equiv p \cdot \tilde{E} \pmod{p^2}.$$
2. **Degree-1 Border Rank Locus $\mathcal{B}_\Delta^{(1)}(\mathbb{F}_p)$ (equicharacteristic degeneration over dual numbers $\mathbb{F}_p[\varepsilon]/(\varepsilon^2)$):**
   $E \in \mathcal{B}_\Delta^{(1)}(\mathbb{F}_p)$ iff there exist $u_s, a'_s \in \mathbb{F}_p^{n_1}$, $v_s, b'_s \in \mathbb{F}_p^{n_2}$, $w_s, c'_s \in \mathbb{F}_p^{n_3}$ ($s = 1, \dots, \Delta$) such that over $\mathbb{F}_p[\varepsilon]/(\varepsilon^2)$:
   $$\sum_{s=1}^\Delta (u_s + \varepsilon a'_s) \otimes (v_s + \varepsilon b'_s) \otimes (w_s + \varepsilon c'_s) = \varepsilon \cdot E,$$
   i.e., $\sum_{s=1}^\Delta u_s \otimes v_s \otimes w_s = 0$ in $\mathbb{F}_p$ AND $E = \sum_{s=1}^\Delta (a'_s \otimes v_s \otimes w_s + u_s \otimes b'_s \otimes w_s + u_s \otimes v_s \otimes c'_s)$.

### Observe the Exact Algebraic Difference (The Witt-Carry Class $\kappa$)
For any mod-$p$ cancelling $\Delta$-tuple $U = \{(u_s, v_s, w_s)\}_{s=1}^\Delta$ with $\sum_{s=1}^\Delta u_s \otimes v_s \otimes w_s = 0$ over $\mathbb{F}_p$:
- Lifting each vector arbitrarily to $\{0, \dots, p-1\}$ gives an integer sum divisible by $p$, hence a **Witt arithmetic carry tensor**
  $$\kappa(U) := \frac{1}{p}\!\left(\sum_{s=1}^\Delta \tilde{u}_s \otimes \tilde{v}_s \otimes \tilde{w}_s\right) \bmod p \;\in\; \mathbb{F}_p^{n_1 \times n_2 \times n_3}.$$
- Varying the $p$-parts $(a'_s, b'_s, c'_s)$ sweeps out the **tangent subspace** $T(U) = \{\sum_s (a'_s \otimes v_s \otimes w_s + u_s \otimes b'_s \otimes w_s + u_s \otimes v_s \otimes c'_s)\}$.
- Therefore:
  - Over $\mathbb{F}_p[\varepsilon]/(\varepsilon^2)$, the fiber over $U$ is the linear subspace **$T(U)$**.
  - Over $\mathbb{Z}/p^2\mathbb{Z}$, the fiber over $U$ is the affine coset **$\kappa(U) + T(U)$**, well-defined as a cohomology class $[\kappa(U)] \in \mathbb{F}_p^{n_1 \times n_2 \times n_3} / T(U)$!

### Core Scientific Objectives (Total Honesty — Prove Whichever Side Is True!)
1. **Determine Exact Equality vs Separation Between $\mathcal{L}_\Delta(p)$ and $\mathcal{B}_\Delta^{(1)}(\mathbb{F}_p)$:**
   - **Small $\Delta \in \{1, 2, 3\}$:** Prove cleanly in Lean that $[\kappa(U)] = 0$ for EVERY cancelling $\Delta$-tuple with $\Delta \le 3$ and every prime $p$, hence **$\mathcal{L}_\Delta(p) = \mathcal{B}_\Delta^{(1)}(\mathbb{F}_p)$ for $\Delta = 1, 2, 3$ and ALL primes $p$!** (Note: check carefully whether `σ_3` / `p`-divisible terms also lie in $\mathcal{B}_3^{(1)}(\mathbb{F}_p)$ by setting $u_s = 0, a'_s \neq 0$ — YES! Wait: over $\mathbb{F}_p[\varepsilon]/(\varepsilon^2)$, $(0 + \varepsilon a') \otimes v \otimes w = \varepsilon (a' \otimes v \otimes w)$! Check every detail!)
   - **CRITICAL QUESTION ($\Delta \ge 4$):** Does $[\kappa(U)]$ EVER become nonzero (i.e. $\kappa(U) \notin T(U)$) for some prime $p$ and some cancelling $\Delta$-tuple $U$ ($\Delta = 4, 5, 6, \dots$)?
     - **First:** Test $\kappa(U) \in T(U)$ computationally for $\Delta = 4, 5, 6, 7, 8$ over $p = 2, 3, 5$ (for tensors of sizes $2\times 2\times 2$, $2\times 2\times 3$, $2\times 3\times 3$, $3\times 3\times 3$, $2\times 2\times 2\times \dots$)!
     - **WAIT A SECOND — THINK CAREFULLY ABOUT TWO DISTINCT QUESTIONS:**
       - **Question 1 (Fiberwise Separation):** Does there exist a cancelling $\Delta$-tuple $U$ with $\kappa(U) \notin T(U)$ (nonzero carry cohomology class $[\kappa(U)] \neq 0$)?
       - **Question 2 (Global Locus Separation):** Even if some $U$ has $\kappa(U) \notin T(U)$, does the global union $\mathcal{L}_\Delta(p) = \bigcup_U (\kappa(U) + T(U))$ STRICTLY DIFFER from $\mathcal{B}_\Delta^{(1)}(\mathbb{F}_p) = \bigcup_U T(U)$ — i.e., is there an explicit tensor $E$ in $\mathcal{L}_\Delta(p) \setminus \mathcal{B}_\Delta^{(1)}(\mathbb{F}_p)$ OR in $\mathcal{B}_\Delta^{(1)}(\mathbb{F}_p) \setminus \mathcal{L}_\Delta(p)$?!
     - **Check a concrete candidate for $p = 2$!** Over $\mathbb{F}_2$, the integer sum of $0/1$ entries is divisible by $2$, and $\kappa(U)_{ijk} = \lfloor \frac{1}{2}\#\{s : u_{s,i} v_{s,j} w_{s,k} = 1\}\rfloor \bmod 2$ — literally the **second elementary symmetric polynomial $e_2(x_1, \dots, x_\Delta)$ of the binary rank-1 tensors $x_s = u_s \otimes v_s \otimes w_s$ evaluated entrywise**!!
       WAIT A SECOND!! For $\Delta = 4$ over $\mathbb{F}_2$, if $x_1 + x_2 + x_3 + x_4 = 0$ over $\mathbb{F}_2$, then entrywise either $0$, $2$, or $4$ of the $x_s$ are $1$:
       - $0$ ones $\implies \kappa = 0$
       - $2$ ones $\implies \kappa = 1$
       - $4$ ones $\implies \kappa = 0$ (since $4/2 = 2 \equiv 0 \pmod 2$!!)
       So for $\Delta = 4$ over $\mathbb{F}_2$, $\kappa(U)_{ijk} = 1$ iff **EXACTLY 2** of $x_1, x_2, x_3, x_4$ equal $1$ at $(i,j,k)$, i.e. $\kappa(U) = e_2(x_1, x_2, x_3, x_4) \bmod 2$!
       - **Check `k = 4` vs `k = 5` vs `k = 6` with BOTH `p = 2` AND `p = 3`!**
       - Can $\kappa(U)$ escape $T(U)$? And if so, what is the **EXACT minimal $(\Delta, p, n_1, n_2, n_3)$** where:
         (a) $[\kappa(U)] \neq 0$ (fiberwise Witt-carry obstruction), AND
         (b) $\mathcal{L}_\Delta(p) \neq \mathcal{B}_\Delta^{(1)}(\mathbb{F}_p)$ (global locus separation, OR prove $\mathcal{L}_\Delta(p) = \mathcal{B}_\Delta^{(1)}(\mathbb{F}_p)$ globally if every $\kappa(U)$ is absorbed by another cancelling tuple $U'$ or always lies in $T(U)$!)?
2. **Bonus Orthogonal Connection (If Time Permits After Core Theorem):**
   - Look at `V31`'s open question on `2×3×3` over $\mathbb{F}_2$ (`57,456` excluded tensors with $\mu \le (2,3,3)$ that Strassen's commutator cannot detect): does an exact finite-field **pencil/Kronecker or slice-rank invariant** characterize $\mathcal{L}_3(2) = \mathcal{B}_3^{(1)}(\mathbb{F}_2)$ on $2 \times 3 \times 3$, OR does the exact $\Delta$-threshold theorem for $\mathcal{L}_\Delta(p)$ vs $\mathcal{B}_\Delta^{(1)}(\mathbb{F}_p)$ already yield a sharp, complete paper-grade theorem? Prioritize depth & completeness of the **Witt-Carry vs Border-Rank Theorem** first!
3. **Formal Verification in `Init`-Only Lean 4.37.1 (`deliverable/lean/WittCarryBorderRank/`):**
   - Strictly `leanprover/lean4:v4.37.1`, `packages = []`, ZERO Mathlib, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
   - Prove cleanly:
     - Formal definitions of `ReachModP2 p Δ E` ($\mathcal{L}_\Delta(p)$), `BorderRank1 p Δ E` ($\mathcal{B}_\Delta^{(1)}(\mathbb{F}_p)$), tangent space `TanFiber`, and well-definedness of the Witt-carry affine coset (`witt_carry_coset_well_defined`: lifting a cancelling tuple shifts $\kappa$ ONLY within `TanFiber`!).
     - Exact equality theorem `reachModP2_iff_borderRank1_le3`: $\mathcal{L}_\Delta(p) = \mathcal{B}_\Delta^{(1)}(\mathbb{F}_p)$ for $\Delta \in \{1, 2, 3\}$ and ALL primes $p$ (and arbitrary dimensions)!
     - **THE MAIN THEOREM (whichever direction holds!):**
       - **If fiberwise and/or global separation holds:** Formalize the exact explicit minimal witness tuple $U_*$ (and tensor $E_*$ if global separation holds!) AND prove in Lean: (i) $\sum U_* \equiv 0 \pmod p$, (ii) $\kappa(U_*) \notin T(U_*)$ (nonzero Witt-carry cohomology class!), AND (iii) global separation $E_* \in \mathcal{L}_\Delta(p) \setminus \mathcal{B}_\Delta^{(1)}(\mathbb{F}_p)$ (or vice versa) if global separation holds — PLUS characterize the exact flattening-rank / algebraic invariant separating them!
       - **If $[\kappa(U)] = 0$ ALWAYS (or global equality holds for ALL $\Delta$):** Prove the universal theorem for ALL $\Delta$ and ALL primes $p$ in Lean!
     - `PrintAxioms.lean` confirming EVERY headline theorem depends ONLY on a subset of `{propext, Classical.choice, Quot.sound}` (or `[]`).
     - Run `lake build --wfail` AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v WittCarryBorderRank` -> BOTH exit 0!
4. **Independent Zero-Shared-Code Python Verifier (`deliverable/src/`):**
   - Zero bare `assert`s (AST check), stdlib-only, identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`.
   - Independently verify every fiberwise / global witness, carry formula, and finite-field census!
5. **Clean PR-Ready Packaging (`deliverable/`) & Final Report:**
   - Remove `.lake/`, `__pycache__/`, binaries; include `deliverable/.gitignore` (`lean/.lake/`, `__pycache__/`).
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, write `deliverable/README.md` with zero em dashes, zero internal IDs (`OPUS56`, `V32`, `V31`, `V29`, `V28`, `LPI-`, `SOP-`, `AUDIT-`, `#45xx`), zero `/home/` paths, zero agent/vendor names; verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` passes `0/0`!
   - Generate `deliverable/SHA256SUMS` and verify `sha256sum -c SHA256SUMS` = 100% OK!
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v32_witt_carry_vs_border_rank/OPUS56_V32_REPORT.md` summarizing every proved Lean theorem, exact fiberwise & global verdict for $\mathcal{L}_\Delta(p)$ vs $\mathcal{B}_\Delta^{(1)}(\mathbb{F}_p)$, minimal $(\Delta, p, n_1, n_2, n_3)$ witness or universal proof, axiom check, `leanchecker --fresh` exit code, and `SHA256SUMS` hash.

### Pacing Discipline
40-minute timeout (`2400s`). Phase 1: Python discovery & exact mathematical test of $\kappa(U) \in T(U)$ and global separation for $\Delta = 4, 5, 6, 7, 8$ (`~6 min`). Phase 2: `Init`-only Lean 4.37.1 formalization + `lake build --wfail` + `leanchecker --fresh` (`~22 min`). Phase 3: independent verifier + clean `deliverable/` + `OPUS56_V32_REPORT.md` (`~8 min`). Finish cleanly before `t = 36 min`!
