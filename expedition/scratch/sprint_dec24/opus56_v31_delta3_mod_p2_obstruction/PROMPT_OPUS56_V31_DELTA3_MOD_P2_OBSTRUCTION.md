# Pure-Math Frontier Strike: Exact Algebraic Obstruction for `Δ = 3` Unrestricted Mod-`p²` Tensor Lifting (`Delta3Lifting`, `Init`-Only Lean 4.37.1)

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v31_delta3_mod_p2_obstruction`
**Domain:** Pure multilinear algebra, finite-field algebraic geometry, and Lean 4.37.1 formal verification (`Init`-only, zero Mathlib, `packages = []`).

### Mathematical Context (Prior Verified Theorems)
You may inspect our prior verified Lean libraries as read-only references (do NOT modify them):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/deliverable/lean/` (general `Δ ≥ max_i μ_i(D)` for unrestricted mod-4 lifts)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v28_prime_p_and_grassmann_mu3/deliverable/lean/` (general prime `p` mod-`p²` lifting + Grassmannian dual covers; all 15/15 `4×4` binary FMM cells resolved to exact `μ = (2,2,2)`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/deliverable/lean/` (complete `Δ = 2` theorem over general prime `p`: `Δ = 2 ⇔ σ₂ ∪ Tan`, `cayley_eq_disc`, odd-prime `isotropic_iff_cayley_square`, characteristic-2 `cayley_mod2_not_criterion` + `not_secTan_two_iff`)

### Core Scientific Question
Consider an arbitrary finite prime `p` and an arbitrary 3-tensor over `ℤ/p²ℤ` whose reduction modulo `p` vanishes:
$$x_1 + x_2 + x_3 \equiv 0 \pmod{p}, \qquad x_s = a_s \otimes b_s \otimes c_s \in \mathbb{Z}^{n_1} \otimes \mathbb{Z}^{n_2} \otimes \mathbb{Z}^{n_3},$$
with lifted residue $R = \frac{1}{p}(x_1 + x_2 + x_3) \bmod p \in \mathbb{F}_p^{n_1 \times n_2 \times n_3}$.

1. **Exact Classification of `Δ = 3` Residues over Arbitrary Prime `p`:**
   What is the **exact necessary and sufficient** geometric/algebraic characterization of the locus $\mathcal{L}_3(p)$ of residues reachable with $\Delta = 3$ arbitrary integer rank-1 tensors modulo $p^2$?
   - Analyze EVERY cancellation branch of $x_1 + x_2 + x_3 \equiv 0 \pmod p$:
     - **Branch A (all 3 divisible by $p$):** $\sigma_3$ (sum of $\le 3$ rank-1 tensors over $\mathbb{F}_p$).
     - **Branch B (one divisible by $p$, two cancelling mod $p$):** $(\sigma_2 \cup \mathrm{Tan}) + \sigma_1$ (a $\Delta=2$ residue plus one arbitrary rank-1 tensor).
     - **Branch C (all 3 nonzero mod $p$, summing to $0$ mod $p$):** Prove the **3-Term Rank-1 Zero-Sum Rigidity Lemma** over any prime field $\mathbb{F}_p$: if three nonzero rank-1 tensors satisfy $u_1 \otimes v_1 \otimes w_1 + u_2 \otimes v_2 \otimes w_2 + u_3 \otimes v_3 \otimes w_3 = 0$, then at least **two** of the three modes must be 1-dimensional (proportional across all three terms), and the third mode satisfies a 3-term linear relation!
     - Derive the EXACT shape of the resulting mod-$p^2$ lift residue in Branch C (check the "L-shaped corner" / 2-mode tangent subspace structure where in an adapted basis with $u = e_0, v = e_0$, the $(i \ge 1, j \ge 1)$ sub-block vanishes identically!) — AND determine whether Branch C is strictly contained in Branch B, overlaps it, or produces genuinely new residues NOT in $(\sigma_2 \cup \mathrm{Tan}) + \sigma_1$! (Check BOTH $p = 2$ and odd primes $p = 3, 5, \dots$!)
2. **Sharp Obstructions Separating $\mathcal{L}_3(p)$ from Flattening Rank $\le (3,3,3)$:**
   - Every $R \in \mathcal{L}_3(p)$ has flattening rank $\le (3,3,3)$ (proved in `PrimeModP2Lifting`).
   - **Critical Question:** What is the **smallest** tensor size $(n_1, n_2, n_3)$ where flattening rank $\le (3,3,3)$ FAILS to imply $R \in \mathcal{L}_3(p)$?
     - Test **$2 \times 2 \times 2$** over $\mathbb{F}_2$ and $\mathbb{F}_3$ (is EVERY $2 \times 2 \times 2$ tensor in $\mathcal{L}_3(p)$, or are some excluded? Remember over $\mathbb{F}_2$ max tensor rank of $2 \times 2 \times 2$ is 3, so $\sigma_3$ already hits all of $2 \times 2 \times 2$ over $\mathbb{F}_2$ — check $\mathbb{F}_3$ too!).
     - Test **$3 \times 3 \times 3$** (e.g., the $3 \times 3 \times 3$ identity/cyclic/W-state/structure tensors, max rank $\ge 4$ or $\ge 5$ tensors, Strassen's commutation equations $A B^{-1} C = C B^{-1} A$, Koszul flattenings, slice-rank / compression obstructions)!
     - Derive an **explicit, easily checkable algebraic obstruction criterion** (polynomial or linear-algebraic invariant, e.g., **slice rank / compression / $4\times 4$ or $3\times 3$ minor / Strassen commutator obstruction**) that proves $R \notin \mathcal{L}_3(p)$ EVEN WHEN $\operatorname{rank}(\operatorname{flatten}_i(R)) = 3$ for all $i \in \{1,2,3\}$!
     - Check **explicit $3 \times 3 \times 3$ excluded witnesses** over $\mathbb{F}_2$ and $\mathbb{F}_3$, and compute exact reachability/obstruction counts on canonical $3 \times 3 \times 3$ families (including $2\times 2$ matrix multiplication $M_{2,2,2}$ embedded or $3\times 3\times 3$ tensor classes)!
3. **Formal Verification in `Init`-Only Lean 4.37.1 (`deliverable/lean/Delta3Lifting/`):**
   - Strictly `leanprover/lean4:v4.37.1`, `packages = []`, ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO `unsafe`.
   - Prove the core theorems cleanly:
     - `rank1_sum3_zero_implies_two_modes_collinear` (exact 3-term rank-1 zero-sum rigidity over $\mathbb{Z}/p\mathbb{Z}$ for any prime $p$!)
     - `delta3_mod_p2_iff_branch_classification` (exact necessary and sufficient characterization of $\mathcal{L}_3(p)$ into its exact branches, including whether Branch C reduces or is distinct!)
     - `delta3_slice_or_compression_bound` / `delta3_obstruction_sound` (your exact algebraic obstruction separating $\mathcal{L}_3(p)$ from $\mu \le (3,3,3)$!)
     - Explicit Lean-verified **concrete $3 \times 3 \times 3$ obstructed tensor(s)** over $\mathbb{F}_2$ (and $\mathbb{F}_3$ if clean!) whose flattening ranks are $(3,3,3)$ yet provably NOT in $\mathcal{L}_3(p)$ (so $\Delta \ge 4$ even though $\max_i \mu_i = 3$!)!
     - `PrintAxioms.lean` confirming EVERY headline theorem uses ONLY `[]` or `[propext, Classical.choice, Quot.sound]`.
   - Run `lake build --wfail` AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v Delta3Lifting` -> BOTH MUST exit `0`!
4. **Independent Zero-Shared-Code Computational Verification (`deliverable/src/`):**
   - Write clean Python (zero bare `assert`s! identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`) and/or C++ (`-O3 -std=c++20 -Wall -Wextra -Werror`, zero CodeQL signed/unsigned widening or shift hazards, delete compiled binaries from `deliverable/`!) to:
     - Independently verify every branch relation (especially whether Branch C $\subseteq$ Branch B or Branch C $\setminus$ Branch B $\neq \emptyset$ over $\mathbb{F}_2$ and $\mathbb{F}_3$!).
     - Independently check the concrete $3 \times 3 \times 3$ obstructed witness(es) by exhaustive search over all $\Delta = 3$ mod-4 / mod-9 lifts or exact algebraic verification!
     - Test whether any binary FMM schemes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v28_prime_p_and_grassmann_mu3/deliverable/data/seeds/` (or classical $3\times 3$ binary FMM schemes if readily constructed) hit the $\Delta = 3$ obstruction!
5. **Clean PR-Ready Packaging (`deliverable/`) & Final Report:**
   - Do NOT leave `.lake/` or `__pycache__/` or compiled binaries inside `deliverable/`. Add `deliverable/.gitignore` (`lean/.lake/`, `__pycache__/`).
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, write `deliverable/README.md` with zero em dashes, zero internal IDs (`OPUS56`, `V31`, `V29`, `V28`, `V26`, `LPI-`, `SOP-`, `AUDIT-`), zero `/home/` paths, and zero agent/vendor names; verify via `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (`0/0`!).
   - Generate `deliverable/SHA256SUMS` and verify `sha256sum -c SHA256SUMS` = 100% OK.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v31_delta3_mod_p2_obstruction/OPUS56_V31_REPORT.md` summarizing every proved Lean theorem, exact Branch C verdict, smallest obstructed $(3,3,3)$ witness(es), exact axiom check, `leanchecker --fresh` exit code, and `SHA256SUMS` hash.

### Budget & Pacing Discipline
You have a **40-minute** timeout (`2400s`). Prioritize: (1) mathematical discovery & Branch C resolution (`~5 min`), (2) `Init`-only Lean 4.37.1 proofs + `lake build --wfail` + `leanchecker --fresh` (`~20 min`), (3) independent Python verifier + `deliverable/` packaging + `OPUS56_V31_REPORT.md` (`~10 min`). Finish cleanly with `OPUS56_V31_REPORT.md` written before `t = 35 min`!
