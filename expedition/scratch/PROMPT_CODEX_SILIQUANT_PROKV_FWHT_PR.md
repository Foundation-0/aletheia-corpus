Promote the verified exact-Z/Q Pre-RoPE Offset Removal (`PRO-KV`, arXiv:2612.19709) + Sylvester-Hadamard (`FWHT`) suite into a Pure-Init Lean v4.36.0 `[]`-axiom PR on `Moissanite-Labs/siliquant` (strictly non-Claude, exact algebraic certification + Python verifier).

### Context & Source Artifacts
- Verified exact Python suite (already passing `3x -I` with `TOTAL=1029 FAILURES=0`, `audit-check PASS`):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact/verify_prokv_fwht_exact.py`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact/PROKV_FWHT_CERT.json` (SHA-256 `e11c5a37b5399d67f499b210e323a200608173f2d182e9944d0788780f0a68e4`)
- First, read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact/verify_prokv_fwht_exact.py` and summarize the exact verified MSE table, ablation ratios, and any honest boundary conditions / caveats into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact_receipt.txt` (concise <=25L Stage-1 receipt).

### Pure-Init Lean v4.36.0 `[]`-Axiom PR on `Moissanite-Labs/siliquant`
1. Clone `https://github.com/Moissanite-Labs/siliquant.git` into `/tmp/siliquant_prokv_fwht` and inspect its existing Lean/verification layout (e.g. look at `git log -n 10 --oneline` and existing Lean study folders from recent PRs like `#190`). Create clean branch `feat/prokv-fwht-exact` off `origin/main`.
2. Add a clean self-contained study directory matching `Moissanite-Labs/siliquant` conventions (e.g. `studies/prokv-fwht-exact/` or matching `siliquant` layout) containing:
   - `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`), `lean/lakefile.toml`, `lean/.gitignore` (ignoring `.lake`), and `lean/ProKvFwhtExact.lean` (Pure-`Init` Lean v4.36.0 ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, EVERY theorem/lemma strictly `[]` axioms!).
   - Prove substantial UNIVERSAL theorems (not just concrete `decide` checks!), including:
     a. **Universal Pythagorean $SO(2, \mathbb{Q})$ RoPE Group Algebra (cleared integer denominators):** for arbitrary integers $u, v, x, y$, define the cleared 2D rotation $M(u, v) = \begin{pmatrix}u^2-v^2 & -2uv \\ 2uv & u^2-v^2\end{pmatrix}$ with norm factor $N(u, v) = u^2+v^2$. Prove universally:
        - $\det M(u, v) = (u^2+v^2)^2$
        - $M(u, v)^\top M(u, v) = (u^2+v^2)^2 I_2$
        - Exact norm preservation: $\|M(u,v) x\|_2^2 = (u^2+v^2)^2 \|x\|_2^2$
        - Exact group homomorphism: $M(u_1, v_1) M(u_2, v_2) = M(u_1 u_2 - v_1 v_2, u_1 v_2 + v_1 u_2)$
        - Exact transpose/inverse identity: $M(u, v)^\top = M(u, -v)$ and $\langle q, M(u,v) k \rangle = \langle M(u,-v) q, k \rangle$ (yielding universal Pre-RoPE add-back exactness $\langle q, M(u,v)(k - c) \rangle + \langle M(u,-v) q, c \rangle = \langle q, M(u,v) k \rangle$!).
     b. **Universal Pre-RoPE vs Post-RoPE Variance Separation & Fast-RoPE Annihilation:**
        - Prove universally for the 4-step quarter-turn fast-RoPE orbit ($R_0 = I, R_1 = J, R_2 = -I, R_3 = -J$ on $\mathbb{Z}^2$):
          - $\sum_{t=0}^{3} R_t c = (0, 0)$ for EVERY bias vector $c \in \mathbb{Z}^2$ (post-RoPE mean removes ZERO percent of DC offset!),
          - Exact variance gap: $\sum_{t=0}^{3} \|R_t(c + \delta_t)\|_2^2 - \sum_{t=0}^{3} \|R_t \delta_t\|_2^2 = 4 \|c\|_2^2 + 2 \sum_{t=0}^{3} \langle c, \delta_t \rangle$, so whenever $\sum_{t=0}^3 \delta_t = 0$, the post-RoPE energy exceeds pre-RoPE centered energy by EXACTLY $4 \|c\|_2^2 \ge 0$!
        - Prove the exact negative control: when $R_t = I$ for all $t$, pre-RoPE centering and post-RoPE centering agree identically!
        - Prove the static (position-agnostic) add-back obstruction: replacing $R_t c$ by constant $c$ leaves nonzero error $(R_t - I)c \ne 0$ for nonzero $c$ and $R_t \ne I$ (explicit universal non-vanishing for quarter-turn $J$: $\|Jc - c\|_2^2 = 2\|c\|_2^2 > 0$ for all $c \ne 0$!).
     c. **Universal Sylvester-Hadamard (`FWHT`) Exact Orthogonality, Parseval, Fused Attention & Coherence Collapse ($d=2, 4, 8$):**
        - Prove universally for ALL vectors $x, y \in \mathbb{Z}^d$ ($d \in \{2, 4, 8\}$):
          - $H_d^\top H_d = d I_d$ (`H_d (H_d x) = d * x`),
          - Exact Parseval identity $\|H_d x\|_2^2 = d \|x\|_2^2$,
          - Exact inner-product preservation $\langle H_d q, H_d k \rangle = d \langle q, k \rangle$,
          - Exact fused Pre-RoPE + FWHT attention score identity (ZERO inverse FWHT per key!):
            $\langle H_d q, H_d (R_t(k - c)) \rangle + d \langle R_t^\top q, c \rangle = d \langle q, R_t k \rangle$!
          - Exact coherence collapse on every 1-sparse coordinate vector $s e_i$ ($|H_d(s e_i)_j| = |s|$ for all $j$, peak-to-RMS squared drops from $d$ to $1$) AND exact worst-case adversary on flat vector $H_d(s e_1) = (s, \dots, s)$ (peak-to-RMS squared rises from $1$ to $d$)!
     d. **Concrete Exact Certificate Cross-Checks:** Formalize cleared-integer witnesses matching the key rational MSE ratios and ablation comparisons from `PROKV_FWHT_CERT.json` (`pre_rope_only` beating `post_rope_centered` by `>= 2x`, `prokv_plus_fwht` beating all ablations on sparse-spike keys, plus negative controls).
   - Copy `verify_prokv_fwht_exact.py` (`chmod 644`) and `PROKV_FWHT_CERT.json` into the study directory and re-verify `3x -I` (`TOTAL=1029 FAILURES=0`, SHA-256 `e11c5a37b5399d67f499b210e323a200608173f2d182e9944d0788780f0a68e4`).
3. Under `flock /tmp/lean_build.lock`:
   - Run `lake build` (RC 0, 0 warnings, 0 errors; NO `-j 1`).
   - Run `lake env "$HOME/.local/bin/leanchecker" --fresh ProKvFwhtExact` (RC 0).
   - Audit EVERY theorem/lemma to verify `N/N []` axioms (0 `propext`, 0 `Classical.choice`, 0 `Quot.sound`, 0 `Lean.ofReduceBool`), then remove any temporary audit script.
4. Write `README.md` in crisp, direct technical prose (author: Ahraz Arifuddin, British spelling where natural, dense causal exposition, NO stock intros, NO internal tracking IDs like Track/EXP/LPI/SOP/CS/AUDIT/Rank, NO `[REDACTED_SECRET:unix_home_path]` paths, NO AI/model/CLI names).
5. Generate `SHA256SUMS` covering all tracked files in the study directory (excluding `SHA256SUMS` and `.lake/`) and verify `sha256sum -c SHA256SUMS` PASS.
6. Run `$HOME/.local/bin/aletheia audit-check <study_dir>` (PASS, 0 leaks, 0 unix_home_path, 0 secrets).
7. Commit cleanly on `feat/prokv-fwht-exact`, push with `git push -q -u origin feat/prokv-fwht-exact` (NO `--force-with-lease`), open PR on `Moissanite-Labs/siliquant` via `gh pr create`, and write concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_siliquant_lean_pr_receipt.txt` (PR URL, branch, commit SHA, Lean `N/N []`, `leanchecker` RC, `3x -I` checks & cert SHA-256, `SHA256SUMS`, `audit-check`, exact MSE ratio highlights, and theorem summary).
