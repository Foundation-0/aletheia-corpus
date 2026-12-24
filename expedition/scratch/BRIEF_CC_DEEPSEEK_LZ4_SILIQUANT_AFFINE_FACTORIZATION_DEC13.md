# Autonomous Engineering Brief: Exact Affine-Channel Bias Factorization & Quantized Key-Rotation Error Decomposition (`Moissanite-Labs/siliquant`)

You are working in `/tmp/work_lz4_siliquant`, a fresh shallow clone of `Moissanite-Labs/siliquant`.
**CRITICAL RULES:**
- Keep ALL root files and existing studies untouched! Put ALL new files exclusively under `studies/affine-bias-factorization-vctrl/`.
- Self-contained study with its own `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`) and `lean/lakefile.toml`.
- Environment: `CUDA_VISIBLE_DEVICES=""` `PYTHONDONTWRITEBYTECODE=1`. Acquire `flock /tmp/aletheia_lean_build.lock` around `lake build` and `$HOME/.local/bin/leanchecker --fresh`.
- Zero internal IDs (`EXP-*`, `LPI-*`, `SUBQ-*`, `LZ-*`, `S220`, `S222`, `SOP-*`, `Track S*`, `CS-*`), zero `[REDACTED_SECRET:unix_home_path]` paths, zero model/AI/CLI names anywhere in code, docs, commits, or PR body. Crisp, direct technical prose.

## Scientific Scope (Exact 4-Language Formal & Computational Certificate)
Build `studies/affine-bias-factorization-vctrl/` proving and certifying the exact algebraic laws of **affine-channel bias factorization under position-dependent orthogonal/RoPE rotations** ($R_t(W_k h_t + b_k) = R_t(W_k h_t) + R_t(b_k)$) coupled with low-bit weight quantization and exact bias pinning (explaining why factoring out and pinning attention bias $b_k$ in exact precision eliminates massive catastrophic quantization amplification in RoPE models like Qwen2.5/Qwen4 while adding `<0.002 bpw` overhead!):
1. **Exact RoPE / Orthogonal-Block Affine Factorization & Norm Invariance:**
   - Represent a 2D positional rotation block over exact rationals/scaled integers using rational Pythagorean/Cayley rotations $R(c, s) = \begin{pmatrix} c & -s \\ s & c \end{pmatrix}$ with $c^2 + s^2 = d^2$ (so $R^\top R = d^2 I_2$ over `Int`!).
   - Prove universally in pure-`Init` Lean 4 (ZERO Mathlib, ZERO `sorry`/`axiom`/`native_decide`, ZERO tautological hardcoded single-number theorems — universal algebraic proofs over quantified `Int` parameters!):
     (a) **Exact Linearity / Distributivity:** $R(c, s)(W h + b) = R(c, s)(W h) + R(c, s)(b)$ universally over `Int`, and exact block-diagonal extension across $m$ 2D RoPE pairs!
     (b) **Exact Euclidean Norm & Inner-Product Preservation:** $\|R(c, s) v\|_2^2 = d^2 \|v\|_2^2$ and $\langle R(c, s) u, R(c, s) v \rangle = d^2 \langle u, v \rangle$ (with exact relative-position invariance $R(c_1, s_1)^\top R(c_2, s_2) = R(c_1 c_2 + s_1 s_2, c_1 s_2 - s_1 c_2)$!).
     (c) **Exact Quantization Error Decomposition (Pinned vs Folded Bias):**
         Let $W = \widehat{W} + E_W$ and $b = \widehat{b} + e_b$. Under **folded bias quantization** (absorbing $b$ into quantized weight range $[-\alpha, +\alpha]$ when $\|b\|_\infty \gg \|W h\|_\infty$!), the effective step size inflates by factor $\kappa = (\|W\| + \|b\|)/\|W\|$ AND the rotated error satisfies:
         $$R_t(W h + b) - R_t(\widehat{W} h + \widehat{b}) = R_t(E_W h) + R_t(e_b)$$
         with exact squared norm $d^2 \|E_W h + e_b\|_2^2$.
         Under **factored pinned bias** ($e_b = 0$, $\widehat{b} = b$ exact!), the bias error term vanishes identically AND the weight quantization step size shrinks by factor $1/\kappa$, proving strict error reduction whenever $b \ne 0$ and the attention logit perturbation $|\langle R_t q, R_t(E_W h + e_b) \rangle|$ drops strictly by removing both the $e_b$ bias floor AND the $\kappa$-inflated dynamic-range penalty!
     (d) **Exact Attention-Logit Separation & Control-Plane Bias Perturbation Bound:**
         Prove universally that an adversarial shift $\delta b$ in the unpinned bias channel induces an exact position-dependent logit shift $\langle R_{t_q} q, R_{t_k} \delta b \rangle = \langle R_{t_q - t_k} q, \delta b \rangle$, bounded sharply by $\|q\|_2 \|\delta b\|_2$ via Cauchy–Schwarz (achieved with equality when $\delta b \propto R_{t_q - t_k} q$!), explaining both quantization collapse under large key biases AND why pinning the bias channel in exact precision removes the dominant quantization cliff at negligible byte overhead (`B_bias / B_weights`).
2. **Large-Bias Dynamic-Range Absorption Trap & `binary64` Cancellation Control:**
   - Certify exact integer instances modeling Qwen-style large key-projection biases ($\|b_k\|_\infty = 64 \times \|W_k\|_\infty$), showing folded 3-bit quantization collapses the weight resolution (catastrophic logit error) whereas factored pinned bias preserves full weight resolution with exact `0` bias drift; include a `binary64` large-bias catastrophic cancellation control ($b = 2^{53}$, $w = 1$ where `(b + w) - b == 0.0` in `binary64` while exact integer arithmetic preserves `1`!).

## Deliverables (Under `studies/affine-bias-factorization-vctrl/`)
1. `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`), `lean/lakefile.toml`, `lean/AffineBiasCert.lean`: pure-`Init` (`prelude` + targeted `Init.*` only), **>=60 universal algebraic theorems**, `0 sorry`, `0 axiom`, `0 native_decide`, `#print axioms` = `[]`, `lake build` + `$HOME/.local/bin/leanchecker --fresh` `RC=0` with peak RSS `< 250 MiB`.
2. `python/verify_affine_bias.py`: exact `int`/`fractions.Fraction`, `0` bare `assert`s, read-only default (`--write` emits `certificate.json`), `R4` 3x `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`), rich mutation suite (`>=72` mutants, `100%` rejected).
3. `src/affine_bias_cert.c`: strict `-std=c11 -Wall -Wextra -Werror -pedantic`, exact integer arithmetic (`__int128`/overflow-checked), byte-identical `certificate.json` parity with Python, passes `-O3` and `-O1 -g -fsanitize=address,undefined`, un-hoistable `timespec_get` throughput benchmark (`--bench`).
4. `certificate.json`, `check.sh` (`RC=0`), `STUDY.md`, `.gitignore`.
5. Run `$HOME/.local/bin/aletheia audit-check --safety-scan --include-host-hygiene --lean-audit studies/affine-bias-factorization-vctrl` and verify `PASS` (`0` findings).
6. Do NOT touch any root files or other studies. Commit on `feat/affine-bias-factorization-vctrl` off `origin/main` (if you have git/gh push, open PR; if restricted, leave clean verified commit in `/tmp/work_lz4_siliquant` and write `<=24L` summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CC_DEEPSEEK_LZ4_SILIQUANT_DEC13.md`).
