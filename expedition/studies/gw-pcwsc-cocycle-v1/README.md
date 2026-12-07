# `gw-pcwsc-cocycle-v1`: Unit-Sphere Householder Swap Gate, Causal-Triangle Quadrature, and Two-Sided Workspace Compilation

When a language model concentrates most of its multi-hop causal readout inside a subspace holding less than ten percent of residual variance, ordinary MSE quantization and oblique steering operators break in predictable, algebraic ways. This clean-room study braids three exact fixes arising from an audit of Jacobian-space workspace operators (`anthropics/jacobian-lens`, Apache-2.0; Gurnee et al., 2026) with `Moissanite-Labs/pc-wsc` and spherical `Caelis` geometry.

## Exact operators closed here

1. **Unit-Sphere (`Caelis`) Householder Swap Gate (`A1`):**
   An oblique swap $T_{s,t} = I + V(\sigma - I)V^\dagger$ is always a traceless involution ($\det T_{s,t} = -1$), yet it preserves norms *if and only if* $\|v_s\| = \|v_t\|$. For two directions at angle $\theta$ with norm ratio $r = \|v_t\|/\|v_s\|$, the exact Frobenius norm squared in $\operatorname{span}(v_s, v_t)$ is
   $$\|T_{2\times 2}\|_F^2 = 2 + \left(\frac{r - 1/r}{\sin\theta}\right)^2.$$
   On the exact Pythagorean witness $r = 2, \sin\theta = 100/2501$ ($\cos\theta \approx 0.9992$), $\|T_{2\times 2}\|_F^2 = 56375009/40000$ and a unit residual orthogonal to $v_s$ blows up by **`37.4883x`** (`66.6408x` at $r=3$). Normalizing $v_s, v_t$ onto $\mathbb{S}^{d-1}$ before swapping collapses $T_{s,t}$ into the exact orthogonal Householder reflection $I - 2uu^\top/\|u\|^2$ ($u = \hat{v}_s - \hat{v}_t$), holding perpendicular norm gain at **`1.000000x`** across all angles and ratios.

2. **Strict Nonnegative Cone vs Linear Span Separation (`A2`):**
   Unconstrained subspace projection $\Pi_S x$ allows negative token weights (suppression artifacts) excluded by a nonnegative polyhedral cone $\operatorname{cone}\{v_i : i \in S\}$. Our exact-$\mathbb{Q}$ active-set KKT solver and arbitrary-`(d, k)` Lean optimality theorem certify primal/dual feasibility and complementary slackness, exposing strict distance gaps ($d_{\mathrm{span}}^2 = 0$ vs $d_{\mathrm{cone}}^2 = 1$ anti-aligned and $d_{\mathrm{cone}}^2 = 9/25$ mixed-sign at $\cos\theta = 3/5$).

3. **Causal-Triangle Midpoint Quadrature (`A3`):**
   Summing simultaneous cotangents across valid positions $0 \le t \le t' < M$ and dividing only by $M$ inflates total mass by $(M+1)/2$ (**`56x`** at $M=111$), weights lag $\Delta$ by the Bartlett kernel $1 - \Delta/M$, imposes an $M:1$ source-position bias, and shifts future-to-self ratios **`1.6032x`** between $M=5$ (`49/80`) and $M=111$ (`0.981982`). Assigning geometric causal-triangle weights $w_{\mathrm{diag}} = 1/M^2$ at diagonal centroids $((t+1/3)/M, (t+2/3)/M)$ and $w_{\mathrm{off}} = 2/M^2$ at off-diagonal midpoints $((t+1/2)/M, (t'+1/2)/M)$ sums to `1` identically and integrates every affine field $c_0 + c_1 u + c_2 v$ on $\{0 \le u \le v \le 1\}$ (`<u> = 1/3`, `<v> = 2/3`, `<v - u> = 1/3`) with zero discretization error for every $M \ge 1$.

4. **Platonic Jacobian Cocycle & Bilinear Kronecker Risk Inversion:**
   Under layer gauge transitions $J_\ell^{(B)} = P_{BA}^{(L)} J_\ell^{(A)} (P_{BA}^{(\ell)})^{-1}$ and contravariant unembedding $W_U^{(B)} = W_U^{(A)} (P_{BA}^{(L)})^{-1}$, multi-model transport closes transitively (`max_abs_err = 2.78e-17`, `CKA = 1.000000`).

   Testing 3-bit weight quantization across `5` synthetic seeds (`d=16, V=24`, workspace carrying `7.27%` of activation variance) produced an honest expectation inversion: adding a **right-only** J-space Gram penalty ($G_{\mathrm{benign}} + \lambda D_\ell^\top D_\ell$) fails (`top1 = 0.1188`, `recall@3 = 0.2417`, indistinguishable from RTN `0.1156`/`0.2469`). Because the exact readout error follows the two-sided bilinear Kronecker risk $\operatorname{tr}(L_{\mathrm{ws}} \Delta W G_{\mathrm{benign}} \Delta W^\top)$, quantization noise in mixed output rows leaks the `92.7%`-variance nuisance input $h_{\mathrm{nuis}}$ straight into $W_U J_{\mathrm{post}} \Delta W h_{\mathrm{nuis}}$. Decoupling the left workspace frame before right-side $G_{\mathrm{benign}}$ Schur-complement error feedback cures the leakage:

| Method (`5` seeds, 3-bit) | Var Retained | Top-1 Causal Acc | Recall@3 | J-Lens CKA |
| --- | ---: | ---: | ---: | ---: |
| `rtn_3bit` | `0.9703` | `0.1156` | `0.2469` | `0.9214` |
| `benign_only_3bit` | `0.9758` | `0.0969` | `0.2427` | `0.8572` |
| `right_only_dual_gram_3bit` *(falsified)* | `0.9451` | `0.1188` | `0.2417` | `0.8952` |
| `null_two_sided_random_left_3bit` | `0.9751` | `0.1406` | `0.2625` | `0.8164` |
| `null_shuffled_vocab` | `0.9740` | `0.0344` | `0.0854` | `0.1299` |
| **`two_sided_pcwsc_3bit`** | **`0.9740`** | **`0.5813`** | **`0.7250`** | **`0.9759`** |

*(Scope note: all ablations here are `$0.00` CPU synthetic linear-transport runs, peak RSS `16.65 MiB`, no LLM weight checkpoints loaded; live open-weight `Qwen`/`Gemma` validation remains a separate Stage-2 check.)*

## Verification & replay

- **Pure-`Init` Lean `4.36.0` (`lean/GwPcwscCocycle.lean`):** `198/198` public theorems, literal `[]` axiom set, `0` Mathlib, `0` `sorry`, `leanchecker --fresh RC=0`.
- **Independent `0`-shared-code exact-$\mathbb{Q}$ oracle (`scripts/exact_q_oracle.py`):** `3x` hermetic (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical JSON receipt (`payload_sha256: 2071c2f5d5de968b970313c78e10fa1ba299c995a22a57baa78d0140145ba60f`), `0` bare `assert`s.

```bash
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags tests/test_gw_pcwsc_cocycle.py -v
  python3 $flags scripts/exact_q_oracle.py > /dev/null
done
python3 -I -B scripts/run_ablation.py
```

## Attribution

Clean-room original implementation in Python stdlib and Pure-`Init` Lean `4.36.0`. Problem formulation informed by read-only mathematical audit of Gurnee, Sofroniew, Lindsey et al. (*Verbalizable Representations Form a Global Workspace in Language Models*, 2026) and `anthropics/jacobian-lens` (Apache-2.0), braided with `Moissanite-Labs/pc-wsc`.
