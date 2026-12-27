# `Arch-Genesis v4` (`CDQI`) Carbon Frontier Findings (`CPU-Only`, `H4=0`, `0` GPU/Lean)

## 1. T4 Bedrock Sieve (`SOP-27` Future-Back Inversion) & Three Proved Impossibilities
- **Shared T4 Flaw:** Attention and SSMs both evolve **unbounded Euclidean wires** over an **unfactored history indexed by extrinsic clock lag $\Delta t$**.
- **3 Exact-$\mathbb{Q}$ Obstructions (`verify_arch_genesis_v4.py` Suite 1):** (A) *SSM `H2` Fiber Wall & Nullspace Pump:* rank-$d_h$ states suffer error $\ge \frac{1}{2}\|v-v'\|_\infty$ for $N_{\text{bind}} > d_h$, and uncapped `HouseholderDelta` ($\lambda=1$) diverges as $\|S_t\|_F^2 = t \in \{1..7\} > d_h=4$ under $k_t \in \ker(S_{t-1}), v_t=e_1$; (B) *Static Lag Dilemma:* no static bias $b(\Delta t)$ satisfies recall $b(T) > -\Gamma$ and $M$-overwrite margin $b(T) \le -(M-1)\delta$ once $M > 1+\Gamma/\delta$; (C) *Degree-2 Wire & Softmax Sink:* un-anchored $\sum p_{t,j}=1$ manufactures `BOS` sinks while `relu^2`/`SwiGLU` blows past ANE `Q15.16` `32,767`.

## 2. `Arch-Genesis v4` (`CDQI`) Exact-Operator Braid (`ARCH_GENESIS_V4_SPEC.md`)
- **Compact-Ball & Dissipative Highway:** $\Pi_{\mathcal{B},64}(x)_b = c^*(\sigma_q)\, g_b \odot x_b / \sqrt{1+\|x_b\|_2^2/64}$ ($\|y_b\|_2 < 8g_{\max}=16$, global $g_{\max}$-Lipschitz, `Peer-E1` `RepDS` $c^* = (1+\sigma_q^2/\sigma_s^2)^{-1}$: `64/64` exact-$\mathbb{Q}$ checks, `-10.44%` noisy MSE) inside `DERF` $h^{(k)}=(1-\gamma_k)h^{(k-1)}+\gamma_k\Phi_k(h^{(k-1)})$ ($\lambda_L < 0$).
- **Quotient-Innovation Mixer:** Clean-room `GMN` Delay-Simplex ($\Lambda=\{0,1,2,4\}, L_S=1$: `1L` stream induction **`100.0%`** @ `1x/4x/8x` vs `RoPE-1L` `9.72%/11.11%/5.56%`) + Frobenius-capped pre-write Chunk-WY `HouseholderDelta` ($\|S_t\|_F \le \sqrt{d_h}$, `0/1` ortho-overwrite error, `2.98e-7` WY parity) braided via **Causal Self-Occlusion Tombstoning (`CSOT`)** $o_j(t) = -\alpha_{\text{occ}}\sum_{r=j+1}^{t-1}\frac{\beta_r}{2}[(k_r^\top k_j-\frac{1}{2})_+]^2 \le 0$ (`0` decay @ lag $10^6$, `-6` nats/overwrite), symmetric log-cardinality $\kappa(t)=\max(1, \frac{\ln(e+t)}{\ln(e+T_{\text{ref}})})$, and **Sink-Boosted `WD-CSD v6`**: $y_t = p_{t,0} y_t^{\text{rec}} + \sum_{j<t} p_{t,j} v_j$.
- **Exact-$\mathbb{Q}$ `WD-CSD v6` (`256/256` trials, `0` viol):** `markov_null` keeps **`0.0%`** clusters (`100%` KV DRAM bypass vs `100.0%` kept un-anchored); `20x` aniso keeps **`12.5%`** vs **`80.39%`** spherical-only.
- **Zero-Search `LPI-376` `Mode.Check` (`0` floats):** Certifies **`608/608`** trained `v4` linear rows (`worst = 29.04 <= 32,767`, **`1,128.38x`** `Q15.16` headroom) + `5/5` core certs, refutes `4/4` baseline bugs, kills **`10/10`** kind-pinned forgeries.

## 3. Matched-Parameter CPU Benchmark (`d=64, H=4, d_h=16, N_keys=32`, Trained @ `1x=32` Only, `0.0` Causal Leak)
| Arm | Params | `1x(32)` | `2x(64)` | `4x(128)` | `8x(256)` | `16x(512)` | FFN Kurtosis | Adv `down_proj` (`Q15.16`) | Native `W4-H64` `8x` (`0` `Peel2`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Transformer-RoPE` | `45,312` | `76.39%` | `23.61%` | `16.67%` | `13.89%` | `11.11%` | `396.52` | `48,004.38` (`FAIL`) | `14.06%` |
| `Transformer-ALiBi` | `45,312` | `84.72%` | `75.00%` | `38.89%` | `36.11%` | `34.72%` | `99.19` | `46,007.21` (`FAIL`) | `35.94%` |
| `Pure-HouseholderDelta` | `45,572` | `90.28%` | `55.56%` | `36.11%` | `29.17%` | `22.22%` | `168.23` | `48,124.33` (`FAIL`) | `31.25%` |
| **`Arch-Genesis v4` (Dense)** | `45,958` | **`100.0%`** | **`100.0%`** | **`100.0%`** | **`100.0%`** | **`100.0%`** | **`16.43`** (`24.1x` cut) | **`6.57`** (`PASS <=29.04`) | **`100.0%`** (`21.73 dB` `W4A4`) |
| **`v4` + `WD-CSD v6` Sparse** | `45,958` | — | — | — | **`100.0%`** (`91.75%` topH / `68.23%` mean, `0` viol) | **`100.0%`** (`86.55%` topH / `54.05%` mean, `0` viol) | **`16.43`** | **`6.57`** | `Shuffled-Null = 4.17%` |

## 4. Honest `Law-4` Limits & Seals
- Sparse `WD-CSD v6` wall-clock wins require `width>=1024, N>=16K+` (`N*=35,575` @ `d=128`); dense `CSOT` prefill is $O(T^2 d_h)$ ($O(1)$ cluster update at decode); `0` non-commercial `gmn` code used.
- **Verification:** `verify_arch_genesis_v4.py` `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical, payload `aa5ba95bb27450e1f3f37a355dcd1072616cb010a64dbfbf5458dfd77e374b93`, `0` bare asserts, `aletheia audit-check` `PASS`.
