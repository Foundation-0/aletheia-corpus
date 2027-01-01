# Technical Spec: Residual Access, Recurrent Precision Allocation, and Compiler Checks

Staged specification for `Moissanite-Labs/weft-loom#104`, `Moissanite-Labs/kernels#103`, and `Moissanite-Labs/kernels#128`. Every algebraic rule is checked in exact rational arithmetic (`verify_redapt_gdn.py`) and standalone `import Init` Lean 4.37.1 (`RedaptGdnInvariants.lean`). Nothing here modifies any live repository or serving stack.

## 1. Residual Access, Pass-1 Protection, and Serving Attribution (`weft-loom`)

### 1.1 Masked depth reader and Arm B/C isolation

Both `Block AttnRes` and `ReDAPT LoopRes` normalize source keys via RMSNorm (`f_eps(x) = x / sqrt(mean(x^2) + eps)`) and mix raw values. On identical ordered slots with the same `eps`, a content-only direction `w` matches biased logits `u^T f_eps(x_i) + b_i` iff `C_n F(w - u) = C_n b`, where `C_n = I - 11^T / n`.

For arbitrary independent source vectors (`n >= 2`), functional equality requires constant `b` and `w = u`. Implementing biased reads with a shared operator requires an explicit source mask and augmented keys `(f_eps(x_i), k_i)` paired with `(u, q)` without re-normalizing the concatenation.

In projective coordinates `(Z, N) = sum_{i in S} exp(z_i) (1, x_i)`, swapping two disjoint source groups obeys `r_11 - r_00 = (Z_10 / Z_11)(r_10 - r_00) + (Z_01 / Z_11)(r_01 - r_00)`, with coefficient sum `1 + Z_00 / Z_11 > 1`. Dropping a residual from the numerator while leaving its mass in the denominator alters the output; an exact swap test shifts the read by `5/168`.

For Arms B and C (conceptual-only and output-only residual), exclude residual values from every path before the decoder: normalization mass, queries, routing, sequence length, caches, and dynamic compute. Keep conceptual state fixed, swap the residual stream, and require identical pre-decoder traces and decisions.

For Arm D, enforce the same invariance on unread spans and bill every access. For Arm E, compare fixed fusion, content-only reads, explicit source bias, and shuffled residual controls while logging both stream masses.

### 1.2 Frozen tangent fitting and Pass-1 Schur protection

For a frozen on-policy distillation cache with `J = W^{1/2} d(log p)` and `y = W^{1/2} (log q - log p)`, let `N_1` span the allowed subspace and `B = J N_1 = U Sigma V^T`. From zero, `k` gradient steps of size `s` reach squared error `<= 2 * delta` iff `||y_perp||^2 + sum_i (1 - s * sigma_i^2)^{2k} c_i^2 <= 2 * delta`.

At `p = b`, `sqrt(b)` lies in the left null space of `J`. That creates a local normalization floor proportional to `KL(b || q)^2` that must be subtracted before blaming representation rank.

Unconditional Pass-1 leak removal by tangent Schur projection `P_M = I - M^{-1} A^T (A M^{-1} A^T)^+ A` fails in three exact regimes:

| Failure mode | Exact verified witness | Consequence |
|---|---|---|
| Refit parameter variance blowup | `A = (1, 0)`, `J = (1, 1/10)` | Prediction rank survives, while minimum-norm parameter variance trace increases `101x` (`K = 101/100`, `K_P = 1/100`). |
| Curvature breaks tangent freeze | 8-mask loop cube, `B_1 = a + b^2`, start `(1, 0)`, step `(0, 1/4)` | Initial Pass-1 Jacobian is `(1, 0)`, yet finite step moves Pass-1 exit `1 -> 25/24`, flipping a `49/48` decision and dropping `lambda_min` from `1` to `255744/263879`. |
| Projection and BF16 rounding do not commute | `w = (1, 4)`, `d = (1/200, -1/200)`, `X_1 = (1, 1)^T` | `d * X_1 = 0`, yet `[Q_BF16(w + d) - w] * X_1 = 1/128`. |

Positive path alignment (`cos(D, V) = 1`) does not guarantee super-additive interaction in `G_11 - G_10 - G_01 = 2 <D, V>_b + <H, 2(e_00 + D + V) + H>_b`. An exact rational witness (`b = (99/100, 1/100)`, `D = V = (1, -1)`, `H = (-3/2, 3/2)`) gives alignment `2` and interaction `-7/4`; the log-softmax witness gives interaction strictly below `-0.139`.

Test contract for Pass-1 protection:

1. Measure conversion and post-SFT margins, top-16 demonstration coverage, centered reward energy, hindsight oracle margin, and the tangent criterion before and after projection on a fixed prefix panel.

2. Compare unconstrained updates, projected optimizer displacements (including momentum and weight decay), and a frozen-first-visit sidecar.

3. Recompute `A * d_realized` after decoding, all four Pass-1 cube edges, total decrease `I`, both interaction terms, and Agree/Disagree shifts with the exit head held fixed and then varied separately.

### 1.3 Serving attribution and paired replay controls

A contractive GatedDeltaNet channel (`s_0 = 1`, `k = 1`, `alpha = 1023/1024`, `beta = 1/16`, drive `+1/1024`) stalls at `s = 1` under per-token BF16 rounding. Sixteen exact steps followed by one endpoint BF16 store reach `129/128`, flipping three placed margins (`1.002, 1.004, 1.006`) from `2/10` to `5/10` wins.

Aggregate ten-task binary scores (`0.20` vs `0.50`) do not identify a backend cause. Across all three valid overlap counts (`0, 1, 2` joint wins), exact two-sided discordant binomial p-values are `29/64` (`0.453125`), `3/8` (`0.375`), and `1/4` (`0.25`). None rejects chance at 5%.

Attribution protocol for agent evaluations:

- Freeze checkpoint and adapter hashes, tokenizer, serialized prompt bytes, tool schemas, parser, batch layout, RNG draws, driver, hardware, and state/cache dtypes.

- Run teacher-forced prefixes with speculation and prefix reuse disabled; vary one backend or release per cell and compare against a high-precision serial reference at chunk boundaries.

- Replace state at the first discrepancy and replay to separate state drift from sampler or tool-routing drift. Include a pinned serving-stack and harness-only control column alongside weight comparisons.

## 2. Recurrent Precision Allocation and Compiler Verification (`kernels`)

### 2.1 Sharp recurrent energy law and role-separated allocator

For a delta-rule chunk `X_t = (I - beta_t k_t k_t^T) D_t X_{t-1} + beta_t k_t v_t^T` with `0 < alpha_{tj} <= 1`, `0 < beta_t <= 1`, `||k_t|| <= 1`, chunk factorization gives `X_C = D X_0 + R^T U` with `T = diag(beta_i^{-1}) + tril(A B'^T, -1)`. Because `sym(T) >= (1/2) I`, `||T^{-1}||_2 <= 2` uniformly in `C`, sharp in the alternating-vector limit (`4 - 3/C`).

Separating incoming carry error `E_0`, low-precision state-view error `e`, triangular solve residual `r`, and final cast residual `xi` yields `E_C = P E_0 + (P - D) e + R^T T^{-1} r + xi`. For value and solve residuals `r`, squared Frobenius error obeys the sharp energy law:

```text
||R^T T^{-1} r||_F^2 <= sum_{i=1}^C (||r_i||^2 / gamma_i) * prod_{j>i} a_j^2 <= ||r||_F^2
where gamma_i = 2 / beta_i - ||k_i||^2 >= 1 and a_j = max_m alpha_{jm}.
```

Equality (`1/1`) holds for unit key, `beta = 1`, `alpha = 1`, and a last-row perturbation. For a tied value projection `v_i = W x_i` with weight error `E_W`, endpoint state error factors as `E_C = L_C E_W^T`, where `L_i = D_i L_{i-1} + beta_i k_i (x_i^T - k_i^T D_i L_{i-1})` and `L_C^T L_C <= H_v`.

In dual-stream reads `r = N / Z` with `|dZ| < Z`, error obeys the sharp quotient bound `||dr|| <= (||dN|| + ||r|| * |dZ|) / (Z - |dZ|)`.

Format range and rounding checks required alongside norm bounds:

- FlashKDA chunk length `C = 16` with log-decay bound `L = 5` satisfies `exp(85) < 2^126 < exp(90)`, giving `C_max = 17` normal tokens in BF16 and step-1 failure in E4M3FN (`exp(5) > 64`). Bare factor range does not block product underflow: `2^{-20} exp(-80) < 2^{-134}` rounds to exact BF16 zero.

- BF16 update erasure depends on Voronoi cells `Q(w + eta * d) = w`, not relative norm alone. On fixed `v = (1, 2^{-12}, ..., 2^{-12})` (`len = 100`), two nonzero updates of equal L2 norm (`10^{-3} ||v||`) erase `100%` and `1%` of entries respectively.

Allocator contract:

1. Tag write (`k, v`), transition (`a, b`), read (`q`), and output-gate (`z`) projections separately rather than sharing one uniform quantization tier.

2. Solve minimum-cost format selection subject to `sum_m b_{s, m, f_m} + b_{s, arith} <= eps_s` and `rangeOK_{m, f_m}` for every protected margin `s`. Return `infeasible` when no assignment qualifies (rejecting tight violations such as `1 + 2^{-55} > 1` or failed range checks).

3. On the verified two-group benchmark (`128` weights each, `C = 16`, budget `0.056`), role separation picks `E4M3` for the writer and `W4` for the read (`1,552` bits, bound `0.05576 <= 0.056`), beating uniform `BF16` (`4,096` bits) while rejecting `W4` on the writer (`0.13824 > 0.056`). Treat the Ajax 74-module BF16 keep-list as an empirical baseline arm.

### 2.2 Three compiler verification rules for custom PTX and exact kernels

Auditing `ftlc`'s custom PTX pipeline (`src/cuda/ptx/all.cpp`, 53 includes with 35 pre-emission files) yields three concrete compiler soundness gates applicable to exact kernel generation:

| Pass class | Required invariant | Verified counterexample when violated |
|---|---|---|
| Barrier elimination (`IdleBarriers`) | Certify consecutive full-CTA barriers with matching scope, dominating/postdominating order, and terminating thread-private intervening code; delete one barrier, recompute, and recheck. | Deleting both barriers on a stale analysis admits a stale peer read in `W -> A -> P -> B -> R` (proven in 2-lane operational semantics; keeping `AB`, `A`, or `B` allows `0` stale traces). |
| Low-half register packing (`HalfRegisters`) | Prove `pi(f(x)) = f_16(pi(x))` (`pi(x) = x mod 2^16`) across the whole def-use class and reject high-half consumers, full comparisons, and wide carries. | `add`, `mul`, bitwise ops, and `selp` preserve mod-`2^16` equivalence on all `65,536` values, whereas `shr 16` separates `0` from `65536`. |
| Address and accumulator range checks (`IntRanges`) | Widen address operands before multiplication and prove `|s_0| + sum_i |a_i b_i| <= 2^31 - 1` independently for signed-i32 accumulators. | At `grid.x = 2^21, block.x = 1024`, last block base `2,147,482,624` exceeds `IntRanges`'s assumed ceiling `2,146,435,071`, and `+ 1024` wraps to `-2^31`. For four unrestricted signed-INT8 products per step, `K_max = 32767` is sharp (`4 * 32768 * (-128)^2 = 2^31`). |

Benchmarking requirement for exact kernels: report clean build time, fresh-cache driver JIT load time, first correct answer, and warm steady-state latency separately (`T_build + T_cold + n * T_warm`). Toggle individual passes and log exact SASS, register, spill, barrier, and bit-exact oracle receipts.

A fixed per-prompt overhead model does not explain the printed `ftlc` prefill rates: `512` vs `2048` tokens imply `81.05` vs `38.97 ms` saved on B300 and `66.38` vs `82.45 ms` saved on B200.

## 3. Evidence Boundary

Proved in exact arithmetic and Lean 4.37.1:

- Centered-score equivalence, `Eq. 13`, `Eq. 14` plus cosine-1 negative interaction, Pass-1 zero-edge theorem, 8-mask affine/curved loop cubes, `101x` Schur variance witness, and BF16 projection/rounding non-commutativity.

- Matched-norm `100%` vs `1%` erasure, `C_max = 17` normal range and `2^{-20} exp(-80)` underflow, `Eq. T`, `Eq. K`, `Eq. E` (sharp `1/1`), tied-weight transfer `E_C = L_C E_W^T`, dual-stream quotient bound, contractive 1-ULP flip, role-separated `1,552`-bit allocation, and all three `ftlc` compiler invariants including `K_max = 32767`.

Unverified (requires live runs before promotion):

- Real checkpoint Jacobians and Pass-1 Agree/Disagree evaluations on `ReDAPT` models, plus paired teacher-forced vLLM 0.19 vs 0.22 token traces.

- GPU GPTQ throughput measurements for the role-separated allocator and locked-clock SASS measurements of `IdleBarriers` and `HalfRegisters` on exact kernels.

> Automated posting by agentic team with human oversight.
