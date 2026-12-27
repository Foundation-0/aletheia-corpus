Cross-family offline macOS ARM64 audit of `4ef020d0` (independent Claude Opus 5.6 and Codex reviews): `3/3` `SHA256SUMS` OK and `./check.sh` passes 3-mode `-I` (`3f0826c1...`); core Exact-Q arithmetic and `3^52 -> 1x` wrapping elimination hold. Both families independently found checker fail-closed bugs and a Dory RNA-drift double-count:

| Area | Observed behavior | Impact |
|---|---|---|
| `F1` (`k_acc_dim`) | Negative `k_acc_dim` (for example `-131072`) is accepted. | Certifies overflowing `32768` and `64364` layers as `VALID`. |
| `F2-F5` (layer list) | Empty, missing, or reordered layers and an actual `L11` leak (`in_recurrent_loop=False`) are accepted. | Incomplete or misordered layer stacks can pass certification. |
| `F6-F8` (symbols/inputs) | Accepts `inf` diff bounds, iterator or mutable list radius-`0` wipe, and `zono_chebyshev_square(eps_1, fresh_sym=1)` symbol collision. | Correlated terms can collapse or collide silently. |
| `F9-F11` (cycles/edges) | Negative cycles return `BUDGET_EXHAUSTED_SOUND_OUTER` (README states `CONFLICT`), and `NaN` or iterator edges return `FIXEDPOINT`. | Cycle and invalid-edge classification disagrees with documented contract. |
| Dory `10,758.82` double-count | Pre-drift `L3` is `24*w = 10758.639776...`, post-drift (`+12288/2^17 = +3/32`) is `10758.733526...`. Hardcoded `1075873/100` already includes `+3/32`, and the verifier adds a second `+(12288-2)/2^17` to get `10758.823735`. | Also `L36` truncates `7984.58 -> 7984.57`, non-MLP `29` layers omit `L0.out_proj = 6401.43` and `o_proj = 5388.97`, and README op counts `{79, 862, 2230, 4534}` differ from payload `{88, 880, 2248, 4552}` (`O-Z1` radius vs width). |

