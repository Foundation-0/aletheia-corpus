# W19-SILICON-MIRROR-DIFFUSION · LPI-235 · 2026-12-21

Bare-Metal Hardware-Isomorphic Latent Diffusion ("Naked on the Chip" + External Language Codec + Thomson Least-Resistance Equivalence + Bare-Metal C/C++ Stack).

Verify: `scripts/verify_silicon_mirror_diffusion.py` · 49/49 PASS · 0 FAIL · 0 floats · 0 bare asserts · 3x R4 byte-identical (3817 bytes, SHA-256 `ecde2eea762324a4e3505dd0df93a20d2ab366028a59503751aaa30d246c5dc7`).
Prereg: `PREREG_LPI235_KILLGATES.txt` (SHA-256 `44eb9c1f42b0f2670a1e5227b7f346246710b93f438bed23c8487947b75d2185`).
Peel: `SOP27_WHY_PEEL_W19_SILICON_MIRROR.md`.

---

## 1. Digital CMOS vs Analog/Thermodynamic Silicon Split (SOP-27 T1-T4 Peel)

The PI vision fuses three claims that must be honestly separated before any of them can be believed.

### 1.1 What is EXACT on analog / resistive / equilibrium-propagation silicon

On a resistive network (or equilibrium-propagation / coupled-oscillator / RC hardware), the physics literally solves a variational problem:

- **Thomson's Principle:** current distributes to minimize dissipated power `min I^T R I` subject to Kirchhoff current law `B I = b`. The minimizer is `I* = R^-1 B^T V` where `L V = b` with `L = B R^-1 B^T` (the weighted Laplacian). Verified exactly in S1.
- **RC relaxation:** `C dV/dt = -L V` relaxes node potentials along the gradient of the Dirichlet energy `E(V) = (1/2) V^T L V`. Physical least-resistance relaxation IS gradient-flow diffusion on the graph. This is not a metaphor; it is the same operator.
- **Equilibrium propagation:** the hardware settles to a fixed point that minimizes an energy function; the settling dynamics are literally a diffusion/Langevin process on the energy landscape.

On this class of silicon, "the diffusion core is a mirror for electricity moving along the path of least resistance" is **exact**: both the electrical physics and the diffusion sampler minimize the same weighted Dirichlet functional.

### 1.2 What is EXACT on digital CMOS silicon (RTX 3080, H200, M1 Max, i9-11900H)

Digital CMOS is **not** a resistive network. Logic gates restore `0`/`Vdd` rails every clock cycle; the continuous relaxation picture does not apply. On digital silicon, "least electrical resistance" must be reinterpreted exactly as:

- **Minimizing dynamic wire-capacitance energy** `sum_tier E_tier * Bytes_tier` plus **switching activity** `alpha_i * C_i * V^2`, where `E_tier` is the per-byte energy of each memory tier (Reg=1, L1=5, L2=20, HBM=640 in normalized units, verified S2).
- **Persistent SRAM/register-resident scan loops:** load the working set once, keep it on-tile across all K diffusion steps, never round-trip to DRAM. Verified: persistent L1 beats HBM-streaming by the exact ratio `K*W*640 / (W*640 + K*W*5)` (S2).
- **Warp/SIMD-aligned structured mixing** (FWHT, Monarch, Sinkhorn): butterfly-structured operators that match warp geometry so no lane idles and no cross-warp shuffle hits DRAM.
- **Valve compute-skipping on latched tiles:** when a coordinate's update magnitude falls below a deadband (LPI-231 hysteresis), skip its compute (`alpha -> 0`). Verified: active-coordinate decay `alpha_t = (1/2)^t` saves exactly `W*E_L1*(K - sum alpha)` (S2).
- **Zero framework/DRAM round-trips:** no Python, no Ray, no gRPC, no XLA recompilation between steps.

The "mirror for electricity" claim on digital CMOS is **exact only after this translation**: the shared object is not electron flow but the **weighted Dirichlet / transport action** `E(v) = sum_e w_e ||v_e||^2` with `w_e` reinterpreted per domain (Section 3).

### 1.3 What is METAPHOR (rejected, Law 5)

- "The chip wants to run the model" (teleology; silicon has no objectives).
- "Diffusion = electricity" as a literal identity on digital CMOS (false; rails restore every cycle, S4).
- "Naked on the chip" implies zero software stack is possible (false; there is always at minimum a memory controller, a clock tree, and a programming model; the honest claim is minimization of abstraction-layer energy, not its elimination).

## 2. External Language Codec (Token-Free Latent Diffusion Core)

### 2.1 Prior-art accounting (Law 4)

| Prior art | What it already does | What LPI-235 adds |
|---|---|---|
| LCM (Latent Consistency Models) | Distills diffusion to few-step latent sampling | Does not externalize the language codec; still operates in token-embedding space |
| BLT (Byte Latent Transformer) | Patches bytes into latent blocks | Encoder is learned end-to-end inside the model; not a fixed external codec |
| LDM / DiT | Latent diffusion for images (VAE codec external to the DiT core) | Closest analog; LPI-235 extends the pattern to language with a hardware-isomorphic scan core |
| JEPA | Predicts in latent space, no pixel/token reconstruction | No diffusion sampler; no hardware co-design |
| SONAR / latent CoT | Continuous latent reasoning traces | No chip-geometry isomorphism, no PLC valve compute-skip |

**Genuinely new combination:** pulling the `V`-vocab embedding + `lm_head` softmax strictly outside the `K`-step inner scan cycle (`1 encode + K latent scans + 1 decode`), AND making the latent core hardware-isomorphic (persistent SRAM scan tiles + PLC valve compute-skipping + relaminarized irrotational flow from LPI-233). No single prior work combines all three.

### 2.2 Exact memory/compute/curvature savings

Internal vocab-softmax scan: each of `K` steps pays `C_core + C_vocab` where `C_vocab = O(V d)` HBM bandwidth for the embedding gather + `lm_head` softmax over `V` tokens. Externalized codec: `C_enc + K*C_core + C_dec` (one encode, `K` latent scans, one decode).

**Exact crossover (verified S3):** `K* = (C_enc + C_dec) / C_vocab`. With `C_core=100, C_vocab=400, C_enc=C_dec=300`: `K* = 3/2`. Internal wins at `K=1` (`500 < 700`); external wins for all `K >= 2`, with the gap growing linearly in `K`.

**Curvature saving:** the `lm_head` softmax Hessian contributes the `Hellinger = (1/4) Fisher` term (W19-DIFFUSION-PORTAL receipt). Removing it from the inner loop removes that curvature contribution from every scan step; the latent core sees only the smooth Dirichlet/transport geometry.

### 2.3 Exact failure modes / obstructions (honest)

1. **Codec reconstruction bottleneck:** end-to-end error `>= eps_codec` regardless of `K`. Verified S3: `error(K) = eps_codec + K*eps_step >= eps_codec = 1/100` for all finite `K`; the floor is never attained. If the codec is lossy, no amount of latent refinement recovers the lost information (Shannon rate-distortion wall, SOP-27 bedrock).
2. **Semantic drift in latent space:** each latent scan step adds `eps_step` drift; over `K` steps the drift accumulates linearly (`K*eps_step`). Beyond `K*` the energy saved is real but fidelity only degrades.
3. **SRAM capacity ceiling:** the latent working set must fit on-tile (`48-228 KB/SM` on sm_86, or L2 size). Verified S2 negative control: exceeding L1 capacity by even 1 element spills to HBM at the exact `128x` marginal tier ratio (`640/5`); the energy advantage collapses toward HBM-streaming. This is a hard cliff, not a gradient.

## 3. The Exact Shared Variational Operator (Unification)

All three domains minimize the **same** functional form:

`E(v) = sum_e w_e ||v_e||^2`

| Domain | Weight `w_e` | Constraint | Minimizer |
|---|---|---|---|
| Resistive circuit (Thomson) | `R_e` (resistance) | `B I = b` (Kirchhoff) | `I* = R^-1 B^T V` |
| CMOS memory hierarchy | `E_tier` (pJ/byte) | byte-conservation | all bytes in cheapest tier |
| Benamou-Brenier optimal transport | `rho` (density) | continuity equation | `v* = rho^-1 B^T V` |

**Curl waste theorem (verified S5, all three):** for diagonal positive `W` and linear constraint `A v = b`, the minimizer `v*` satisfies `W v* = A^T lambda`. For ANY `c` with `A c = 0` (divergence-free / solenoidal / byte-conserving-reassignment):

`E(v* + c) = E(v*) + 2 c^T W v* + c^T W c = E(v*) + 0 + c^T W c > E(v*)`

because `c^T W v* = c^T A^T lambda = (A c)^T lambda = 0` exactly. The cross-term vanishes identically; the solenoidal component adds strictly positive dissipation `c^T W c > 0` in **all three** domains. This is the exact content of "relaminarized irrotational flow is optimal" (LPI-233 R2) lifted to a domain-universal statement: **curl always wastes action, on silicon and in transport alike.**

## 4. Bare-Metal C/C++ Stack Architecture (Friend's "Dumped JAX/SGLang" Datapoint)

### 4.1 Where 10x-1000x is real (latency-bound sequential loops)

- **Zero Python/Ray/gRPC glue:** the diffusion scan cycle is a sequential fixed-point loop with data-dependent interlocks (LPI-231/232). Python eager pays interpreter + dispatch overhead per step; native C++ pays none.
- **Single flat static arena:** one pre-allocated memory region, zero allocator calls in the hot loop, zero framework tensor-descriptor overhead.
- **Persistent kernels / CUDA Graphs with device-side conditional latches:** the entire `K`-step scan launches once; device-side latches (PLC interlocks) branch without host round-trips.
- **Fused SRAM scan cycles:** read-compute-commit fused into one kernel; no intermediate global-memory write-back between sub-steps.
- **Zero XLA recompilation:** static shapes, ahead-of-time compiled, no JIT guard re-evaluation per step.
- **Lock-free RL rollout-verify-update ring:** single-producer single-consumer ring buffer in shared memory; no mutex, no kernel launch per transition.

These are exactly the workloads where the friend's from-scratch C/C++ rewrite delivers orders-of-magnitude gains, and they match our LPI-234 Stage-1 target (Laminar-PLC-Loop scan cycle, kill gate `>= 20x` vs Python eager).

### 4.2 Where hardware rooflines cap speedup (honest)

- **cuBLAS-bound dense GEMMs / attention:** already at HBM/FLOP roofline; native rewrite yields `1.0x-1.2x` only (LPI-234 audit, KG-234-3). No software stack change beats physics.
- **HBM-bandwidth-bound streaming:** if the working set cannot fit on-tile (Section 2.3 cliff), the kernel is memory-bound and the framework overhead is noise relative to DRAM latency.
- **Already-GPU-resident sm_86 kernels** (track-s49..s74, silikernels): no Python in the loop already; `1.0x`.

**Roofline honesty rule (KG-235-6):** any `10x-1000x` claim must ship with an arithmetic-intensity-vs-machine-balance model showing the target is latency-bound, not bandwidth-bound. Blanket claims without the split are rejected.

## 5. Kill Gates (preregistered)

See `PREREG_LPI235_KILLGATES.txt` (SHA-256 `44eb9c1f...d2185`). Six gates KG-235-1..6 covering: Thomson/curl exactness, CMOS hierarchy energy ratio + overflow cliff, codec crossover `K*` + fidelity floor, digital/analog peel honesty, unified variational operator, and bare-metal roofline honesty. All exact-rational checks verified in `scripts/verify_silicon_mirror_diffusion.py` (49/49 PASS, 3x R4 byte-identical).

## 6. Reproduce

```
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign
python3 -I -B scripts/verify_silicon_mirror_diffusion.py
python3 -I -O -B scripts/verify_silicon_mirror_diffusion.py
python3 -I -B -W error scripts/verify_silicon_mirror_diffusion.py
# all three byte-identical, SHA-256 ecde2eea762324a4e3505dd0df93a20d2ab366028a59503751aaa30d246c5dc7
```
