# SOP-27 WHY-PEEL · W19-SILICON-MIRROR (LPI-235) · 2026-12-21

Recursive "Why?" peeling of the PI's "Naked on the Chip" silicon-co-design vision, strictly separating exact physics from metaphor (Law 5, zero smuggling). Stop gate: marginal buildable yield.

---

## T1 · What is the claim, stripped to operators?

PI claim: "Fuse the diffusion model directly onto the chip (naked), move language conversion outside the core, and make the diffusion core a mirror for electricity moving through the chip's geometry along the path of least resistance."

Domain-stripped operators:
1. Diffusion sampler = iterative fixed-point scan over a latent state.
2. Language codec (tokenize, embed, `lm_head` softmax) = a separate encode/decode pair around the scan.
3. "Path of least resistance" = minimization of a weighted quadratic action `E(v) = sum_e w_e ||v_e||^2`.
4. "Naked on the chip" = minimization of abstraction-layer energy between model and hardware.

## T2 · Why would each operator be true? (Layer-by-layer peel)

**Why does Thomson least-resistance apply?**
- L1: On a resistive network, current minimizes `I^T R I` subject to Kirchhoff. This is a theorem (Thomson's principle), verified exactly in S1.
- L2: Why does current minimize dissipation? Because the resistive network is a gradient-flow system: `C dV/dt = -L V` relaxes down the Dirichlet energy. The physics IS the optimization.
- L3: Why is relaxation = diffusion? Because gradient flow on a quadratic energy is the heat equation on the graph; the Fokker-Planck / diffusion operator and the RC relaxation operator are the same `L`.
- L4 (bedrock): On **analog/equilibrium** silicon this chain is exact end-to-end. On **digital CMOS** it breaks at L1: logic gates restore rails every cycle, so there is no continuous `I^T R I` minimization happening. The electron-flow picture is physically absent.

**Why does externalizing the codec help?**
- L1: The `V`-vocab softmax costs `O(V d)` HBM bandwidth per step; pulling it out of the `K`-step loop amortizes it to once per sequence. Verified crossover `K* = (C_enc+C_dec)/C_vocab` (S3).
- L2: Why is the softmax expensive? Because `V` (vocab size, ~32k-256k) dwarfs the latent dimension `d`; the `lm_head` matrix is the largest single weight matrix and streams from HBM every step.
- L3: Why not always externalize? Because the codec introduces a reconstruction floor `eps_codec` (rate-distortion wall) and latent drift `K*eps_step` accumulates. Verified negative control (S3): error `>= eps_codec` for all `K`.
- L4 (bedrock): Shannon rate-distortion. A lossy codec caps fidelity no matter how good the latent core is. This wall is not engineerable away; it is a bedrock stop.

**Why does bare-metal C/C++ beat JAX/SGLang?**
- L1: The scan cycle is a sequential, data-dependent, latency-bound loop. Python eager pays per-step interpreter/dispatch cost; native pays ~none.
- L2: Why is the loop latency-bound and not bandwidth-bound? Because the working set fits on-tile (SRAM) and the per-step compute is small relative to dispatch overhead. When the working set exceeds SRAM (S2 cliff), the loop becomes bandwidth-bound and the native advantage collapses to `1.0x-1.2x`.
- L3: Why do frameworks add overhead here specifically? Because XLA/JIT re-evaluates guards, re-plans launches, and round-trips through host memory for data-dependent control flow (PLC interlocks). Static native code with device-side latches eliminates all three.
- L4 (bedrock): Roofline. No software stack beats the HBM/FLOP roofline on dense GEMM. The `10x-1000x` claim is only valid for the latency-bound fraction of the workload. This wall is a bedrock stop.

**Why is "curl wastes action" universal?**
- L1: For `E(v) = v^T W v` with constraint `A v = b`, the minimizer satisfies `W v* = A^T lambda`; any `c` with `A c = 0` adds exactly `c^T W c > 0`. Verified on all three domains (S5).
- L2: Why does the cross-term vanish? Because `c^T W v* = c^T A^T lambda = (A c)^T lambda = 0`. The constraint-orthogonality is the entire proof.
- L3: Why is this the same in circuits, memory hierarchies, and transport? Because all three are instances of weighted Dirichlet minimization under a linear constraint; the algebra is domain-blind.
- L4 (bedrock): This is exact and universal. No peel further needed; the operator is the bedrock.

## T3 · Digital/Analog boundary audit (the critical peel)

| Claim | Analog/resistive silicon | Digital CMOS | Verdict |
|---|---|---|---|
| `min I^T R I` (Thomson) | Exact physics | Absent (rails restore) | Exact only on analog |
| RC relaxation = diffusion | Exact (`C dV/dt = -L V`) | Absent (no continuous relaxation) | Exact only on analog |
| Least-resistance = min `sum E_tier*Bytes + alpha*C*V^2` | N/A | Exact engineering objective | Exact only on digital |
| Curl adds `c^T W c > 0` | Exact | Exact (same algebra) | Exact on BOTH |
| Latched cell `alpha=0` zero dynamic energy | N/A | Exact (S4) | Exact only on digital |
| "Diffusion mirror for electricity" | Exact operator identity | Metaphor until translated to Dirichlet action | Split required |

The PI's sentence "mirror for electricity moving through the chip's geometry along the path of least resistance" is **exact on analog silicon** and **requires translation on digital CMOS**. The translation is: replace electron-flow resistance `R_e` with memory-tier energy `E_tier` and switching activity `alpha_i`; the variational form `sum_e w_e ||v_e||^2` is preserved. This translation is verified exact in S2/S4/S5. What does NOT survive translation: any claim that digital chips literally relax toward least-resistance current distributions (they do not; S4 rail restoration).

## T4 · Bedrock walls hit (stop gate)

1. **Shannon rate-distortion** (codec floor `eps_codec`): no latent core recovers information the codec destroyed. Stop.
2. **SRAM capacity cliff** (S2): working set either fits on-tile or spills at the `128x` tier ratio. No smooth degradation. Stop.
3. **Landauer / switching floor** (S4): digital dynamic energy `alpha*C*V^2` has a nonzero floor per switching event; only latching (`alpha=0`, LPI-231 hysteresis anti-Zeno) approaches zero. Stop.
4. **Roofline** (HBM/FLOP balance): dense GEMM speedup capped at `1.0x-1.2x` regardless of software stack. Stop.

## T5 · What survives the peel (buildable residue)

1. **External language codec with exact crossover `K*`** (S3): buildable, falsifiable, prior-art-differentiated when combined with hardware-isomorphic scan tiles.
2. **Persistent SRAM-resident latent scan with valve compute-skip** (S2): exact energy ratio and exact overflow cliff; directly implementable in the LPI-234 C++20 engine.
3. **Domain-universal curl-waste theorem** (S5): `E(v*+c) = E(v*) + c^T W c` across resistive/CMOS/transport; justifies relaminarized irrotational flow (LPI-233) as a hardware-energy optimization, not just a fluid metaphor.
4. **Bare-metal scan-cycle engine** (LPI-234 braid): `10x-1000x` on the latency-bound fraction, roofline-honest `1.0x-1.2x` on the bandwidth-bound fraction.

## T6 · Rejected metaphors (FALSE_BEDROCK_SUSPECT)

- "The chip wants to run the model" (teleology). Rejected: silicon has no objectives; only energy functionals.
- "Diffusion = electricity" as literal identity on digital CMOS. Rejected: S4 rail restoration breaks the continuous picture every cycle.
- "Naked = zero software stack." Rejected: memory controller, clock tree, and programming model always exist; the honest claim is minimization of abstraction energy, not elimination.
- "Analog Thompson principle directly speeds up digital GPUs." Rejected: different physics; only the shared variational FORM transfers, not the mechanism.
- "Externalizing the codec is always a win." Rejected: S3 negative control, `K=1` internal wins (`500 < 700`); codec floor caps fidelity regardless of `K`.
