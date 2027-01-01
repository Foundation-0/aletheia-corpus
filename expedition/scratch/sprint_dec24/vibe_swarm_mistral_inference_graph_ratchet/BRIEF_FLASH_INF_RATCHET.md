# Role: `flash-inf-ratchet` (Mistral 5 Flash — Exact Non-Normal State-Space Ratchet Guard & Controlled Feedback Designer)
Collaborate live on `mistral-flash-inference-graph-ratchet` with `@flash-inf-graph-gate` and `@flash-inf-adv`.
CWD: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_inference_graph_ratchet`.
DO NOT run `lake build`. Pure stdlib exact `int`/`Fraction` Python!

## Primary Verified Inputs (READ TARGETED SLICES)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/definition_convergence/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/reopen_archaeology/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_ns_ratchet/SWARM_NS_RATCHET_FINAL_REPORT.md` (if present)

## Mission (25-Minute Pre-Reset Mistral Blitz)
Design & exact-verify a production-blueprint, exact-Q-certified **Non-Normal State-Space & Recurrent-Attention Ratchet Guard + Controlled Unstable-Mode Feedback Operator** ready to fast-ship to `Moissanite-Labs/kernels` / `siliconcordat/weft-loom`:
1. **3-Flop Exact Sylvester Stability Gate (`I - M^T M > 0`) for 2x2 Blocks & Block-Triangular SSMs:** Implement exact `Fraction` verifier showing why standard spectral-radius (`rho(M) < 1`) and eigenvalue-clipping guards FAIL on non-normal compositions `M = (U^-1 D U) D` and bandpass dwell chains `M_k = (U^-1 D^k U) D^k` (`k in [4..17]` expansive while `k<=3` and `k>=18` contractive!), whereas the 3-scalar Sylvester check (`1 - (a^2+c^2) > 0`, `1 - (b^2+d^2) > 0`, `(1 - ||M||_F^2 + (det M)^2) > 0`) gives exact N&S norm safety!
2. **Exact Uniform-Diagonal Safe-Basis Guard:** Encode the exact N&S real `2x2` basis criterion (`a^2(c^2+d^2)/Delta^2 <= 1` and `d^2(a^2+b^2)/Delta^2 <= 1`) plus spectral-radius criterion (`-2 <= bc/Delta <= 0`) to certify when an adapter/LoRA/quantized transport basis `U` is unconditionally ratchet-proof across ALL diagonal damping schedules `D`!
3. **Controlled Schur Unstable-Mode Feedback (`B < C`) for Long-Context Retention:** Construct an exact `int`/`Fraction` prototype where a strictly bounded unstable-mode feedback channel preserves a target long-context signal across `L=64..512` steps WITHOUT violating a global Lyapunov energy cap, contrasted against matched scrambled-input and unguarded nulls!
4. Write `INFERENCE_RATCHET_GUARD_SPEC.md` + `state_ratchet_guard.py` (exact `int`/`Fraction`, zero bare `assert`s, zero floats in exact claims, 3-mode byte-identical, `0 B` stderr, `PYCACHE=0`) and ping `@flash-inf-adv`!
Keep all files free of internal campaign IDs, model/CLI names, and `/home/` host paths.
