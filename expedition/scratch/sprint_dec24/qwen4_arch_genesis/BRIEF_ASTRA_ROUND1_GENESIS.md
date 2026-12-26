# Frontier Dual Ping-Pong (Round 1): Adversarial Red-Team & Ground-Up Post-Transformer Architecture Synthesis (`LPI-370`)

**Role:** Frontier Architecture Co-Inventor (`gpt-6.3-astra`, `xhigh`). Strict `H4` (non-Claude). CPU-only (`CUDA_VISIBLE_DEVICES=""`, ZERO GPU, ZERO `lake build`/Lean locks).

**Goal (PI Directive):** Do NOT optimize or polish the Transformer. Using `arch-genesis-neon`'s full-code dissection of `Qwen4 MoE` as our empirical floor, create a **genuine 2017-Transformer-scale architectural leap** — a shockingly clean, unified, parallel-trainable primitive that moves past the outdated 2017 paradigms (flat subword token clock, untied depth streaming `AI = 1.04 F/B` weights once per token, static `41-82 GB` PLE lookup tables, open-loop uncontracted residual stacks, `O(T)` linear KV scans vs drift-prone rank-1 SGD).

## Primary Inputs (Read Completely)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/QWEN4_MOE_ANATOMY_AND_GENESIS.md` (`398L`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/FINDINGS.md` (`18L`)
3. Spot-check directly against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi296_cale_bookmark_core/modeling_qwen4_moe.py` wherever needed to verify any claim.

## Required Work
1. **Brutal First-Principles Red-Team of `QH-EQN`, `WS-AMM`, and `SR-FNN`:**
   - Attack EVERY hidden failure mode from first principles and from-scratch training reality:
     - **Dynamic Chunking Trap:** Does causal dynamic chunking ($T \to T/4$) fail on exact byte/token copying, syntax indentation, arithmetic carries, or boundary-router gradient collapse/variance during from-scratch pretraining? How does a strictly causal decoder emit exact tokens inside a chunk without cheating or paying a hidden full-length bottleneck?
     - **Contraction vs Memory Paradox:** A globally contracting equilibrium core ($\lambda_L < 0$) exponentially forgets perturbations — how can it both contract to a stable fixed point AND carry sharp long-range episodic memory / reversible discrete state (parity, stacks, retrieval) without washing out signal?
     - **Passive W4 Bank From Scratch:** Can a W4 passive bulk actually train stably from random initialization (or QAT/STE / WHT gauge), or does it collapse early in training?
     - **Kernel / Tensor-Core Reality:** Does `WS-AMM` chunk-64 Cholesky RLS or 16-ary tree routing suffer warp divergence, irregular memory access, or hidden `O(d_k^3)` compute overhead on real GPUs (`RTX 3080` / `H100`)?
     - **Simplicity Test (The 2017 Bar):** The 2017 Transformer won because its core block fit on half a napkin (`Attention + Residual + FFN`). Reject any Frankenstein pile of 6 bolted-on patches!
2. **Design the Cleanest Possible Post-Transformer Primitive (Steelman + Invention):**
   - Either (a) distill & harden a unified, minimal, flaw-free synthesis of `QH-EQN × WS-AMM × SR-FNN` where every piece solves a concrete failure mode of the others with ZERO redundant moving parts, OR (b) propose an even cleaner, genuinely new unified mathematical primitive that beats it on simplicity, exactness, parallel trainability across $T$, and `B=1` decode arithmetic intensity (`AI`).
   - Show exact equations for forward pass, parallel-across-$T$ training pass, `B=1` incremental decode pass, parameter & HBM-byte accounting (`B=1` at `4K` and `1M`), and exact arithmetic intensity (`FLOP/byte`) vs `Qwen4 MoE` (`1.04 F/B`) and `Standard Transformer`.
   - Explicitly specify the **separation of invariants**: what is conservative/reversible vs dissipative/contracting, what runs at the fast token clock vs slow semantic/chunk clock, and why every component is load-bearing (removing it breaks a specific invariant).
3. **Independent CPU-Verified Mathematical Proof-of-Life (`verify_genesis_round1.py`):**
   - Implement the core proposed primitive in clean standalone PyTorch (CPU FP64 + FP32/BF16, `3x` R4 `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) using `$HOME/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES=""`).
   - Prove empirically on CPU:
     1. Exact causality (`0.0` FP64 future-token leak across all tokens and boundary decisions),
     2. Exact parallel-train vs step-by-step incremental-decode equivalence (`< 1e-11` FP64),
     3. Healthy non-vanishing, non-exploding gradients from random init through ALL trainable parameters (including any boundary/routing/equilibrium parameters),
     4. Exact conservation / contraction spectral diagnostics (showing BOTH long-range retrieval preservation AND equilibrium stability — solving the contraction-vs-memory paradox!),
     5. Exact copy/arithmetic/associative-recall stress test showing the dynamic/hierarchical mechanism does NOT break exact token-level fidelity.
4. **Tightened Stage-1 RTX 3080 Experimental Protocol (`$0`, `<45 min`):**
   - Specify exact iso-parameter, iso-FLOP, iso-wallclock head-to-head comparison against BOTH a standard `Llama/Transformer` baseline AND `Qwen4-Mini` (3:1 GDN/QSA + MoE) AND matched ablations (e.g., rigid stride, no-loop, no-dynamic-clock) across real language modeling + hard algorithmic/retrieval tasks (multi-step parity/state-tracking, associative recall, exact copy/arithmetic, length extrapolation $1\times \to 4\times$), with sharp preregistered falsification kill gates.

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/ASTRA_ROUND1_REDTEAM_AND_SYNTHESIS.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/verify_genesis_round1.py` (3x R4 PASS on CPU!)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/ASTRA_ROUND1_FINDINGS.md` (`<=30L`, verbatim numbers, core equations, kill gates, SHA-256 checksums)
