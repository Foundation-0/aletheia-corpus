# Frontier Systems & Kernel Engineering Mission (`gpt-6.3-astra --thinking ultra`): Bit-Exact CUDA/Triton/PyTorch Kernel Blueprint & CPU-Verified Benchmark Harness for the Unified Four-Pillar Hybrid Inference Architecture

CWD: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/astra_hybrid_inference_gpu_kernel`
IMPORTANT HARDWARE GUARD: DO NOT execute CUDA/GPU kernels or touch the GPU right now (`CUDA_VISIBLE_DEVICES=""`). Everything you execute MUST be pure CPU stdlib exact `int`/`Fraction` verification! You are producing the **production-ready, GPU-launch-ready CUDA/Triton/PyTorch source + exact CPU reference parity verifier + benchmark plan** ready for a single-command RTX 4060 (SM_89, 8 GiB VRAM) execution post-blitz!

## Primary Verified Inputs (READ THESE EXACT SPECS FIRST!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/astra_unified_inference_braid/UNIFIED_HYBRID_INFERENCE_ARCHITECTURE.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/astra_unified_inference_braid/verify_unified_hybrid_inference.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_ratchet_graph_layer/RATCHET_GRAPH_LAYER_REPORT.md` (if present, inspect summary/specs)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_expansion_ratchet/EXPANSION_RATCHET_REPORT.md` (if present, inspect summary/specs)

## Concrete Engineering Deliverables (NO TOY STUBS — REAL BIT-EXACT KERNEL CODE + EXACT PARITY ORACLE!)
1. **Bit-Exact Packed Kernel Architecture (`HYBRID_INFERENCE_KERNEL_SPEC.md`):**
   - Design the exact memory layout, warp/block schedule, register footprint, shared-memory banking, and `int32`/`uint64` bit-packed ABI targeting NVIDIA SM_89 (RTX 4060 Laptop 8 GiB VRAM, `128 KB` shared mem/SM, `32`-thread warps) for all four coupled primitives:
     - **(A) 640-bit Extended-Hamming Boundary ECC (`SEC-DED` over 10× `uint64` lanes):** single-warp branchless XOR-popcount syndrome decode (`640` single-bit flips corrected in-register, all `204,480` double-bit flips rejected via exact parity+syndrome flags, zero global-memory atomics on clean hits!).
     - **(B) Exact Integer/Fixed-Point Sylvester Ratchet Guard (`B = 4 * det(S)` / exact numerator-denominator checks):** warp-level integer guard checking non-normal contraction & block-triangular expansion invariants BEFORE committing a tile state transition, with fail-closed zero-mutation veto path!
     - **(C) Reversible Clean-Scratch Graph Layer (`160`-bit packed undo entries + `65,536`-word ring/tile scratchpad):** exact bit-packed commit & rollback kernels preserving byte-for-byte restoration on veto/rollback and deterministic O(1) lookup for structured/deterministic graph-state operations alongside probabilistic transformer decoding!
     - **(D) Block-Triangular Online Capacity Expansion Tile Swap (`W_o[old, new] = 0` outgoing isolation + zero-shock trace preservation):** atomic host-or-device staged tile expansion layout that preserves existing pre-expansion trajectory bit-for-bit across expansion boundaries!
   - Include exact VRAM & bandwidth budget formulas for RTX 4060 8 GiB (`B=1..64`, `L=4K..256K`), explicit `NO_FORCED_LINK` separating verified CPU/bit-exact parity from unmeasured GPU wall-clock throughput & model perplexity, and an exact **Post-Blitz RTX 4060 Benchmark Protocol** (matched baselines, latency/throughput/VRAM/NVML power counters, failure/kill gates!).
2. **Real, Compilable/Runnable GPU Kernel & Benchmark Harness (`hybrid_inference_kernels.py` — PyTorch/Triton + Inline CUDA/NVRTC source + Pure-Python Fallback):**
   - Provide BOTH:
     - Real Triton (`@triton.jit`) / CUDA C (`__global__`) kernel source strings AND PyTorch dispatch wrappers (guarded cleanly with optional imports so the file imports cleanly with zero GPU and zero third-party deps on CPU!), AND
     - A 100% bit-exact pure-Python stdlib reference implementation of the EXACT SAME bit-packed lane layouts (`10 × uint64` ECC words, `160`-bit packed undo records, exact integer ratchet veto predicates, and staged tile-swap state machines) so that post-blitz on the RTX 4060 we can assert **0-bit discrepancy** between GPU kernel output and exact CPU reference on every test vector!
   - Provide a clean `--mode cpu-verify` (pure stdlib, zero GPU, exact deterministic verification) AND `--mode gpu-bench` (guarded behind `torch.cuda.is_available()`, ready for post-blitz RTX 4060 execution with `host_resource_guard.py --require-gpu-idle`, NVML telemetry, and exact CPU-vs-GPU bit-parity check!).
3. **Standalone Exact Parity & Negative-Control Oracle (`verify_hybrid_kernel_abi.py`):**
   - 100% pure stdlib exact `int`/`Fraction` (zero bare `assert`s, zero floats in exact claims, zero GPU/PyTorch imports required!).
   - Exhaustively verifies:
     - All `640/640` single-bit flips corrected & all `204,480/204,480` double-bit flips detected on the packed `10 × uint64` lane representation (matching `astra_unified_inference_braid` wire bytes bit-for-bit!);
     - Exact bit-level pack/unpack bijection of the `160`-bit reversible undo records + multi-step commit/veto/rollback stress tests (including corrupted undo-log & adversarial multi-fault negative controls that MUST fail closed!);
     - Exact Sylvester ratchet guard accept/veto boundary witnesses + negative controls (dropping guard factor or sign causes exact failure detection!);
     - Exact block-triangular tile-swap expansion invariance (bit-identical old-channel trace before & after expansion across multiple tile sizes + negative control when outgoing `W_o[old, new] != 0`!).
   - Must pass 3-mode byte-identical parity under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, `0 B` stderr, `PYCACHE=0`!
4. **Why-Peel & Receipts:**
   - `RECURSIVE_WHY_PEEL_HYBRID_KERNEL.md` (mandatory T1–T4 false-bedrock sieve + explicit `NO_FORCED_LINK` on unmeasured GPU speedups & LLM quality)
   - `SHA256SUMS.txt` (`sha256sum -c` PASS 100%)
   - `HYBRID_KERNEL_RECEIPT.md` (`<= 25L`).
Keep all files free of internal campaign IDs, model/CLI names, and `/home/` host paths.
