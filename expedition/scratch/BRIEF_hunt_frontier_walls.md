# Brief: Neo-Lab Acquisition White-Space & Frontier Technical Walls (Late 2026)

**Role:** Frontier AI Strategist & Technical Researcher (`hunt-frontier-walls`)
**Output:** `$HOME/Projects/expedition/scratch/HUNT_FRONTIER_WALLS.md`

## Mission
Identify the exact **irreducible technical walls** that frontier AI labs (NVIDIA, Google DeepMind, Anthropic, OpenAI, Meta, xAI, Thinking Machines, Safe Superintelligence, Harmonic, Lila Sciences) are slammed against in late 2026 — specifically the kinds of provable, hardware-demonstrated primitives that make a frontier lab **acquire a small research neo-lab** (rather than build in-house over 18 months).

## Concrete Research Tasks
1. **Live Frontier Scan (`search_web` — targeted, high-signal queries):**
   - Scan recent (2025–2026) high-value AI research neo-lab acquisitions / acquihires / seed-to-acquisition breakthroughs (e.g., kernel compilers, FP4/Blackwell low-bit training & inference, RLVR collapse / post-training stability / verifier hacking, formal verification of kernels & reasoning, mechanistic monitoring/control, multimodal agentic security, continuous-time/geometric/non-transformer primitives).
   - Identify the **top 6–8 sharpest open technical walls** in late 2026 where frontier labs are currently bleeding compute or blocked on safety/correctness:
     1. **Blackwell `NVFP4`/FP4 Native Training & Verified Kernel Synthesis** (e.g., master-weight-free FP4 training, zero-overhead exact-bounded quantization rotations, formally verified PTX/CUTLASS kernels).
     2. **RLVR / Post-Training Collapse, Reward-Hacking & Credit Assignment** (early gauge-invariant detection + closed-loop intervention before collapse).
     3. **Verifiable Self-Improvement / Autonomous Math & Code Discovery** (breaking out of Mathlib bloat/vacuity/tactic-collapse into trustworthy self-verifying loops).
     4. **Provable Multimodal / Agentic Security** (moving from brittle neural guardrails to mathematically invariant defenses against visual/temporal/prompt attacks).
     5. **Exact Test-Time Compute / Representation Geometry / Cross-Model Transfer** (what actually beats naive best-of-N or Procrustes?).
     6. **Any 2026 sleeper wall** we haven't listed (e.g., deterministic inference / bit-exact reproducibility across TP/GPUs, long-horizon memory/KV-cache exact compression, zero-overhead runtime verification of CUDA/triton kernels, quantum/error-correcting code synthesis).
2. **Acquisition Bar Filter (Ruthless):**
   - For each wall, define the **exact "Acquisition-Grade Demo Bar"**: what single benchmark, theorem, or live hardware proof on a 2026 frontier chip (`Blackwell sm_120`, `H200`, `B200`) + 2026 frontier model (`Gemma-4-31B`, `Qwen3.5-27B`, `Nemotron-3.5-30B`, `Muse-Glimmer-30B`) would make a VP of Research at NVIDIA / DeepMind / Anthropic / OpenAI / Meta stop scrolling and call their corp-dev team?
   - Explicitly list **Anti-Patterns (DO NOT BUILD)**: what looks flashy on Twitter/X but fails due diligence in 5 minutes (wrappers, toy-model-only claims, unverified speedups, numerology, benchmark overfitting).

## Constraints
- Stay `<200K` context, zero GPU touch (`K-06`), strictly evidence-backed (cite real 2025–2026 papers/facts from `search_web` where found; never fabricate citations).
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/HUNT_FRONTIER_WALLS.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with file path, SHA-256, and top 5 acquisition-grade walls) + `swarm_wait(since=6263)` in the same turn.
