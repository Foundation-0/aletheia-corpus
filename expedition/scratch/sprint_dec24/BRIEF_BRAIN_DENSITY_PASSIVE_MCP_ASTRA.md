# Adversarial Hardware-Physics & Architecture Audit: Brain Compute Density + Passive-Chip Bulk + Active "MCP-Like" Context Layer (`LPI-322`)

## Raz's Core Question
1. Why is the human brain able to achieve orders-of-magnitude higher effective compute density (~20W, ~10^15 synapses, ~10^11 neurons) than current digital intelligence? What fundamental architectural mistakes are we making in digital hardware/models?
2. Specifically: the human brain uses **context-aware computing** (dynamically gating/routing which circuits activate based on context) to make faster, cheaper calculations. Can we maintain an **MCP-like active context layer** for a neural model paired with **embedding information into the passive parts of the chip** (e.g., hardwired metal/mask-ROM layers like Taalas, BEOL passive interconnects/capacitors/resistors, parasitic RC, passive LUTs/`LOP3`, analog Kirchhoff crossbars / `Track S258` `HWI-472.1`)?

## Your Role (Adversarial Physicist & Systems Architect — Zero Hype, Exact Numbers)
Work inside `scratch/sprint_dec24/brain_density_passive_mcp/`. Also inspect (read-only) `cartography/PI_IDEAS_LEDGER.md` (`HWI-445.1`, `HWI-471.1`, `HWI-472.1`, `HWI-473.1`, `HWI-477.1`), `scratch/sprint_dec24/strike_quad_ridge_xor/SOP27_WHY_PEEL_QUAD_RIDGE.md`, and any local notes on `03-lop3-net` (`weird-silicon`) or `Track S258` if present in `$HOME/Projects/expedition`.

Produce TWO files:
1. **`physics_budget_and_crossover.py`** (pure stdlib Python, 3-mode R4 `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts, >=5 planted-fault checks):
   - First-principles energy & density budget (published physical constants & CMOS 3–5nm / HBM3e / SRAM / biological synapse orders of magnitude, explicitly citing assumptions & ranges):
     - **Factor 1: Memory-Compute Co-location (HBM fetch `~5-10 pJ/bit` vs SRAM `~0.1-0.5 pJ/bit` vs CMOS FP8/INT4 MAC `~0.05-0.2 pJ` vs biological synapse `~1-10 fJ/event`):** compute exact von Neumann transport tax ratio.
     - **Factor 2: 3D Fan-in / Rent's Rule Wire-Density Gap** (cortical 3D axonal wiring `~10^4` fan-in/neuron vs 2D planar CMOS BEOL metal stack).
     - **Factor 3: Event-Driven Activation Sparsity (`~1-2%` cortical firing rate vs `100%` dense Transformer FFN/attention):** exact dynamic-energy multiplier AND why dense SIMD/GPU warps fail to harvest unstructured sparsity below ~90% without block/MoE/context structure.
     - **Factor 4: Analog Physics-for-Free (Kirchhoff summation, passive RC decay, dendritic coincidence/bilinear gating) vs Digital Precision Tax** (and the exact **ADC/DAC boundary wall** + thermal noise `k_B T / C` SNR limit that caps analog effective bits at ~4–8 bits!).
     - **Factor 5: Context-Aware Routing ("Hardware MCP Plane" over Passive Chip Bulk `A + U C^{-1} V^T` / `W_passive + Delta W(c_t)`):**
       - Formalize the **Two-Tier Passive-Fabric + Active-Context-Router Architecture**:
         - **Tier 0 (Passive Bulk):** Frozen high-capacity weights/dictionaries/basis baked into passive metal/mask-ROM/BEOL/LUT/analog impedances (`~0.01-0.1 pJ/op` read, **zero HBM movement**, ultra-high area density, **immutable or ultra-slow write**).
         - **Tier 1 (Active Hardware-MCP Context Layer):** Small mutable SRAM state `c_t` (rank-`r` Woodbury-Schur context update, dynamic MoE/block mask, fast-weight associative state like Paired-RoPE Hermitian or low-rank LoRA/FiLM gain-shift) that selects *which* passive blocks energize and *how* their outputs recombine!
       - Compute exact **energy/op and area crossover** (`N, d, r`, active sparsity `s`, ADC/DAC overhead `E_conv`, context-switch frequency) showing:
         (a) **When Passive-Bulk + Active-MCP wins decisively** (compute exact speedup & J/token reduction vs HBM-bound GPU), AND
         (b) **Exact Kill Walls** where it FAILS (1. ADC/DAC conversion energy dominating if tiles are too small; 2. model-update / mask-respin economics when passive weights are hardwired; 3. irregular dynamic routing destroying array utilization if granularity is finer than a tile/block; 4. linear-only context modulation hitting the Additive-Key XOR Wall unless the context layer includes bilinear/dendritic gating!).
2. **`BRAIN_DENSITY_PASSIVE_MCP_REPORT.md`** (`<=110L`, crisp, zero buzzwords, zero em dashes):
   - **Plain-English Intuition (<=15L)** explaining the 5 real reasons the brain crushes GPU density and how Passive-Bulk + Hardware-MCP Context works.
   - **Quantitative Physics Table** (Cortex vs HBM-GPU vs Passive-Mask-ROM/BEOL + Active-MCP Context).
   - **Adversarial Kill-Wall Audit** (4 hardest physics/economic objections + exact conditions to survive each).
   - **Exact Mathematical Convergence** with our own work (`SchurEig` Woodbury-Schur `A + U C^{-1} V^T`, `HWI-471.1` Thomson/DtN, `HWI-472.1` `Track S258`, `03-lop3-net` `LOP3` LUTs, `SiliQuant` ternary/2-bit static base + active rank-`r` residual, `Paired-RoPE Hermitian` fast-weight context).
   - **3 Concrete, Buildable Experiments** (ranked by feasibility: (1) on today's GPU via `LOP3`/SRAM-frozen-base + dynamic context-gated routing/Woodbury-Schur context state, (2) on FPGA / SkyWater-130 passive RC/ROM + SRAM context controller simulation, (3) honest long-horizon ASIC spec).
