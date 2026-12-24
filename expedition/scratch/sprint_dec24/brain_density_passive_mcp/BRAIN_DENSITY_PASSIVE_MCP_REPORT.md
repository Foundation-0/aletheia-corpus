# LPI-322 | What to freeze, what to switch

## Plain-English intuition
**Freeze the dictionary and select whole blocks before reading them. Test the digital version first.**
Twenty watts buys remarkable behavior. A synaptic event, a multiply-accumulate (MAC) and a correct answer measure different things. Their counts cannot establish a universal compute-density advantage.
1. Synapses store strength where they act. Streaming a fresh weight from memory can cost hundreds of times the arithmetic.
2. Axons branch through a volume. A flat chip has fewer routes across a cut as it grows, even with several metal layers.
3. Quiet cells avoid much signal traffic. Random zeros still occupy most GPU instruction groups.
4. Currents add and stored charge fades naturally. Precision, restoration and nonlinear coincidence detection cost energy.
5. Context can suppress entire paths. A small controller can choose which stored blocks receive power and which residual to add.
Here “MCP” means a local selector with memory. A protocol call on each token would spend a separate latency budget.

## What the numbers compare

| Quantity | Cortex or whole brain as marked | GPU streaming weights | Frozen fabric + SRAM controller |
|---|---|---|---|
| Storage | [One cortical sample](https://research.google/pubs/a-connectomic-study-of-a-petascale-fragment-of-human-cerebral-cortex/) ≈150M contacts/mm³ | [H200](https://www.nvidia.com/en-us/data-center/h200/) 141 GB HBM3e, 4.8 TB/s peak | Modeled 537M 2-bit weights on 24.5633 mm² including controller, 21.86M/mm² |
| Fan-in | 10¹⁵ contacts / 10¹¹ neurons ≈10⁴ contacts per neuron, whole-brain sketch | 4,096 terms per dense row | 128 terms per tile dot, four selected input blocks per output block |
| Local energy | Assumed 1–10 fJ/contact | Assumed FP8/INT4-class 0.05–0.2 pJ/MAC | Assumed 0.01–0.1 pJ/embedded product including read, before periphery |
| Movement | [Cortical audit](https://arxiv.org/abs/2102.06273) also finds communication costly | HBM path 5–10 vs small SRAM 0.1–0.5 pJ/bit | Zero base-weight HBM reads, 2,099,200 adapter bytes per switch |
| Activity | Hypothetical 1–2 spikes/s per cell, at most one per 10 ms bin | 100% of eligible dense FFN and attention pairs | 12.5% of weight tiles, controller always on |
| Accounted energy | [20 W at 10¹⁵ attempts/s](https://www.computer.org/csdl/journal/mc/2018/03/08118143/13Jkr9Oz0GN) gives 20 fJ/attempt including overhead | 16.1 pJ/base MAC for one 2-bit fetch | 0.245730 pJ/useful base MAC including context and conversion |

**Evidence boundary.** Energy ranges above are sensitivity inputs. [Antepara et al., table 3](https://escholarship.org/content/qt6189368s/qt6189368s_noSplash_8589457fdac04188de748390daac1128.pdf#page=7) fit GH200 HBM/L1 datapaths at 2.99/0.29 pJ/bit and totals at 11.68/1.45. A cache includes control.
[5 nm INT4 silicon](https://hc2023.hotchips.org/assets/program/conference/day2/Keynote%202/Keynote-NVIDIA_Hardware-for-Deep-Learning.pdf#page=54) reached 95.6 TOPS/W at 50% density. [IBM mixed-signal silicon](https://research.ibm.com/publications/a-64-core-mixed-signal-in-memory-compute-chip-based-on-phase-change-memory-for-deep-neural-network-inference) reached 9.76/2.48 TOPS/W in one/four phases with 8-bit I/O. At two ops/MAC these imply 0.0209 and 0.205/0.806 pJ per counted MAC under different conventions.
At 2 Hz the high local estimate alone consumes 20 W. Release failures, resting metabolism and spike costs matter. Never multiply the five effects into a brain speedup.

## Four physical checks before routing
- **Transport.** One use of b bits costs bh/m MAC energies. At h=8, SRAM e=0.2 pJ/bit and m=0.1 pJ/MAC, h/e=40 (range 10–100), INT4 fetch/m=320 (100–800), FP8=640 (200–1,600). Including arithmetic, INT4 HBM/SRAM=32.1/0.9=107/3. Reuse divides only the fetch.
- **Wiring.** [Rent's rule](https://pubmed.ncbi.nlm.nih.gov/20421990/) estimates crossing terminals k·nᵖ. At equal unit pitch, square and cube cuts carry L√n and n^(2/3) tracks. For n=2³⁰, L=k=8, p=0.6, demand 2,097,152 exceeds capacities 262,144 and 1,048,576 by 8× and 2×. This 4× geometry ratio assumes equal pitch. Fan-in counts local branches too.
- Eight usable 40 nm pitch layers give 200,000 crossings/mm before blockages. At an assumed 0.2 fF/µm and 0.7 V, one 1 mm line cycle costs CV²=98 fJ. Folding neighbors together (HWI-445.1) helps only if routed traffic falls.
- **Sparsity.** Active fraction q gives ideal dynamic gain 1/q=50–100×. With 10% ungateable work it is 1/(0.1+0.9q)=8.47–9.17×. For [32-lane warps](https://docs.nvidia.com/cuda/archive/12.4.0/cuda-c-programming-guide/index.html) and independent lanes, busy probability 1−(1−q)³² is 96.5663% at 90% zeros. Half idle takes 97.8572% zeros. This is an issue model. Predication, compaction and structured sparse kernels differ.
- **Signal.** Iⱼ=ΣᵢGᵢⱼVᵢ. A 1 µS path at 0.1 V for 10 ns dissipates GV²t=0.1 fJ. Signed weights need differential paths or offsets. Passive RC gives exp(−t/RC), while [dendritic nonlinearities](https://pubmed.ncbi.nlm.nih.gov/31896716/) require a separate mechanism. A 1 ns pole needs 7 ln 2=4.852 ns for 6-bit half-LSB settling.
- With [k=1.380649×10⁻²³ J/K](https://physics.nist.gov/cuu/Constants/Value/k.html), [sample noise](https://www.analog.com/media/en/training-seminars/design-handbooks/Practical-Design-Techniques-Sensor-Signal/Section5.PDF#page=34) σ²=kT/C and [ideal quantizer RMS](https://www.analog.com/media/en/training-seminars/design-handbooks/Practical-Analog-Design-Techniques/Section4.pdf#page=4) Vpp/(√12·2ᵇ), thermal parity needs C≥12kT·4ᵇ/Vpp².
- At 300 K, 0.2 Vpp, 1–100 fF gives 4.83–8.15 thermal bits. Six/eight/ten bits need 5.09/81.43/1,302.94 fF. Equal independent noise powers cost another half bit combined. Mismatch, IR drop, clipping and drift lower precision. Six bits are lossy here. A 128-term ternary dot on integers −127 through 127 can take 32,513 values, requiring 15 bits for exact recovery.

## Two tiers and a reproducible crossover
**Tier 0.** Freeze a ternary dictionary in two bits per weight, including zeros. Metal links, mask ROM with digital MACs or fixed differential conductances encode it. Drivers and sense circuits remain active. A base revision needs new masks or slow reprogramming. Parasitics require extraction and calibration. [Taalas reports hardwiring plus LoRA](https://taalas.com/the-path-to-ubiquitous-ai/). Its claim supplies no cell cost here.
**Tier 1.** SRAM state cₜ chooses a block mask M before drive, then y=(M⊙A)x+U[C⁻¹(Vᵀx)] with optional output gain and bias. Route per token from a changing activation summary. Replace the full adapter with frequency f per token. The budget uses precomputed 8-bit U,V,C⁻¹ and includes no online inversion or training.
**Unit of work.** N=32 serial d=4,096 square projections per token, rank r=8, weight bits b=2, tile side T=128, skipped fraction s=7/8, f=1/64. Attention scores, KV traffic, embeddings, host, cooling and quality changes excluded. Add common work to both before predicting end-to-end gains.

| Batch-one model | Dynamic energy/token | Time/token | Energy ratio vs fabric | Time ratio vs fabric |
|---|---:|---:|---:|---:|
| Dense GPU | 8.6436216832 mJ | 27.962027 µs | 524.1516× | 12.3889× |
| GPU reading only selected weights, free routing and residual | 1.0804527104 mJ | 3.495253 µs | 65.5189× | 1.54861× |
| Proposed one-phase array | 16.49069056 µJ | 2.257024 µs | 1 | 1 |

The dense comparison saves **0.00862713099264 J/token** in this model. The routed comparison saves **0.00106396201984 J/token**. With assumed 70/10 W background added over each runtime, energy ratios fall to 271.40×/33.92×. No chip speed or quality parity was measured.

**What routing adds.** An ungated frozen array without the residual costs 83.55053568 µJ and 10.24 µs. Paying for context and enabling 128 tiles buys 5.067× lower energy and 4.537× speed. Savings require ≤949 live tiles for energy and ≤896 for time. The rest of the dense GPU comparison comes from changing hardware and data movement.
- GPU with M base MACs and B tokens sharing weights uses E=M(8b/B+0.1) pJ, t=max(Mb/(38,400B), M/250,000) ns. B=2 already beats fabric time per token for ideal routed batching. Dynamic energy crosses at B=109.792. Batching changes throughput and queueing.
- Let K=(d/T)², L=ceil((1−s)K/u) live tiles at target fill u, P=2dr+r², H=8P+K bits per layer, a phases, X=ADC+DAC=8+2 pJ per output/input pair. One shot includes all signed paths. Digital proxy sets X=0 and needs its own measured product cost.
- E in pJ = NL[a(0.04T²+TX)+24Te] + N[10,000+He+0.1P] + f·8NP(8+e). Terms are array with 8-bit in/16-bit partial out, controller with SRAM reads, and external refill. At u=a=1 they cost 10.443817, 3.895194 and 2.151680 µJ.
- t in ns = N[10a·ceil(L/32)+10+max(H/32,000,P/4,000)] + f·8NP/2,000. Assume balanced ports, serial stages, 1.2288 TB/s local tile traffic, 4 TB/s context SRAM, 4 TMAC/s controller and 250 GB/s refill. Routing, mask updates and merge must fit 10 ns and 10 nJ/layer.
- Capacity requires NH+524,288 ≤ 4 MiB in bits. Rank 15 fits, 16 spills. [3/5 nm bit cells](https://www.meti.go.jp/meti_lib/report/2022FY/000632.pdf#page=292) ≈0.0199/0.021 µm² motivate testing 0.033 µm²/bit SRAM including overhead.
- Die µm² = 12M logic + 2²⁵·0.033 SRAM + 32T·200 shared converter ports + NK·128 local switches + Nd²b·z. Assumed effective z=0.006 µm²/bit includes sign encoding. At 32 mm² require z≤0.012926012 (rounded). Base-only SRAM costs 35.4335 mm². Die wins below z=0.01612369 or from N=18 at nominal z. Sparsity leaves fixed area unchanged.
- Resulting useful density is 1.2105 TMAC/s/mm². No matched GPU package area is assumed. Sweeping z to 0.020 raises area to 39.596 mm². Layout and port sharing are unproven.

## Four ways to kill it

| Failure | Survival test, other inputs fixed |
|---|---|
| 1. Converter energy or delay | X/T exceeds the 0.04 pJ core below T=250. Conversion exceeds all other tile energy below T=130 for a=1. To beat routed GPU energy require X < (E_GPU−E_at_X=0)/(NLaT), nominally 2,039.3465 pJ. At T=16 and a=4 the limit is 62.175 pJ. X=80 loses at 1.37951 mJ and 288 mm². Nominal shot must stay below 59,021/3,000 ns. Four phases at 10 ns lose on time. |
| 2. Frozen weights become obsolete | For per-version cost F, net saving g/token and throughput R, require g>0 and lifetime >F/(gR). Hypothetical USD 10M and USD 1/M tokens need >10¹³ tokens/version. At USD 0.10/kWh dense dynamic savings alone need 41,728,820,427,917,940 tokens. Include yield, replacements and lost sales in F. Renew adapters only while quality holds. |
| 3. Fragmentation and state churn | Against routed GPU time require L≤224 at f=1/64, hence u≥4/7. Scattered 1/8 activity touching all tiles takes 11.217024 µs even granting fine masking. At L=128 require f<1003/6150, or ≥7 tokens between periodic full switches. A full switch every token takes 10.522624 µs total. |
| 4. Additive-key XOR | Each fixed linear score on row+column keys has Δ=S₀₀+S₁₁−S₀₁−S₁₀=0. XOR needs Δ=−2 for 0/1 targets. Strict binary separation also contradicts equal diagonal sums. Add a joint feature such as ij so i+j−2ij works. A nonlinear selector can supply it. Nonzero Δ alone never guarantees recall. |

## Exact links to the local work
- [SchurEig](../braid_schur_eig/SCHUR_EIG_BRAID_TREATISE.md) telescopes ∏(1+Sₜ)=det ΣYY,0 / det ΣYY,T. For invertible A, C and D=C+VᵀA⁻¹U, det(A+UC⁻¹Vᵀ)=det A·det D/det C and its inverse is A⁻¹−A⁻¹UD⁻¹VᵀA⁻¹. A mask can invalidate a cached solve. Refactoring dense D costs O(r³) after forming it. The forward residual needs no A⁻¹.
- [HWI-471.1](../../../cartography/PI_IDEAS_LEDGER.md#L119) minimizes ½iᵀRi subject to Bᵀi=I. With fixed boundary voltages, interior elimination gives DtN Λ=LBB−LBI LII⁻¹ LIB. Conductance changes g·vvᵀ are rank one. Ground before inversion. Reciprocal passive networks constrain signs and symmetry. Arbitrary learned matrices need extra circuitry.
- [S258, HWI-472.1](../../../track-s258-silicon-conductive-medium/STAGE1_SUMMARY.md) Arm 4A simulated 12.10–16.82 pJ per 30-variable solve, no SPICE binary or tapeout. Arm 4B measured 8.73× peak GPU speedup, falling to 0.96× at 112 KiB past 99 KiB. RTX 3080 Laptop global memory differs from HBM3e.
- HWI-473.1 found a 48 KiB CPU cache boundary. HWI-477.1 tile pressure cut load variation 5.13× on one shift, yet lost 0.0528 F1 on another. Arm 1 failed to beat matched random routing on F1. Test accuracy separately.
- [03-lop3-net](../../portals/ml_wave_dec20/weird_silicon_repo/03-lop3-net/README.md) encodes 8-bit truth tables in active GPU instructions. Fashion fast reports 114.2 KiB code and zero weight LDG. Instruction fetch remains. The proposed [SiliQuant](../../../track-s32-siliquant-tpu-bounds-residual-lut/SILIQUANT_TPU_BOUNDS_REPORT.md) variant uses ternary A plus rank-r error correction. Exact correction requires residual rank ≤r with representable factors.
- [Paired-RoPE](../BRIEF_PAIRED_ROPE_HERMITIAN_CPU_PROBE.md) uses φ=(Re,Im)(conj(u)v) invariant to common phase. A fast memory Fₜ=γFₜ₋₁+yₜφ(kₜ)ᵀ reads Fₜφ(q). Bound its rank or pay for full state. [XOR audit](../strike_quad_ridge_xor/SOP27_WHY_PEEL_QUAD_RIDGE.md) saw 8×8 roll features recover from 16.41% to 100% without rotation. This gives no language-model gain.

## Build in this order
1. **GPU.** Keep a 256² two-bit base (16 KiB) and rank-8 factors in shared memory. Use LOP3 for ternary selection, four of 32 input groups per output block, and a small Schur solve against a direct CPU oracle. Sweep batch, shuffled masks and spill. Compare packed dense, routed and matched-random on held-out loss, XOR, DRAM bytes, p95 time and integrated joules. Require equal quality and lower time and energy.
2. **FPGA + Sky130 simulation.** Drive a 128² ROM with a BRAM mask controller. Replay the same traces through extracted Sky130 differential RC columns in ngspice. Sweep mismatch, temperature and load. Count conversion, reset and merge. Reject if 6-bit error budget or 10 ns target fails. FPGA timing cannot certify analog energy.
3. **ASIC.** Place and route one bank with 32 shared ports, converters and 4 MiB SRAM. Compare a digital ROM bank at equal accuracy. Scale only after measuring effective bit area, port contention, leakage, yield and update cadence against all four limits. Stop before masks if the routed GPU wins.

Reproduce with `python3 -I -B physics_budget_and_crossover.py`, then add `-O` or `-W error`. Exact rational boundaries print beside rounded values.
