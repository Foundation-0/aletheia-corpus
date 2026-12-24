# When a neural network fits in the instructions

Wave 1B · 23 December 2026 US Central · CPU audit · A and B

## Layer 1 · What to build

**Use this for decisions whose inputs are already bits.** A thread takes the same yes/no question about 32 different examples, puts the answers in one register, and combines three such registers with one instruction. The instruction itself says what answer to give for every combination. A small classifier can run without looking up a separate array of weights. The processor still fetches instructions, reads inputs and writes outputs.

The best reason to try this is also the reason to be careful. In the [Fashion-MNIST timing file](https://github.com/alesha-pro/weird-silicon/blob/ebcce89/03-lop3-net/metrics/fashion_mnist_bench_mlp_match.json), 262,144 prepacked examples take **33.79 μs**. Preparing the bits alone takes **872.14 μs**. Including preparation and byte output gives **906.86 μs**, slightly slower than the small FP16 model's **869.55 μs**. The latter also gets **87.47%** right against **84.63%**. A producer that already emits bit planes changes the decision. A separate conversion kernel can consume the entire saving.

**The strongest transfer is a small exact compiler test.** A single three-input gate has just 256 possible programs. We checked every one. On three ordered thresholds of one number, only four input combinations occur. Every table then has a unique equivalent XOR-with-constant rule on those four combinations. This gives a way to distinguish genuine nonlinear interactions from apparent complexity caused by unused cases. It does not make a single already-native LUT cheaper.

**The parity wall has a precise boundary.** If three wires are shuffled reversibly inside a larger machine, spectators force an even permutation. A neural gate may erase two inputs. With saved wires and one temporary result, two gates can even implement a four-wire odd permutation. A random circuit's mixing rate therefore cannot predict the classifier's accuracy.

Priority order for Wave 2 is to verify the compiler and measure conversion costs before allocating a training run. The companion [routing and decoding report](NEURALSPLICE_INKLING_WHY_PEEL_CONVERGENCE.md) gives the decision this sidecar could make. It must have a safe fallback.

## Layer 2 · Source boundary and independent checks

The source is [Alexey Fateev's seven experiments](https://github.com/alesha-pro/weird-silicon/tree/ebcce89e15776bab8c2f66d53dfe10059afea678), main `ebcce89e15776bab8c2f66d53dfe10059afea678`. Relative file citations in the central analysis start at [03-lop3-net](https://github.com/alesha-pro/weird-silicon/tree/ebcce89e15776bab8c2f66d53dfe10059afea678/03-lop3-net). Snapshot at 00:19:50 UTC on Dec 24. One branch, eight open PRs. A byte inventory covered all 175 tracked files, including binaries. The seven directories contain 15, 24, 16, 18, 18, 62 and 18 files plus four root files. Parsed 69 Python files and 43 JSON files across the seven. The source inventory and selected runtime tests have different scopes. No retraining, GPU, device counter, Lean build or deployment here.

Evidence labels below distinguish **reported** upstream numbers, **replayed** CPU observations, **exact** finite identities, and **proposed** tests. The source's [NOTICE](https://github.com/alesha-pro/weird-silicon/blob/ebcce89/NOTICE) records MIT for the initial `063d4e4` release and [MITNC-1.0](https://github.com/alesha-pro/weird-silicon/blob/ebcce89/LICENSE) at this snapshot. Git shows zero changes under 03 between those commits. Use independently written logic for downstream PRs and preserve provenance. No Claude involvement.

### 1 · From examples to a byte

[Layers](https://github.com/alesha-pro/weird-silicon/blob/ebcce89/03-lop3-net/lop3_net/layers.py#L15) `lop3_net/layers.py:15` concatenates threshold-major planes $x_{rp}=1[I_p/255>t_r]$. The two result files both have $D=3·784=2352$. Fashion uses $(.08,.35,.68)$ and digits $(.15,.50,.80)$. The CUDA packer compares bytes strictly against the floored cutoffs $(20,89,173)$ and $(38,127,204)$. No pixel ambiguity at those particular cutoffs.

`train.py:109` uses a seeded 55,000/5,000 split and keeps candidates with fit-set standard deviation above .05. Each branch either samples three distinct feature indices per first gate or preselects up to `k_in` distinct indices for the branch. Later triples use cycles of random permutations for the first wire and two distinct alternatives, with no requirement of balanced fan-out for those alternatives (`lop3_net/layers.py:112`, `lop3_net/layers.py:159`). Separate branches feed $C v$ output bits each. For $B$ branches, depth $d$, hidden width $w$, and $v$ votes per class, gate count is $B[(d-1)w+Cv]$. No learned wire router. The maximum number of raw leaves feeding one gate is $3^d$, often fewer because paths overlap.

For $u=(a,b,c)$ and $m=4a+2b+c$ the eight logits are independent parameters, not a categorical distribution over 256 programs. With $b_j(m)$ the bits in that order, let

$$
p_m=\sigma(\theta_m/\tau),\qquad
\lambda_m(u)=\prod_{j=1}^3[b_j(m)u_j+(1-b_j(m))(1-u_j)],\qquad
h(u)=\sum_{m=0}^7\lambda_m(u)p_m .
$$

The code interpolates along $c$, then $b$, then $a$. On the Boolean cube it selects a single corner. Inside it, the product is the *independent Bernoulli* extension. Two wires with a shared ancestor need not be independent. For identical fair bits the true XOR is always zero, whereas XOR evaluated at their two marginals is $1/2$. The extension is a training surrogate even before rounding. Its local derivative is $\lambda_m p_m(1-p_m)/\tau$. Each input derivative interpolates differences of adjacent entries. Unvisited corners receive no direct gradient on hard inputs, saturation suppresses learning, and flat downstream tables attenuate upstream gradients.

[Training](https://github.com/alesha-pro/weird-silicon/blob/ebcce89/03-lop3-net/train.py#L145) `train.py:145`, `train.py:172`, `train.py:197` and `lop3_net/layers.py:303` distinguish three modes.

* Actual training uses $N(0,0.25^2)$ logits, zero residual bias, $\tau=1$, `hard_ste=False`, and cross-entropy on $\sum_{b,j}h_{bcj}/T$. CLI defaults are $T=7$, Adam at .025 decaying by cosine to .002, batch 512, 180 epochs, seed 42, no flips. Only the final learning rate follows from the default, and the archived JSON does not pin every argument.
* Optional STE uses $1[\theta>0]+p-\operatorname{stopgrad}(p)$. It gives discrete forward values with a surrogate gradient. No evidence of deployed STE training, temperature annealing or hard bit-flip search in 03. Validation at epoch 1, each twentieth epoch and the end selects the highest discrete accuracy, preferring the later tie.
* Export at `lop3_net/layers.py:94` is $t=\sum_m 2^m1[\theta_m>0]$. Zero maps to zero. `forward_discrete` gathers the corner directly. A branch votes, classes sum, and the first maximum wins. One byte replaces eight floating logits for the function alone. Routing is additional information.

**Reported learning dynamics** from [Fashion](https://github.com/alesha-pro/weird-silicon/blob/ebcce89/03-lop3-net/metrics/fashion_mnist_lop3_summary.json) and [digits](https://github.com/alesha-pro/weird-silicon/blob/ebcce89/03-lop3-net/metrics/mnist_lop3_summary.json). Percentages are soft/discrete.

| Data | Gates | Epoch 1 validation | Selected validation | Epoch 180 validation | Test | Recorded seconds |
|---|---:|---:|---:|---:|---:|---:|
| Fashion | 3,840 | 73.20/72.50 | 85.24/85.00 at 80 | 85.18/84.68 | 84.67/84.63 | 270.90 |
| Digits | 3,392 | 79.60/78.84 | 93.06/92.96 at 180 | 93.06/92.96 | 93.53/93.30 | 277.81 |

The timer includes work through export/verification. The reported discrete and GPU comparison is 100,000/100,000 votes and 10,000/10,000 predictions per dataset. The code tests the votes path with NumPy-packed inputs. This alone does not certify the separate timed byte packer or every generated entry point. FP16 baseline accuracies for hidden widths 64/32, 128/64, 256/128, 512/256, 1024/512 are respectively 87.47, 88.33, 89.47, 89.96, 90.39% and 97.24, 97.98, 98.07, 98.34, 98.51%. Dense baselines use all 60k examples, AdamW, 35 epochs and Fashion flips. The name `mlp_match` does not establish matched quality. The training script's defaults produce 3,840 gates and **two** planes. No checkpoint, explicit run config for both models, complete cubin or full disassembly is tracked. The README benchmark invocation uses `--baseline` where `benchmark_and_profile.py:598` requires `--dataset` and accepts `--mlp-key`.

**Replayed on CPU.** The actual packer round-tripped 1,025 × 13 bits into a $(2,13,32)$ allocation with 33 live words per feature. Two seeded tiny depth-three, two-branch networks with and without direct input gave identical hard-STE and discrete votes. In both, 292 of 1,025 synthetic soft decisions differed from hard decisions. This is a control on untrained logic. Direct depth one with width 8 versus 6 output wires failed at 16 versus 12 columns. Two branches with `k_in=17` clamped to 13 produced an out-of-bounds index 28 for length 26. These reproduce two #2 defects without implicating the published ten-class shapes.

### 2 · What gets executed and moved

[NVIDIA PTX](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#logic-and-shift-instructions-lop3) defines the table convention by feeding the function the masks `F0,CC,AA`. For lane $j$ the output of `lop3.b32` is bit $4A_j+2B_j+C_j$ of the immediate. Each thread handles a word of examples, a full warp 1,024 examples. For sample $s$, $w=\lfloor s/32\rfloor$, $j=s\bmod32$, feature $i$ goes to bit $j$ of word

$$
32(D\lfloor w/32\rfloor+i)+(w\bmod32).
$$

The allocator pads to a whole warp, the launch masks inactive words, and the consumer discards invalid tail bits. Adjacent threads read a 128-byte feature span. `benchmark_cpp.cu:21` transposes through a 32×33 byte shared tile with 32×8 threads. Only the first warp builds the masks. In that packer adjacent **stores** across pixels are 128 bytes apart. Coalesced inference loads do not guarantee coalesced preparation. A producer-side ballot across examples is the first optimization to price.

[Compiler](https://github.com/alesha-pro/weird-silicon/blob/ebcce89/03-lop3-net/lop3_net/compiler.py#L70) `lop3_net/compiler.py:75`, `:167`, `:248` and `:331` reuse two register banks and emit empty compiler memory barriers between branches. Each class reduces bits by column. A full adder emits XOR3 `96` and majority `E8`, preserving $a+b+c=s+2h$. Half-adders are C XOR and AND. Define $b=\mathrm{bitlength}(Bv)$ and $q=\mathrm{bitlength}(C-1)$ for $C>1$. The comparator starts at $x_0\land\neg y_0$ and folds from low to high via `B2`, replacing the prior comparison when bits differ. `CA` selects the winning vote planes, skipping the last unneeded update. Class-index planes update with OR/AND. Strict greater-than keeps the first class. The fast output stores $q=4$ planes, 0.5 byte/sample at full packing. A conventional word popcount would destroy sample identity.

**Exact static source count.** One explicitly emitted PTX instruction per gate per live thread, plus $2BC F(v)$ for within-branch full adders, $C A(B,v)$ for accumulation, $(C-1)(b-1)$ comparisons and $(C-2)b$ vote muxes. Here $F(n)=\lfloor(n-1)/2\rfloor+F(\lfloor n/2\rfloor)$ for $n>1$ and zero otherwise. `verify_lop3_and_splice_math.py:186` counts each three-input accumulation column, one instruction on the terminal bit and two elsewhere. Independent execution of the upstream source emitter with stand-in wires and immediate 42 confirmed both counts.

| Shape $(B,d,w,v)$ with ten classes | Neural | Tree | Accumulate | Compare | Mux | Inline PTX/body |
|---|---:|---:|---:|---:|---:|---:|
| CLI defaults (16,4,60,6) | 3,840 | 960 | 600 | 54 | 56 | **5,510** |
| Example (16,4,54,5) matching digit gate count | 3,392 | 640 | 600 | 54 | 56 | **4,742** |

The second shape is a witness, not recovered metadata. Even 3,840 alone does not force the first shape. For a known body multiply its inline count by $\lceil N/32\rceil$ for the logical thread count. Count warp issues separately. Compiler folding, C arithmetic lowered to LUTs and addressing change the final machine count.

**Reported sm_86 static census** from the two summary JSONs, 16 bytes per instruction. All four report 255 registers/thread and zero local stores/loads or spill bytes.

| Dataset and output | Total | Code bytes | LOP3.LUT | LDG | STG |
|---|---:|---:|---:|---:|---:|
| Fashion planes | 7,312 | 116,992 | 6,493 | 778 | 4 |
| Fashion bytes | 7,784 | 124,544 | 6,637 | 778 | 32 |
| Digits planes | 6,432 | 102,912 | 5,732 | 665 | 4 |
| Digits bytes | 6,904 | 110,464 | 5,876 | 665 | 32 |

**Trust boundary.** `lop3_net/compiler.py:582` counts loads by opcode. `lop3_net/compiler.py:622` assigns the weight-load count the literal zero. There is convincing source evidence in the pointer interface and immediate operands, but no independent load-provenance proof in that field. Only partial [SASS](https://github.com/alesha-pro/weird-silicon/tree/ebcce89/03-lop3-net/sass) is available. `lop3_net/compiler.py:612` compares code bytes to a fixed 131,072-byte budget. A size test proves neither the instruction-cache hierarchy nor residency. Registers near the architectural limit can constrain concurrent warps. “Zero” refers to a separate weight array. Instruction bytes, registers, input/output and code fetch all cost resources.

For $L$ 32-bit input loads and four stores, requested bytes per full thread are $4(L+4)$. Fashion gives 3,128 B or 97.75 B/sample, digits 2,676 B or 83.625 B/sample. Static LUT word operations per requested byte are $6493/3128=2.076$ and $5732/2676=2.142$. Useful neural bit evaluations per byte are 39.284 and 40.562. These are different units. Full allocated inputs cost 294 B/sample before padding and the raw image costs 784 B. Repeated addresses, cache fills, instruction misses and transaction granularity prevent interpreting these ratios as measured DRAM intensity. For a consistent unit, a roofline bound is $\min(P_\text{word}/(\#\mathrm{LUT}/32), BW/B_\text{sample})$. Use actual issued operations and measured traffic for a device prediction.

### 3 · Read the clocks before choosing a baseline

All rows below are **reported**, from the [four benchmark JSONs](https://github.com/alesha-pro/weird-silicon/tree/ebcce89/03-lop3-net/metrics). RTX 3090, CUDA events. “Packed” and “sum” compare to the same C++ cuBLAS FP16 model. The sum is two separately timed kernels, pack plus byte inference (`benchmark_and_profile.py:235`), without host transfers. Peak uses 262,144 examples. Cold uses 65,536 and rotates 308.3/411.0 MB input rings.

| Data vs hidden sizes | Packed / FP16 M samples/s | Packed ratio | Pack + byte μs | Sum ratio | Cold packed / FP16 M samples/s | Cold ratio | Effective GB/s |
|---|---:|---:|---:|---:|---:|---:|---:|
| Fashion 64/32 | 7758.05 / 301.47 | 25.73× | 906.86 | **0.96×** | 3205.0 / 219.3 | 14.61× | 313.3 |
| Fashion 128/64 | 7686.30 / 208.57 | 36.85× | 941.08 | 1.34× | 2996.3 / 175.1 | 17.11× | 292.9 |
| Fashion 512/256 | 7679.39 / 64.08 | 119.84× | 919.63 | 4.45× | 3098.3 / 61.1 | 50.67× | 302.9 |
| Digits 128/64 | 8727.67 / 208.98 | 41.76× | 936.75 | 1.34× | 3402.0 / 171.5 | 19.84× | 284.5 |

On the first row, the timings in μs for batches 1,024 / 4,096 / 10,016 / 65,536 / 262,144 are packed 14.55 / 16.79 / 16.82 / 17.76 / 33.79, sum 21.38 / 34.25 / 53.76 / 223.83 / 906.86, cuBLAS 33.41 / 33.66 / 59.83 / 286.36 / 869.55. The sum crosses more than once. At peak, eager/compiled FP16 and PyTorch `_int_mm` take 948.30/1931.49/1955.94 μs. `benchmark_and_profile.py:167` adds FP16 scaling and reclamping to INT8. Inputs are synthetic, including random 31-bit nonnegative packed words. The baseline's FP16 test accuracy comes from PyTorch, not an accuracy run of every timed backend. The cold ratio excludes packing. Effective GB/s is modeled at `benchmark_and_profile.py:334`.

The bandwidth duel (`benchmark_cpp.cu:253`, `benchmark_and_profile.py:406`) is a 256 MiB read stream repeated 120 times, not transformer decoding. In table order the solo rates are 880.4, 879.7, 867.0, 879.6 GB/s. For equal **491,520** classifications, LOP3 retains 99.79/99.84/101.30/99.86% and FP16 retains 95.61/94.68/88.14/94.59%. The stress comparison uses **4,096,000 vs 2,048,000** classifications and yields 98.82/98.79/100.26/98.96% vs 83.24/83.32/62.36/83.02%. Ratios above 100% are compatible with noise. At batch 4096 `dmon -s u` on hardcoded device 3 records 0.0% memory utilization vs 26.7/34.0/29.7/34.7%. This is a sampled utilization field. Nsight returned `ERR_NVGPUCTRPERM`. There is no measured zero-traffic, zero-contention or energy-per-op certificate.

### 4 · A — Walsh, parity and the cut

**Exact.** `verify_lop3_and_splice_math.py:67` checks each truth table using two transforms and a direct nearest-affine search. Write $s(x)=(-1)^{f(x)}$, $H_8[m,x]=(-1)^{m·x}$ over three bits and $W=H_8s$. The subscript 3 in WHT₃ counts variables, the matrix has order eight, $H_2^{\otimes3}$. A literal order-three real sign Hadamard cannot have orthogonal rows. $H_8^2=8I$, $\sum_m W_m^2=64$. Correlation with the closest signed character gives distance $4-\|W\|_\infty/2$. Boolean Möbius inversion gives algebraic normal form over $\mathbb F_2$. Set the zero polynomial's degree to zero for the table. “Peak gap” here means largest minus second largest absolute Walsh coefficient **with multiplicity**.

| Degree | Count | Absolute spectrum, sorted | Affine distance | Peak gap | Truth weight parity |
|---:|---:|---|---:|---:|---|
| 0 | 2 | 8 and seven zeros | 0 | 8 | even |
| 1 | 14 | 8 and seven zeros | 0 | 8 | even |
| 2 | 112 | four 4s and four zeros | 2 | 0 | even |
| 3 | 128 | one 6 and seven 2s | 1 | 4 | odd |

There are 70 balanced gates. The 16 affine tables cover the 8-bit truth-table cube to Hamming radius **2**, attained by every quadratic. Radius one fails already by $16(1+8)<256$. This is an exact finite covering result for logic approximation. An all-256 program library has zero table error. A memoryless single gate has no canonical Markov spectral gap. Peak separation, affine distance and derivative magnitude are different questions. For example, parity `96` has $W_7=8$ only, degree one and three essential inputs. Majority `E8` gives $(0,4,4,0,4,0,0,-4)$ and degree two. AND3 `80` has degree three yet lies one flip from a constant.

**Connection to real instructions.** The 120 immediates in the [Fashion excerpt](https://github.com/alesha-pro/weird-silicon/blob/ebcce89/03-lop3-net/sass/lop3_fashion_mnist_sass_lop3_excerpt.txt) split **0/9/40/71** by degree 0/1/2/3. This includes address logic such as offset `0090`. No inference about the learned distribution follows. At `0970`, `50` gives $(4,-4,0,0,4,4,0,0)$, and `0980`, `5d` gives $(-2,-6,2,-2,-2,2,2,-2)$. The probe also records `bb`, `23`, `B2` and `CA`. It checks 32 parallel lanes for every immediate, all eight full-adder and mux cases, all 16,384 unsigned seven-bit comparisons and tails at 1,31,32,33,1023,1024,1025,10000. The algebra checks complements and tie behavior independently of CUDA.

**Composition.** With sign inputs $s_i$, the output is $\sum_m(W_m/8)\prod_{i:m_i=1}s_i$. Substitution of upstream polynomials multiplies characters by XOR of their masks. Equal masks combine and may cancel. A depth-$d$ coordinate has ANF degree at most $\min(n,3^d)$, not necessarily that value. No fixed spectrum can be assigned to the archived layers without wires and bytes. Even wiring two identical upstream functions to XOR erases them. A deterministic irreversible transition can have collisions or fixed points. To quote a mixing gap one must specify a random kernel, state space and invariant measure.

**Comparison with [Foundation-0/ramanujan #7](https://github.com/Foundation-0/ramanujan/pull/7), `1406ede`.** This was an open branch, not main. Its 000115 operator chooses a uniform three-wire subset and uniform permutation of its eight patterns. For a single input this refreshes three bits. A character of support $r$ survives iff the triple misses its support. Thus $\lambda_r=\binom{n-r}{3}/\binom n3$, so the nonconstant gap is $3/n$. `verify_lop3_and_splice_math.py:124` builds the origin distribution independently and transforms it for $n=3,\ldots,8$, obtaining $1,3/4,3/5,1/2,3/7,3/8$. This argument works for every $n\ge3$. Refreshing only one designated output bit uniformly at a random coordinate instead would give $1/n$. That change of dynamics alone changes the answer.

For $n\ge4$ a reversible three-wire move lifts to $2^{n-3}$ disjoint copies. Its sign is $+1$. Products stay inside $A_{2^n}$. For ordered distinct $t=2^n-1$ inputs the missing image is determined, so parity separates two invariant sectors, also at $t=2^n$. The global gap is zero there. This does not prove generation of the full alternating group or compute all smaller-$t$ gaps. The probe checks adjacent generators on each small size. **Different parity** appears in a clean XOR oracle $(x,z)\mapsto(x,z\oplus f(x))$. Its sign on four bits is $(-1)^{|f|}$ because each true row swaps exactly one pair. The cubic ANF coefficient is exactly $|f|\bmod2$. All 128 cubics give odd lifts. AND3 followed by XOR with $z$, carrying $x$ forward, swaps just words 14 and 15. This needs a temporary and non-reversible internal computation. Adding a spectator duplicates the swap. It breaks no three-wire reversible theorem.

**The genuinely shared Hadamard operation.** For rows $u_i$ and Gram matrix $G$, the entrywise square is $\langle u_i\otimes u_i,u_j\otimes u_j\rangle$. It copies an index before contraction. Walsh multiplication uses the same diagonal restriction, $\chi_a(x)\chi_b(x)=\chi_{a\oplus b}(x)$. But applying a Walsh transform is a linear basis change, while an entrywise square can lose signs. For a sign-valued gate the pointwise square is identically one. `verify_lop3_and_splice_math.py:172` independently pairs the five-cycle Horn sign matrix (negative on cycle neighbors, positive elsewhere) with $G$ and $G\circ G$. The two integer cases give $429\to-347$ and $-4\to32$. From the recorded LiftedConeDefect inputs $S=21108989361466$, $L=7036242657860$, $A=S-L$, it checks $2S-3A=-(S-3L)=-261387886$. This last check validates the aggregate identity only. See `scratch/lpi292_hadamard_why_peel/verify_qwen_nn_peel.py:255` and [math0 #314](https://github.com/Foundation-0/math0/pull/314). No new universal cone theorem follows.

**Clebsch gives a constructive test.** On $\mathbb F_2^4$ with XOR generators $1,2,4,8,15$, the adjacency spectrum is $5^1,1^{10},(-3)^5$ where superscripts count multiplicities. For signs $z$, same-color edges number $20+z^\top A z/4\ge8$. Mask 7 reaches eight, mask 1 gives 24. The 3:1 mixture prices this at $3/64$ using denominator $16^2$. Condition on an ordered induced matching of edges 03 and 12 and label a vertex by whether it sees exactly two roots. `verify_lop3_and_splice_math.py:145` exhausts all 480 cases up to edge orientation and restores multiplicities. **Every cut is a single signed character**, 96 each at masks 7,11,13,14,15. The first four fit one parity LUT with suitable input selection and sign. Mask 15 requires two such instructions from raw bits by fan-in. All give $8/256=1/32$. This is conditional on the matching, with mask selection paid separately. It is not a global six-point bound. The source derivation is `scratch/lpi291_push_and_braids/braid_b/BRAID_B_PRICING_CLEBSCH_CONE.md:27` and `:43`.

### 5 · B — What is being quantized?

LUTs live in $\mathbb F_2[a,b,c]/(a^2-a,b^2-b,c^2-c)$. That ring has eight square-free basis monomials and 256 elements. The real multilinear extension agrees on Boolean vertices with the selected truth values. The compiled core executes with zero numerical multipliers per truth evaluation. Address arithmetic, input conversion, training and the dense network one might want to replace are separate.

| Object | Rate and compute denominator | Defensible comparison |
|---|---|---|
| Fixed LUT | 8 bits/gate or one bit per learned corner, 8/3 per input incidence only as bookkeeping | One inline LUT per 32 samples. Naive independent indices at $D=2352$ add $3·12$ bits. A 16-byte SASS instruction consumes code space. |
| `hA16BG128:b560s16` | 560 payload + 16 scale bits per 128 real weights = 4.5 bpw | Ball index, decode and real dot product. A LUT can implement a parity/check subexpression. |
| Ternary | $\log_2 3$ bits/symbol for uniform ideal coding, two bits for a direct fixed-width code, plus scales | Signed selection and accumulation still depend on activation type and layout. See [BitNet b1.58](https://arxiv.org/abs/2402.17764). |
| $E_8$ | A lattice has no unique bpw. Packed SQ4_E8Y uses 144 B per 256 weights = 4.5 bpw | Shared inverse scales and Hadamard can move to activations. A rotated dot product still has real operands. |

See `cartography/HF_MODEL_CATALOG.md:69`, [quant](https://github.com/Moissanite-Labs/quant) local `a932382` `README.md:27` and `README.md:166`. For Weft the transfer is exact packed input/output layout and a reference decode test. No equality between an arbitrary learned LUT and a lattice nearest-point rule has been exhibited. **000071 is a public-key lattice decoding reference.** The finite truth-table covering computation above is independent of it. I excluded work on cryptographic hardness or decoding attacks. No conclusion about that problem is needed for this rate comparison.

There is no representation-only PTX count for these dense formats. A source can use zero explicit `lop3.b32` while the optimizer emits many `LOP3.LUT`. For a parity of $m$ independent bits, fan-in gives $\lceil(m-1)/2\rceil$ ternary instructions for $m\ge2$, achieved with a final zero input if needed. Eight bits cost four, per thread, before shared-subexpression reuse. This is an exact unit for comparing an A16 syndrome subgraph. It says nothing about the whole GEMV. No joules/op are supplied. Measure $\int(P_\text{pair}-P_\text{base})dt/N_\text{valid}$ with matched work, report both absolute and incremental energy with uncertainty, and separately divide by the number of issued LUTs if available. A negative noisy difference is not free compute.

**S220.** `track-s220-kv2bit-ropebias-had16/STAGE1_REPORT.md:14` records Qwen2.5-1.5B perplexities 10.303 BF16, 21926.249 raw, 27286.695 sink only, 15.128 bias separation only and 14.242 for bias separation plus four sinks and the selected Hadamard at 2.0897 bpw. The Walsh-coherent stress composite at `:38` is 15.34 dB vs 9.89 randomized Sylvester. This is an empirical sensitivity. For $k_t=R_t(Wh+b)$, separate $R_tb$ before lossy coding and add its score back. A linear transform preserves the decomposition. A quantizer generally does not. With $x=\pm\mathbf1_8$ and $b=2\mathbf1_8$, the signs of $H_8(x+b)$ coincide while those of $H_8x$ differ. No downstream LUT can undo that collision. LUTs can follow a retained side channel or compute Boolean functions in the Walsh basis. They cannot rotate real magnitudes losslessly after thresholding.

**A stronger exact rescue.** For three increasing thresholds on one scalar, legal words are $000,100,110,111$. Every Boolean restriction equals $d\oplus\alpha a\oplus\beta b\oplus\gamma c$ there. Take $d=f(000)$ and coefficients equal to successive XOR differences. These four rows are affinely independent over $\mathbb F_2$. All 16 restrictions have 16 completions and exactly one affine completion. The probe enumerates them. For three unrelated pixels all eight rows may be reachable. A sampled absence is unsafe to treat as a forbidden row. Optimize only with a proved support invariant, and only where canonicalization removes loads or enables sharing.

### 6 · The other experiments and the author graph

Each sibling changes where a mapping is stored. The relevant comparison is the cost of getting into and out of that representation.

| Path | Actual mechanism and reported boundary | Local check or consequence |
|---|---|---|
| [01-silicon-bframe](https://github.com/alesha-pro/weird-silicon/tree/ebcce89/01-silicon-bframe), `01-silicon-bframe/README.md:14` | Motion vectors choose channel and spatial offsets on a 6×2 tiled luma canvas. Each step computes clip to byte of $\lfloor(w_0 A+w_1 B+16)/32\rfloor+o$. Eight stages of four frames, 1,152 parameters. Denominator and weights limited to avoid NEON overflow. Kodak24 25.04 dB, +13.17 dB. NVDEC 51.23 FPS, M5 Pro 76.38. Concurrent GEMM −1.93%. | CPU syntax audit saw 98,304 macroblocks, no residual, weights −48…48. FFmpeg decoded 33 frames after input IDR insertion, 25,952,256 luma positions. The standalone B-frame stream lacks that reference. `01-silicon-bframe/run_demo.py:283` skips hardware comparison on CPU. |
| [02-pte-tuning](https://github.com/alesha-pro/weird-silicon/tree/ebcce89/02-pte-tuning), `02-pte-tuning/pte_module.py:157` | Frozen 12288×4096 BF16 gate projection, 24,576 pages/layer. Eight layers 12 to 33 stride 3. Grouped remaps or swap-basis choice, optional Gumbel perturbation, softmax STE and budget pruning. One 4 KiB page is half a row. SQL/math exact 83.3/95.8% vs rank-8 LoRA 91.7/100%, despite 99.27/99.66% NLL-gain recovery. | Parsed both 32-byte headers' payloads as 8-byte pairs. 2,919 and 2,303 disjoint swaps, no cross-layer pair, 23,384 and 18,456 B. Physical bytes are fixed, effective $W$ changes. Reported GPU granule 2 MiB spans 256 rows. The CPU trick does not transfer at this resolution. |
| [04-lazarus-crc](https://github.com/alesha-pro/weird-silicon/tree/ebcce89/04-lazarus-crc), `04-lazarus-crc/README.md:53` | Model-generated candidates for four damaged source spans with surviving archival checksums. Reports 12/14 primary and 9/14 random exact recoveries. | Inventory and source scope only. Candidate recall bounds recovery. File integrity is a separate check from semantic similarity. |
| [05-codec-puppet](https://github.com/alesha-pro/weird-silicon/tree/ebcce89/05-codec-puppet), `05-codec-puppet/README.md:16` | A 224,142-parameter sender GRU selects motion vectors over portrait and mouth references. Receiver performs motion compensation. | Replayed CPU audit, 197,682 startup bytes then 450 P frames with zero residuals, 452 decoded frames, 44,433,408 bytes. At 25 fps the P-only 7.395 kbps becomes 95.254 kbps including startup. Missing `avc_atlas.py` affects rebuilding, not replay. |
| [06-shaper-net](https://github.com/alesha-pro/weird-silicon/tree/ebcce89/06-shaper-net), `06-shaper-net/README.md:18` | GSUB carrier glyphs, 16k word vocabulary, two 128-state recurrent tables, 128² readout. SST-2 85.83% on 1,821 vs random 47.61%, keyword FSM 59.58%. | Called system HarfBuzz on the supplied OTF. All 12 demo badges matched both reference and gold. This checks a small state-machine port, not test accuracy. |
| [07-kilo-pdf](https://github.com/alesha-pro/weird-silicon/tree/ebcce89/07-kilo-pdf), `07-kilo-pdf/README.md:20` | PDF type-4 stack programs under type-1 shading. 75-parameter depth initializer and 113-parameter residual field with five ray steps, or 1,024 routed SIREN experts. CoreGraphics parity PSNR 37.98/52.59 dB. | Both files, 7,144/50,101 B, have zero image objects listed by `pdfimages -list`. Rendering cost scales with output samples. |

The negative control is [TEX-KAN](https://github.com/alesha-pro/weird-silicon/blob/ebcce89/README.md#killed-experiments-tex-kan-no-go) `README.md:89`. Trilinear texture hardware matched its simulator closely yet took 1.046 ms per million points and lost to fused math. Correct lowering and useful acceleration require different tests.

**SOP-9.** All PR heads fetched and diffed against their merge bases. [#2](https://github.com/alesha-pro/weird-silicon/pull/2) generalizes the hardcoded four-plane unpacker and repairs both shape failures. [#5](https://github.com/alesha-pro/weird-silicon/pull/5) resolves CUDA tools and traces whether LDG address registers derive from argument zero. This is a heuristic with ABI and instruction assumptions. Include an unrelated-pointer mutation. [#3](https://github.com/alesha-pro/weird-silicon/pull/3) restores the motion atlas and changes device defaults. [#4](https://github.com/alesha-pro/weird-silicon/pull/4) changes hash invocation and cleanup. [#6](https://github.com/alesha-pro/weird-silicon/pull/6) adds a CPU B-frame reference. [#7](https://github.com/alesha-pro/weird-silicon/pull/7) adds a non-GPU harness. [#8](https://github.com/alesha-pro/weird-silicon/pull/8) caches Qwen adapter views. [#9](https://github.com/alesha-pro/weird-silicon/pull/9) adds its GIF only. No PR treated as merged.

**SOP-10/18.** [alesha-pro](https://github.com/alesha-pro?tab=repositories) was the sole human contributor returned. Paginated GitHub owner inventory 55/55, 38 originals and 17 forks. Public HF namespace inventory 25 models, 4 datasets, 1 Space, 2 collections. The reproducibility bundle contains inventories and ref checks. Branch/PR counts below include main.

* [llm.asm](https://github.com/alesha-pro/llm.asm) (4/49) is the hand-authored Ampere SASS line. [4x3090](https://github.com/alesha-pro/4x3090-llm-benchmarks) (4/2) archives 638 runs. [Laguna](https://github.com/alesha-pro/laguna-dflash-4x3090) (1/0) separates synthetic and fixed-content workloads. The [Strata fork](https://github.com/alesha-pro/Strata) shares upstream Niko1221/Strata with Warren's fork. Model, precision and hardware must be controlled before borrowing a speed.
* [Maya Inkling Mini](https://github.com/alesha-pro/maya-inkling-mini) (1/19) reports up to 131 plain and 231 DSpark tok/s on one 3090. It is a deployment baseline for KG-WS-4, subject to matching checkpoint and decode rules. [vllm-cross-model-kv](https://github.com/alesha-pro/vllm-cross-model-kv) (1/0) learns a Qwen3 0.6B → 1.7B KV map, reporting $R_K^2=.760$, $R_V^2=.625$, HellaSwag retention .940 and tail-PPL ratio 1.100. This is a better analog of the approximate Inkling bridge than exact layout translation.
* Prior art [Petersen et al.](https://arxiv.org/abs/2210.08277) relaxes two-input logic choices. The relevant change is independent trilinear table entries followed by immediate specialization. Neither Boolean completeness nor bit slicing is a new theorem here.

### 7 · Interposition and recursive why-peel

SOP-19 ran `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title Cube --text "<Cube text in operators>" --json`. Stage A is fixed incidence → multilinear selection → sign threshold → packed reduction. Stage B is restriction of a function to reachable inputs, quotient by pointwise equality, then a lane-preserving realization. RAG returned eight hits led by S216. Tool scores are lexical counts. The tool includes a seventh biological pillar in addition to the six named groups.

| Pillar | Score | Transfer or obstruction |
|---|---:|---|
| SiliQuant / Weft | 5 | Exact affine covering and bit layout, no dense rate equivalence |
| HoloSphere / SiliKernels / HoloEmit / SiliSense | 2 | Compile parity, vote and compare. Telemetry must include packing. HoloSphere state would need a proved Boolean interface. |
| math0 / quotient-lp / ramanujan | 2 | Characters, lifted signs and Clebsch masks. No path-cost guarantee from a Walsh spectrum. |
| Connectome | 1 | Triple incidence alone gives no biological dynamics. |
| OptiFab | 0 | A finite truth table could encode tolerance bins only after certifying reachable bins. No physical design data here. |
| Aletheia | 3 | Mutate bit order, comparator, packed lane and lift sign. Test an independent emitter. |
| Bayt al-Ḥikma | 0 | Place-value carry is the exact invariant $s+2h=a+b+c$. No historical priority inference. |

**Wall A, apparent spectral universality.** Why compact? A truth table is local. Why exactly eight bits? There are $2^8$ independent functions. Why does parity survive? The reversible restriction repeats permutations, while the classifier discards information. Why can't a single spectral number predict a layer? Wiring identifies variables and changes the polynomial.

* **T1 prototype** — Compare all 256 tables and actual instruction samples. A fixed offset convention and a partial SASS sample can bias a count.
* **T2 basis** — Walsh characters, ANF, nearest-affine enumeration and direct packed DNF agree on their shared invariants. They measure different kinds of complexity.
* **T3 inversion** — Preserve all source wires and lift to XOR with a target. Odd parity reappears exactly for cubics on four wires. Duplicate once and it vanishes.
* **T4 certificate** — The sign theorem and radius-two bound are tight under the stated hypotheses. A universal classifier gap remains undefined. The four-wire transposition refutes extending the sign restriction to arbitrary Boolean circuits.

**Wall B, apparent capacity and throughput ceiling.** Why fast? One instruction serves 32 examples. Why does this fail on raw inputs? The producer pays a transpose and thresholds. Why not infer a fixed 3,840-gate ceiling? Code layout, register pressure, cache sharing and available planes are independent variables.

* **T1 prototype** — Reverse the first benchmark by charging its measured pack cost. Check #2 and #5 before trusting other shapes or load provenance.
* **T2 metric** — Replace LUT/s with correct classifications per joule and valid decisions per end-to-end second. Include the accuracy-matched alternative and the refusal case.
* **T3 quotient** — Move packing to the producer. Restrict tables only with a proved address set. Collapse the three-threshold chain and compare against shuffled and independent wires.
* **T4 certificate** — A deterministic downstream function cannot distinguish equal codes. The biased sign collision proves this obstruction. The claimed cache and energy limits remain **FALSE_BEDROCK_SUSPECT** until measured. For the 64/32 comparison the exact budget from rounded times is $869.55-34.72=834.83$ μs. The observed packer exceeds it by 37.31 μs.

**Future-back and self-peel. Q1** The universal invariant sought in a successful compiler is equality at every reachable lane before the vote. **Q2** The erasure boundary is `lop3_net/layers.py:94` for logits and `lop3_net/compiler.py:248` for class reduction. Magnitude is lost at the former and per-gate identity at the latter. **Q3** The collision between entrywise multiplication and character contraction gives a cheap parity rule only with retained labels. Apply the inverse test to our own proposal. Replacing a native gate by an affine LUT still uses one instruction. Only eliminated inputs, shared expressions or a cheaper producer can repay the rewrite.

### 8 · SOP-22 and Wave 2 strike specifications

U-1 multiply useful work by sharing bit planes across gates. U-2 enforce the parameter-free truth-table and count invariants. U-3 charge the pack budget above at every batch. U-4 combine the producer with the exact candidate-set mask and compare to a ternary or A16 parity subgraph. U-5 feed only a draft-width suggestion to the independently verified controller in the companion report. Complexity beyond this boundary is a measured question.

**KG-WS-1 · Packed producer and classifier.** Targets [Moissanite-Labs/quant](https://github.com/Moissanite-Labs/quant) and [Moissanite-Labs/kernels](https://github.com/Moissanite-Labs/kernels) (GitHub resolves SiliKernels here). PR scope is a reference, emitter, microbenchmark and recorded cubin manifest. Start with seeded Fashion splits, publish full config, table bytes, wire ordering and truth-vector digest. Compare stand-alone transpose, producer ballot, and prepacked arms against the same discrete reference and FP16 64/32, plus a calibrated quality-matched small baseline. Run identical 1,024, 4,096, 10,016, 65,536 and 262,144 batches and the tail tests. Separate small online batches. Record raw-to-byte CUDA events, warm/cold wall time, requested vs measured traffic, stalls, machine instruction totals, register and spill counts, integrated NVML energy and a real co-running decode at matched outputs. Collect 30 randomized paired blocks after thermal stabilization, report medians and paired 95% bootstrap bounds. No hardware counters means withhold a cache attribution.

* Kill on **one** vote/ID mismatch, any unaccounted load or spill for the zero-spill claim, or failure to reject a planted extra weight pointer. For promotion require ≥84.5% Fashion, comparison within 0.25 percentage points of the matched control, lower 95% speed ratio >1.10 at both 65,536 and 262,144 including conversion, and co-run decode loss ≤2%. Require upper 95% energy ratio <1 for an energy claim. Otherwise retain only a labeled prepacked result. These are proposed gates.

**KG-WS-2 · Sign, reachability and compiler equivalence.** Extend [ramanujan #7](https://github.com/Foundation-0/ramanujan/pull/7) with a separate oracle theorem and [HoloEmit](https://github.com/Moissanite-Labs/holoemit) with an immediate/lane semantics test. Local `holoemit/README.md:22` already covers `96/E8/CA`. Add general truth addresses, `B2`, strict ties, tail masking and affine extension on a thermometer chain. Prove degree-three coefficient = truth parity = four-wire XOR-lift sign bit, spectator cancellation, and the conditional mask characterization. A clean Lean target quantifies over input words and lanes. Neither the small enumeration nor HoloEmit's ≤31-register allocation theorem verifies a 255-register cubin. Kill on one counterexample, accepted reversed-address or invalid-support mutant, undeclared axiom, `sorry`, native oracle or failed fresh kernel replay. For a performance PR also require fewer measured loads or instructions at identical outputs. Otherwise file only the proof and reference cases.

### Reproduction

Run the [standalone verifier](verify_lop3_and_splice_math.py) with `$HOME/.venvs/aletheia-gpu/bin/python3` and each of `-I -B`, `-I -O -B`, `-I -B -W error`, CUDA hidden. All three stdout SHA-256 values are `55648bc6c7b8919b8f26950011bba29177429548130665be53b19a3e777a4c31`. The separate journal mode and evidence manifest are described in [the companion](NEURALSPLICE_INKLING_WHY_PEEL_CONVERGENCE.md). No bare assertions or floating-point literals in the verifier. Eight targeted mutations failed as intended. The novelty claim is a tested connection and an engineering proposal, not a claim of first discovery.
