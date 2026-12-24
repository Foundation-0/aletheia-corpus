# SOP-27 Why-Peel × SOP-25 False-Bedrock Sieve — Strike 3

**Independent cross-family audit.** Read-only inspection of `strike3_orthogonal_primitives/`. No GPU jobs run, no Strike 3 files modified. All numerical claims verified against `expA_bayes.json`, `expB_nonabelian_scan.json`, `expC_monotone_eq.json`, `bayes_audit.json`, and source files.

---

## Experiment A — Answer-Directed Bayesian Design (CLEAN PASS)

### T1 — Why World IG collapsed to ~3.1% while Answer-Directed hit 94.60–94.93%

**The MI decomposition is exact and verified.** `I(W; O) = I(Y; O) + I(N; O | Y)` where `W` = full world (31 targets + 10 nuisance bits), `Y` = the answer variable (one target or one bit), `N` = everything else.

The mechanism is precise and numerically confirmed:

| Probe target | Prior balance | MI about probed variable | Source |
|---|---|---|---|
| Unvisited nuisance bit | Perfect (1:1) | `1 - h(0.05)` = **0.713603 bits** | `bayes_audit.json` |
| Best target row (k=15 or 16 of 31) | Imperfect (15:16) | **0.712995 bits** | `bayes_audit.json` |

The gap is **0.000608 bits** — tiny but strictly positive. World IG sees unvisited nuisance bits as *strictly* more informative than any target row (because 31 is odd, no target row can achieve a perfect 50/50 split). It therefore spends **all 10 probes on nuisance bits** (`choices[3]==list(range(10))` in `verify_bayes.py`). After 10 probes on bits it knows the 10 nuisance bits well but has learned almost nothing about the target — hence ~3.1% (249–278/8192, barely above the 1/31 ≈ 3.2% chance rate).

Answer-directed Bayes computes `EIG(Y; O | H)` — it recognizes that `I(N; O | Y)` is irrelevant to the task and only maximizes `I(Y; O)`. For a bit-target it directly scores each bit's posterior entropy reduction; for a target-world it restricts imbalance minimization to rows only (bits have exactly zero MI with the target factor under full support, as noted in the `bayes.py` comment).

**The +91.21 pp lead is the nuisance-domination tax.** World IG pays it; answer-directed refuses to pay it.

### T2 — Hidden fragilities in `bayes.py`

1. **Exact discrete table tractability.** The entire approach relies on exact integer posterior updates (multiply by 19 or 1) over a finite hypothesis space of 31 worlds × 2^10 bit configurations = ~31K hypotheses. This is only tractable because the space is tiny and discrete. For continuous or combinatorial hypothesis spaces (e.g., program synthesis, real-valued parameters), exact Bayesian updates are intractable and sampling-based approximations (particle filters, MCMC, variational inference) introduce error that compounds over steps.

2. **Greedy 1-step suboptimality.** The policy maximizes one-step expected information gain. `enumerate_policy` computes the exact expected MAP accuracy of the *greedy* design — not the optimal multi-step policy. For the cuts deck, greedy coincides with bisection (asserted `t.equal(out['answer'][1],out['bisect'][1])`) and bisection is optimal for prefix cuts. For the subset deck, greedy may be strictly suboptimal vs. lookahead. The "exact" numbers (94.93% cuts, 94.88% subset) are greedy-exact ceilings, not optimal-policy ceilings.

3. **Sensitivity to misspecified noise rate.** The score `r1 = .05 + .9*prob` hardcodes the 5% flip rate. The constant `0.28639695711595625` is exactly `h(0.05)`. If the true noise rate differs, the MI estimates are miscalibrated and the policy misranks actions. The experiment does not test robustness to noise misspecification.

4. **Benchmark structure bias.** The cuts deck (nested prefixes) makes bisection provably optimal — a best-case scenario. The subset deck (random 15-of-31) is harder but still small, low-noise (5%), uniform-prior. Real active learning involves larger spaces, structured priors, higher noise, and non-stationary environments.

### T3 — Highest-leverage Stage-2 unlock

**Active probe selection in ML mechanistic interpretability.** The exact pathology — world IG wasting budget on nuisance dimensions while the answer variable starves — is the central problem in interpretability probe design. You have a high-dimensional model (the "world") and care about one specific circuit or feature (the "answer"). Naive information-gain probe selection maximizes `I(model; probe)` and wastes budget on irrelevant dimensions. Answer-directed Bayes maximizes `I(circuit; probe | history)` directly. This is immediately applicable to:

- **Causal scrubbing / activation patching:** which intervention most informs the target hypothesis?
- **Sparse autoencoder feature selection:** which feature probe maximally reduces uncertainty about a specific behavior?
- **Experimental gate routing in Aletheia/Verge:** route compute to experiments that maximally inform the active hypothesis, not the whole model space.

### T4 — False-bedrock check

None found. The PASS is clean: exact integer arithmetic, FP64-verified, independent CPU audit (`verify_bayes.py`) confirms all MI orderings and leaf sums. The 9/9 planted faults caught include "world objective swapped in" — the experiment actively tests for the confusion it reports.

---

## Experiment 3a — Packed S₅ Parallel Prefix Scan (FAIL: speed gate only)

### T1 — The L=1024 crossover: exact diagnosis

| L | Parallel ms | Serial ms | Speedup | Parallel launches |
|---|---|---|---|---|
| 1024 | ~0.38 | ~0.23 | **0.61×** | 3 |
| 4096 | ~0.38 | ~0.98 | 2.45× | 3 |
| 8192 | ~0.43 | ~1.97 | 4.31× | 3 |
| 16384 | ~0.44 | ~3.96 | 8.37× | 3 |
| 65536 | ~1.40 | ~28.3 | 10.71× | 3 |

**Parallel time is nearly flat (0.38→0.44ms) from L=1024 to L=16384**, then jumps at 65536. This is the signature of **fixed kernel-launch overhead dominating at short L**. The parallel path (`scope.py:prefix`) makes 3 launches: `localprefix` (grid=numel/256), `localprefix` again (second level), `carry`. Each launch costs ~5–15μs on L4. At L=1024 with n=32 streams, numel=32,768, grid=128 blocks — each block does trivial work and the GPU is mostly idle waiting for launch overhead.

**Serial time scales linearly**: 0.23 → 0.98 → 1.97 → 3.96 → 28.3 ms. The serial kernel (`scope.cu:serial`) is a single launch, one warp (32 threads), each thread handling one stream with all state in registers. At L=1024 each thread does 1024 iterations of a 5-element packed compose — pure integer register ops, no memory traffic between iterations. The crossover is where serial's linear cost exceeds parallel's fixed overhead + distributed cost: between L=1024 and L=4096.

At L=65536, serial hits a memory wall (28ms vs expected ~16ms from linear extrapolation) — the stack array in global memory stops fitting in cache. Parallel also jumps (0.44→1.40ms) as grid size exceeds SM capacity (L4 has 58 SMs).

### T2 — Can `scope.cu` be fused/warp-shuffled at L≤1024?

**Yes.** The current `localprefix` uses 256 threads/block (8 warps). For short L, a single-launch design is possible:

1. **Single-block warp-shuffle scan.** For L≤1024 with n=32 streams: 32×1024 = 32,768 elements = 1,024 warps. One block of 1,024 threads (32 warps) handles one stream per warp using the existing `scanwarp` (Hillis-Steele via `__shfl_up_sync`), then a second warp-scan over the 32 warp totals, then broadcast. This eliminates 2 of 3 launches.

2. **Cooperative groups grid sync.** A single kernel with `cg::this_grid().sync()` replaces the multi-launch carry propagation entirely.

3. **Fundamental limit.** Even fully fused, parallel must write intermediate results to global memory and re-read them. Serial keeps everything in registers. For very short L, the memory traffic of parallel may still outweigh compute savings. The honest target is parity at L=1024, not beating serial by 1.5×.

### T3 — PR readiness for `Moissanite-Labs/kernels`

**Not yet ready.** The kernel is correct (0 errors in 99,287,040 outputs) and cleanly written, but:

- Needs the fused short-L variant (above) to avoid the 0.61× embarrassment at L=1024.
- The `compose` function is specific to S₅ packed in 16-bit words (3 bits × 5 elements). Needs generalization or clear documentation as an S₅-specific primitive.
- No comparison against existing scan libraries (CUB `DeviceScan`, modern GPU scan papers).
- The pairing/retration logic (`scope.py:pair`) is Python-side and would need kernel fusion for a production PR.

**Verdict:** correctness is PR-ready; performance story is not. Fix the short-L path first.

### T4 — False-bedrock check

None. Zero errors across all configurations. The order test (166 ordered noncommuting pairs distinguished) and crossing control (retraction requires nesting) are well-designed negative controls.

---

## Experiment 3b — Learned SO(4) Prefix Scan (FAIL: fundamental obstruction)

### T2 — CRITICAL EXACT SYMMETRY AUDIT (SOP-25b): CONFIRMED

**The brief's representation-theoretic claim is mathematically correct and computationally verified.**

**S₅ irrep dimensions:** 1, 1′, 4, 4′, 5, 5′, 6. Sum of squares: 1+1+16+16+25+25+36 = 120 = |S₅|. ✓

**Both 4D irreps send transpositions to det = −1:**

- **Standard 4D irrep** (subspace {x : Σxᵢ = 0} of R⁵): A transposition (i j) acts as a reflection on R⁵ (det = −1). The all-ones vector spans the complement and is fixed, so det on the 4D subspace = −1. Verified numerically: det = −1.

- **4′ = 4 ⊗ sgn:** Twisting by sgn multiplies det by sgn(g)^dim = (−1)⁴ = +1. So det(4′(τ)) = det(4(τ)) × 1 = **−1**. Verified.

**Therefore any homomorphism φ: S₅ → SO(4) factors through S₅/A₅ ≅ Z₂ (abelian).** The reasoning:

1. A 4D representation decomposes into irreps whose dimensions sum to ≤4.
2. The only irreps with det = +1 on all elements are: trivial (1). Sign (1′) has det = −1 on odd elements. Both 4D irreps have det = −1 on odd elements.
3. To get det(φ(g)) = +1 for odd g, you need an even number of "odd-det" blocks. Within 4D, the only possibilities are: 1+1+1+1 (all trivial), 1+1+1′+1′, 1′+1′+1′+1′ — all diagonal with ±1 entries, all **abelian**.
4. You cannot use a single 4 or 4′ block (det = −1 on odd g). You cannot pair 4+4′ (that's 8D, exceeds SO(4)).
5. **Every 4D representation of S₅ in SO(4) is diagonalizable with ±1 entries, hence abelian, hence kills A₅.**

**A₅ DOES embed in SO(4)** (via the 3D icosahedral rotation representation, SO(3) ⊂ SO(4), plus a trivial 1D block). But extending A₅ to S₅ requires adding a transposition, which forces det = −1, pushing the representation into O(4)\SO(4). **S₅ does NOT embed in any single SO(4) block.**

**Multi-head does NOT help.** `learned.py` uses `d//4 = 80` heads, each an independent SO(4) block. The scan composes matrices *within* each head. A direct sum of SO(4) blocks is a subgroup of SO(4)⁸⁰ — each block individually has det = +1 and each block individually cannot faithfully represent S₅. The obstruction is **per-block**, and multi-head replicates the obstruction 80 times rather than circumventing it. The brief's intuition is correct: "a direct sum of SO(4) blocks STILL has det = +1 per block and STILL kills A₅ in every single block."

**What the model actually learned:** The commutator norm is 0.35–0.51 (nonzero — the frames learned *some* non-commuting structure), the serial scan error is ~1e-6 (the scan is computed correctly), and det error is ~5e-7 (matrices stay in SO(4)). But S₅ accuracy is 0.75% (chance is 1/120 ≈ 0.83%). The model learned to compute *a* non-commutative scan in SO(4) but it cannot represent S₅ faithfully.

### T1 — Under-training (400 steps)

Real but secondary. All four architectures (SO(4), RoPE, GRU, SSM) fail at S₅ — all score ~1% (chance level). The loss barely moves (4.98 → 4.64, vs ln(120) ≈ 4.79 for uniform). 400 steps × 32 batch = 12,800 samples is very little for a 120-class sequential task. **But even with infinite training, T2 blocks faithful S₅ representation in SO(4).** T1 explains why the controls also fail; T2 explains why SO(4) *cannot* succeed even in principle.

### T3 — Non-abelian credit assignment

The scan composes L=32 matrices via `scan()` (recursive pair reduction). Gradients flow through O(log L) levels of matrix multiplications. The serial error of ~1e-6 confirms the forward pass is correct. Whether gradients can *teach* the right matrices through 32-step composition is untested — but it's moot given T2.

### T1/T2/T3 separation verdict

| Factor | Present? | Evidence |
|---|---|---|
| T1 (under-training) | Yes, affects all models | All 4 architectures at chance; loss barely moves |
| T2 (SO(4) chirality obstruction) | **Yes, PROVEN** | Representation theory + numerical verification; S₅ has no faithful SO(4) rep |
| T3 (credit assignment) | Untested, likely present | Not isolable given T1+T2 |

**T2 is the dominant, proven obstruction.** The experiment was doomed by group theory before training began. The 3.45× RoPE latency overhead is pure waste — the SO(4) frames add compute cost with zero representational benefit for S₅.

### T4 — False-bedrock check

The FAIL is honestly reported. The `det_err` check (~5e-7) confirms matrices stay in SO(4). The `comm` check (>0.34) confirms non-commutativity. The experiment did not hide the obstruction — but the *interpretation* that this is purely a training problem would be false bedrock. It is a **mathematical impossibility** for the SO(4) parameterization to represent S₅ faithfully.

---

## Experiment C — Skew-Safe L2 Monotone Equilibrium (FAIL: strict saturation + unverifiable DRAM)

### T1 — Why K=16 already hits 100%

The `family` function generates **signed-path 2-SAT**: variables arranged in a random permuted path, edges labeled with signs (equivalence/XOR), one endpoint pinned. The target is `cumprod(signs)` along the path — the unique satisfying assignment.

This is essentially **parity propagation along a chain** — a system of linear equations over GF(2) on a path graph. The signed Laplacian resolvent `(I + αA)⁻¹` is a *dense* matrix inverse that propagates information globally in one step. Even K=16 iterations of the proximal operator converge because:

1. The graph is a path (diameter ≤ n−1 ≤ 31 for n=32).
2. The resolvent already mixes globally — it's not a local message-passing scheme.
3. The decoder only needs the **sign pattern** to be correct, not exact values. Residual decreases (3.31 → 2.37 → 1.51) but signs are already right at K=16.

The strict gate (K=16 < K=32 < K=64 in accuracy) fails because accuracy is **saturated** — all K solve 2048/2048. This is not a method failure; it's a **task-too-easy failure**. The residual ordering (3.31 > 2.37 > 1.51) shows the expected monotone improvement, but accuracy cannot distinguish saturated performance.

### T2 — Exact scope boundary

The signed-Laplacian resolvent is a **specialized graph-path solver**. It works because:

- The graph is a path (tridiagonal Laplacian after permutation).
- Constraints are all equivalence/XOR (2-SAT on a path = union-find with parity).
- There is a **unique** solution (pin + path = fully determined).
- All instances are **satisfiable by construction**.

The SUMMARY itself states: *"The signed Laplacian supplies the path structure. This restricted family gives no evidence about arbitrary 2-SAT instances."*

**What would prove generalization:**

1. **Random 2-SAT near the phase transition** (clause/variable ratio ≈ 1.0): arbitrary graph with cycles, non-unique solutions, model must find *any* satisfying assignment. This removes the path structure and the uniqueness crutch.

2. **Unsatisfiable instance detection:** include UNSAT instances where the model must prove contradiction (e.g., odd parity cycle). The current family cannot express UNSAT — every instance is satisfiable by construction.

3. **Cyclic constraint propagation:** add back-edges creating cycles, requiring consistency checking around loops. The signed Laplacian on a general graph is no longer tridiagonal and the resolvent may not converge monotonically.

The key test: **can the monotone equilibrium detect UNSAT?** If it can only find solutions when they exist and cannot prove non-existence, it is a solver for a restricted satisfiable subclass, not a general 2-SAT engine.

### T3 — DRAM counter failure

The Nsight Compute counters were restricted (`RmProfilingAdminOnly: 1`, admin=false, ncu absent). Logical byte counts (from `TorchDispatchMode`) show the equilibrium uses **more** logical bytes than the transformer (1.8 GB vs 0.7 GB at n=2048), but logical bytes ≠ physical DRAM traffic — they exclude cache hits, fused kernel workspaces, and hardware transfers. The `measured_dram_0_8` gate is **unverifiable** in this environment, not failed.

### T4 — False-bedrock check

The 100% vs 0.02% Transformer gap is real and large. The skew-safety proof (forward norm 5.06e6 vs resolvent 1.69e-10, zero monotonicity violations over 64 steps) and IFT gradient check (1.54e-12 error) are rigorous. But the **scope is narrow**: this is a signed-path parity solver with a dense resolvent, not evidence that monotone equilibria generalize to arbitrary constraint satisfaction. The SUMMARY is honest about this limitation.

---

## Cross-Family Synthesis

| Exp | Verdict | Root cause | False bedrock? |
|---|---|---|---|
| A | **PASS** | Answer-directed MI decomposition avoids nuisance-domination tax | None — clean |
| 3a | **FAIL** (speed only) | Kernel launch overhead at short L; correctness perfect | None — honest FAIL |
| 3b | **FAIL** | **T2: S₅ has no faithful SO(4) representation (proven)** | Would be false bedrock to call this a training problem |
| C | **FAIL** (saturation + unverifiable) | Task too easy (path 2-SAT saturated at K=16); DRAM counters restricted | Scope is honestly stated as narrow |

**The single most important finding:** Experiment 3b's failure is **mathematically necessary**, not empirically contingent. S₅ cannot be faithfully represented in SO(4) because both 4D irreps send transpositions to det=−1, and any det=+1 4D representation of S₅ is abelian (factoring through Z₂). Multi-head SO(4) blocks replicate the obstruction per-block rather than circumventing it. No amount of training, parameter tuning, or architectural modification within the SO(4) parameterization can fix this. The path forward requires O(4) (allowing det=−1) or SO(5) (where S₅ does embed via the standard 5D representation restricted to the sum-zero subspace... actually S₅'s standard representation is 4D; SO(5) would need the 5D irrep). The minimum faithful special-orthogonal representation of S₅ is in **SO(5)** via the 5D irreducible representation.
