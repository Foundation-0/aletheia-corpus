You are running `GPT 6.3 Astra` (`ultra` effort) on **Moonshot 6 (`Wave 3F`): Joint $S_d \times \mathbb{R}_{>0}^d \times O(d_k)$ Gauge-Aligned Model Merging & Linear Mode-Connectivity Shootout (ZERO Lean Builds)**.

CONTEXT ON DISK (READ-ONLY SOURCE — DO NOT MODIFY `[REDACTED_SECRET:unix_home_path]/Projects/astra-m4-weightspace`):
- Your Moonshot 4 (`[REDACTED_SECRET:unix_home_path]/Projects/astra-m4-weightspace` @ `cef75d2c64a5`, `90/90 []` Lean `4.36.0`) proved exact invariance & full-rank orbit separation under the neural gauge group $S_d \times \mathbb{R}_{>0}^d \times O(d_k)$ and crushed raw/perm-only weight-space baselines (`99.50%` vs `53.4%`/`60.7%`, `0/7200` gauge flips).
- Standard weight-merging (e.g., Git Re-Basin) aligns **only** hidden-neuron permutations $P \in S_d$, leaving **positive diagonal scaling gauge $D \in \mathbb{R}_{>0}^d$** (ReLU/SwiGLU) and **attention head orthogonal/invertible gauge $Q \in O(d_k)$** ($W_Q^\top W_K$, $W_V W_O$) unaligned!

SCIENTIFIC HYPOTHESIS & HONEST FALSIFICATION:
Work strictly inside a fresh local workspace `[REDACTED_SECRET:unix_home_path]/Projects/astra-m6-gauge-merge` (local git repo; **ZERO `lake build` / Lean invocations** — do NOT touch `/tmp/astra_lean_pool.lock`!; ZERO pushes/PRs/new GitHub repos; `CUDA_VISIBLE_DEVICES=""`; peak RAM `<1.5 GiB`).

1. **Exact Mathematical Theory of Joint Gauge Alignment & Midpoint Barrier:**
   - Derive the exact closed-form midpoint interpolation error for (i) a 2-layer ReLU block under $(P, D)$ misalignment vs **Exact Geometric-Mean Path Balancing** ($d_i^* = \sqrt{\|w_{2,i}\| / \|w_{1,i}\|}$, which is exact-scale-invariant and canonical!), and (ii) a Multi-Head Attention block $(W_Q, W_K, W_V, W_O)$ under head-permutation + per-head $O(d_k)$ Procrustes + $GL(d_k)$ balancing!
   - Prove algebraically (and verify in exact-$\mathbb{Q}$ Python `fractions.Fraction` + `3x -I -B`) that for ANY two networks on the same $S_d \times \mathbb{R}_{>0}^d \times O(d_k)$ orbit, **Joint Gauge Alignment achieves EXACT `0` interpolation barrier** across all $\alpha \in [0, 1]$, whereas naive averaging AND permutation-only Git Re-Basin suffer arbitrarily large barriers as log-scale spread $\sigma \to \infty$ or $Q \in O(d_k)$ rotates!
   - Also derive any **exact obstruction** where $GL(d_k)$ (non-orthogonal) scaling vs $O(d_k)$ Procrustes trades off norm preservation vs exact bilinear alignment!
2. **Real Independent-Seed Model Merging Shootout (`CPU-only`, `<1.5 GiB` RAM, `>=5` distinct random seed pairs):**
   - Train genuine independently-initialized compact **ReLU-MLP + Multi-Head Attention** models from distinct random seeds (`seed A` vs `seed B`, `10` distinct pairs!) on TWO concrete tasks (e.g., nonlinear geometric/tabular classification + algorithmic/sequence attention task) AND also test **adversarially gauge-perturbed trained pairs** (`PDO.5`, `PDO2`).
   - Evaluate linear interpolation $\theta(\alpha) = (1-\alpha)\theta_A + \alpha \mathcal{T}(\theta_B)$ for $\alpha \in \{0, 0.1, \dots, 1.0\}$ across 4 alignment methods:
     1. **Naive weight averaging** (no alignment),
     2. **Permutation-only Git Re-Basin** (weight-matching Hungarian on MLP + head-permutation only on attention),
     3. **Permutation + Path-Scale Balancing** ($S_d \times \mathbb{R}_{>0}^d$),
     4. **Full Joint Gauge Alignment** ($S_d \times \mathbb{R}_{>0}^d \times O(d_k)$: Hungarian + exact geometric-mean balancing + per-head Orthogonal Procrustes / joint $(W_Q, W_K)$ & $(W_V, W_O)$ alignment, plus activation-matched variant!).
   - Report **midpoint loss barrier**, **midpoint accuracy drop**, **area-under-barrier**, **worst-case $\alpha$ barrier**, AND **C11 `-O3 -march=native` alignment latency (`ms/pair`, UBSan clean)**!
   - **Brutal Law-4 Honesty:** Explicitly separate (a) **same-orbit gauge-perturbed pairs** (where exact zero barrier is guaranteed) from (b) **genuinely independent-seed pairs** (reporting transparently whether Full Joint Gauge Alignment beats Permutation-only Git Re-Basin on independent seeds, by how much, and on which layers/tasks it fails or ties!).

STRICT VERIFICATION & RULES:
- **ZERO Lean / `lake build` / `leanchecker` calls!**
- `CUDA_VISIBLE_DEVICES=""`, `<1.5 GiB` peak RSS (measure and report exact peak RSS!), `3x -I -B` (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout, zero bare `assert`s, UBSan clean on C11, R5 negative controls (`>=10` mutants killed: broken Procrustes orthogonality, swapped $D$/$D^{-1}$, leaked test labels, etc.).
- Write `RESULTS.md` in `[REDACTED_SECRET:unix_home_path]/Projects/astra-m6-gauge-merge/` and compact **`<=35L`** receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_M6_GAUGE_MERGE_DEC11.md` with verbatim closed-form barrier identities, exact Same-Orbit vs Independent-Seed barrier tables across all 4 alignment methods, C11 alignment speed, Law-4 caveats, and SHA-256 hashes.
