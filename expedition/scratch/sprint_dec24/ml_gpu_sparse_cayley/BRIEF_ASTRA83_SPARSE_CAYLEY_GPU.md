# ASTRA-83: $O(1)$-Parallel-Depth Edge-Colored Sparse Matching-Cayley Neural Transport — Exact Algebra, Triton `SM_86` Kernel, Representation-Theoretic Phase Transition & Real-Text LM on RTX 3080

## Working Directory & Hardware Environment
- Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml_gpu_sparse_cayley` (create clean files directly inside this directory!)
- Reference prior study (read-only context, already shipped as `Moissanite-Labs/weft-loom#99`):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi440_arxiv_soviet_wetch/astra82_deep_synthesis/MANUSCRIPT.md`
- GPU Python environment: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`torch 2.15.0+cu132`, `triton 3.9.0`, NVIDIA GeForce RTX 3080 Laptop GPU, 8 GiB VRAM, `SM_86`).
- **MANDATORY HOST GUARD FOR EVERY GPU RUN:**
  Wrap EVERY GPU training/benchmark command with:
  ```bash
  PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
  python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
    --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 900 -- \
    [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B <script.py>
  ```
  - Always initialize `cuda:0` before `torch.cuda.reset_peak_memory_stats()`, keep peak VRAM `< 6.0 GiB`, call `torch.cuda.empty_cache()` at teardown, verify `torch.cuda.memory_allocated() == 0`, and confirm `nvidia-smi` returns `< 50 MiB` between runs!
  - NEVER run pure-stdlib R4 verification on GPU (`CUDA_VISIBLE_DEVICES=""`).
- Offline local text data available (ZERO network downloads, `HF_HUB_OFFLINE=1`!):
  - `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/data/train-*.parquet` (inspect schema cleanly first, e.g. `pyarrow`/`pandas` or standard parquet reader in `aletheia-gpu` venv)
  - `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/s49b_eval/wikitext2_val.txt` (1.1 MiB) and `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/s49b_eval/wikitext2_test.txt` (1.3 MiB)
- Real GPU power/energy telemetry: sample `nvidia-smi --query-gpu=power.draw --format=csv,noheader,nounits` in a lightweight background sampler thread (e.g. `0.2s` interval) during timed training/eval runs to report real `avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, and `energy_wh_run` (with explicit laptop board-power measurement disclaimer!).

## Scientific Premise (`SOP-22` Unlock + `SOP-25` Hardware Inversion)
In `Moissanite-Labs/weft-loom#99`, we proved that rolling-shift skew bivectors $B = \sum_{s \in S} B_s$ generate Lie closure $\bigoplus_{i=1}^g \mathfrak{so}(d/g)$ with $g = \gcd(d, S)$, that additive Euler steps $x + \alpha B x$ strictly inflate squared norm by $+\alpha^2\|Bx\|^2$, and that ordered sparse cycle-Cayley solves preserve $\mathrm{SO}(d)$ orthogonality to `< 7e-15` over `256` steps in $O(d|S|)$ CPU time.

**Key Hardware Inversion:** Solving a full cycle $(I - \frac{\alpha}{2} B_s) z = (I + \frac{\alpha}{2} B_s) x$ sequentially has $O(m_s) = O(d/\gcd(d, s))$ serial depth along the cycle, which can bottleneck GPU parallelism. **HOWEVER**, by edge-coloring each cycle of length $m_s$ into disjoint matchings (**2 matchings** when $m_s$ is even; **3 matchings** when $m_s$ is odd; **1 matching** when $m_s = 2$), every matching is a block-diagonal collection of completely independent $2\times 2$ skew-symmetric blocks! Applying the exact $2\times 2$ Cayley map on each pair $(x_u, x_v)$ with skew parameter $a_{uv}$:
$$Q(a) = \frac{1}{1+a^2}\begin{pmatrix} 1 - a^2 & -2a \\ 2a & 1 - a^2 \end{pmatrix}, \qquad Q(a)^\top Q(a) = I_2,\; \det Q(a) = +1$$
yields **Ordered Sparse Matching-Cayley Transport (`SparseMatchingCayley-O1`)**:
- **$O(1)$ parallel GPU depth** per matching (zero serial scan, zero linear solver!),
- **$O(d|S|)$ FLOPs and memory traffic**,
- **Exact $\mathrm{SO}(d)$ orthogonality** ($\|Qx\|_2 = \|x\|_2$, $\det = +1$, exact inverse $Q(-a)$, exact analytical backward pass!),
- **Non-Abelian holonomy ALREADY inside a single shift** ($[B_s^{\text{even}}, B_s^{\text{odd}}] \neq 0$ for $m_s \ge 3$!), AND
- **Exact Lie closure $\bigoplus_{i=1}^g \mathfrak{so}(d/g)$ with $g = \gcd(d, S)$**!

Your mission is to test this operator **rigorously, honestly, and adversarially** across four coupled stages — with strict falsifiable kill gates and zero cherry-picking or rationalization if an arm underperforms.

---

## Stage 0 — Pure-Stdlib Exact-Algebra Oracle & R4 Verification Suite (CPU, Zero Floats)
Create pure-stdlib Python files (`verify_matching_cayley.py`, `mutate_matching_cayley.py`, `run_r4.py`, zero third-party imports, zero `float`s, zero bare `assert`s):
1. **Theorem 1 (Exact Matching-Factorization Orthogonality, Reversal & Analytical VJP):**
   Over exact `fractions.Fraction`, verify for all $d \in \{2..16\}$, arbitrary shift sets $S$, and arbitrary rational parameters $a$:
   - Exact edge-coloring partition into $\le 3$ matchings (`1` if $m_s=2$, `2` if $m_s \ge 4$ even, `3` if $m_s \ge 3$ odd), covering every undirected edge of $\operatorname{Cay}(\mathbb{Z}_d, \pm S)$ exactly once (when canonicalized to $1 \le s \le \lfloor d/2 \rfloor$).
   - Exact $Q(a)^\top Q(a) = I_d$, $\det Q(a) = +1$, exact inverse $Q(a)^{-1} = \text{reverse-order } Q(-a)$, exact midpoint identity $(I - M)z = (I + M)x$.
   - Exact analytical backward VJP identity: given upstream gradient $g_z$, derive and verify exactly in `Fraction` both $g_x = Q(a)^\top g_z$ and $\frac{\partial \mathcal{L}}{\partial a_{uv}} = \frac{2}{1+a^2}\big(g_{z,v} \frac{x_u + z_u}{2} - g_{z,u} \frac{x_v + z_v}{2}\big)$ (or exact equivalent form — derive and prove it from first principles and verify against exact rational directional derivatives!).
2. **Theorem 2 (Exact Lie Closure & Non-Abelian Holonomy):**
   Verify by exact rational commutator closure + graph component counting:
   - Matching generators $\{B_s^{(c)}\}$ generate the EXACT Lie algebra $\bigoplus_{i=1}^g \mathfrak{so}(d/g)$ with $g = \gcd(d, S)$ (identical invariant to full cycle-Cayley!).
   - Prove and witness that for $m_s \ge 3$, $[B_s^{\text{even}}, B_s^{\text{odd}}] \neq 0$: even a single shift $s=1$ has strict non-Abelian commutator holonomy (unlike a single pooled cycle-Cayley which commutes with itself!).
3. **Theorem 3 (Exact Representation-Theoretic Obstruction for $g > 1$):**
   Prove and verify over exact rational group representations (and character/degree bounds):
   - Every finite subgroup of $\mathrm{SO}(3)$ has order dividing $60$ or is cyclic/dihedral ($C_n, D_n, A_4, S_4, A_5$): **$S_5$ (order 120) has NO faithful homomorphism into $\mathrm{SO}(3)^k$** for ANY $k$! Therefore at $d = 12$, any shift set with $g = \gcd(12, S) = 4$ (whose Lie closure is $\mathrm{SO}(3)^4$) **PROVABLY CANNOT** realize a faithful orthogonal representation of $S_5$, whereas $g = 1$ ($\mathrm{SO}(12)$) CAN (via standard 5D signed-even/permutation embedding inside $\mathrm{SO}(5) \subset \mathrm{SO}(12)$)!
   - Even stronger: verify $A_6$ (simple group of order 360, minimum faithful real orthogonal degree $= 5$ since its smallest nontrivial irreducible real/complex representation has degree $5$!): at $d = 16$, $g = 4$ ($\mathrm{SO}(4)^4$) **PROVABLY CANNOT** embed $A_6$ faithfully, whereas $g = 1$ ($\mathrm{SO}(16)$) CAN!
4. **R4 Harness (`run_r4.py`):**
   - `>= 35` targeted adversarial mutants in `mutate_matching_cayley.py`, **100% killed, `0` survivors, `0` misattributed, `0` exception-only**.
   - Byte-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`, invalid CLI flag exit-2 usage checks, `0` bare `assert`s, `0` `__pycache__`, writes `R4_RECEIPT.json` and `SHA256SUMS.txt`.

---

## Stage 1 — Fused Triton 3.9.0 (`SM_86`) Kernel & GPU Roofline Microbenchmark (`bench_triton_cayley.py` -> `TRITON_GPU_BENCH.json`)
Implement a genuine, clean **Triton 3.9.0** custom `torch.autograd.Function` for **`SparseMatchingCayley-O1`** (fused forward kernel applying all matching passes in registers/SRAM where feasible or fused per-pass matching kernel + fused analytical backward kernel using the exact Theorem 1 VJP — zero autograd tape explosion across shifts!).
1. **Numerical Correctness Gate:**
   - Check Triton forward vs exact PyTorch `float64` reference across `d in {16, 64, 128, 256, 512, 1024}` (`max_abs_err < 1e-6` in fp32).
   - Check Triton analytical backward (`dL/dx` and `dL/da`) vs `torch.autograd.gradcheck` / `float64` finite differences (`rel_err < 1e-4` in fp32, `< 1e-10` in fp64 reference).
   - Measure **256-layer stacked squared-norm drift** $\max_i |\|x^{(256)}_i\|^2 / \|x^{(0)}_i\|^2 - 1|$ for `SparseMatchingCayley` (`fp32` and `bf16`) vs `EulerShift` (`x + alpha B x`).
2. **Real RTX 3080 (`SM_86`) Roofline Sweep (`d in {64, 128, 256, 512, 1024}`, `|S| = 4`, batch `N = 4096`, CUDA event timing after warmup):**
   Compare:
   - `Triton-MatchingCayley-O1` (fused fwd and fwd+bwd)
   - `PyTorch-Eager-MatchingCayley` (unfused baseline, to quantify real Triton fusion speedup!)
   - `Bordered-CycleCayley-Exact` (exact bordered cycle solve on GPU — measure real serial-depth penalty!)
   - `Dense-Linear-Matmul` (`nn.Linear(d, d)`)
   - `Dense-Cayley-Solve` (`(I - B)^{-1}(I + B)x` via `torch.linalg.solve`, where feasible for `d <= 512`)
   - `EulerShift-CliffordStyle` (`x + alpha sum_s B_s x`)
   Report exact latency (`us`), throughput (`GB/s`), exact crossover dimension $d^*$, and honest verdict on whether `Triton-MatchingCayley-O1` beats `Dense-Linear` and `Bordered-CycleCayley` on real `SM_86` silicon!

---

## Stage 2 — Representation-Theoretic Phase Transition & `16×–32×` OOD Extrapolation on RTX 3080 (`exp_group_ood_gpu.py` -> `GROUP_OOD_GPU.json`)
Test **non-solvable group word composition** (predict the running cumulative group product $g_1 g_2 \cdots g_t$ at every position $t = 1, \dots, L$ given token sequence $g_1, \dots, g_L$):
- **Primary Task A (`S_5`, order 120, `d = 12`!):**
  - Why $d = 12$? Because by Theorem 3, **$g = 4$ (`S = {4}` or `{4, 8}`, giving $\mathrm{SO}(3)^4$) PROVABLY CANNOT faithfully embed $S_5$**, whereas **$g = 1$ (`S = {1, 2, 3, 4}` or matched `|S|` coprime shifts, giving $\mathrm{SO}(12)$) CAN!**
  - Train on short sequences `L_train = 8` (held-out test sequences at `L = 8, 16, 32, 64, 128, 256` — up to **`32×` train length!**), across **3 independent seeds (`42, 43, 44`)**, with matched parameter counts and matched training budget!
- **Primary Task B (`A_6`, simple group of order 360, `d = 16`!):**
  - Why $d = 16$? Because by Theorem 3, **$g = 4$ ($\mathrm{SO}(4)^4$) PROVABLY CANNOT faithfully embed $A_6$** (min faithful real orthogonal degree is $5$!), whereas **$g = 1$ ($\mathrm{SO}(16)$) CAN!**
  - Same protocol: `L_train = 8`, OOD test `L = 8, 16, 32, 64, 128, 256`, **3 seeds**!
- **Arms (strictly matched parameter count & step budget, ZERO peeking at OOD lengths during training/model selection!):**
  1. **`MatchingCayley-g1` (OURS — $g = 1$, ZERO LayerNorm/RMSNorm, ZERO RoPE)** — token-conditioned sparse matching-Cayley state update $h_t = Q_{g=1}(x_t)\, h_{t-1}$!
  2. **`MatchingCayley-g4` (Theorem-1/Theorem-3 Causal Ablation — $g = 4$, IDENTICAL param count, IDENTICAL FLOPs, IDENTICAL exact $\mathrm{SO}(d)$ orthogonality, ONLY broken Lie closure!)** — use the exact same number of matching angles / parameter budget distributed strictly inside the $g = 4$ cosets!
  3. **`EulerShift-Raw` (`CliffordNet`-style additive $h_t = h_{t-1} + \alpha B(x_t) h_{t-1}$, ZERO LayerNorm)**
  4. **`EulerShift-RMSNorm` (with RMSNorm at every step)**
  5. **`Diagonal-Complex-SSM` (commutative unit-modulus diagonal complex recurrence — standard Mamba/LRU/S4D-style associative scan baseline!)**
  6. **`PreNorm-Transformer-RoPE` (matched-parameter causal Transformer with RoPE)**
  7. **(Optional sanity control):** `Dense-Cayley-SO(d)` (exact full $O(d^2)$ skew-matrix Cayley upper bound to see if our sparse $O(d|S|)$ `MatchingCayley-g1` matches dense $\mathrm{SO}(d)$!).
- Record for EVERY arm & seed: exact param count, final hidden norm drift at `L=256`, exact accuracy at `L = 8, 16, 32, 64, 128, 256`, wall-clock time, and peak VRAM. Check **Kill Gate K2** honestly!

---

## Stage 3 — Offline Real-Text Language Modeling Matched-Clock Race on RTX 3080 (`exp_lm_race_gpu.py` -> `LM_RACE_GPU.json`)
Test whether `Triton-MatchingCayley-O1` actually helps on **real natural language modeling** (NOT just synthetic group algebra!), using ONLY offline local text (`lpi239_fable_slice` train/val split, plus optional `wikitext2_val.txt` / `wikitext2_test.txt` evaluation; byte-level or clean deterministic BPE/char vocab built strictly from train split, ZERO train/val leakage!):
- **Matched-Parameter, Matched-Wall-Clock Race (`~120s–180s` per arm per seed, 2 seeds, e.g. `~2M–6M` params, context `L_train = 256`, OOD context eval `L = 512, 1024`):**
  1. **`Transformer-RoPE` (Baseline):** Clean standard Pre-Norm causal Transformer with RoPE & SwiGLU.
  2. **`EulerShift-Mixer` (`CliffordNet`-style Baseline):** Replace/augment token/channel mixer with additive rolling-shift skew bivectors (`+ RMSNorm`, matched params).
  3. **`MatchingCayley-g1-Hybrid` (OURS — Triton fused):** Replace/augment the residual/channel/state-transport mixer with our fused `Triton-MatchingCayley-O1` ($g = 1$, RMSNorm-free orthogonal transport path, matched params!).
  4. **`MatchingCayley-g4-Ablation` (Matched-param $g > 1$ ablation):** Verify whether Lie closure $g=1$ vs $g>1$ matters on real English text as well as group algebra!
- Measure for every arm & seed: exact param count, steps completed in fixed clock, `tok/s`, peak VRAM (`MiB`), held-out `val` BPB & PPL, `2×`/`4×` context-length BPB (`L=512, 1024`), layerwise activation norm ratio $\|x^{(L)}\|/\|x^{(0)}\|$, and real `nvidia-smi` board power/energy (`avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + disclaimer).
- **Honest `SOP-25` Evaluation:** If `MatchingCayley` wins on non-Abelian OOD + Triton speed BUT trails or ties `Transformer-RoPE` on WikiText/Fable LM (or vice versa), say so **bluntly and quantitatively** and isolate the exact structural reason!

---

## Strict Engineering, Clean-Room & Hygiene Rules
- ZERO copied code from any unlicensed repo; 100% original implementation.
- ZERO `/home/` paths, ZERO usernames, ZERO model/vendor/tier/CLI names, ZERO internal IDs (`LPI-*`, `ASTRA-*`, `OPUS-*`, `EXP-*`, `AUDIT-*`) inside `MANUSCRIPT.md`, `verify_matching_cayley.py`, `mutate_matching_cayley.py`, `run_r4.py`, `triton_matching_cayley.py`, `bench_triton_cayley.py`, `exp_group_ood_gpu.py`, `exp_lm_race_gpu.py`, or any JSON output! (Put local data paths as CLI flags `--data-dir` / env vars with clean defaults, never hardcoded `[REDACTED_SECRET:unix_home_path]/...` in source!)
- ZERO bare `assert`s in `verify_matching_cayley.py`, `mutate_matching_cayley.py`, `run_r4.py`.
- Run `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --write --jobs 4` and `--check --jobs 4` and `sha256sum -c SHA256SUMS.txt` before finishing; confirm `PYCACHE=0` across the entire directory!
- Confirm GPU VRAM is `< 50 MiB` clean at the end of the run!

## Deliverables
Write inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml_gpu_sparse_cayley/`:
1. `MANUSCRIPT.md` — full publication-grade technical manuscript covering Theorems 1–3, Triton `SM_86` kernel derivation & roofline, $S_5$/$A_6$ representation-theoretic phase transition & `32×` OOD extrapolation, real-text LM race + energy telemetry, honest kill-gate scorecard, and `SOP-25` analysis (clean-room neutral, zero internal IDs or `/home/` paths!).
2. `verify_matching_cayley.py`, `mutate_matching_cayley.py`, `run_r4.py`, `R4_RECEIPT.json`, `SHA256SUMS.txt`.
3. `triton_matching_cayley.py`, `bench_triton_cayley.py`, `TRITON_GPU_BENCH.json`.
4. `exp_group_ood_gpu.py`, `GROUP_OOD_GPU.json`.
5. `exp_lm_race_gpu.py`, `LM_RACE_GPU.json`.
6. Compact executive receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ml_gpu_sparse_cayley/ASTRA83_SPARSE_CAYLEY_GPU_REPORT.md` (`<= 60` lines) summarizing: exact R4 check/mutant counts, Triton crossover $d^*$ & 256-layer norm drift, $S_5$/$A_6$ `g=1` vs `g=4` vs baselines across `L=8..256` (3 seeds), offline LM race `val` BPB/PPL/`tok/s`/`J/tok` (2 seeds), exact kill-gate verdicts (`K1/K2/K3`), and `SHA256SUMS.txt` status.
