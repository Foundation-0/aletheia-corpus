# Door 16 — `FanoToricApex` Sparse $O(d)$ 3-Form + Torus-Apex Deterministic Graph/Structured Reasoning Layer (Exact-$\mathbb{Q}$ Proof + Preregistered Stage-1 CPU/GPU Harness)

**Scope:** Non-Claude (`gpt-6.3-astra xhigh`) per H4. CPU-ONLY during this task (ZERO GPU — GPU is reserved for Door 8B and then Door 16 once Lean pool clears; ZERO Lean builds — Lean pool is held by other workers!).

## Mathematical Motivation (Strictly Law-5 Exact Operators — ZERO Smuggling!)
Three independent theorems proved earlier today expose TWO structural blind spots in standard pairwise-attention + residual ML layers on deterministic/structured graph tasks:
1. **Pairwise Gram Blindness (Door 7 `GramControl.lean` + Door 9 `LogDetG2ConeUnification.lean`):** Pairwise inner products $Q K^\top$ and Euclidean metric $B_\varphi = I_7$ cannot distinguish states with identical Gram matrix & determinant (in 2D: equal Gram+det integral states with different closure depths; in 7D: distinct signed Fano 3-forms in $\mathrm{SO}(7)/G_2$ sharing $B_{\varphi'} = I_7$). A sparse 7-triple **Fano alternating 3-form contraction** $\Phi(u,v)_k = \sum_{(i,j,k)\in\mathcal{F}} (u_i v_j - u_j v_i)$ (the octonionic cross product $u \times_{\mathbb{O}} v$!) costs only **$O(d)$ FLOPs** (42 MACs per 7-channel block — ZERO $O(d^2)$ blowup!), satisfies exact orthogonality $\langle u \times_{\mathbb{O}} v, u\rangle = \langle u \times_{\mathbb{O}} v, v\rangle = 0$ and Lagrange norm $\|u \times_{\mathbb{O}} v\|^2 = \|u\|^2\|v\|^2 - \langle u,v\rangle^2$, and provably breaks pairwise Gram blindness!
2. **Unipotent Horoball Drift vs. Torus-Collapsed Canonical Apex (Door 10A):** Purely unipotent/additive residual updates ($x \mapsto x + N x$) sit inside an exponentially large horoball of degenerate fixed states ($\ell^{\lfloor R/2\rfloor}$ drift directions), whereas coupling with a **non-trivial diagonal torus contraction** ($\chi \neq 1$, plus Door 8A's parameter-free `63/2` complementary-saturation step/gating law!) collapses the unipotent horoball onto a **unique canonical fixed point (apex)**!

## Grounding Inputs (Read-Only, Bounded Slices)
- Door 9 (`LogDetG2ConeUnification.lean` Fano triple list & sign-flip counterexample):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door9_logdet_g2_unification/DOOR9_LOGDET_G2_UNIFICATION_REPORT.md`
- Door 8A (`63/2` tariff & saturation):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door8_tariff_and_saturation/DOOR8_TARIFF_AND_SATURATION_REPORT.md`
- Door 8B-Prep (reference harness style, NVML/fail-closed `STAGE1_VERDICT.json`, R4 3/3):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door8b_shtuka_reversible_gpu/DOOR8B_PREP_AND_CPU_SMOKE_REPORT.md`

## Output Directory
Write ALL new artifacts inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door16_fano_toric_graph_layer/`

## Required Deliverables (Adversarial Law-3/4 Rigor — Design to KILL If It Doesn't Win Honestly!)

### 1. Exact-$\mathbb{Q}$ Operator Verification (`verify_door16_fano_toric_exact.py`, R4 3/3 Byte-Identical)
Stdlib Python (`fractions.Fraction` / `int`, ZERO floats, ZERO bare `assert`s):
- Verify the sparse 7-triple octonionic cross product $u \times_{\mathbb{O}} v$ on $\mathbb{Q}^7$ (and block-diagonal $\mathbb{Q}^{7B}$):
  - Exact antisymmetry, exact orthogonality to both inputs, exact Lagrange identity $\|u \times_{\mathbb{O}} v\|^2 = \|u\|^2\|v\|^2 - \langle u,v\rangle^2$ across randomized rational inputs.
  - Exact **Gram-Blindness Separation Certificate**: construct explicit pairs of 3-node / 7D structured graph states $(G_A, G_B)$ that have **100% identical pairwise Gram matrices** $X_A X_A^\top = X_B X_B^\top$ (so ANY pure pairwise dot-product attention / 2-WL message-passing layer outputs identical representations!) yet are separated with exact margin $\ge 1$ by ONE sparse $O(d)$ Fano 3-form pass!
  - Exact **Horoball-to-Apex Contraction Certificate**: prove/verify on exact rational linear-algebra trajectories that a pure unipotent step $I + N$ exhibits polynomial drift $\| (I+N)^k v \| \sim k$ while the torus-coupled contraction collapses all trajectories exponentially onto a unique canonical apex with exact contraction rate.

### 2. Preregistered PyTorch Layer & Honest Matched-FLOPs / Matched-Params Benchmark Harness (`run_door16_gpu_bench.py`)
Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES=""` for CPU smoke testing (ZERO GPU during this prep task!), and ensure the script supports `--device cuda` cleanly with `expandable_segments:True`, NVML power/energy telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_wh_run`), zero peak VRAM leak (`memory_allocated()==0` on exit), and fail-closed `STAGE1_VERDICT.json`.
- **Architecture (`FanoToricApexLayer`):** A drop-in, sparse $O(d)$ deterministic graph/structured-reasoning layer combining:
  1. Blockwise 7D Fano 3-form octonionic cross-product message passing (`42` ops per 7D block, exact $G_2$-equivariant core),
  2. Diagonal torus contraction gate ($\chi \neq 1$, bounded away from `1` so unipotent horoball drift collapses to a canonical apex),
  3. Exact complement-to-Transformer hybrid option (attachable as a lightweight deterministic side-branch alongside standard attention/MLP!).
- **Strict Controls & Matched Nulls (Zero Strawmen!):**
  - Compare at **strictly matched parameter count AND matched FLOPs** (within 5%) against:
    - **Baseline A:** Standard multi-head dot-product Transformer / Graph Attention layer (`GAT` / `MHA`).
    - **Baseline B:** Standard gated MLP / SwiGLU + residual (`2-body` non-Fano control).
    - **Baseline C (Ablation 1 — Random 7-Triple Non-Fano Control):** Replace the Fano triples with random sparse 3-way triples (testing whether **exact Fano/$G_2$ orthogonality + Lagrange norm** actually matters vs. generic sparse 3-way products!).
    - **Baseline D (Ablation 2 — Pure Unipotent $\chi=1$ Control):** Remove the torus contraction (testing whether horoball collapse actually reduces OOD length-extrapolation drift!).
    - **Null E (Quotient-Safe OOD & Scrambled-Input Null):** Multi-permutation OOD & scrambled-input null (SOP-25!).
- **Three Benchmark Tasks (Length-Extrapolation OOD Focus!):**
  1. **Task T1 (Chiral / Gram-Blind 3-Body Graph Closure & Orientation Parity):** Pairs of graphs/triples with identical pairwise Gram matrices (tests exact structural expressivity).
  2. **Task T2 (Non-Abelian Group Composition $S_4$ / $D_6$, Train $L \le 12 \to$ Test OOD $L = 32, 64, 128$):** Deterministic algebraic state tracking (tests horoball-to-apex stability under long OOD rollouts!).
  3. **Task T3 (Deterministic Multi-Hop Directed Graph Reachability & Cycle Parity, Train $N=12 \to$ OOD $N=32$):** General deterministic graph reasoning (tests whether the layer helps on standard structured graph tasks — NOT just tailor-made Fano puzzles!).

### 3. Preregistered Kill Gates (`KG-1..KG-5`, SHA-256 Sealed BEFORE GPU Run!)
Define exact, quantitative, fail-closed kill gates BEFORE seeing GPU results:
- `KG-1`: Exact rational verifier R4 3/3 PASS + zero NaNs + deterministic replay.
- `KG-2`: Strict separation on T1 (`>= 95%` accuracy vs pairwise-Gram attention stuck at chance `~50%`).
- `KG-3`: OOD length extrapolation on T2 ($L=64/128$) & T3 ($N=32$) must beat matched-param MHA/MLP AND beat Ablation D (unipotent $\chi=1$) by a statistically significant margin across `>= 3` seeds!
- `KG-4`: Ablation C honesty test — if random sparse 3-way triples match or beat Fano triples on T2/T3, report that honestly (`FANO_SPECIFICITY_FALSIFIED` -> keep generic sparse 3-way, drop Fano claim!).
- `KG-5`: Wall-clock throughput & peak VRAM budget on RTX 3080 (`< 4 GiB` VRAM, competitive or faster ms/step vs matched MHA).

### 4. Run CPU Smoke Test & Seal `SHA256SUMS`
- Run `verify_door16_fano_toric_exact.py` under R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical!).
- Run `run_door16_gpu_bench.py --device cpu --smoke` with `CUDA_VISIBLE_DEVICES=""` to verify zero bugs, zero NaNs, exact param/FLOP matching across all 5 arms, and clean `STAGE1_VERDICT.json` emission.
- Seal all files in `SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS).
- Write `DOOR16_FANO_TORIC_PREP_AND_CPU_SMOKE_REPORT.md` ending with `# VERDICT: DOOR16_PREREG_AND_CPU_SMOKE_READY_FOR_GPU`.
