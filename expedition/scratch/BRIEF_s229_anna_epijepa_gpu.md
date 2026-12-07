# Brief: `probe-s229-anna-gpu` — Track S229 Live RTX 3080 GPU (`EXP-Q111b`: `the-puzzler/ANNA` + `EpiJEPA log2 det(I + eta W^T W)` Rank-1 Collapse Cure & Grokking / Manifold Geometry)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
HARD RULE: Strictly non-Claude work. You are the **SOLE** live GPU worker (`K-06` Single-Loader Guard).

## Scientific Objective (`Track S229` -> `$HOME/Projects/expedition/track-s229-anna-epijepa-gpu/`)
Test empirically on live RTX 3080 (`3` independent seeds `101, 202, 303`) the exact operator composition predicted by Wave-27 Cluster C (`$HOME/Projects/expedition/scratch/WAVE27_CLUSTER_C_ANNA.md`, read in bounded slices) and formally proved in `Track S224` (`S224.lean`):
- **`ANNA`** (`Col-BN + S^(C-1) + detached k-NN Laplacian Dirichlet + unit-grad`) accelerates modular-arithmetic grokking and promotes internal geometric symmetry, **BUT** suffers a provable **`Rank-1` antipodal collapse trap** (`L_ANNA = 0` at $\pm v$) and representation MSE penalty (`~1.8x` in upstream `cat` benchmark).
- **`EpiJEPA` isotropic spectral coding-rate regularizer** (`-lambda * log2 det(I + eta * Z^T Z / d)` / Gram-determinant barrier) strictly separates isotropic full-rank representations from Rank-1 antipodal collapse!

## Preregistered Experimental Matrix (Lock `PREREG.json` BEFORE Running Live GPU!)
Evaluate on **TWO** clean, self-contained, zero-download tasks across **3 seeds (`101, 202, 303`)** (strictly disjoint train/val splits, identical architecture/optimizer/budget):
1. **Task 1 — Modular Addition Grokking (`(a + b) mod 97`, 50/50 train/val split):**
   - Measure: step to `>= 99%` val accuracy (`steps_to_grok`), final val accuracy, effective spectral rank `exp(H(sigma^2))`, antipodal collapse fraction (`max |cos| > 0.99`), and `log2 det(I + eta * W^T W)`!
2. **Task 2 — Continuous Manifold Autoencoding / Synthetic Symmetry-vs-MSE Benchmark (2D Torus / 3D Sphere / Structured Multi-Scale Shapes on $S^2$/$T^2$):**
   - Measure: held-out reconstruction MSE, internal representation symmetry/Dirichlet smoothness, AND effective spectral rank (directly testing whether `ANNA + EpiJEPA` breaks `ANNA`'s `1.8x` MSE-vs-symmetry Pareto trade-off!).

## Arms (5 Core + R5 Must-Fail Controls)
1. **`BASELINE_STD`:** Standard MLP (ReLU/GELU + LayerNorm/AdamW, `weight_decay=1.0` for grokking, standard AE for manifold).
2. **`ANNA_ORIG`:** Faithful `Col-BN + S^(C-1) + detached k-NN Laplacian Dirichlet + unit-grad` (exact upstream operator from `the-puzzler/ANNA`, verified against `WAVE27_CLUSTER_C_ANNA.md`!).
3. **`EPIJEPA_ONLY`:** Standard MLP + `EpiJEPA` `log2 det(I + eta * Z^T Z)` spectral regularizer (ablation isolating `EpiJEPA` alone).
4. **`ANNA_PLUS_EPIJEPA` (Candidate):** Composed `ANNA` (`Col-BN + S^(C-1) + detached k-NN Laplacian`) + `EpiJEPA` `log2 det(I + eta * Z^T Z)` barrier!
5. **R5 Must-Fail / Negative Controls:**
   - **`R5_RANK1_COLLAPSE_INJECT`:** Explicit Rank-1 antipodal initialization / collapse probe verifying `ANNA` loss approaches `0` while `EpiJEPA` barrier fires loudly (`delta_logdet > 0`) and restores full rank!
   - **`R5_UNMATCHED_SHUFFLED_KNN`:** Randomly permuted neighbor graph in `ANNA` Dirichlet term (must degrade grokking/symmetry vs genuine `k`-NN!).
   - **`R5_NO_DETACH_ABLA`:** Undetached k-NN Laplacian (verifying `ANNA`'s collapse/instability mode when detach is removed!).
   - **`R5_SHUFFLED_LABELS`:** Shuffled modular-addition targets (must stay at chance `~1/97`, confirming zero leakage!).

## Preregistered Kill Gates (Lock in `PREREG.json` BEFORE GPU Execution!)
- **`KG-1` (Rank-1 Collapse Prevention & Effective Rank):** On the Rank-1 collapse probe AND Task 1/2 representations, `ANNA_PLUS_EPIJEPA` achieves strictly higher effective spectral rank than `ANNA_ORIG` across all 3 seeds (`p < 0.05`) and prevents Rank-1 antipodal collapse (`collapse_frac == 0.0` vs `ANNA_ORIG` collapse on R5 probe).
- **`KG-2` (Grokking Acceleration Retained or Improved):** On `(a + b) mod 97` across 3 seeds, `ANNA_PLUS_EPIJEPA` reaches `>= 99%` val accuracy in strictly fewer steps than `BASELINE_STD` (or higher final val acc at matched budget) without losing `ANNA_ORIG`'s grokking speed advantage (within `<= 1.2x` of `ANNA_ORIG` steps, or faster!).
- **`KG-3` (Symmetry-vs-MSE Pareto Improvement):** On Task 2 manifold reconstruction across 3 seeds, `ANNA_PLUS_EPIJEPA` reduces held-out reconstruction MSE by `>= 15%` vs `ANNA_ORIG` (breaking `ANNA`'s MSE penalty!) while preserving strictly better Dirichlet smoothness than `BASELINE_STD`, AND `R5_SHUFFLED_LABELS` stays at chance (`< 5%`).
- **`KG-4` (Hardware & Hygiene):** Peak VRAM `<= 4.0 GiB`, teardown `torch.cuda.memory_allocated() == 0`, post-run `nvidia-smi < 50 MiB`, live NVML energy fields (`nvml_avg_power_w`, `energy_j_per_tok` / `energy_j_per_step`, `energy_wh_run` + uncontrollable-variables disclaimer), `>= 20` offline R5/closure probes blocked, R4 parity, `3x -I --check` bit-identical, `audit-check PASS`, zero leaks.

## Mandatory Host Resource Guard (`K-06` + `1-Pass GPU`)
1. Run `--cpu-selftest` & `--torch-selftest` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) and lock `PREREG.json` BEFORE touching GPU0.
2. Wrap live GPU execution in:
   `time env HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B <script> --run-live-gpu`
   (Set `NotificationTimeoutSeconds: 300`, flush `STAGE1_VERDICT.json` BEFORE teardown, confirm `memory_allocated() == 0` & `nvidia-smi < 50 MiB`).
3. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with verdict, 3-seed grokking/MSE/rank table across all arms, VRAM, NVML energy, SHA-256s) + `swarm_wait` in the SAME final turn.
