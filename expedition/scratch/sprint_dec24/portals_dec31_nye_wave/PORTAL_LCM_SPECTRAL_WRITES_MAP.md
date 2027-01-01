# Portal map: Latent Concept Model × high-mode spectral writes

Phase-1 only. Oracle: `oracle_lcm_spectral_writes.py` (seed 0, 0.0813s, NumPy, no Hub weights).

## T0 — Carl Allen LCM

Sibling enumeration (Law 1). `carl-allen/latent-concept-model` has one branch `main` @ `968dce78` (2026-12-31), 8 commits, 0 PRs, 0 issues, MIT code / CC-BY-4.0 codebook. Public repos: this one and `carl-allen.github.io` (pushed 2026-12-31). Homepage post `/theory/2026/12/29/towards-understanding-llms-part1.html` points at the same Part I. `latent_structure_part2.html` returns HTTP 404. Part II is named in §9 and not published. Older siblings on the homepage (ICML 2019 analogies, variational classification `2305.10406`) are cited priors, not this codebook.

Files: `lcm/codebook.py`, `lcm/recover.py`, `scripts/recover_codebook.py`, `scripts/quickstart_inspect.py`, `notebooks/lcm_quickstart_colab.ipynb`, `pyproject.toml`, `LICENSE`, one barcode PNG.

HF `carl-allen/qwen3-4b-lcm-codebook` (sha `9e0a78bb`, 168083202 bytes, CC-BY-4.0). Schema only, shards not downloaded:

| file | shape | sha256 |
| --- | --- | --- |
| `W31d_P1b_BlobPruned_P.npz` | COO `(31588, 16269)` | `f37aca3728d14a6680578bfbf1b5f3d5e26ef90b12b8b2936fd58619f2767b06` |
| `W31d_P1b_BlobPruned_M_ft.npy` | f32 `(2560, 16269)` | `2dca99ae9b38cab63a455841372a6c2f60946169787d16f90795cc4fd47cef83` |
| `whole_word_clean_indices.npy` | i64 `(31588,)` | `63b3a7f3f3719961764bc155d20e040eb4a8e3e0c97d98a547f18f88bd369b46` |

Author equations, output layer only. Conditional sufficiency, deterministic bundles `p(z|w)∈{0,1}`, conditional independence up to support normalizer `Z_0(c)`, sparse active bits. Then

`log p(w|c) = P_{:,w}^T L_{:,c} + b_w − log Z(c)` (2)

Shear `S_δ`: `L' = L + δ 1^T`, `b' = b − P^T δ`, logits fixed (2.7). `δ = 0` is conditional log-odds (2.8). `δ_j = −log p̃(v_j)/p̃(v_0)` is the PMI gauge (2.9). Centered form `W̊^T C ≈ P̊^T L` (4), working lens `W̊ ≈ M P̊`, `C ≈ (M^+)^T L` (5), with `K ≫ d`.

Topology does not change the factorization. It fixes eigenvectors of `Γ = P̊^T Σ_L P̊` (equivalently `W̊^T Σ_C W̊`). Cliques: regular `(m−1)`-simplices, `cos = −1/(m−1)`. Trees: conditional orthogonality under `Σ_C`. Cycles/paths: decaying Fourier/cosine modes. Topics: hypercube `{0,1}^r`.

Recovery (`recover.py` docstring): Stage 0 spherical k-means + CosGap + tapered MacKay EB-ARD; Stage 1 re-expansion to `K=20480`; Stage 2 tree DAG with energy `E_tree = J Σ p_u(1−p_a)`, `J=0.09`; Stage 3 peel mean-context axis `c̄` (`alpha_sqrt=0.35`) then hybrid KL on `M` (1800+1200 steps); Stage 4 prune atoms with `n_k≥100` and `‖Σ_C^{1/2} m_k‖^2 < 0.25` median, then 700 KL steps. Word algebra in `codebook.py` is squared L2 on real sums in `P`, not mod-2 closure.

Reported, not recomputed (M not loaded): 16.4 bits/word, 99.90% sparse, held-out KL `0.062` nats vs random-hash `0.913`, `1.06×` PPL, top-1/3/5 `87.0/97.9/99.5%`, median AUROC `96.5–99.0%` on 11 models, Pythia bit-linear `82.8–84.5%`. Figure 3: `K_4` off-diag `−0.33` vs ideal `−0.33`; family `|r|=0.90`; gender `|r|=0.96`; months `R^2=0.98`; digits `|r_1|=0.99`, `|r_2|=0.96`. README replay claim: 99.29% of atoms bit-identical, held-out hybrid KL `0.0756` vs `0.0755`. §9 limit: polysemy, subwords, idioms make the ELBO KL term strictly positive. Hidden layers that build `C` are out of scope. Whole words are ~9.7% of Qwen3-4B parameters and ~84% of next-token mass on the 31588-word slice.

## T0 — danveloper/high-mode-spectral-writes

One branch `main` @ `ef60817c` (2026-12-29), 1 commit, 0 PRs, 0 issues, WTFPL. No sibling paper repo. User account history is unrelated pre-2016 forks.

Code: `spectral_writes/rotation.py`, `writer.py`, `probes.py`; `experiments/discover_flat_bands.py`, `write_recall_band.py`; `tests/test_spectral_writes.py`; `results/*.json`; `viz/`. Assets include an 11MB mp4. Not executed here.

Operators as implemented, not as the README headline.

`S_c = E[½(g h^T + h g^T)]`, `g = ∇_h (log p(right) − log p(wrong))`. `S_c` is symmetric by construction.

`fit_rigid_rotation` returns a thin Stiefel frame `R ∈ R^{d×(K b)}` with polar retraction, objective `Tr(R_c^T S_c R_c)` up and `Tr(R_c^T S_{c'} R_c)` down. Checked quantity is `‖R^T R − I‖_max`, not `‖R R^T − I‖`.

`P_prot` = all bands except Recall. `P_recall` = one band. Warehouse projector `I − P_prot P_prot^T` properly contains `P_recall`.

Double-sided write (`writer.py`):

`ΔW = (I − P_prot P_prot^T) ΔW_raw (I − U_t U_t^T)`

or, recall-only, `P_recall P_recall^T` on the left. `U_0` is the top-`r` right singular frame of SwiGLU inputs; each batch appends a QR block (`+64`, JSON `null_rank` ends at 576). Adam moments are projected before and after the bias correction. `measure_protected_drift` is `‖P_prot^T ΔW‖_F` and `‖ΔW U‖_F`.

Published selectivity JSON (`universal_9model_rigid_rotation.json`): all 9 rows store `orth_err=2.4e-7`. Held-out hits are `6/6` or `5/5`. Selectivity (diag drop / off drop) runs from `3.076` (`LFM3`) to `11.799` (`Qwen3.5-2B`). PCA selectivity on the same file is `0.455–1.029` with at most `1` on-diagonal hit. `active_layers` is stored as an endpoint pair (example `[16, 59]`), not a per-layer spectrum. Hub HEAD is 200 for all 9 ids. Weights were not downloaded, so those selectivity numbers stay author-reported.

Frontier JSON vs README §5, same 64 facts, Muse `ds_288_full_cumulative` last row: acc `98.5`, NLL `0.915`, prior-recall acc `95.0`, `prior_mean_dnll=0.011`, `null_rank=576`. README table for “Recall + Warehouse”: NLL `0.874`, prior-recall `100%`, collateral `ΔNLL +0.139`, protected drift `0.000005`. The frontier file contains the substring `drift` zero times. Ablation chat samples are named Zephyr/Veridium/Meridian; the README transcript is Alex Rivera / HarborSync. Qwen JSON full arm: acc `98.5`, NLL `0.784`, `prior_mean_dnll=−0.011`, against README `96.9%` / `0.912` / `+0.007`.

## Why-peel

T1. Two artifacts in one repo disagree on NLL, prior-recall, collateral `ΔNLL`, and the persona. The `0.00000` weight-drift headline is not a field in `frontier_lora_vs_highmode_27b_30b.json`. Identical `orth_err` across 9 models is the print tolerance, not 9 measured residuals.

T2. “`R ∈ O(d)`” and “trailing singular / high-frequency modes” are stronger than the code. The fit object is Stiefel`(d, Kb)`. On Muse, `6×128 = 768` against `d = 6656`. The writable set is the orthogonal complement of five causal bands, which still includes leading singular directions of `Cov(h)` if those directions are not in `P_prot`.

T3. `S_c` symmetric does not make the next attention or MLP Jacobian normal. A Euclidean output nullspace constrains `ΔW`, hence the immediate `Δh = ΔW k` only. Softmax attention and a non-normal block `J` map that `Δh` into the complement. See oracle.

T4. LCM Part I stops at whole-word `(W, C)`. Spectral writes edit `mlp.down` and never state a theorem that low-mode logits are invariant. §9 and the NLL columns already limit both claims. The toy below does not replace a 27B rerun.

## Oracle scoreboard

Steelman first. Shear (2.7) and clique cosine `−1/(m−1)` are exact in the gauge the post states. The double-sided projector does annihilate `P_prot^T ΔW` and `ΔW U`. The README’s own Muse row already prints protected NLL drift `−0.153` next to weight drift `0.00000`, so the authors did not claim every scalar was frozen.

| claim | verdict | oracle number |
| --- | --- | --- |
| Shear leaves logits fixed (PMI gauge included) | `[SURVIVED]` | `max\|Δlogit\|=8.88e-16` at `‖δ‖_∞=0.636` |
| Flat clique is a regular simplex | `[SURVIVED]` | `m=6`, mean cos `−0.200`, dev `0` |
| Rank below `m−1` keeps the simplex | `[FALSIFIED]` | rank-2 dev `0.986`, mean `−0.157` |
| Row-norm shell undoes anisotropy | `[FALSIFIED]` | shell dev `1.191` = raw dev `1.191` (cosine is radial-invariant) |
| Peel of one `c̄` direction restores it | `[PARTIAL/FRAGILE]` | peel dev `0.662` |
| Ambient ZCA preserves clique angles | `[FALSIFIED]` | ZCA mean cos `~0`, dev `0.200` (rows orthonormalized) |
| Contrast-subspace `Σ^{-1/2}` restores angles | `[SURVIVED]` | dev `2.43e-14`, mean `−0.200` |
| Exact product law without `Z_0` | `[PARTIAL/FRAGILE]` | illegal-cell KL `0.0780` nats on a 2-bit exclusive pair |
| One binary column for a homonym | `[FALSIFIED]` | marginal entropy `1.386` nats (`2 ln 2`); KL to any `{0,1}` code is infinite |
| `softmax(W^T C)=softmax(P^T L)` at `d≪rank` | `[FALSIFIED]` | rank `40` logits, `d=8`: KL `0.750` nats, top-1 `0.3875`, tail energy `0.421` |
| Same truncation beats a matched random hash | `[SURVIVED]` as a direction only | hash KL `3.758` (ratio `5.01×`). Not Allen’s `0.062` vs `0.913` |
| Word-algebra sums stay on the realized section | `[FALSIFIED]` | `400` trials, off-section `0.99`, zero-resid `0.01`, mean min L2 `3.178` |
| `‖P_prot^T ΔW‖_F=0` and `‖ΔW U‖_F=0` | `[SURVIVED]` | `1.04e-14`, `8.67e-15` |
| Fitted `R` is in `O(d)` | `[FALSIFIED]` | col err `9.99e-16` on `48` columns; `‖RR^T−I‖_max=0.493` in `d=64` |
| Eigen-aligned normal `J` keeps high writes out of low | `[SURVIVED]` | high→low gain `1.36e-16` |
| Non-normal block keeps them out | `[FALSIFIED]` | gain `0.902` (`N_{low,high}=0.22`, eigenvalues unchanged) |
| One softmax attention head keeps them out | `[FALSIFIED]` | `‖dy‖` fraction in low `0.578`, in high `0.414` |
| Euclidean band null is `GL(d)`-invariant | `[FALSIFIED]` | low component `0` before shear, `0.800` after `α=0.8`; Euclidean null still holds fraction `0.147` of whitened-low energy |
| Pinning the high band leaves the low trajectory | `[SURVIVED]` if `J` is normal and band-aligned | high resid `1.963→0.864`, low gap vs unforced `1.7e-15` |
| Same pin under non-normal `J` (I4a shape) | `[FALSIFIED]` as “fluency frozen”; paradox pattern `[SURVIVED]` | high resid `2.184→0.975` while low gap vs unforced `23.19` |
| Readout mix vs `h_ext` | split | readout-mix low-logit delta `0`; `h_ext` then non-normal `J` moves low logits by `3.511` |
| Kreiss vs spectral radius | `[SURVIVED]` on the 2×2 prototype | `A=[[0.45,0],[0,0.45]]`: Kreiss `1.00`, max `‖A^k‖=0.45`. `g=6`: Kreiss `6000`, max transient `6.03` at step 1, `ρ=0.45` |

## Coordinate-free bridges

`transverse-interp` / `GL(d)`. Logits `W^T h` are invariant under `W ↦ G^{-T} W`, `h ↦ G h`, `G∈GL(d)`. The spectral shield `I−P_prot P_prot^T` is invariant under `O(d)` changes of the frame it was fit in, and not under that shear. The edit that commutes with the gauge is the `Σ`-orthogonal projector `Π_Σ = Σ^{-1} P (P^T Σ^{-1} P)^{-1} P^T`. Oracle witness: after one shear, a Euclidean-null vector has low component `0.800`, and a Euclidean-null edit still carries `0.147` of its whitened-low energy. Contrast whitening restored the clique (dev `2.43e-14`); ambient ZCA destroyed it (mean cos `0`). That is the same split as whitened Procrustes versus raw `O(d)`.

`Moissanite-Labs/kernels`. `vec(ΔW) ↦ (R_right ⊗ L_left) vec(ΔW)` with both factors orthogonal projectors. Implementation is two GEMMs, already what `project_matrix` does. No new kernel until a measured `Σ`-whitened left factor replaces `P_prot P_prot^T`.

`siliquant` / `SphereMap`. Row-normalization does not change cosine, so it cannot repair the simplex (dev stays `1.191`) and cannot see LCM shear `δ`, which moves `L` and `b` with zero logit change. The operator that matched the clique is centered contrast whitening, which is Stage 3’s `Σ_C` metric, not a shell map. SphereMap’s Sinkhorn column gauge is a different quotient (H5a: positive diagonal right-multiplication is killed by column normalization). Do not substitute one for the other.

`Arbiter1` `.pbkc` and `INFOP01-I4a`. A cartridge that only mixes the final distribution is the readout channel: low-logit delta `0` in the toy. A write into `mlp.down` is `h_ext` inside the core: `Δh = ΔW k(h)` with `Δh` in the Euclidean warehouse, then the next `J`. Under the non-normal block, tightening the high residual (`2.184→0.975`) coexists with low-trajectory gap `23.19`. That is the I4a shape (tighter equilibrium residual, worse fluency observable) in coordinates, not a claim that BAOAB’s `0.01126→0.00048` and `0.6395→0.9115` bpb were re-simulated. `.pbkc` “0 core bloat” is a different operator from `merge_into_weights`.

Section-carry. `c` measures failure of a chosen section to be a homomorphism. Here the section is the realized set of columns of `P`. Allen algebra forms `p_i − p_j + p_k` in `R^K` and snaps by L2. On the toy codebook, `0.99` of those targets leave the section (zero residual `0.01`). `Z_0` is the same obstruction in probability: the illegal cell costs `0.078` nats against a pure product. Binary `P` is a sparse coordinate chart with a cocycle, not a carry-free sum.

## Dispositions

`ESCALATE_TO_PROVER` for four identities the toy only probed: shear (2.7); clique cosine `−1/(m−1)` after centering, and its destruction by ambient ZCA versus restoration by contrast `Σ^{-1/2}`; `‖P^T (I−PP^T) A (I−UU^T)‖_F = 0`; and the block-triangular lemma that a high-band pin can reduce high residual while `P_low^T (h_pin − h_free)` grows when `J_{low,high}≠0`.

`RE_ENTER_PORTAL_latent_structure_part2` — URL 404, hidden-state `C` and polysemy explicitly deferred.

`RE_ENTER_PORTAL_high-mode-spectral-writes` — reconcile README §3–§5 with `results/frontier_*.json` and `recall_band_ablation_*.json` before any weight-drift number is reused. Re-fit `R` on one public small model and publish the raw `‖R^T R−I‖` and `‖RR^T−I‖` plus per-layer `P_low^T J P_high`.

`HOLD_NO_PR`. No kernel, quantizer, or cartridge change follows from this pass.

Not done: no download of `M_ft.npy` or `P.npz`, no 27B/30B forward, no re-optimization of Stiefel `R` on real `S_c`. Selectivity ratios and Allen’s `0.062` nats remain author-reported.
