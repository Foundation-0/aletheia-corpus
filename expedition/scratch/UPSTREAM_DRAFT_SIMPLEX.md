# Upstream Collaborative Issue Draft — `simplex-safety/character-counts`

- **Target Repository:** `https://github.com/simplex-safety/character-counts` (`main @ 6f749f3010208e33122d2a969093f0475b37f8a0`)
- **Verified Metadata:** `isPrivate = false`, `hasIssuesEnabled = true`, `hasDiscussionsEnabled = false`, `openIssues = 0`, `openPRs = 0`, `licenseInfo = null` (no `LICENSE` / `CONTRIBUTING.md`)
- **Action Type:** Collaborative GitHub **Issue** only (NO code copied and NO PR due to `license: null`). **STAGED ON DISK ONLY — DO NOT POST YET** (awaiting forensic check + final confirmation).

---

## Suggested Issue Title

`Converging independent results on prefix-KV attention bypass, sparse SAE dead zones, and Gemma-4-E2B non-normality (+ small reproducibility notes)`

## Draft Issue Body (Ready to Copy-Paste)

Hi Eric, Kyle, Marmik, and Adam — thank you for publishing such a clear, reproducible companion repo for *"What does it take to find a feature manifold?"*! The correlated-confound permutation nulls (`count-preserving`, `remaining-preserving`, and `w + c` sanity control in `tracing_steering/variance_by_grouping.py`), the `rd_all` newline attention-masking ablation (`tracing_steering/run_count_steering.py`), the `L0=10` SAE sparsity comparison (`sae_tiling/fig_across_sparsity.py`), the cross-family `P=8/4/2` Fourier analysis (`hex_periodic/`), and the exact mod-`524287` Krylov Hankel rank script (`linewrap_theory/hankel_rank_exact.py`) are an unusually high bar for mechanistic interpretability.

We recently released a small MIT-licensed mechanistic interpretability repository ([`Moissanite-Labs/transverse-interp`](https://github.com/Moissanite-Labs/transverse-interp), offline CPU-verifiable with CI) that independently converged on three closely related empirical findings — including honest negative results — and we wanted to share them in case they are helpful for follow-up work:

### 1. Independent Corroboration of Redundant Prefix-KV Attention Bypass (`rd_all` <-> `platos-key-base-instruct/`)
In `tracing_steering/data/count_steer_remaining_masked.json`, your `W120` donor arm on a `W=90` English recipient shows a large conflict peak at `c* = 90` (`0.8368`) that drops `5.64x` to `0.1484` when the read token is masked from all prior newlines (`rd_all`), whereas masking only the most recent newline (`rd_ge10_last`: `0.8014`) or only older newlines (`rd_ge10_older`: `0.7391`) leaves the bypass largely intact.

In our [`platos-key-base-instruct/`](https://github.com/Moissanite-Labs/transverse-interp/tree/main/platos-key-base-instruct) study on `Qwen2.5-1.5B` Base <-> Instruct factual activation grafting, we observed the exact same prefix-KV dominance phenomenon from the grafting side: patching only the final token (`last_pos`) produced **`0.0%` self-swap across `L0..L19`** (recovering `56.2–59.4%` only in the final layers `L22..L27`) because recipient attention overwrote single-token residual edits from untouched prefix KV entries. Putting both observations together suggests a clean `2x2` diagnostic (`last-token` vs. `full-prefix` patching $\times$ `unmasked` vs. `rd_all`-style anchor masking) for separating direct residual pathways from redundant prefix-KV bypass across tasks.

### 2. Sparse SAE Dead Zones (`L0=10` `b_dec` Collapse) vs. Training-Free Geometric Recovery (`superposition-grokking/`)
In `sae_tiling/data/gemma-2-9b-tiling-sparsity.json`, the `layer_11/width_16k/average_l0_10` SAE (`8` selected latents) drops below `max_p < 0.05` across all `12` consecutive counts `c = 25..36` (`min max_p = 0.0035`), collapsing affine reconstructions onto `b_dec` (`||recon - b_dec||` down to `0.010`, mean error `4.938` vs. `1.884` at `L0=60`).

In our controlled superposition benchmark ([`superposition-grokking/`](https://github.com/Moissanite-Labs/transverse-interp/tree/main/superposition-grokking)), we saw a complementary failure mode: on dense isotropic inputs ($h \sim \mathcal{N}(0, I_8)$), both `L1` and oracle-`TopK` SAEs collapse to `F1 = 0.000`, whereas training-free 2nd-order transverse jump detection recovers `F1 = 0.996` (`238–274x` fewer FLOPs on $m/d \in \{2..4\}$ ReLU dictionaries). Equally important, we also documented two explicit ceilings where SAEs still beat our training-free method: high crowding (`d=32, m=256`: `TopK SAE 7.72x` vs. `0.68x`) and smooth activations at bounded radius (`GELU`/`SiLU`/`SwiGLU` at $R=2$: `0.000` vs. `TopK SAE 0.883`, requiring 3rd-order $\Delta^2 \nabla F$).

### 3. `Gemma-4-E2B` KV-Sharing Non-Normality Transition (`real-llm-tomography/`)
We noticed `models.yaml` includes `google/gemma-4-E2B` (`layer_path: model.language_model.layers`, `use_bos: true`) alongside `gemma-4-E4B` and `gemma-4-31B` in `hex_periodic/`. In [`real-llm-tomography/`](https://github.com/Moissanite-Labs/transverse-interp/tree/main/real-llm-tomography), we measured a sharp **`20.4x` Henrici non-normality drop** (`0.4240 -> 0.0208`, layer-permutation Holm `p = 0.0020`) and skew-ratio drop (`0.4131 -> 0.0804`, `p = 0.0020`) across `Gemma-4-E2B-it`'s KV-sharing boundary (`L0..14 -> L15..34`). It would be fascinating to check whether `Gemma-4-E2B`'s `c -> r` variance crossover and `P=8` periodic onset lock onto that same `L14/L15` KV-sharing transition! (And for full transparency: in that same repo, we also report an honest negative showing that gradient-based `EAP-IG` still beats our geometric tomography on `9/9` component-ablation AUC cells, and a follow-up disclosure that gradient-free curl steering collapses once train-split anchor selection is removed.)

### 4. Three Small Reproducibility / Repo-Metadata Notes
While reading the scripts closely, we noticed three minor items that might help outside reproducers:
1. **Missing `LICENSE` file:** The repository currently has no `LICENSE` file on GitHub (`license: null`), which leaves reuse and pull-request terms ambiguous for academic researchers who want to build directly on the scripts. Adding an explicit license (e.g., MIT or Apache-2.0) would make downstream reproduction much easier.
2. **External `tracing_steering/data/english.txt`:** `tracing_steering/run_count_steering.py:68` asserts the presence of `tracing_steering/data/english.txt` (understandably excluded from git); adding a small helper snippet or SHA-256 check in `tracing_steering/README.md` showing how to regenerate/verify the exact 256-passage file would help end-to-end verification.
3. **Optional Hugging Face dataset/model revision pinning:** `sae_tiling/tiling.py:90,141` and `hex_periodic/harvest_fourier.py:107` load unpinned HF model/dataset refs (`agentlans/project-gutenberg-top100`, `google/gemma-2-9b`), whereas `sae_clustering/plm_ising.py:13` already notes pinning revisions at runtime — pinning revisions uniformly across scripts would guarantee long-term bit-reproducibility.

Happy to compare notes or run complementary cross-family `Gemma-4-E2B` / `Qwen2.5-1.5B` checks if you find any of these directions interesting!
