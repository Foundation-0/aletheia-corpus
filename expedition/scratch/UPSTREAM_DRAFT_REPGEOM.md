# Upstream Collaborative Issue Draft — `dkarkada/symmetry-stats-repgeom`

- **Target Repository:** `https://github.com/dkarkada/symmetry-stats-repgeom` (`main @ 738ce8aaafbad3a4a63b04c2b7d71973a58de8c2`)
- **Verified Metadata:** `isPrivate = false`, `hasIssuesEnabled = true`, `hasDiscussionsEnabled = false`, `openIssues = 0`, `openPRs = 0` (`1` merged PR `#1` *"Add MIT license"*), `licenseInfo = MIT` (no `CONTRIBUTING.md`)
- **Action Type:** Collaborative GitHub **Issue** (+ offer to submit a small MIT cleanup PR if welcomed). **STAGED ON DISK ONLY — DO NOT POST YET** (awaiting final confirmation).

---

## Suggested Issue Title

`Converging empirical findings on GL(d) vs. O(d) alignment & grokking controls (+ minor script-robustness & README v3 notes)`

## Draft Issue Body (Ready to Copy-Paste)

Hi Dhruva, Daniel, Andres, Matthieu, and Yasaman — thank you for releasing the paper (`arXiv:2602.15029v3`) and clean MIT-licensed companion repository! Appendix B.2's derivation of the asymmetric $GL(d)$ dual gauge $(\hat{W} A, \hat{W}' A^{-\top})$ vs. balanced-initialization $O(d)$ conservation ($W^\top W - W'^\top W' = 0$), the empirical signed decomposition $M^\star = M^+ - M^-$ (`WW^\top = |M^\star|`), the collective helper-word month-circle recovery (`fig4.ipynb`), and Appendix D Theorem 5's Kronecker Fourier $\otimes$ Walsh–Hadamard diagonalization are remarkably clarifying.

We recently published a small MIT-licensed mechanistic interpretability benchmark repository ([`Moissanite-Labs/transverse-interp`](https://github.com/Moissanite-Labs/transverse-interp), offline CPU-verifiable with CI) whose empirical and formal findings connect directly to three points in your paper:

### 1. Empirical Manifestation of Asymmetric $GL(d)$ Anisotropy & `mKNN` Anti-Correlation (`platos-key-base-instruct/`)
In our [`platos-key-base-instruct/`](https://github.com/Moissanite-Labs/transverse-interp/tree/main/platos-key-base-instruct) study on `Qwen2.5-1.5B` Base <-> Instruct alignment (`H = 1536`, all `28` layers), we found that isotropic mutual-$k$NN (`mKNN(k=10)`) peaks in early lexical layers (`L1 = 0.9656`, where counterfactual swap is `0.0%`) and **strongly anti-correlates with downstream causal graftability** across depth (`base -> inst` $\rho_s = -0.7253$, block-perm `p = 0.0335`; `inst -> base` $\rho_s = -0.6825$, `p = 0.0225`).

This fits your theoretical framework cleanly: early layers preserve universal, high-variance symmetric statistical modes ($|M^\star|$) shared across models trained on natural text, whereas deeper functional layers diverge into anisotropic, task/readout-specific $GL(d)$ gauge orbits that isotropic nearest-neighbor similarity misses (motivating our ongoing cross-family Whitened/ZCA Procrustes work noted in the repo roadmap).

### 2. Static $M^\star$ Fourier Circles as an Essential Control for Grokking Tomography (`superposition-grokking/`)
Your Proposition 1 / Corollary 2 result showing that exact circular Fourier geometry arises purely from static translation-symmetric co-occurrence $M^\star$ provides an important theoretical warning for grokking studies: **Fourier circles alone do not establish algorithmic grokking**. In our [`superposition-grokking/`](https://github.com/Moissanite-Labs/transverse-interp/tree/main/superposition-grokking) benchmark ($p \in \{97, 113\}$), pairing grokking runs against matched non-grokking controls (`random_label`, `zero_wd`, and `frozen_parallel`) with strict Welch + control-flatness gates proved essential — yielding an honest partial outcome (`13/24` strict clauses, `19/24` separation-only) rather than overclaiming static spectral structure.

### 3. Symmetric Potential Jacobians vs. Non-Normal Forward Transport (`theory-lean/` & `real-llm-tomography/`)
In our Pure-`Init` Lean 4.36.0 formalization ([`theory-lean/lean/TransverseDAG/BilinearCurl.lean`](https://github.com/Moissanite-Labs/transverse-interp/blob/main/theory-lean/lean/TransverseDAG/BilinearCurl.lean), zero Mathlib/axioms beyond `[propext, Quot.sound]`), we prove that tied/symmetric-potential blocks have identically zero antisymmetric Jacobian curl ($D_{\mathrm{skew}} = 0$), contrasting with untied bilinear gated blocks (`SwiGLU`/`GeGLU`) and empirical non-normal transport in live LLMs ([`real-llm-tomography/`](https://github.com/Moissanite-Labs/transverse-interp/tree/main/real-llm-tomography), e.g., `Gemma-4-E2B-it`'s `20.4x` Henrici non-normality drop across its `L14 -> L15` KV-sharing boundary, `p = 0.0020`). Your symmetric Gram $|M^\star|$ framework and non-normal intermediate-layer dynamics look like complementary regimes governing static embedding/readout geometry vs. intermediate routing.

### 4. Three Small Script-Robustness & Documentation Notes (Happy to Open a Tiny PR if Useful)
While inspecting the scripts and notebooks, we spotted three minor items that we'd be glad to send a small clean PR for if you'd like:
1. **`README.md:3` arXiv version link:** Currently points to `https://arxiv.org/abs/2602.15029v1` (could be updated to `2602.15029` or `2602.15029v3`, which includes the updated Appendix D Theorem 5).
2. **`prepare_enwiki.py:51` bare `except:`:** Catches `BaseException` (including `KeyboardInterrupt` / `SystemExit`) if interrupted while loading cached data; narrowing to `except (FileNotFoundError, OSError):` prevents swallowing interrupts.
3. **`DATASETPATH` unset guard & `-O`-safe check:** `prepare_enwiki.py:43` and `compute_cooccurrence.py:15` pass `os.getenv("DATASETPATH")` directly to `os.path.join(...)` (which raises `TypeError` if `DATASETPATH` is unset), and `compute_cooccurrence.py:25` uses `assert corpus_vocabsz > 0` (stripped under `python -O`). Replacing those with explicit `if not dataset_path: raise RuntimeError(...)` and `if corpus_vocabsz <= 0: raise ValueError(...)` makes CLI failures self-explanatory.

Thanks again for the great paper and open code — happy to share a small PR for items 1–3 or discuss any of the geometric connections above!
