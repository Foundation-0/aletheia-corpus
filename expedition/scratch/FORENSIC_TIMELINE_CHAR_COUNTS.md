# Forensic Timeline & Content-Overlap Receipt: `simplex.pub/character-counts/` vs. Public GitHub Interpretability Posts (`Law 5`)

- **Timestamp (UTC):** `2026-12-02T19:40:00Z`
- **Role / Guardrails:** `@char-counts-forensic` (`profiles/probe.md`, strictly CPU-only: `0` GPU/weight loads, `0` git pushes/PRs/issues)
- **Question:** Could `simplex.pub/character-counts/` (*What does it take to find a feature manifold?*, Michaud, Ray, Chaudhari, Shai, Dec 2, 2026) have seen our public GitHub interpretability posts and rushed to publish ahead of us, or is it independent?
- **Verdict:** **INDEPENDENT (`NO` priority rush / `0` overlap).** `simplex-safety/character-counts` was created **52h 49m** before our first public interpretability post (`aletheia#144` comment #2 at `2026-12-02T06:01:26Z`), `289` experiment/data files (including `Gemma-4-E2B/E4B/31B` & `Qwen3`) were pushed **52h 30m** earlier (`2026-11-30T01:31:36Z`), `linewrap_theory/` + `tracing_steering/` were pushed **21h 36m** earlier (`2026-12-01T08:25:21Z`), the blog HTML was finalized **2h 29m** before `Moissanite-Labs/transverse-interp` was created (`2026-12-02T19:09:43Z`), and technical fingerprint overlap is **0 / 7** (`0 / 252` repo code/text files, `0 / 43,506` article words).

---

## 1. Chronological Master Timeline (Exact UTC)

| Timestamp (UTC) | Source | Event / Artifact | Significance |
|---|---|---|---|
| `2024-05-24T21:14:10Z` (`arXiv:2405.15943`) | Simplex (`Shai et al.`) | *Transformers represent belief state geometry in their residual stream* (NeurIPS 2024) | Establishes Simplex's HMM / $\varepsilon$-machine belief-state geometry program. |
| `2025-09-02T17:59:50Z` (`arXiv:2509.02565`) | `Michaud, Gorton, McGrath` | *Understanding sparse autoencoder scaling in the presence of feature manifolds* | Prior Michaud SAE manifold scaling paper (`2025`, >1 yr prior). |
| `2026-09-09` (`belief-updates.pub`) | Simplex (`Ray, Riechers, Shai`) | *The geometry of nonergodic composition* (`citation_publication_date: 2026/9/9`) | Directly supplies the nonergodic block-diagonal HMM mixture $\bigoplus_w T_w^{(x)}$ used in `character-counts`. |
| `2026-11-29T23:51:20Z` / `23:52:16Z` | Ours (`Foundation-0/aletheia#138,#139`) | RLVR info bounds & incremental Z-set (`#110` comment `2026-11-30T00:23:57Z` mentions `"2-basis tomography"` for RLVR) | Strictly RLVR/MDL distribution-shift bounds; **0** neural activation geometry, TDT, or character counts. |
| `2026-11-30T01:12:42Z` | **Simplex** (`simplex-safety/character-counts`) | GitHub repo `created_at` | **46h 03m** before `aletheia#144` existed; **52h 49m** before our first interp post. |
| `2026-11-30T01:31:36Z` | **Simplex** (`71f1bffb38`, Eric Michaud) | Initial push: **217 files, +219,431 lines** (`289` tree paths incl. `hex_periodic/`, `sae_tiling/`, `sae_clustering/`, `joint_centroids/`, `prose_character_count/`) | Already includes all 12 hex Fourier models (`google--gemma-4-E2B`, `E4B`, `31B`, `Qwen3-{4,8,14}B-Base`, `gemma-2-9b`, etc.). |
| `2026-11-30T02:23:08Z` | **Simplex** (`f248ca6c5f`, Eric Michaud) | `Publish the co-activation counts of the 1B-token harvest` | `Gemma-2-9B` `16k` SAE `L11` 1B-token co-activation harvest completed. |
| `2026-12-01T08:25:21Z` | **Simplex** (`f1ce8d799a`, Kyle J Ray) | `Add code for the line-wrap theory section and the tracing and steering appendix` (**153 files, +35,452 lines**) | Commits `linewrap_theory/hankel_rank.py`, `mss_core.py`, `predictive_geometry.py`, & `tracing_steering/`. |
| `2026-12-01T20:15:14Z` – `21:20:32Z` | **Simplex** (`628831e860`..`22e1d4fb68`, Kyle J Ray) | Figure filename & label alignment (`"as it is embedded in the post"`, `"as now in the post"`) | Proves the `character-counts` blog manuscript & embedded figures already existed before `aletheia#144`. |
| `2026-12-01T23:15:53Z` | **Ours** (`Foundation-0/aletheia#144` body) | Execution Plan: 6 CPU-resident INT8 advisory micro-models (`ahrazzle`) | **0** TDT / neural tomography / Gemma / Qwen / character-count content. |
| `2026-12-01T23:58:18Z` | **Ours** (`aletheia#144` comment `7329986093`) | HF release verification of the 6 INT8 micro-models | **0** TDT / neural tomography / interpretability geometry content. |
| `2026-12-02T01:35:48Z` & `04:20:47Z` | **Simplex** (`371cfe7b3c`, `646f207789`, Kyle J Ray) | Fig. 13 random control & Hankel table (`Gemma-2-9B` token lengths 1-15, post notation) | Completed **1h 41m** before our first public interpretability post. |
| **`2026-12-02T06:01:26Z`** | **Ours** (`aletheia#144` comment `7336549583`) | **First public interpretability post:** Pure-`Init` Lean 4.36 (`WallBreakerA`, `TrigCReal`), TDT ($\partial_r \Lambda_r|_{r=2}$, $D_{\mathrm{skew}}^{\mathrm{tan}}$, $\Omega_{\mathrm{loop}}$, $K_m^{\mathrm{obl}}$, $\bar{\mu}_n$), Painlevé I, power-activation twins & CPU INT8 micro-model probes | Mentions **0** `Gemma`, **0** `Qwen`, **0** `mKNN`, **0** `SwiGLU` `D3`, **0** SAE, **0** character counts. |
| `2026-12-02T06:27:07Z` (`pushed_at: 06:27:09Z`) | **Simplex** (`6f749f3010`, Kyle J Ray) | **Final repo commit:** adds `linewrap_theory/hankel_rank_exact.py` (+246 lines) | Exact mod-`524287` verification of the mixture Hankel rank table already in `hankel_rank.py` (`04:20:47Z`); zero relation to `aletheia#144`. |
| `2026-12-02T11:34:58Z` | **Simplex** (`simplex.pub/character-counts/assets/*.png`) | HTTP `Last-Modified` on embedded PNG figure (`42aaa1d01f2481f29beec1d16d4265bc.png`) | Deployed **7h 35m** before `Moissanite-Labs/transverse-interp` (`nonergodic-geometry` Vercel redeploy `11:09:31Z`). |
| `2026-12-02T13:31:36Z` | **Ours** (`aletheia#144` comment `7347019024`) | `TrigCReal` (`702` decls) & irreducible finite Coxeter classification (`255` decls) | Pure formal math; **0** LLM interpretability. |
| `2026-12-02T16:10:10Z` / `16:14:17Z` | **Ours** (`Foundation-0/continuum#33` & `ground0#4`) | PRs adding/registering `transverse-dag-theory` (`191` Pure-`Init` Lean 4.36 decls: $\kappa_2$, `SwiGLU`/`GeGLU` curl, gauge obstructions) + `WallBreakerA`, `TrigCReal`, `CoxeterPiDichotomy` | **9h 43m AFTER** `simplex-safety/character-counts` final commit (`06:27:09Z`); **0** `mKNN`, **0** `Gemma`/`Qwen`. |
| `2026-12-02T16:40:08Z` | **Simplex** (`simplex.pub/character-counts/` HTML) | HTTP `Last-Modified: Wed, 02 Dec 2026 16:40:08 GMT` (`citation_publication_date: 2026/12/2`, `29,574` words; `repo updated_at: 17:58:28Z`) | **2h 29m BEFORE** `Moissanite-Labs/transverse-interp` was created (`19:09:43Z`). |
| **`2026-12-02T19:09:43Z`** (`pushed_at: 19:26:41Z`) | **Ours** (`Moissanite-Labs/transverse-interp`) | First public release of real-LLM tomography (`Gemma-4-E2B-it`, `Qwen2.5-1.5B` vs `EAP-IG`), `superposition-grokking`, & `Plato's Key` (`mKNN` anti-correlation) | Created **12h 42m** (pushed **12h 59m**) **AFTER** Simplex's final code push and **2h 29m AFTER** `simplex.pub/character-counts/` HTML `Last-Modified`. |

---

## 2. Exact Technical Content & Fingerprint Comparison (`Law 5`)

Full-text word-boundary scan of `simplex.pub/character-counts/` (`243,569` stripped chars / `43,506` text tokens) and recursive scan of all `252` code/text/JSON/JS files (`<2 MB`) in `simplex-safety/character-counts`:

| Our Unique Fingerprint / Method | First Publicly Posted by Us (UTC) | Hits in `simplex.pub/character-counts/` HTML | Hits in `simplex-safety/character-counts` Repo (`252` files) | Exact Context / Disambiguation |
|---|---|---|---|---|
| `TDT` / `Transverse Defect Tomography` / `transverse-dag-theory` | `2026-12-02T06:01:26Z` (`#144` c2) / `16:10:10Z` (`continuum#33`) | **`0`** | **`0`** | Absent. Simplex uses supervised centroid PCA, DFT spectra, and Leiden SAE clustering. |
| `kappa2` / `kappa_2` / `ln(2)^2` / series-parallel `cumulant` | `2026-12-02T06:01:26Z` (`#144` c2) | **`0`** | **`0`** | Absent. Simplex derives linear lower bounds via Fliess Hankel matrix rank. |
| `SwiGLU` / `GeGLU` `D3` `[J_up, J_gate]` cross-Hessian curl | `2026-12-02T16:10:10Z` (`continuum#33`, `transverse-dag-theory`) | **`0`** | **`0`** (1 regex artifact `+d3+` in base64 float blob `data_toy_chart.json`) | Absent. Zero Hessian, curl, or gated bilinear commutator derivations. |
| `P_obl` / oblique biorthogonal Mori–Zwanzig projector | `2026-12-02T06:01:26Z` (`#144` c2) | **`0`** | **`0`** | Absent. Simplex uses similarity Procrustes (`2` hits) strictly as a centroid visual alignment. |
| `mKNN` anti-correlation / `Plato's Key` | `2026-12-02T19:22:39Z` (`transverse-interp`) | **`0`** | **`0`** | `Plato` (`1` hit) refers solely to Huh et al. *The Platonic Representation Hypothesis* (`arXiv:2405.07987`). |
| `TrigCReal` constructive trigonometric reals | `2026-12-02T06:01:26Z` (`#144` c2) | **`0`** | **`0`** | Absent. |
| `Pure-Init` Lean `4.36.0` formal proofs | `2026-12-02T06:01:26Z` (`#144` c2) | **`0`** (`\bLean\b = 0`) | **`0`** | Absent (`Lean` in earlier naive substring checks came from English `"clean"` / `"cleanest"`). |

### Lineage Confirmation (`Law 5`)
- **`character-counts` is unambiguously Simplex's own pre-existing Computational Mechanics / Belief-State Geometry / SAE-Manifold program:**
  1. Direct extension of Gurnee et al. (2025, Anthropic *When models manipulate manifolds*, `40` explicit citations) and Michaud, Gorton & McGrath (`arXiv:2509.02565`, Sep 2025).
  2. Uses Simplex's signature $\varepsilon$-machine / predictive belief-state formalism (`Shai et al. 2024`, `arXiv:2405.15943`), nonergodic mixture geometry (`Ray, Riechers, Shai`, Sep 9, 2026 `belief-updates.pub/nonergodic-geometry/`), Fliess (`1974`) modular Hankel rank (`hankel_rank.py`, `hankel_rank_exact.py`), `Gemma-2-9B` + `Gemma Scope` `1B`-token Pile co-activation harvesting, and `hex_periodic/` (`Gemma-4-{E2B,E4B,31B}`, `Qwen3-{4,8,14}B-Base`, committed `2026-11-30T01:31:36Z`).
  3. Any conceptual resonance (`SAE` limitations, prefix-attention overwrites in causal patching, `Hankel` nonergodic mixtures, `Gemma-4` evaluation) is strictly **independent convergent work** from disjoint methods (`Law 5`), with Simplex committing its `Gemma-4` and `tracing_steering` experiments **1–2 days before** our public GitHub interpretability posts existed.

---

## 3. Forensic Evidence Sources
- GitHub REST API metadata & commit logs (`gh api`) for `simplex-safety/character-counts`, `Foundation-0/aletheia#110,#138..144`, `Foundation-0/continuum#33`, `Foundation-0/ground0#4`, and `Moissanite-Labs/transverse-interp` queried at `2026-12-02T19:35Z–19:39Z`.
- Live HTTP `HEAD`/`GET` headers and full HTML text (`simplex.pub/character-counts/`, `belief-updates.pub/character-counts/`, `belief-updates.pub/nonergodic-geometry/`, `export.arxiv.org/api/query?id_list=2509.02565`) queried at `2026-12-02T19:35Z–19:38Z`.
- Full shallow clone scan of `simplex-safety/character-counts` (`252` text/code files) verified clean and removed from `/tmp`.
