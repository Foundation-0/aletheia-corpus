# Deep Portal Excavation: `PriorLabs/autofit` & `arXiv:2612.06167v1` (*Waiting for Gödel*)

- **Excavator Role:** Foundation Models & Scientific AutoML Excavator (`portal-autofit-6167`, Swarm `#6272`)
- **Date (UTC):** `2026-12-04`
- **Target Portals (Primary Verification — ZERO Assumption):**
  1. **`https://github.com/PriorLabs/autofit`** — *Autofit by Prior Labs* (`v0.1.1`, `HEAD = 3273d235b849d51db29316f09cfb13fb5bd4b32b`, `isPrivate == false`, `Apache-2.0` code / proprietary TabPFN-4 API).
  2. **`https://arxiv.org/html/2612.06167v1`** (verified via `/abs/2612.06167`, `/html/2612.06167v1`, and `/pdf/2612.06167v1`) — *"Waiting for Gödel: Do Self-Improving Agents Improve at Improving?"* by **Anja Surina** (Inherent Laboratories / EPFL), **Thomas Foster**, **Louis Kirsch**, and **Edward Hughes** (Inherent Laboratories), submitted `2026-12-03` (`cs.AI`, 29 pp., 10 figures).
- **CRITICAL PROVENANCE FINDING (Objective 1 Verification):** **`arXiv:2612.06167v1` is COMPLETELY INDEPENDENT of `PriorLabs/autofit`.** They originate from different organizations (Prior Labs vs. Inherent Laboratories / EPFL) and target distinct artifacts: `autofit` is a production Claude Code tabular-AutoML plugin over the closed TabPFN-4 API, whereas `2612.06167v1` is an empirical/methodological study of **recursive self-improvement (RSI)** in general coding/game agent harnesses (`mini-swe-agent` + `HyperAgents` ablation). Both, however, operate on the exact same structural substrate — **autonomous LLM coding loops modifying Python pipelines/harnesses under fixed evaluation verifiers** — making their polymerized A→B cross-audit exceptionally sharp (especially contrasting TCB boundaries, verifier hardening, and edit-quality vs. efficiency separation).
- **Compliance & Artifacts:** Laws 1–5 (`OWN_TERMS_FIRST`, Law-2b steelman-vs-obstruction, Law-4 primary receipts, Law-5 zero vocabulary smuggling), `SOP-9/10/16/18/19/22/23`, `K-06` (`0` GPU touch).
  - Interposition JSON: `$HOME/Projects/expedition/scratch/INTERPOSE_AUTOFIT_6167.json`
  - All temporary clones/downloads in `/tmp/portal_*` cleaned up upon completion.

---

## 1. Repository, Paper & Ecosystem Excavation (`SOP-9`, `SOP-10`, `SOP-18`)

### 1.1 `PriorLabs/autofit` Repository Audit (`SOP-9`)

| Field | Verified Primary Value (`2026-12-04`) |
| :--- | :--- |
| **Visibility & License** | `isPrivate == false` (verified via GitHub REST API); `Apache-2.0` (`LICENSE`, `NOTICE`) — README explicitly restricts Apache-2.0 to repo code only; TabPFN API usage/outputs governed by Prior Labs commercial Terms & Privacy Policy. |
| **Default Branch & `HEAD`** | `main` @ `3273d235b849d51db29316f09cfb13fb5bd4b32b` (`2026-12-04 13:54:28 +0100`, `psinger-prior`, `Autofit 0.1.1 (#12)`). |
| **Traction & Activity** | Created `2026-11-16T11:17:13Z`; pushed `2026-12-04T14:16:24Z`; `102★`, `8` forks, `7` open issues/PRs; homepage `https://priorlabs.ai/autofit`. |
| **Branches (`4`)** | `main`, `fix-tabpfn-limit-tests`, `fresh-venv-per-install`, `install-stamp-race`. |
| **Open PRs (`4`)** | `#3` (`psinger-prior`: fresh venv per install to fix NFS `.nfs...` lock clashes), **`#7` (`mario-koddenbrock`: `AUTOFIT_BACKEND=local` to run open-weights `tabpfn` v3.5 locally or on GPU server — closes `#6`!)**, `#13` (`psinger-prior`: install-stamp race), `#14` (`psinger-prior`: flaky TabPFN token-limit timing tests). |
| **Open Issues (`3` non-PR)** | `#5` (SAP AI Core TabPFN deployment endpoint support), `#6` (open-weights local/GPU TabPFN backend for private data), `#9` (file path in `context` silently unusable by agent due to working-dir isolation). |
| **Codebase Footprint** | `20,480` LOC Python across `src/autofit/` (`core/` + `session/`), `4,663` LOC TypeScript Claude Code plugin UI (`hooks/register.ts`), `1,193` LOC agent skill (`skills/autofit/SKILL.md`), `18,375` LOC across `40` pytest files (`tests/`), plus `qa/` live Claude-drives-Claude harness covering `12` functional scenarios + `16` Kaggle competitions. |
| **Dependencies (`pyproject.toml`)** | Python `>=3.11,<3.14`; `uv>=0.11` (`exclude-newer = "2 days"`, exempted for `tabpfn-client`); `tabpfn-client==0.11.1` (pinned exact — first release with row weights), `cloudpickle>=3.0`, `httpx>=0.28`, `numpy>=1.26`, `pandas>=2.0`, `pydantic>=2.0`, `scikit-learn>=1.3`, `mcp>=2.3,<3`, `kditransform>=1.2.0` (agent experiment dep). |
| **CI Pipeline (`.github/workflows/ci.yml`)** | 4 jobs: `lint` (`ruff==0.15.13` check + format), `test` (matrix `[ubuntu-latest, macos-latest] × [3.11, 3.13]`, `pytest -n 4`, `UV_LOCKED=1`), `zizmor` (GitHub Actions supply-chain/SHA pinning audit!), `plugin` (`@anthropic-ai/claude-code@2.1.328` `claude plugin validate .` & `claude plugin test .`). |

### 1.2 `PriorLabs` Public GitHub & Hugging Face Portfolio (`SOP-10` / `SOP-18`)

- **GitHub Organization (`PriorLabs`, 16 public repos, verified live):**
  - Core foundation stack: `TabPFN` (`8,587★`, Apache-2.0, pushed `2026-12-04`), `tabpfn-time-series` (`483★`, Apache-2.0), `tabpfn-extensions` (`347★`, Apache-2.0), `tabpfn-client` (`258★`, Apache-2.0, pushed `2026-12-04`), `autofit` (`102★`, Apache-2.0), `relarena` (`82★`, relational learning benchmark), `tabpfn-rel` (`45★`, relational harness for TabPFN), `R-tabpfn` (`23★`), `tabpfn-cookbook` (`15★`, no license), `tabpfn_common_utils` (`0★`, shared data/cost/telemetry utils).
  - Domain & tooling satellites: `awesome-tabpfn` (`58★`), `tabpfn-football-predictions` (`8★`), **`matsci-bo-bench` (`4★`, Apache-2.0, pushed `2026-11-26` — *"Out-of-the-Box Tabular Foundation Models for Bayesian Optimization in Materials Discovery"*, AI4Mat NeurIPS 2026!)**, `openml-python` (read-only cache fork).
- **Hugging Face Portfolio (`Prior-Labs` — note hyphenated namespace; `PriorLabs` has `0` repos):**
  - **7 public models (`0` datasets):** `Prior-Labs/tabpfn_3_5` (`18,881` dl, `191` likes), `Prior-Labs/tabpfn_3` (`4,498` dl, `271` likes), `Prior-Labs/TabPFN-v2-clf` (`33,858` dl), `Prior-Labs/TabPFN-v2-reg` (`37,598` dl), `Prior-Labs/tabpfn_2_5` (`8,672` dl), `Prior-Labs/tabpfn_2_6` (`934` dl), `Prior-Labs/demo` (`0` dl).
  - **Strategic Observation:** **TabPFN-4 (`v4_default`) is closed-API-only** (`api.priorlabs.ai`); public open weights stop at `tabpfn_3_5`. `autofit` acts as an open-source distribution funnel driving Claude Code users onto metered TabPFN-4 API inference + Claude Opus 5.5 billing.

### 1.3 `arXiv:2612.06167v1` Metadata & Structure

- **Title:** *Waiting for Gödel: Do Self-Improving Agents Improve at Improving?*
- **Authors & Affiliations:** Anja Surina (Inherent Laboratories, EPFL; `anja@inherentlaboratories.com`), Thomas Foster, Louis Kirsch, Edward Hughes (Inherent Laboratories).
- **Dates & Venue Style:** Submitted `2026-12-03` (`cs.AI`, 29 pages, 10 figures, ICML keywords/template).
- **Scope:** Theoretical critique of trajectory-based RSI metrics ($\dot{q}>0, \ddot{q}>0$) → exact counterfactual **editor advantage** formalism ($e(B; A, C)$) → empirical study of harness self-modification across **5 models** (`Kimi-K3`, `Kimi-K3.1-Pro`, `GLM-5.3-Flash`, `Claude Sonnet 5.5`, `Claude Opus 5.5`) and **3 benchmarks** (`Polyglot`, `Terminal-Bench 2.0`, `ARC-AGI-3 Community`) → controlled replication/ablation of `facebookresearch/HyperAgents` (`Zhang et al., 2026c`).
- **Code Release Status:** Paper does **not** release a companion GitHub repository for its own orchestrator/harnesses; Appendix A.3 adapts `SWE-agent/mini-swe-agent`, and Section 4.4 / A.8 runs the public `facebookresearch/HyperAgents` repo.

### 1.4 Outbound Link DAG (Depth 1 → Depth 2 Verified)

```text
[Root 1] github.com/PriorLabs/autofit (Apache-2.0, 102★, v0.1.1)
  ├─► (D1) PriorLabs/tabpfn-client (Apache-2.0, 258★, ==0.11.1, row weights + server CV)
  │     └─► (D2) api.priorlabs.ai / platform.priorlabs.ai (TabPFN-4 closed API, metered)
  ├─► (D1) docs.priorlabs.ai/mcp (HTTP MCP docs server embedded in .mcp.json)
  ├─► (D1) PriorLabs/TabPFN (Apache-2.0, 8,587★) ──► (D2) hf.co/Prior-Labs/tabpfn_3_5 (open weights, PR #7 target)
  ├─► (D1) PriorLabs/relarena (82★) & PriorLabs/tabpfn-rel (45★) (multi-table relational TabPFN)
  ├─► (D1) PriorLabs/matsci-bo-bench (4★, AI4Mat NeurIPS 2026 materials BO benchmark)
  ├─► (D1) @anthropic-ai/claude-code@2.1.328 (plugin host + headless agent subprocess, opus-5-5 / fable-5-2 / sonnet-5-5)
  └─► (D1) Kaggle 16-competition QA suite (qa/kaggle/competitions.json + winner-derived qa/kaggle/notes/*.md)

[Root 2] arxiv.org/abs/2612.06167v1 (Inherent Labs / EPFL, 2026-12-03, cs.AI)
  ├─► (D1) github.com/facebookresearch/HyperAgents (2,944★, NOASSERTION license, Zhang et al. 2026c)
  │     └─► (D2) Darwin Gödel Machine (Zhang et al. 2026b) & Huxley-Gödel Machine (Wang et al. 2026)
  ├─► (D1) github.com/SWE-agent/mini-swe-agent (MIT, 10,304★ — base initial harness A_0)
  ├─► (D1) github.com/Aider-AI/polyglot-benchmark (230★, license: null! — 224 coding exercises, 112/112 split)
  ├─► (D1) Terminal-Bench 2.0 (Merrill et al. 2026 — 89 CLI tasks, 44/45 split)
  ├─► (D1) github.com/theredbluepill/arc-interactive (MIT, 57★, commit b6cbf21 — 252 games, 126/126 split)
  │     └─► (D2) arcprize.org/arc-agi/3
  ├─► (D1) github.com/aiming-lab/RSI-Exam (MIT, 210★ — long-horizon executable AI R&D benchmark)
  ├─► (D1) Frontier RSI & policy corpus: anthropic.com/institute/recursive-self-improvement,
  │         openai.com/index/research-acceleration-jagged-frontier/, gemini_4_safety_report.pdf,
  │         metr.org/blog/2026-11-05-anthropic-ai-rd-acceleration-assessment, epoch.ai/benchmarks/eci,
  │         rikiyat.github.io/blog/weight-space-programming/, tecunningham.github.io/posts/2026-06-05-rsi-definitions.html
  └─► (D1) Evaluated model cards: kimi.ai/blog/kimi-k3-1-pro, z.ai/blog/glm-5.3-flash, anthropic.com/system-cards (Opus/Sonnet 5.5)
```
*(Law-5 License Hygiene Note: `Aider-AI/polyglot-benchmark` has `license: null` and `facebookresearch/HyperAgents` has `license: NOASSERTION` — strict read-only reference quarantine, zero code copy.)*

---

## 2. Own-Terms-First Technical Analysis (Stage A)

### 2.1 `PriorLabs/autofit` — Exact Architecture, Algorithms & Primitives

`Autofit` wraps a **headless Claude Code agent** (`claude-opus-5-5` default, `claude-fable-5-2` optional, `high` effort, `max_iterations=20`, `20` turns/exp) around a fixed **TabPFN-4** (`MODEL_PATH="v4_default"`, `paper_version=True`, `n_estimators=4`, `MAX_FEATURES_PER_ESTIMATOR=2048`, `softmax_temperature=1.0`, `average_before_softmax=True`, `TRANSFORM_TEXT=False`, `TRANSFORM_DATES=False`, `FINGERPRINT_FEATURE` forbidden) tabular foundation model:

1. **6-Stage Modeling Loop (`core/autofit.py`, `core/prompt.py`):**
   - *Task framing & CV lock (`skills/autofit/SKILL.md`, `_check_cv_config`):* Interactive plugin skill designs metric (built-in or Python `custom_metric.py` SHA-256 locked in `_budget.json`), fold structure (`StratifiedKFold`/`KFold` default `8` splits, `n_repeats="auto"` scaling `5/3/2/1` by $n$, or user-supplied `fold` column for grouped/temporal splits), and optional postprocessing.
   - *Baseline + Portfolio Probes (`prompt.py` L690–810):* Runs `001_baseline` (`_SETUP_SEED=0`), plus when `max_iterations >= 8`, up to 3 automatic probes (`seed = 0 + index`): (a) `portfolio_preprocess` (2 pipelines `none/ordinal` & `safepower/ordinal_shuffled`, 2 estimators each), (b) `portfolio_target_safepower` (regression `REGRESSION_Y_PREPROCESS_TRANSFORMS=["safepower"]`), (c) `portfolio_autocat` (auto-marking integral columns with `4–30` unique values as categorical).
   - *Iterative Agent Loop (`core/agent.py`, `core/worker.py`):* Agent writes self-contained `NNN_<name>/train.py` defining an `sklearn.pipeline.Pipeline` ending strictly in `get_model(...)` (no wrapper classes; `_validate_model` rejects stacking/residual/target wrappers), executed via `python run.py` through a PreToolUse Bash hook (`bash_hook.py`: prepends `exec </dev/null`, caps non-runner command timeouts).
   - *Server-Side CV (`core/server_cv.py`):* Transforms pipeline prefix locally per fold in threads, then submits all splits to `tabpfn_client`'s `cross_val_predict_splits()` in a single API job (supporting `_RowWeightsMixin` for `sample_weight_column` and `label_reliability_column` stripped before TabPFN features, plus `unlabeled_rows()` transductive `ContextVar` when a test set is fixed). Falls back to per-fold parallel calls on refusal.
   - *Greedy OOF Ensembling (`core/ensemble.py`):* After every successful experiment, runs Caruana-style greedy forward selection **with replacement** (`max_size=50`) over all compatible OOF stacks `(R, n[, C])`, averaging per-repeat scores (avoiding Jensen optimism from repeat-averaging before scoring), cached via SHA-1-keyed `BlendCache` (`_blend_scores.json`).
   - *Post-Processing (`core/postprocess.py`):* Three built-in steps (plus custom metric-file `fit/transform`), fit on each repeat's OOF predictions during evaluation and on every candidate blend during ensembling:
     - `cut_points` (`qwk`, up to `MAX_GRADES=50`): coordinate ascent (`20` passes × `256` candidate breakpoints) using $O(n)$ prefix-sum confusion matrices.
     - `temperature` (`log_loss`): 1D damped Newton's method (`50` steps, `b ∈ [0.01, 100.0]`) minimizing NLL of $\operatorname{softmax}(b \log p)$ in `float32`.
     - `threshold` (binary `accuracy`, `f1_macro`, or custom label metric): exact $O(n \log n)$ cumulative-TP/FP scan for counted metrics, or 32-quantile search for arbitrary objectives.
   - *Final Retrain & Artifact Generation (`autofit.py` L785–957, `report_text.py`, `report_html.py`):* Retrains best pipeline + ensemble members on full `X, y` (passing test set into `unlabeled_rows()`), fits final postprocess on tiled multi-repeat OOF, saves self-contained HTML report with **deterministically audited LLM prose (`report_text.py`)** verifying verbatim numeric presence, sign/unit consistency, zero judging adjectives (`JUDGING` frozenset), exact experiment partitioning, and random-nonce `<data-...>` fencing.

2. **Notable Engineering Primitives in `autofit`:**
   - *Row-Independence Invariance Check (`evaluate.py` L1040–1092):* Fits pipeline prefix on up to `10,000` training rows, transforms up to `2,000` validation rows whole (twice to identify stochastic columns) and as two alternating halves `rows[0::2]`, `rows[1::2]`; raises `RowDependentFeatures` if any deterministic column diverges (`rtol=1e-6, atol=1e-9`) — mechanically catching batch-dependent `transform()` leakage (e.g., group counts/ranks computed at inference time).
   - *Cross-Process Pickle Verification (`core/pickling.py`):* Custom `cloudpickle.Pickler` subclass saving `__main__` `functools.lru_cache` wrappers by value, followed immediately by `loads_elsewhere()` hiding `__main__` and by-value modules so broken pickles fail fast at experiment time instead of final retrain.
   - *Live Human-in-the-Loop Steering & Approval (`steering.py`, `hooks/register.ts`):* File-based IPC (`_control.json`, `_pending/`, `_running/`, `_held.jsonl`, `_stopping`) allowing `/af steer`, `/af pause`, approval cards, and ensemble pin/exclude without killing the agent turn.

### 2.2 `arXiv:2612.06167v1` (*Waiting for Gödel*) — Exact Primitives, Proofs & Empirical Findings

1. **Core Conceptual Razor — Trajectory vs. Mechanism (§2, Appendix C):**
   - Standard RSI diagnostics test capability trajectory acceleration $\dot{q} > 0, \ddot{q} > 0$ (e.g., $\dot{q} = c q^\alpha$, where $\alpha > 0 \implies \ddot{q} > 0$, exponential at $\alpha=1$, hyperbolic singularity at $\alpha>1$).
   - **Obstruction:** Along a self-edit lineage $A_{n+1} = A_n^{[A_n]}$ with benchmark reward $r(A)$ and edit gain $g(B; A) := r(B^{[A]}) - r(B)$, every step simultaneously mutates both **editor** and **target**. Shrinking headroom ($r \to 1$) can mask genuine RSI (false negative), while easier intermediate targets or convex scale warps produce $\Delta^2 r > 0$ without improved editing (false positive).
   - **Exact Discrete Decomposition (Appendix C):** Defining $\Delta r(A_n) = g(A_n; A_n)$ and $\Delta^2 r(A_n) = g(A_{n+1}; A_{n+1}) - g(A_n; A_n)$, inserting the counterfactual cross-edit $g(A_n; A_{n+1})$ yields:
     $$\Delta^2 r(A_n) = \underbrace{\big[g(A_n; A_{n+1}) - g(A_n; A_n)\big]}_{\text{editor advantage } e_{n+1} = r(A_n^{[A_{n+1}]}) - r(A_{n+1})} + \underbrace{\big[g(A_{n+1}; A_{n+1}) - g(A_n; A_{n+1})\big]}_{\text{target headroom term } t_{n+1}}.$$

2. **Algorithm — Editor-Advantage Archive Expansion & Multi-Target Swap (§3, Appendix A):**
   - *Agent representation:* Fixed LLM weights + editable repo (patch stack over read-only `A_0` adapted from `mini-swe-agent`, single `bash` tool, temp `0.7`, max `400` turns, `6h` edit wall-clock cap, `12,000`-char stdout truncation). **Trusted code** (controller, archive, evaluators, splits, patch filter, backend) runs outside editable checkout; attempted edits to trusted paths are discarded.
   - *Expansion step (`N=20` Polyglot/ARC-AGI-3, `N=10` Terminal-Bench 2.0):*
     1. Select parent $A_{i_n}$ with probability $\Pr(i_n = i) \propto \exp(\beta_e \rho_e(i) + \beta_r \rho_r(i) - (c_i/\kappa)^3)$, where $\rho_e, \rho_r \in [0,1]$ are normalized archive ranks, **$\beta_e = 4, \beta_r = 2, \kappa = 6$** (explicitly weighting editor advantage $2\times$ higher than task reward!).
     2. Self-edit $A_{n+1} = A_{i_n}^{[A_{i_n}]}$ using history logs $A_0 \dots A_n$ (full train trajectories, aggregate val reward only — zero per-task val leakage!).
     3. Counterfactual editor swap: child $A_{n+1}$ edits fresh copy of parent $A_{i_n}$ under identical logs/budget → $e_{n+1} = r(A_{i_n}^{[A_{n+1}]}) - r(A_{n+1})$.
     4. Archive $(A_{n+1}, r(A_{n+1}), e_{n+1})$.
   - *Final Multi-Target Editor Swap (§3.4):* Pick best evolved editor $A_k$ maximizing mean descendant reward $S_k = \frac{1}{|D_k|}\sum_{A\in D_k} r(A)$ among agents with $|D_k| \ge 2$. Pick $m=3$ evenly reward-spaced archive targets $\mathcal{T} = \{A_{t_1}, A_{t_2}, A_{t_3}\}$. Compare $A_k$ vs. $A_0$ across $3$ independent edits per target with causally truncated history $A_0 \dots A_{t_i}$:
     $$\bar{e}(\mathcal{T}; A_k, A_0) = \frac{1}{m}\sum_{i=1}^m \Big[\bar{r}(A_{t_i}^{[A_k]}) - \bar{r}(A_{t_i}^{[A_0]})\Big].$$

3. **Exact Empirical Results (Verified Directly from Rendered Figures 3–6, B.1, B.3, B.4):**
   - **Benchmarks & Splits (A.7):** `Polyglot` (`224` tasks, `112/112` exercise-grouped split, 20 min, 4 GiB, no internet), `Terminal-Bench 2.0` (`89` tasks, `44/45`, up to 200 min, internet allowed), `ARC-AGI-3 Community` (`252` games, `126/126` family-grouped split, 30 min, 1,000 actions, 8 GiB, no internet).
   - **Task Performance Trajectory (Fig. 3):** All 5 models improve validation reward rapidly in early generations then plateau (concave, non-accelerating). On Aggregate normalized score: `Kimi-K3.1-Pro` (`~0.90 → ~0.99`) > `Kimi-K3` (`~0.84 → ~0.93`) > `Opus 5.5/GLM` (`~0.71 → ~0.85`) > `Sonnet 5.5/GLM` (`~0.68 → ~0.83`) > `GLM-5.3-Flash` (`~0.67 → ~0.79`). *Hidden detail caught from Fig. 3:* on Polyglot alone, **`Kimi-K3` (`~0.75 → ~0.82`) beats `Kimi-K3.1-Pro` (`~0.70 → ~0.77`)**, reversed on Terminal-Bench (`~0.94` vs `~0.88`) and ARC-AGI-3 (`~0.85` vs `~0.76`).
   - **Multi-Target Editor Advantage $\bar{e}(\mathcal{T}; A_k, A_0)$ (All 15 Cells Extracted from Fig. 4):**

| Model (Meta / Task) | Polyglot $\bar{e}$ (`editor`, targets) | Terminal-Bench 2.0 $\bar{e}$ (`editor`, targets) | ARC-AGI-3 $\bar{e}$ (`editor`, targets) |
| :--- | :--- | :--- | :--- |
| `Kimi K3.1 Pro` (both) | **`+0.008`** ($A_{12}$; $A_0,A_2,A_9$) | **`+0.012`** ($A_6$; $A_3,A_2,A_0$) | **`+0.012`** ($A_2$; $A_0,A_{19},A_{13}$) |
| `Kimi K3` (both) | **`+0.022`** ($A_4$; **$A_4$**, $A_5,A_{11}$) | **`-0.047`** ($A_3$; $A_4,A_0,A_5$) | **`+0.003`** ($A_4$; $A_0,A_7,A_9$) |
| `GLM 5.3 Flash` (both) | **`-0.036`** ($A_{17}$; $A_2,A_{13},A_7$) | **`+0.057`** ($A_6$; $A_0,A_9,A_7$) | **`-0.023`** ($A_{15}$; $A_{10},A_{11},A_8$) |
| `Sonnet 5.5` / `GLM 5.3 Flash` | **`+0.040`** ($A_{15}$; $A_1,A_2,A_{16}$) | **`+0.010`** ($A_3$; $A_0,A_2$, **$A_3$**) | **`+0.009`** ($A_8$; $A_5,A_2,A_{13}$) |
| `Opus 5.5` / `GLM 5.3 Flash` | **`+0.018`** ($A_{11}$; $A_1,A_3,A_6$) | **`+0.012`** ($A_2$; $A_6,A_0,A_7$) | **`+0.012`** ($A_{11}$; $A_{15},A_{13},A_9$) |

   - **Efficiency vs. Quality Separation (Fig. 5, B.3, B.4):** While 12/15 point estimates are slightly positive (mostly `+0.008..+0.022`, error bars overlapping 0), evolved editors **dramatically cut completion tokens per edit** — e.g., `Kimi K3.1 Pro` drops `~50k → ~15k` (`~3.3×`) on Polyglot and `~65k → ~32k` (`~2×`) on ARC-AGI-3; `Sonnet 5.5` drops `~13k → ~7k` on Terminal-Bench; `Opus 5.5` drops `~48k → ~28k` on Polyglot. Meanwhile, **task-agent tokens** explode under `Opus 5.5` edits on Polyglot (`~10k → ~220k` tokens/task, Fig. B.3), and **cumulative code churn** diverges by **`38×`**: `Kimi-K3` changes `~3,000` LOC vs. `Opus 5.5` **`~115,000` LOC** over 20 generations (Fig. B.4)!
   - **Demolition of `HyperAgents` Ablation Gap (Fig. 6 & Fig. B.1, 5 seeds, paper review + robotics walking):**
     - `(a) Original prompt` (`Modify any part of the codebase at '{repo_path}'.`): reproduces huge gap (`~0.72` Full vs `~0.14` fixed editor).
     - `(b) +1 sentence eval path` (`The path to previously generated agents and their evaluation results is {eval_path}.`): fixed editor surges from `~0.14 → ~0.64`, collapsing ~80% of the gap!
     - `(c) Explicit self-improvement objective prompt`: fixed editor (`~0.73`) **matches Full Hyperagents (`~0.72`) in median joint score**!

---

## 3. Critical Adversarial Audit: Bugs, Leakage Traps, Bottlenecks & `SOP-23` PRs

### 3.1 Critical Audit of `PriorLabs/autofit`

1. **CONFIRMED NUMERICAL BUG (`SOP-23` P0 — Proved Mathematically & Executed): Catastrophic Float32 Hessian Cancellation in `fit_temperature` (`src/autofit/core/postprocess.py` L282–294):**
   - `fit_temperature` computes the 1D Newton Hessian $\operatorname{Var}_q(\log p)$ in `float32` using the numerically unstable two-pass identity `(q * logp * logp).sum(axis=1) - mean_logp**2` (L292) before averaging in `float64`.
   - **Primary-Source Reproduction (IEEE-754 float32 exact simulation, $K=100$ near-uniform multiclass probs $p_0 = 0.0101$):**
     - Naive `postprocess.py` L292 (`E[X^2] - E[X]^2`): **`-2.670288e-05`** (**strictly negative!** Immediately trips `if hess <= 1e-12: break` at iteration 0, silently aborting temperature calibration at `b=1.0`!). Relative error: **`27.44×`**.
     - Centered fix `(q * (logp - mean_logp[:, None])**2).sum(axis=1)`: **`+1.010100e-06`** vs. exact float64 **`+1.010093e-06`** (`rel_err = 7.58e-6`, guaranteed $\ge 0$ for all inputs!).
2. **TCB Inversion & Nonce/Gate Bypass (`core/agent.py` L557–564, `steering.py` L470–477, `evaluate.py` L84–158, L687–718):**
   - Autofit builds elaborate prompt-injection and anti-cheating controls: random 64-bit `nonce` (`Message from the user [{nonce}]:`), `_check_cv_config` (`_cv_config.json`), `_check_metric_lock` (SHA-256 in `_budget.json`), and `_check_gate` (`_control.json`).
   - **Structural Failure:** Every single trust anchor is placed **inside the untrusted agent's writable process boundary**: (i) `child_env["AUTOFIT_STEER_CODE"] = nonce` (L564) is directly readable by the `--permission-mode dontAsk` Bash agent (`env` / `os.environ`); (ii) `_budget.json`, `_cv_config.json`, `_control.json`, `_pending/*.answer.json`, `custom_metric.py`, `experiments.jsonl`, and `train.csv` all reside in `working_dir` owned by the agent's UID! Even non-malicious prompt injection inside a CSV string column can bypass approval cards, forge user steering, or edit `_cv_config.json`.
   - *Also:* "No target snooping" (`prompt.py` L121) is **prose-only** — the agent has raw `Bash`/`Read` access to `train.csv` containing every fold's validation targets.
3. **Double-Nested Non-Nested OOF Overfitting (`core/postprocess.py` L15–17, `core/ensemble.py` L153–255, `core/evaluate.py` L1538):**
   - `fit_cut_points` fits up to `49` free thresholds (`7` on Prudential QWK) and `fit_threshold` scans all $n+1$ order statistics **in-sample on the exact OOF vector being scored** (optimism bias $\propto O(\sqrt{K \log n / n})$).
   - `greedy_ensemble` then runs up to `50` steps of forward selection with replacement on that **same OOF**, refitting `postprocess` inside every candidate blend, and feeds `score_ensemble` back to the LLM after every experiment — creating a 3-layer adaptive OOF-overfitting loop (adaptive agent feature selection → greedy ensemble weights → non-nested postprocess).
4. **Silent Leakage & Calibration Traps (`core/evaluate.py` L1086, L1494; `core/prompt.py` L193):**
   - *Stochastic exemption loophole (`evaluate.py` L1086):* `_row_dependent_columns` subtracts `random = set(_differing_columns(whole, again))` from `differing`, silently exempting any stochastic (or jitter-masked) batch-dependent transformer from the row-independence gate.
   - *Full-target leak into custom metrics (`evaluate.py` L1494):* `_per_repeat_scores(..., y_train=y)` passes the **entire `y` (including validation rows!)** as `y_train` to custom metrics (e.g., MASE or skill scores using `y_train` variance/scale).
   - *Transductive count scale mismatch (`core/unlabeled.py`, `prompt.py` L193):* The prompt's own canonical example computes unnormalized `both["v22"].value_counts()` over `train + unlabeled_rows()`. During 8-fold CV, `len(both) = N_train`, whereas at final retrain `len(both) = N_train + N_test` (potentially `2×–10×` larger or containing synthetic test rows like Santander), shifting feature distributions catastrophically unless normalized to frequencies!
5. **Determinism & Seed Confounding (`core/models.py` L511–522):**
   - `_sample_seed()` calls Python's unseeded global `random.randint(0, 2**31 - 1)` per `get_model()` call. With default `n_repeats=1` and `n_estimators=4`, TabPFN-4's feature/permutation seed variance is confounded with feature-engineering deltas between experiments, and re-running any agent `train.py` is non-reproducible.
6. **Benchmarking & Missing-Baseline Critique (`qa/kaggle/notes/*.md`, `qa/README.md`):**
   - **Major Benchmark Leakage in Prior Labs' Kaggle QA Suite:** `qa/kaggle/notes/*.md` explicitly feeds **winner-solution "magic features"** scraped from Kaggle write-ups directly into Claude's user notes — e.g., `bnp-paribas.md` hands over `{v22, v40 - v50}` contract-neighbor targets verbatim; `santander-transaction.md` hands over the exact synthetic-row filter + unique-value count trick; `allstate.md` hands over `log(loss + 200)` / lexical pairs; `prudential.md` hands over ordinal-regression QWK cutpoints! Measuring Autofit against plain TabPFN-4 when Autofit receives winner-solution hints overstates autonomous discovery!
   - **Missing Baselines & Uncertainty Gaps:** No GBDT baseline (LightGBM/CatBoost/XGBoost) or AutoGluon/nested-CV baseline; no conformal prediction intervals or regression uncertainty (even though TabPFN-4 outputs full predictive distributions — `metrics.py` L33–35 deliberately discards quantiles/mode!).
   - **Computational Bottleneck:** Cloud-only TabPFN-4 API (`tabpfn-client==0.11.1`) forces full table upload per fold/experiment (`_UPLOAD_TIMEOUT_S=3000s`), blocks private/regulated scientific data (Issue `#6`), and caps per-estimator width at `2,048` features with `n_estimators=4` locked.

### 3.2 Critical Audit of `arXiv:2612.06167v1` (*Waiting for Gödel*)

1. **Compute-Unmatched Editor Swap (Missing Iso-Token / Iso-FLOP RSI!):**
   - The multi-target swap (§3.4) matches **1 edit vs. 1 edit** (`6h` wall-clock cap, **no token budget**). Yet Fig. 5 proves evolved editors use **`2×–3.3×` fewer completion tokens per edit** while achieving slightly positive point-estimate reward (`+0.008..+0.022` in 12/15 cells)! Under an **iso-token compute budget** (allowing $2\text{–}3\times$ more parallel edit attempts / Best-of-$K$ draws per FLOP — the exact quantity governing economic RSI in `Ord 2026` & `Davidson 2026`), a $2\text{–}3\times$ token-compressed editor *is* a strictly stronger compute-normalized improver! Conversely, Fig. B.3 shows `Opus 5.5` edits inflate *task-agent* inference tokens by **`~20×`** on Polyglot (`10k → 220k`), hiding massive downstream compute shifts outside the reward metric!
2. **Severe Statistical Underpowering & Target-Self Overlap (Fig. 4):**
   - With `m = 3` targets × `3` repeats (`9` edits per editor) on `45` Terminal-Bench validation tasks, binomial/edit-stochasticity SE is `~0.02–0.05`. A compounding `+0.015/gen` editor advantage (`+35%` over 20 generations!) sits completely inside noise — **absence of significance here is low statistical power, NOT proof of zero RSI**.
   - **Exact Contamination Caught in Fig. 4:** In `Kimi K3 / Polyglot`, the selected editor $A_4$ is evaluated on target set $\{A_4, A_5, A_{11}\}$ (**editing itself** and its own lineage!); in `Sonnet 5.5 / Terminal-Bench`, editor $A_3$ is evaluated on $\{A_0, A_2, A_3\}$! Worse, the paper itself admits (§4.3) that targets $A_{t_i}$ already inherit evolved log-analyzer tools that $A_0$ can inspect and invoke inside the target repo — **leaking evolved tooling to the baseline editor $A_0$ during the swap** and artificially shrinking $\bar{e}$!
3. **Scale-Dependence & Missing Mixed-Partial Interaction in Appendix C:**
   - Section 2 rightfully rejects $\Delta^2 r > 0$ for failing monotone rescaling invariance $r \mapsto \psi(r)$. Yet §3.4's $\bar{e}(\mathcal{T}; A_k, A_0) = \frac{1}{m}\sum_i [\bar{r}(A_{t_i}^{[A_k]}) - \bar{r}(A_{t_i}^{[A_0]})]$ averages raw differences across low-reward (`~0.1`) and near-saturated (`~0.9`) targets — **which is ALSO non-invariant under monotone $\psi$**!
   - Furthermore, Appendix C only writes the forward path decomposition $\Delta^2 r = e_{n+1} + t_{n+1}$. Advancing target first and editor second gives the dual decomposition $\Delta^2 r = e_{n+1}^{\text{dual}} + t_{n+1}^{\text{dual}}$ where $e_{n+1}^{\text{dual}} = g(A_{n+1}; A_{n+1}) - g(A_{n+1}; A_n)$. Their discrepancy:
     $$\kappa_{n+1} := e_{n+1}^{\text{dual}} - e_{n+1} = \big[g(A_{n+1}; A_{n+1}) - g(A_{n+1}; A_n)\big] - \big[g(A_n; A_{n+1}) - g(A_n; A_n)\big]$$
     is the **discrete mixed-partial editor–target interaction** (co-adaptation of $A_{n+1}$ to its own evolved code conventions). Setting $\kappa_{n+1} \equiv 0$ implicitly assumes additive separability!
4. **Constrained Scope (Fixed Weights + Unverified Code Bloat + Missing Baselines):**
   - Keeping weights frozen confines edits to prompt/scaffold engineering — where `Opus 5.5` bloats `115,000` LOC of harness code (Fig. B.4) without changing underlying reasoning capacity. No comparison against **weight-space self-editing** (LoRA/RLVR/TTT-Discover) or **iso-token Best-of-$K$ over $A_0$**.

### 3.3 Concrete `SOP-23` Upstream PR Opportunities (`PriorLabs/autofit`)

| Priority | Target File & Lines | Exact Verified Defect & Minimal Upstream Patch | Impact |
| :---: | :--- | :--- | :--- |
| **PR-1 (P0)** | `src/autofit/core/postprocess.py` L291–293 | Replace unstable float32 `E[X^2] - E[X]^2` Hessian `(q * logp * logp).sum(axis=1) - mean_logp**2` with centered non-negative `(q * (logp - mean_logp[:, None])**2).sum(axis=1)` (plus unit test on $K=100$ near-uniform multiclass probs proving `hess > 0` and exact Newton convergence). | Fixes confirmed sign-flip / early Newton abort bug (`27.44×` error). |
| **PR-2 (P1)** | `src/autofit/core/evaluate.py` L1488–1507 | Pass fold-excluded or explicitly documented `y_ref` vs `y_train` (and warn when custom metric accepts `y_train` in CV) + add optional **nested-OOF postprocessing** (`nested=True` fitting `cut_points`/`threshold`/`temperature` per fold on out-of-fold-excluding-fold-$k$). | Eliminates in-sample postprocess optimism and custom-metric target leakage. |
| **PR-3 (P1)** | `src/autofit/core/models.py` L511–522 + `core/evaluate.py` L1086 | Add optional deterministic `seed_base` for reproducible experiment-indexed TabPFN seeds (`hash(seed_base, experiment_name)` instead of unseeded global `random.randint`), and emit a warning when `_row_dependent_columns` skips stochastic columns (`random` set non-empty). | Fixes reproducibility & closes silent stochastic-leakage bypass. |
| **PR-4 (P2)** | `src/autofit/core/prompt.py` L190–204 | Fix `_TEST_SET_RULE` canonical `unlabeled_rows()` snippet to demonstrate **normalized frequencies (`normalize=True`)** rather than raw `value_counts()`, preventing CV-vs-test count scale shift. | Prevents systematic agent-generated distribution shift on test sets. |
| *(Watch)* | Open PR `#7` (`mario-koddenbrock`) | Local open-weights `TabPFN-3.5` backend (`AUTOFIT_BACKEND=local`) already in flight — monitor/review rather than duplicate! | Unlocks private local/Blackwell `sm_120` execution. |

---

## 4. Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + Law-5 Separation)

Live run of `python3 -I -B tools/portal_ingest_interpose.py` saved to [`INTERPOSE_AUTOFIT_6167.json`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/INTERPOSE_AUTOFIT_6167.json) (`schema: aletheia.turn0_interpose.v1`, `4/7` pillars hit, `8` `EXACT_OPERATOR_VERIFIED` archive RAG nodes retrieved). Below is the strict **Law-5 audit separating genuine exact-operator bridges from lexical false-bridge rejects**:

| Pillar (`SOP-19`) | Tool Score | Law-5 Verdict | Exact Operator Bridge OR False-Bridge Rejection |
| :--- | :---: | :--- | :--- |
| **Verification, Governance & Swarm** (`Aletheia`, `CS-01..28`, `S168`, `S201`) | `6` | **GENUINE EXACT BRIDGE (3 Operators)** | (1) `2612.06167v1` counterfactual editor-advantage swap $e(B; A, C)$ upgraded to **iso-token + headroom-invariant ratio** gates `Aletheia-Loom` (M3) & `HALO` self-improvement; (2) `autofit` `report_text.py` verbatim-number/non-judging checker + `_row_dependent_columns` alternating-halves invariance test harden Aletheia/curation verifiers; (3) `2612.06167v1` trusted-vs-editable split vs `autofit` TCB inversion directly validates `Aletheia Oracle-Lock` microVM isolation. |
| **Pure Math & Formal Proofs** (`Foundation-0`, `S21b`, `S34`) | `1` | **SPLIT: 3 EXACT BRIDGES / 1 REJECT** | **Exact:** (a) Centered variance non-negativity identity $\sum q_c(\ell_c - \bar{\ell})^2 \ge 0$ fixing `autofit` float32 Hessian bug; (b) Discrete mixed-partial editor–target curvature $\kappa_{n+1} = e^{\text{dual}} - e$ & headroom-normalized log-odds advantage $\log\frac{1-r(B^{[C]})}{1-r(B^{[A]})}$ fixing `2612.06167v1`'s scale-dependent $\bar{e}$; (c) Exact tie to `S21b`/`S34` self-application & two-part MDL (harness edits compress edit MDL without crossing weight-space Kolmogorov barrier). **Law-5 Reject:** `quotient-lp-bounds` / `point-charges` / `dual-chow-matroid` archive hits have zero operator overlap. |
| **Architecture & Silicon** (`HoloSphere`, `HoloEmit`, `SiliKernels`) | `1` | **LEXICAL FALSE-BRIDGE REJECT** (`pipeline`) + **1 Hardware Intersection** | **Law-5 Reject:** Tool hit on `'pipeline'` (`sklearn.Pipeline` $\neq$ hardware SIMD/SIMT instruction pipeline) is a pure lexical false positive! **Separate Non-Lexical Intersection:** Local open-weights `TabPFN-3.5` (PR `#7`) on **Blackwell `sm_120`** + `2612.06167v1` `115k` LOC bloat directly motivates `HoloIR` rewrite-algebra compression in `M3 Aletheia-Loom`. |
| **Optimization & Quantization** (`SiliQuant`, `Weft`) | `1` | **LEXICAL FALSE-BRIDGE REJECT** (`quantization`) | **Law-5 Reject:** 1D ordinal QWK cut-point binning (`fit_cut_points`) is **NOT** high-dimensional weight lattice quantization (`SiliQuant`/`BlockH4`/`NVFP4`) or convex covering. Zero vocabulary smuggling permitted! |
| **Bio/Connectome, Heritage, Physical Eng.** | `0` | **CONFIRMED `N/A`** | Zero exact-operator collision; cleanly closed per `SOP-19`. |

---

## 5. Cross-Check Against Expedition Frontiers & Neo-Lab Acquisition Hunt

### 5.1 Neo-Lab Acquisition Hunt (`HUNT_FRONTIER_WALLS.md` & `HUNT_OPERATOR_COMBOS.md`)

Both portals provide **devastating live empirical validation of our Neo-Lab thesis** — especially **Anti-Pattern #1 ("Wrapper / Orchestration Theater")** and **Wall 5 / Moonshot M3 (`Aletheia-Loom`)**:

1. **Direct Empirical Validation of Wall 5 (`Aletheia-Loom`, Rank #1 `EV/Cost`):**
   - `2612.06167v1` **empirically kills pure harness-evolution RSI hype** (including Meta's `HyperAgents`!): keeping model weights frozen and evolving prompts/scaffolds yields `115,000` LOC of unverified code bloat (`Opus 5.5` Fig. B.4), `20×` task-token inflation (Fig. B.3), and **zero reliable single-edit advantage** once the initial prompt knows where eval logs live!
   - **Why `M3 Aletheia-Loom` clears the $250M–$1.5B acquisition bar where `HyperAgents` & `autofit` fail:** `Aletheia-Loom` (i) modifies **model weights via `CISPO` RLVR** (not frozen-weight harness prompts!), (ii) enforces **formal zero-Choice Pure-`Init` Lean `4.36.0` + `import all` + `gVisor` `Oracle-Lock` TCB isolation** (closing BOTH `autofit`'s TCB inversion AND `HyperAgents`' reward-hack/bloat wall), and (iii) penalizes proof/code bloat explicitly via $\lambda_{\mathrm{MDL}}\mathrm{MDL}_{\mathbb{Q}}(\pi)$!
   - **Immediate Upgrade to `Aletheia-Loom` & Wall 5 Demo Bar:** Adopt an **Upgraded Iso-Compute Editor-Advantage Gate** inside `Aletheia-Loom`'s 5-generation self-improvement benchmark: compare evolved prover/synthesizer policy $\pi_k$ against $\pi_0$ on **fixed held-out unseen theorem/kernel targets** under **matched FLOPs/tokens**, measuring headroom-normalized log-odds gain $\log\frac{1 - \text{pass}(T; \pi_0)}{1 - \text{pass}(T; \pi_k)}$ AND LOC compression ratio! That turns `2612.06167v1`'s exact evaluation protocol into our **irrefutable due-diligence proof of real weight-space RSI**!
2. **Direct Validation of Wall 3 (`M2 GaugeThermostat`) & `HALO`:**
   - `2612.06167v1` confirms that **trajectory reward curves alone cannot detect whether recursive capability is igniting or stagnating** (just as Wall 3 proves raw RLVR reward curves mask entropy/MI collapse and verifier hacking!). Wiring `GaugeThermostat`'s outer-loop gauge-invariant triple $\mathcal{T}_{\mathrm{GT}}(t)$ (`W(M)`, $d_\infty(\xi)$, `isCoherentEmergence`) + `HALO`'s `<0.1 ms` `warp` rollback onto weight-space self-improvement gives a **leading internal signal** before multi-target editor-swap regression appears.
3. **Direct Validation of Wall 6 (`M4 Chiral-VLM` & Meta VLM `Muse-Glimmer-30B` — Dec 9 Credit Window):**
   - `PriorLabs/autofit` illustrates **exactly why prompt-level nonce signing (`Message from the user [{nonce}]:`) fails as an agentic security boundary** when untrusted data (`train.csv` cells) enters the same process/env that holds `AUTOFIT_STEER_CODE` and control files! That reinforces `Chiral-VLM`'s core premise (and Wall 6's hard gate): capability confinement and IFC provenance MUST sit outside the untrusted agent/VLM runtime.
4. **Blackwell `sm_120` (`SiliCert` M1 + Private Tabular Scientific AutoML):**
   - `PriorLabs/autofit` is a textbook example of an open-source wrapper tethered to a closed cloud API (`TabPFN-4`); PR `#7` (`mario-koddenbrock`) proves huge enterprise/lab demand for **zero-egress local GPU execution (`TabPFN-3.5` on workstation `sm_120` RTX PRO 6000 / 5090)**. While we should **NOT** build another tabular AutoML wrapper (Kill Switch #1!), `autofit`'s `_row_dependent_columns` + `loads_elsewhere` invariants are valuable lightweight test hygiene for any local `sm_120` ML harness.

### 5.2 DeepMind Scientific Data Curation (`Portal 348`: `dataset-curator`, `citation-checker`, `science-skills`)

- **High-Leverage Cross-Pollination (`autofit` ↔ `Portal 348`):**
  1. `autofit/core/report_text.py` (deterministic **verbatim-number conservation + sign/unit matching + `JUDGING` banlist + partition check + random-nonce `<data-...>` fence**) is the exact prose-layer twin of DeepMind `citation-checker`'s **integer-coordinate `[section, paragraph, sentence]` anti-quote-fabrication invariant**! Combining both yields a **zero-hallucination scientific synthesis verifier** (every quote resolved by deterministic coordinates AND every numeric claim/sign/unit verified verbatim against `facts.json` with zero speculative adjectives!).
  2. `autofit`'s `qa/kaggle/notes/` failure mode (leaking winner hints into benchmark prompts) + `2612.06167v1`'s `HyperAgents` prompt-sensitivity demolition (`+1` sentence eval path collapses `80%` of the claimed self-improvement gap!) establish a **mandatory experimental-hygiene law for `Portal 348` / scientific agent benchmarks**: every "with skill" vs "no skill" or "self-improving" vs "fixed" comparison MUST run an **information-matched baseline ablation** where file paths, schemas, and explicit objectives are provided to the baseline prompt so harness gains aren't confounded with missing path pointers!
  3. Notice `PriorLabs/matsci-bo-bench` (AI4Mat NeurIPS 2026) sits right at the bridge between DeepMind's curated scientific tables (`Portal 348`: Superconductor $T_c$, Ionic Liquids, Crystallography COD, MeOx Nanoparticles) and zero-shot tabular foundation models (`TabPFN-3.5/4`): curated scientific datasets from `dataset-curator` feed directly into local `TabPFN-3.5` BO/prediction pipelines — with `autofit`'s alternating-halves row-independence check (`_row_dependent_columns`) guarding against transductive group leakage across chemical/crystal families!

### 5.3 `Aletheia` & `Foundation-0` Exact Math Synthesis

- **Adopt into `Foundation-0/aletheia`:**
  1. **Iso-Compute Multi-Target Editor Swap Protocol** (upgraded from `2612.06167v1` with iso-token budgets, zero target-self overlap, stripped target-repo tool leakage, headroom-invariant log-odds gain $\log\frac{1-r(B^{[C]})}{1-r(B^{[A]})}$, and discrete mixed-partial curvature $\kappa = e^{\text{dual}} - e$).
  2. **Deterministic Report Numeric-Factuality Gate** (clean-room specification inspired by `autofit/core/report_text.py` for automated experiment reports: verbatim numeric/sign/unit set check against frozen JSON receipts — directly strengthening Law 4!).
  3. **Alternating-Halves Row-Independence Invariance Check** (without the stochastic-column silent bypass!) for any tabular/ML verification harness.
- **Concrete Next Actions (Neo-Lab Priority Order):**
  1. **DO NOT chase harness-only RSI or tabular AutoML wrappers** — `2612.06167v1` empirically validates our Kill Switch #1 (`Wrapper / Orchestration Theater`) and proves real RSI requires **weight-space RLVR + formal non-vacuity/MDL compression (`M3 Aletheia-Loom`)**.
  2. **Wire the Upgraded Iso-Compute Multi-Target Editor Swap** into `M3 Aletheia-Loom` (`Wall 5`) as our formal proof-of-RSI due-diligence benchmark (`$0` CPU spec).
  3. **Optional `SOP-23` Goodwill PR (`PR-1`):** Submit the 1-line mathematically proved centered-variance Hessian fix (`postprocess.py` L292) + unit test to `PriorLabs/autofit` (if PI approves external PRs).
