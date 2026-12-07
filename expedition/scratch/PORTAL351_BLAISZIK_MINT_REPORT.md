# Portal 351 — `blaiszik` Mint Suite (`mintfig`, `mintmatter`, `mintchip`)

- **Date:** `2026-12-01` (`Wave-39+`)
- **Portal Family:** Google Antigravity Science Program — Ben Blaiszik (`blaiszik`, Globus Labs / UChicago–Argonne)
- **Public Verification (`SOP-9`, `SOP-18`):** All three target repos verified **`private: false`**, **`MIT`** license, live on **PyPI** (`HTTP 200`).
- **Law-4 Epistemic Tag:** Default **`N0`** (external public software excavation + empirical code/math verification; oracle=`exact` for GitHub API/code/reproducer checks, `anchor` for upstream benchmark numbers).
- **SOP-19 Interposition Artifact:** `scratch/INTERPOSE_PORTAL351.json` (SHA-256 `afe182da251276c34cc9f5e75aa6fb84a1c7cfbafef1bc190ea97c8a58e0d69e`, `2/7` automated lexical pillar hits, `rag_available: true`; manual Law-5 adjudication across all 7 pillars below).
- **Upstream Candidates (`SOP-23`, STAGED ONLY — NOT POSTED):** `scratch/plans/UPSTREAM_DRAFTS/BLAISZIK_MINT_UPSTREAM_CANDIDATES.md`.

---

## 1. Repository Metadata, Branches, PRs & Issues (`SOP-9`)

| Repo (`isPrivate=false`) | Version (PyPI) | License | Stars / Forks | Language | Files (`src/*.py` / `tests/*.py`) | Default Branch & Non-Default Branches | PRs (Open / Total) | Open Issues | Core Role in Escalation Ladder |
| :--- | :--- | :--- | ---: | :--- | ---: | :--- | ---: | ---: | :--- |
| [`blaiszik/mintchip`](https://github.com/blaiszik/mintchip) | `0.2.4` (`HTTP 200`) | `MIT` | `3` / `1` (`pellera9/mintchip`) | Python (**0 deps**) | `308` (`39` / `36`, `4.7 MiB`) | `main` (`0cc380b6`); **0** non-default branches | `0` / `1` (`#1` closed/merged `launch-fixes`) | `0` | **Rung 1:** Word-sized Tufte inline graphics (18 chip kinds), shared-scale tables, prose `{{...}}` directives, 10 SWE ingestors, 95% CI `diff`, stdio MCP (5 tools) |
| [`blaiszik/mintfig`](https://github.com/blaiszik/mintfig) | `0.5.1` (`HTTP 200`) | `MIT` | `6` / `1` (`pellera9/mintfig`) | Python (`mpl`, `numpy`, `pillow`) | `1,156` (`61` / `83`, `63.6 MiB`) | `main` (`e87755a7`); **1** non-default branch `mintfig-neon` (`f301596d`, **`ahead=0, behind=4`**, merged/stale) | `0` / `7` (`#1..#7` all closed/merged) | `0` | **Rung 2:** Message-first figures (`mint.explain`), deterministic visual + epistemic claim checker (`mint.check`), 2×4 Braille `--matrix`, exact-mm journal plates, interactive MCP App (`ui://mintfig/figure`, 7 tools) |
| [`blaiszik/mintmatter`](https://github.com/blaiszik/mintmatter) | `0.1.0` (`HTTP 200`) | `MIT` | `2` / `1` (`pellera9/mintmatter`) | Python (`mintfig>=0.5.1`) | `263` (`59` / `62`, `43.8 MiB`) | `main` (`d9f04fe1`); **0** non-default branches | `0` / `0` | `0` | **Rung 3:** Materials & chemistry plugin (`mintfig.panels` + `mintfig.mcp`), 39 panel kinds, built-in pure-Python readers (CIF w/ symops, POSCAR, XYZ, JCAMP-DX, `.mpt`, `.DTA`, TIFF), 44+1 domain/cross-panel physical-law audit rules |

### Key Critical Clarification (Law-5 Vocabulary Anti-Smuggling)
- **`mintchip` is NOT a silicon-chip / CMOS / EDA repository.** Its "chips" are **Edward Tufte word-sized inline graphics** (`num`, `spark`, `ci`, `dist`, `bar`, `gauge`, `delta`, `strip`, `share`, `ratio`, `timeline`, `rank`, `waterfall`, `funnel`, `bullet`, `heat`, `hist`, `status`) designed to sit inside sentences, Markdown tables, PR comments, and terminal reports. Zero silicon/EDA/GDSII code exists in `mintchip`.

---

## 2. Core Architecture & Antigravity Integration

All three repositories share a disciplined agent-first packaging layout:
- **Universal Agent Wiring:** Each repo ships `GEMINI.md`, `gemini-extension.json` (wiring `uvx` stdio MCP servers), `llms.txt`, `skills/<name>/SKILL.md` (kept `<12 KiB`), `.claude-plugin/marketplace.json`, and GitHub Actions (`mintfig-check`, `mintchip-diff`).
- **First-Class Antigravity Host Target:** Both `mintfig/src/mintfig/mcp_server.py` (`MCP_TARGETS`, line 92) and `mintchip/src/mintchip/mcp_server.py` (line 69) explicitly support `"antigravity"` (`agy` alias) writing to `$HOME/.gemini/antigravity/mcp_config.json`, plus interactive SEP-1865 MCP App HTML resource `ui://mintfig/figure`.
- **Lossless Round-Trip & Extensibility:** `mintfig` embeds the full JSON panel specification inside exported PNG metadata so `mint.edit` can re-theme, highlight, drop panels, or retarget journal column widths without re-running data pipelines. `mintmatter` plugs into `mintfig` via standard Python entry points (`[project.entry-points."mintfig.panels"]` and `[project.entry-points."mintfig.mcp"]`), registering 4 MCP tools (`matter_inspect`, `matter_figure`, `matter_check`, `matter_edit`) into `mintfig mcp` with zero extra servers.
- **Deterministic Visual + Epistemic QA Engine:**
  - `mintfig/src/mintfig/figcheck.py` (2,728 L) & `preflight.py` (2,575 L): Executes scripts/notebooks in a process-group-isolated subprocess (`stdin=DEVNULL`, `expected_sha256` verification, capped stdout/stderr drain, `isolated_paths=True` via `-I`, explicit non-sandbox disclaimer), checks reading-width legibility (`>= 11 px` at 700/450 px), bounding-box text overlaps, text struck by data/reference lines, clipped edges, non-zero bar baselines, rainbow colormaps, and malformed glyphs. Wild-50 `check_bench`: `0/25` FP, `25/25` exact-rule recall.
  - `mintfig/src/mintfig/epistemic.py` (4,103 L): Symbolic numeric claim-to-figure binding engine classifying every number in a headline/claim as **verified**, **bound & contradicted (`claim_number_mismatch`)**, or **unverified (`claim_number_unverified`)**. Transparently reports `2.5%` false blocks (`4/163`) and `45.2%` mismatch catch rate (`71/157`) on a fresh out-of-sample 320-headline corpus written by a second model, hence warns by default and blocks under `strict_claims=True` / `MINTFIG_STRICT_CLAIMS=1`.
  - `mintfig/evals/figure_bench/`: 100 deterministic tasks (`25 dev`, `50 public-test`, `25 heldout`) × 4 arms with library-agnostic `svg_audit.py` + `pixel_audit.py` + `rubric.py` + `external_bridge.py` (`mintfig` `87%` first-submit clean / `100%` after retries vs `46%` prompt-coached Matplotlib vs `31%` default Matplotlib; held-out composite `96.1` vs `95.9` coached, demonstrating that prompt coaching alone still fails pixel geometry on `44%` of figures).
  - `mintmatter/src/mintmatter/rules/`: 44 `@rule`-registered rules across 10 domain modules (`general`, `spectroscopy`, `diffraction`, `microscopy`, `electrochem`, `battery`, `electronic`, `thermo`, `parity`, `crosspanel`) + 1 inline warning (`matter_msd_subdiffusive` in `dynamics.py:935`). Includes **cross-panel physical-law verifiers** (`matter_cross_cell_xrd` checking crystal lattice parameters vs XRD Bragg `2θ` reflections, `matter_cross_cell_dspacing`, `matter_cross_xrd_dspacing`, `matter_cross_exafs_bond`, `matter_cross_band_gap`, `matter_cross_battery_capacity`, `matter_cross_overpotential_scale`) and single-panel physics checks (`matter_nyquist_not_equal`, `matter_phonon_imaginary_clipped`, `matter_ce_above_100`, `matter_xps_doublet_ratio`, `matter_xrd_index_inconsistent`, `matter_ternary_not_normalised`, `matter_parity_r2_only`).

---

## 3. Author-Graph & Symmetric Platform Expansion (`SOP-10`, `SOP-18`)

- **GitHub Profile (`users/blaiszik`):** Ben Blaiszik, Globus Labs researcher, `76` public repos, `189` followers, blog `https://www.dlhub.org`.
- **Search `user:blaiszik mint`:** Confirmed exactly **`3`** `mint*` repositories (`mintfig`, `mintchip`, `mintmatter`); no hidden 4th `mint*` repo.
- **High-Signal Sibling Public GitHub Repos (`isPrivate=false` verified):**
  - [`blaiszik/moment-agent-kit`](https://github.com/blaiszik/moment-agent-kit) (`MIT`, `0★`) & `blaiszik/moment-skills` (`NONE`): Agent kit for **[Moment](https://scientificintelligence.org)** (`HTTP 200`), an open research lab maintaining a living typed-pointer project Brief graph with a 51-tool MCP server, OpenAPI 3.1 REST API, Python CLI, and agent skills.
  - [`blaiszik/microstack`](https://github.com/blaiszik/microstack) (`MIT`, `4★`): Multi-agent atomistic microscopy simulation platform (LangGraph + STM/GPAW, IETS/pyPPSTM, TEM/abTEM, AFM/ppafm).
  - [`blaiszik/terminal-bench-science`](https://github.com/blaiszik/terminal-bench-science) (`Apache-2.0`, `1★`): Benchmark evaluating AI agents on real-world scientific workflows in the terminal.
  - [`blaiszik/ml_publication_charts`](https://github.com/blaiszik/ml_publication_charts) (`MIT`, `48★`): Provenance-tracked charts of ML publications across Materials Science, Chemistry, and Physics.
  - [`blaiszik/awesome-matchem-datasets`](https://github.com/blaiszik/awesome-matchem-datasets) (`MIT`, `409★`), [`blaiszik/Materials-Databases`](https://github.com/blaiszik/Materials-Databases) (`NONE`, `105★`), [`blaiszik/best-of-atomistic-machine-learning`](https://github.com/blaiszik/best-of-atomistic-machine-learning) (`CC-BY-SA-4.0`, `1★`).
  - [`blaiszik/impedance.py`](https://github.com/blaiszik/impedance.py) (`MIT`, `1★`): Python package for electrochemical impedance spectroscopy (EIS) analysis — directly adjacent to `mintmatter/electrochem.py` and our `OptiFab` impedance work.
- **Public Hugging Face Scan (`HfApi`, `SOP-18`):**
  - `blaiszik`: `1` public model (`blaiszik/iris-test`), `0` datasets, `0` spaces.
  - `mintfig`, `mintmatter`, `mintchip`, `GlobusLabs`, `materials-data-facility`: `0` models, `0` datasets, `0` spaces (honest negative).

---

## 4. Cycle-Safe Outbound Link DAG (`Depth 1 -> Depth 2`, `SOP-18`)

```mermaid
flowchart LR
  P351["Portal 351 (blaiszik Mint Suite)"]
  MF["blaiszik/mintfig (MIT, v0.5.1)"]
  MM["blaiszik/mintmatter (MIT, v0.1.0)"]
  MC["blaiszik/mintchip (MIT, v0.2.4)"]

  P351 --> MF
  P351 --> MM
  P351 --> MC

  MM -->|"mintfig>=0.5.1 plugin"| MF
  MF -->|"optional [chip] bridge"| MC
  MC -->|"ladder escalation"| MF
  MC -->|"ladder escalation"| MM

  MF --> PyPI_MF["pypi.org/project/mintfig (200)"]
  MM --> PyPI_MM["pypi.org/project/mintmatter (200)"]
  MC --> PyPI_MC["pypi.org/project/mintchip (200)"]

  MF --> GP_MF["blaiszik.github.io/mintfig/ + /bench/ (200)"]
  MC --> GP_MC["blaiszik.github.io/mintchip/ (200)"]
  MM -.->|"404 (not deployed)"| GP_MM["blaiszik.github.io/mintmatter/ (404)"]

  MF -->|"external_bridge.py"| CM["ChartMimic/ChartMimic (135★, NONE)"]
  MF -->|"external_bridge.py"| PPB["JetBrains-Research/PandasPlotBench (13★, Apache-2.0)"]
  MF -->|"external_bridge.py"| P2C["TencentARC/Plot2Code (25★, NONE)"]
  MF -->|"external_bridge.py"| VE["microsoft/VisEval (62★, MIT)"]
  MF -->|"external_bridge.py"| MPA["thunlp/MatPlotAgent (120★, NONE)"]
  MF -->|"journal specs"| NAT["nature.com + science.org author guidelines"]

  P351 -->|"SOP-10 author graph"| MAK["blaiszik/moment-agent-kit (MIT) -> scientificintelligence.org (200)"]
  P351 -->|"SOP-10 author graph"| US["blaiszik/microstack (MIT, 4★)"]
  P351 -->|"SOP-10 author graph"| TBS["blaiszik/terminal-bench-science (Apache-2.0)"]
  P351 -->|"SOP-10 author graph"| IMP["blaiszik/impedance.py (MIT)"]
```

*(Note: `https://www.dlhub.org` from `blaiszik`'s profile reset TCP connection during probe; logged honestly as `ERR: Connection reset`.)*

---

## 5. Turn-0 Seven-Pillar Interposition & Law-5 Adjudication (`SOP-19`, `SOP-16`)

Automated Turn-0 interposition (`scratch/INTERPOSE_PORTAL351.json`, SHA-256 `afe182da251276c34cc9f5e75aa6fb84a1c7cfbafef1bc190ea97c8a58e0d69e`) returned `2/7` lexical pillar hits (`SiliQuant/Weft`, `Pure Math`). Per **Law 5**, every pillar is adjudicated below on **exact-operator transfer vs. structural obstruction**:

| Pillar | Automated Hit | Exact-Operator Transfer or Law-5 Structural Obstruction | Concrete Adoption Action |
| :--- | :---: | :--- | :--- |
| **1. Aletheia (`Verification, Governance & Swarm`, `M1..M6`, `FLEET_SCIENTIFIC_REPORT.md`, `EXP-Q123..Q125`)** | `---` (lexical miss; **STRONG MANUAL HIT**) | **Exact surface-verification transfer:** `mintfig.epistemic` + `mintmatter` Rule 1 ("never type a number the panel can compute — quote `facts`") directly prevents the exact transcription bug caught in our `EXP-Q125` Arm 2 blinded audit (`impedance_sp_quant.py:1805` hardcoded `"3,115"` vs `n_test=3106` and `:1829` `"50752+"` vs `52,144`). **Law-5 wall:** Advisory regex binding (`45.2%` mismatch catch / `2.5%` FP) NEVER replaces exact-$\mathbb{Q}$, strict-JSON `_strict_json_eq`, or Lean `#print axioms` gates; it is strictly a figure/report layer complement. | Adopt `mintfig` (`strict_claims=True`, `mint.check`, `mint.Plate`) for `FLEET_SCIENTIFIC_REPORT.md`, `EXP-Q123..Q125`, and `ahrazzle/*` HF model cards; adopt zero-dep `mintchip table` for compact `<4 KiB` terminal/PR summaries; blueprint a clean-room `aletheia-fig` plugin via `mintfig.panels` entry points. |
| **2. OptiFab (`Physical & Manufacturing`, CMOS `SOLG` SkyWater-130, `EXP-Q124` Silicon Impedance)** | `---` (lexical miss; **PARTIAL TRANSFER + CRITICAL NEGATIVE**) | **CRITICAL LAW-5 OBSTRUCTION:** `mintchip` is NOT a silicon-chip / EDA tool (zero SPICE/GDSII/CMOS operators). **GENUINE OPERATOR TRANSFER (`mintmatter`):** `rules/electrochem.py` (`matter_nyquist_not_equal` conformal 1:1 `Re(Z)` vs `-Im(Z)`, `matter_nyquist_missing_freq`, `matter_nyquist_fit_method`) + `rules/parity.py` (`matter_parity_not_square`, `matter_parity_r2_only`) transfer directly to `OptiFab` / `EXP-Q124` complex PDN/interconnect impedance spectra (extending frequency regex to `GHz`) and predicted-vs-measured silicon surrogate parity validation. | Port conformal Nyquist 1:1 + circuit-provenance + square-parity MAE/RMSE audit rules into `OptiFab` / `EXP-Q124` figure pipeline; cross-check `blaiszik/impedance.py` for EIS equivalent-circuit fitting utilities. |
| **3. Pure Math & Formal Proofs (`math0`, `incentre-lattices`, `point-charges`, `quotient-lp-bounds`)** | `HIT` (`combinatorial_matroid_polytope`, `symbolic_analytic_verification`) | **Genuine mathematical bridge (`mintmatter`):** `io/cif.py` (`parse_symop` using exact `fractions.Fraction` for space-group affine pairs `(R, t)` + Bravais `cell_matrix` + periodic minimum-image deduplication) and `rules/diffraction.py` + `rules/crosspanel.py` (reciprocal lattice $g = h C^{-T}$, $d_{hkl} = \|g\|^{-1}$, Bragg's law, ternary simplex $\sum x_i = 1$) share exact Bravais/dual-lattice geometry with `incentre-lattices`. **Law-5 wall:** `mintmatter` evaluates in `float64` (`0.5%` tolerance) with no Lean/exact-$\mathbb{Q}$ proof certificates (and our exact audit exposed its `float64` `NaN`/`gamma=360` cell-matrix bypass). | Reuse `mintmatter.crystal` + `cif.py` for journal-grade 3D visualization of `incentre-lattices` / `point-charges` structures, always backed by our exact-$\mathbb{Q}$ / Lean verifiers as the source of truth. |
| **4. Optimization & Quantization (`SiliQuant` / `Weft`, `EXP-Q121`, `EXP-Q125`)** | `HIT` (lexical `"lattice"`/`"pruning"`) | **Law-5 lexical non-transfer:** Crystal lattice cells $\neq$ `SiliQuant` E8/Leech/BlockH4 codebooks at code level. Transfer is strictly at the **visualization & CI regression layer** (`mintfig` BPW-vs-KL Pareto fronts + `mintchip diff` with Welch-$t$ fix). | Render `EXP-Q121` / `EXP-Q125` quantization Pareto plates and roofline cliffs via `mintfig` (`strict_claims=True`, CVD-safe `okabe_ito`/`tol`). |
| **5. Architecture & Silicon (`HoloSphere`, `SiliKernels`, `HoloEmit`, `SiliSense`)** | `---` | **Law-5 obstruction:** Zero CUDA/PTX/AVX2/RTL/sensor kernels. **Telemetry/benchmark transfer:** `mintchip from auto` ingests `hyperfine`, `cargo-bench`, `pytest-benchmark`, `chrome-trace` directly into shared-scale tables; `mintfig` `pr_card`/`mint.diff` automates benchmark PR visuals. | Wire `mintchip from` / `mintfig diff` into `SiliKernels` / `SiliSense` microbenchmark reporting (once small-sample Welch-$t$ fix is applied). |
| **6. Biological & Connectome (`Track S102` MaleCNS, `Track S20c` Biosignals)** | `---` | **Law-5 obstruction (`N0`):** Zero connectome, signed-graph, or biosignal operators. Surface-only journal plate formatting (`nature`, `science`, `cell`, `pnas`). | Use `mintfig` `mint.Plate` / `mint.check` only for manuscript figure QA. |
| **7. Historical & Foundational Corpora (`Bayt al-Hikma`, `SOP-16`)** | `---` | **Honest `N0` (Law-5 clean boundary):** Conceptually resonates with classical `matn` (text claim) $\leftrightarrow$ `ṣūra` (geometric diagram) fidelity in Al-Bīrūnī / Ibn al-Haytham / Al-Jazarī manuscripts, but **zero** direct mathematical/code derivation. No `bayt-al-hikma` certificate warranted. | Log honest `N0`; keep `Bayt al-Hikma` cleanly separated per `OWN_TERMS_FIRST`. |

---

## 6. Verified Upstream Catches (`SOP-23` — Staged on Disk ONLY, Never Posted)

Four empirically verified, reproducible bugs/gaps were identified across `mintmatter` (3) and `mintchip` (1) and staged in `scratch/plans/UPSTREAM_DRAFTS/BLAISZIK_MINT_UPSTREAM_CANDIDATES.md`:

1. **`mintmatter` (`dynamics.py:934-938` vs `rules/__init__.py` & `gemini-extension.json:4` & `evals/matter_bench/REPORT.md:42`):** `matter_msd_subdiffusive` is emitted inline instead of registered via `@rule`, leaving `rule_table()` at **44** rules while `gemini-extension.json` claims **45**, causing `evals/matter_bench/REPORT.md:42` to render `Tiers = ?`, and omitting it from `check_matter()`'s `checked` table.
2. **`mintmatter` (`io/cif.py:202-214,371-381`):** NumPy `0/0 -> nan` bypasses `if cz2 <= 0:` in `cell_matrix(5,5,5,90,90,0)` and `gamma=nan` (returning a `NaN` cell matrix instead of `ExplainError`); and `read_cif()` only checks `val <= 0`, allowing `_cell_angle_gamma 360` to pass and emit a degenerate `det = 0` cell matrix.
3. **`mintmatter` (`rules/crosspanel.py:32-43` + `rules/diffraction.py:99-100`):** `reduced("Fe0O0")` raises unhandled `ZeroDivisionError` (`g = 0`, `c / g`, violating `CONTRACTS.md` Rule 3); `reduced("Ca(OH)2")` and `reduced("Al2(SO4)3")` return `None` because parenthesized multipliers are unparsed, silently disabling cross-panel Bragg/d-spacing/EXAFS matching for hydroxides/sulfates/nitrates; and `bragg_d(tt, lam)` lacks a `0 < tt < 360` guard against `ZeroDivisionError`.
4. **`mintchip` (`diff.py:357-386`):** `_entry_se_or_half()` applies asymptotic $z = 1.96$ even for tiny $n$ (`n=2`: `base=[9,11]` vs `head=[12,14]`, Welch $t = 2.121$, $df = 2$, $p = 0.168$ non-significant, yet `diff_benchmarks` reports 95% CI `(0.228, 5.772)` and `failed=True` vs true Welch 95% CI `(-3.08, +9.08)`); and `_diff_ci()` computes `math.hypot(half_b or 0.0, half_h or 0.0)`, silently fabricating zero variance when one side has no uncertainty (`base=[9.5,10.5]` vs scalar `head=11.5` -> `ci=(0.52, 2.48)`, `failed=True`).

---

## 7. Law-4 Novelty & Scope Accounting

- **Novelty Classification:** **`N0`** (public MIT software packages, PyPI releases `mintchip 0.2.4`, `mintfig 0.5.1`, `mintmatter 0.1.0`; 4 verified upstream bug/correctness catches staged for reciprocal contribution per `SOP-23`).
- **Verification Scope:** `mintchip` exercised directly under pure-stdlib Python `3.12`; `mintmatter` numerical defects (`cell_matrix`, `reduced`) verified directly with NumPy under `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`; Matplotlib-rendering tests were NOT executed because `matplotlib` is not installed in the host venv (`untested_mpl_runtime` explicitly noted; source-code + NumPy math verification exact).
- **Hygiene:** Zero model weights downloaded (`WEIGHTS=0`), zero credentials/PII logged, zero upstream PRs/issues opened, temporary shallow clone deleted post-verification.
