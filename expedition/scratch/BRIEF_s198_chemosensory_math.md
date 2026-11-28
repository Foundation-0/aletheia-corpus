# Worker Brief: `s198-chemosensory-math` — Track S198 (`EXP-Q94`, PI `SOP-12` Insight: Mathematical Quantification of Olfactory & Evolutionary Taste Signals — Hyperbolic Curvature, Combinatorial Receptor Codes, & Asymmetric Minimax Risk)

## Mission & Strict Resource Constraints (`K-06` Safe!)
- **CPU-ONLY SCIENTIFIC TOMOGRAPHY & EXACT GRAPH/GEOMETRY PROBE.**
- **NEVER touch GPU, CUDA, PyTorch, HF LLM checkpoints, `epistemic_rag.sqlite`, or `track-s191*..s197*`** (`s194-siliqwen-v2-gpu` holds the GPU lock!). Keep peak RAM `< 1.5 GiB` (`CUDA_VISIBLE_DEVICES=""`).
- **HARD `NO-CLAUDE` RULE:** NEVER invoke Claude anywhere.
- **Zero CAPTCHA bypass / Public-only:** Fetch ONLY real public scientific datasets (GitHub `pyrfume/pyrfume-data`, open `ChemTastesDB` / `BitterSweet` / `Leffingwell` / `GoodScents` / `Hallem-Carlson 2006` *Drosophila* OR×odorant matrix / `Keller 2016` / `Mainland` human ORs / HF open chemistry/olfaction datasets). Verify `isPrivate == false` on any GitHub repo and cite exact licenses & commits! NEVER fabricate chemical or receptor measurements!
- **Zero `unix_home_path` leaks & `WEIGHTS=0`:** Cache downloaded CSV/TSV/parquet files strictly under `$HOME/.cache/s198-chemosensory/` (NEVER put large raw data dumps inside `expedition/`!).
- **Law 5 (`OWN_TERMS_FIRST` — Zero Language Smuggling):** Quantify EVERY molecule and sensory percept using exact, unit-free **graph-theoretic, metric-geometry, and information-theoretic invariants** tested strictly against **matched nulls** (label-permuted, degree/mass-matched, random-Euclidean, and random-sparse-code nulls!).

## Real Public Chemosensory Portals to Excavate (Inspect & Verify Live!)
1. **Olfaction (Multi-Species & Human Molecular Percepts — `pyrfume/pyrfume-data` on GitHub + HF):**
   - Check `gh repo view pyrfume/pyrfume-data --json isPrivate,defaultBranchRef 2>/dev/null` (`isPrivate == false`, enumerate branches/datasets!).
   - Ingest **real** open datasets directly from `pyrfume/pyrfume-data` (raw GitHub CSVs, tiny & lightning-fast!):
     - **Hallem & Carlson (2006)** (`hallem_2006`): real firing rates of **24 *Drosophila* olfactory receptors × 110 odorants** (true biological neural receptor-response matrix!).
     - **Leffingwell / GoodScents / Dravnieks / Bushdid / Keller (2016)** (`leffingwell`, `goodscents`, `dravnieks_1985`, `keller_2016`): real molecular SMILES + human perceptual odor descriptor matrices!
     - **Multi-species / pheromone overlap** if present in `pyrfume-data` (e.g., `mori_2006` / `saito_2009` mouse ORs / `mainland_2015` human ORs — compare insect vs mouse vs human receptor geometry!).
2. **Evolutionary Taste (`Sweet`, `Bitter`, `Umami`, `Sour`, `Salty`, `Tasteless`):**
   - Search public GitHub / HF / Zenodo / `pyrfume-data` for **ChemTastesDB** (`ChemTastesDB` open supplementary CSV / GitHub mirror), **BitterSweet**, or **BitterDB** open SMILES + taste-class tables (`N >= 1,000` real labeled tastant molecules!). Parse molecular graphs directly from SMILES (either using installed `rdkit` if available OR a clean zero-dependency **exact pure-Python SMILES graph parser** computing exact vertex/edge counts, ring cyclomatic number $\beta_1 = |E|-|V|+1$, aromaticity, heteroatom ratios, Wiener index, Zagreb indices, degree sequence, and exact graph Laplacian spectrum — verifying SMILES parser accuracy with strict unit tests!).

## Preregistered Kill Gates (`$HOME/Projects/expedition/track-s198-chemosensory-math/PREREG_W22_S198_CHEMOSENSORY.json`)
Lock `PREREG_W22_S198_CHEMOSENSORY.json` BEFORE running experiments (strictly disjoint `cal`/`held_out_eval` splits, logged deterministic RNG seeds):
1. **`KG-CHEM-1` (Olfactory Metric Geometry — Hyperbolic `CAT(-1)` Curvature & Ultrametric Tree-Likeness vs Matched Euclidean Nulls):**
   - Independently test Zhou-Smith-Sharpee's hyperbolic-olfaction law on real `Hallem 2006` (*Drosophila* 24 ORs × 110 odorants), `Dravnieks` / `Leffingwell` (human percepts), AND `Saito 2009` / `Mainland 2015` (mammalian ORs if present):
     - Compute exact **normalized Gromov $\delta$-hyperbolicity** ($\delta_{\text{rel}} = 2\delta / \text{diam}$), **4-point ultrametric excess**, and **hyperbolic (`Poincaré` / Lorentzian) vs Euclidean MDS distortion** at matched dimension $d \in \{2, 3, 5\}$ vs matched random-Euclidean & column-shuffled nulls (`permutation p < 0.01`)!
     - **Direct bridge to our pure math (`Track S192` `ultrametrica` & `HoloSphere`):** Quantify where real olfaction sits on the exact curvature spectrum **`CAT(-1)` hyperbolic / ultrametric trees vs `CAT(0)` flat Euclidean vs `CAT(+1)` `S^3` `HoloSphere`**!
2. **`KG-CHEM-2` (Biological Combinatorial Sparse Receptor Coding — Compressed Sensing / MoE Router Bridge):**
   - Measure the **effective rank, mutual coherence, Restricted Isometry / Johnson-Lindenstrauss distance preservation, and activation sparsity ($L_0/L_1$ Gini)** of the real `Hallem 2006` (and mouse/human) olfactory receptor matrix vs matched random Gaussian/Bernoulli sensing matrices at identical `(M, N)` dimensions!
   - Quantify whether biological OR arrays act as near-optimal **non-negative sparse compressed-sensing encoders** (`Silqing` MoE / `SiliQuant` sparse code bridge — exact quantitative comparison, zero handwaving!).
3. **`KG-CHEM-3` (Evolutionary Taste as Asymmetric Minimax Bayes Classification Over Molecular Graph Topology):**
   - On real labeled tastant molecular graphs (`Bitter` vs `Sweet` vs `Umami` vs `Sour`/`Salty`, strictly disjoint train/test splits):
     - Compute pure graph-topological invariants (cyclomatic number $\beta_1$, Wiener index, degree entropy, heteroatom fractions, Laplacian spectral gap $\lambda_2$, functional-group graphlets) — ZERO black-box neural embeddings needed!
     - Test the **Evolutionary Asymmetry Hypothesis:** Does the **Bitter** (toxin-defense, `~25` `TAS2R` generalist receptors) molecular manifold exhibit **provably higher topological dispersion / multi-modal cluster entropy / convex-hull volume** than **Sweet** (`1` `TAS1R2/3` specialist receptor) and **Umami** (`1` `TAS1R1/3`) at `permutation p < 0.01`, AND quantify the exact **Bayes minimax false-negative cost ratio** (`FN/FP`) needed to explain `~25:1` receptor allocation — mapping that exact asymmetric allocation law to **`SiliQuant` outlier protection (`P233f #15550` Pareto BPW) & `Aletheia` fail-closed guards**!
4. **`KG-CHEM-4` (Pure-$\mathbb{Q}$ Exact Graph-Topology Witness + `SOP-16` Historical-Corpus Interposition):**
   - Pure `int`/`Fraction` (`0`-float) verification of molecular graph Euler/cyclomatic number $\beta_1 = E - V + C$, exact integer Wiener index, exact Gromov 4-point condition on ultrametric trees ($\delta = 0$) vs $C_4$ cycle ($\delta > 0$) + R5 must-fail controls!
   - `SOP-16` cross-archive check against `Foundation-0/bayt-al-hikma` (**Ibn Sīnā** *al-Qānūn fī al-Ṭibb* — systematic multi-axis combinatorial taxonomy of medicinal tastes/odors & **al-Kindī** *Kitāb Kīmiyāʾ al-ʿIṭr* chemistry of aromatics — strictly honest `Law 5` historical vs exact-operator boundary!).

## Verification, Hygiene & Deliverables (`$HOME/Projects/expedition/track-s198-chemosensory-math/`)
- `PREREG_W22_S198_CHEMOSENSORY.json`, `s198_chemosensory_probe.py`, `test_s198_cpu.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md` (with full Source Provenance Table: repos, commits, licenses, molecule/receptor counts).
- Zero bare `assert` on trust paths, `O_NOFOLLOW` + `fstat`, zero `AST_DUP_DEF`, zero `unix_home_path` leaks.
- Pass **`3x -I` parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_s198_cpu.py` AND `--check STAGE1_VERDICT.json`!
- Pass `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s198-chemosensory-math" --scripts --safety-scan --include-host-hygiene --strict-ancestors` (`0` leaks, `WEIGHTS=0`, `PYCACHE=0`).
- Append concise verdict row to `verification/AUDIT_LOG.md` & update `EXP-Q94` in `cartography/EXPERIMENTATION_QUEUE.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 350K` tokens.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (verdict path + SHA-256, real datasets ingested, `KG-CHEM-1..4` exact metrics: Gromov $\delta$, hyperbolic vs Euclidean distortion, OR compressed-sensing sparsity, Bitter vs Sweet topological entropy & `25:1` minimax risk ratio, `3x -I` + `audit-check` PASS) AND call `swarm_wait` in the **same final turn**!
