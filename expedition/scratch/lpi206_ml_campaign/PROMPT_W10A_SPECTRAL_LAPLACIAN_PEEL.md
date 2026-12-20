# W10-A: Spectral Laplacian & Embedding-to-Exit Peel of Universal Ordered Geometry (LPI-210 Peel-3)

**Environment & Rules (STRICT):**
- CPU-only, offline: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`
- Python venv: `$HOME/.venvs/aletheia-gpu/bin/python3`
- Guard ALL Python runs via: `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 -- ...` (DO NOT pass `--require-gpu-idle`).
- Enforce 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), byte-identical JSON output, ZERO bare `assert`s (verify via AST), deterministic seeds, exact numeric provenance.
- **TIME DISCIPLINE:** Keep total script runtime <= ~45s per R4 pass! Write `RECEIPT_W10A.md` (<=30 lines) immediately after JSON + report.

## Context (Read First)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W9A_CAUSAL_SPLIT_AND_NUMBERLINE.md` and reuse the exact 5 cached checkpoints across 3 lineages (`Qwen2.5-0.5B`, `Qwen2.5-1.5B`, `Qwen2.5-1.5B-Instruct`, `SmolLM2-360M`, `Hone-0-v2-600Cell-Muon-125M`) from `scripts/probe_w9a_causal_opposition_and_numberline.py`.

## Core Scientific Question (`SOP-27` Deep Peel of W9-A's `R² = 0.859–0.959` Universal `0..9` Curve!)
W9-A proved that on pure single-digit `0..9` (zero digit-length / zero token-count / zero character-overlap confound), ALL 15/15 model-frame cells match `|log(1+n_i)-log(1+n_j)|` at `ρ = 0.9063–0.9374` (`p = 1/501`) and ALL 21/21 cross-family pairs match by top-3 PC Procrustes `R² = 0.8591–0.9589` (`p = 1/501`).

Now peel **THREE layers deeper** to find the TRUE MATHEMATICAL BEDROCK of this universal curve:

### 1. Four Clean Ordered Concept Families (Magnitude vs. Pure Ordinal vs. Cyclic Topology!)
Evaluate ALL 5 models in **2 minimal frames** (`"Input: <X>"` and `"Item: <X>"`) PLUS **static `W_embed` (Layer 0 input embedding vector directly, before any layer!)** on 4 crisp ordered sequences (record exact tokenization & confirm single-token coverage for every model!):
1. **Digits (`D1`, N=10, open numerical):** `"0","1","2","3","4","5","6","7","8","9"`
2. **Lowercase Letters (`A10`, N=10, open pure ordinal, ZERO magnitude!):** `"a","b","c","d","e","f","g","h","i","j"` (and uppercase `"A".."J"` as a quick check!)
3. **Days of Week (`DAYS`, N=7, CYCLIC periodic!):** `"Monday","Tuesday","Wednesday","Thursday","Friday","Saturday","Sunday"` (check token counts per model; if any multi-token, also test 3-letter `"Mon","Tue","Wed","Thu","Fri","Sat","Sun"` and record exact token counts!)
4. **Months of Year (`MONTHS`, N=12, CYCLIC periodic!):** `"January","February","March","April","May","June","July","August","September","October","November","December"` (also record token counts and test `"Jan".."Dec"` if needed!).

### 2. Exact Parameter-Free Spectral Template Competition (`Law 5 Stage B` — Zero Free Parameters!)
For EVERY sequence (`D1`, `A10`, `DAYS`, `MONTHS`), EVERY model, and EVERY depth (`W_embed` static embedding -> Layer 0 -> middle layers `x`, `x+a`, `x+a+m` -> final Exit layer):
Take the centered stimulus cloud `X in R^{N x d}` (and its top-3 PCs `U_3 in R^{N x 3}`) and score **exact orthogonal Procrustes `R²`** (plus exact 500-permutation `p`-value!) AND **distance-matrix Spearman `ρ`** against **FOUR parameter-free mathematical templates** (all centered & unit-Frobenius normalized):
- **Template L1 (Straight Linear 1D Line):** `t_k = k` (rank 1)
- **Template L_log (Straight Log 1D Line):** `t_k = log(1 + k)` (rank 1)
- **Template P3 (Open Path-Graph Laplacian / Chebyshev Horseshoe in R³):** `[cos(pi*(k+0.5)/N), cos(2*pi*(k+0.5)/N), cos(3*pi*(k+0.5)/N)]` (exact top-3 nontrivial eigenvectors of the unweighted 1D path Laplacian `L_{P_N}`! Notice PC1 vs PC2 forms the classic horseshoe parabola!)
- **Template C2 (Closed Cycle-Graph Laplacian Circle in R²):** `[cos(2*pi*k/N), sin(2*pi*k/N)]` (exact top-2 nontrivial eigenvectors of the unweighted cycle Laplacian `L_{C_N}`!)
- **Template C3 (Closed Cycle + 2nd Harmonic in R³):** `[cos(2*pi*k/N), sin(2*pi*k/N), cos(4*pi*k/N)]`

**FALSIFIABLE TOPOLOGICAL BIFURCATION:**
- **Open vs. Cyclic Topology Test:** Do **open sequences (`0..9`, `a..j`)** fit the **Open Path-Laplacian Chebyshev Horseshoe (`P3`)** strictly better than the Closed Cycle (`C2/C3`), while **cyclic sequences (`DAYS`, `MONTHS`)** flip to fit the **Closed Cycle-Laplacian Circle (`C2/C3`)** strictly better than the Open Path (`P3`)?!
  - Quantify the exact **endpoint wrap-around ratio**: `d(first, last) / d(first, middle)`! For an open path/horseshoe, `d(0, 9)` > `d(0, 5)` (or stays open); for a true cycle (`Monday..Sunday`, `January..December`), **`d(Sunday, Monday) < d(Monday, Thursday)`** (`wrap_ratio < 1`!!)!
- **Cross-Domain Structural Isomorphism (`0..9` <-> `a..j`!):**
  - Inside EACH model (and across different models!), compute the **exact Procrustes `R²` between the `0..9` curve and the `a..j` curve** (`10` items paired `0<->a, 1<->b, ..., 9<->j`)!
  - If `0..9` and `a..j` have `Procrustes R² > 0.80` (`p = 1/501`) BOTH within AND across completely independent pretraining lineages, then the universal Platonic geometry is NOT "number sense" alone — it is the **universal Path-Laplacian eigenbasis of ANY 1D ordered sequence (`L_{P_N}`)**!

### 3. Birth-to-Exit Depth Trajectory (`W_embed` -> `L0` -> `L_mid (x, x+a, x+a+m)` -> `L_exit`) + Attn-MLP Link!
- **WHERE IS THIS GEOMETRY BORN?!**
  - Compare `Procrustes R²` (both cross-model AND vs `P3`/`C2` templates) at:
    1. **Raw `W_embed` (Layer 0 static lookup table — BEFORE a single attention or MLP layer runs!)**
    2. **Post-L0 (`h_0`)**
    3. **Middle stack (`x`, `x+a`, `x+a+m`, and `cancel_off`)**
    4. **Final Exit layer (`h_final`, before `lm_head`)**
  - **Falsifiable question:** Is the universal Path/Cycle Laplacian geometry **already born in `W_embed`** from pure next-token distributional co-occurrence (and merely transported/refined through the stack), OR is it **emergently constructed inside the transformer layers**? And does **MLP negative-feedback opposition (`x+a -> x+a+m`)** sharpen or weaken the Path/Cycle Laplacian fit?!

### 4. Mandatory SOP-27 T1–T4 Bedrock Certificate Table
Tag every finding (`CERTIFIED_BEDROCK`, `FALSE_BEDROCK_SUSPECT`, `OPEN_BOUNDARY`) with exact witnesses, token-count audit, and 500-permutation `p`-values.

## Deliverables
1. Script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w10a_spectral_laplacian_peel.py`
2. JSON: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w10a_results.json` (3x R4 byte-identical PASS, 0 bare asserts!)
3. Peel Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W10A_SPECTRAL_LAPLACIAN.md`
4. Receipt (<=30 lines, write FIRST right after compute+report): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W10A.md`
