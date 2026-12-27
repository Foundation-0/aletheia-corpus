# Full SOP-9/10/18/19/23/27 Portal Excavation: `jacksonjp0311-gif/tensor-xray` + `228_Last_Layer_Key_Value_Cache.pdf`

You are excavating TWO high-signal ML/systems portals delivered by the PI (strict `H4` — non-Claude!). Execute full T⁰ harvesting, zero skimming, exact-operator interposition, Why-Peeling, and convergence synthesis into THIS working directory (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_tensorxray_llkv/`).

## Portal A — GitHub `https://github.com/jacksonjp0311-gif/tensor-xray` (`SOP-9`, `SOP-10`, `SOP-18`, `SOP-23`)
1. Clone/fetch `jacksonjp0311-gif/tensor-xray` into `raw_t0/tensor-xray/` (shallow or full if small; check size first!).
2. **`SOP-9` Full Branch & Open-PR Excavation:** Enumerate ALL branches and ALL open PRs/issues via `gh api repos/jacksonjp0311-gif/tensor-xray/{branches,pulls,issues}` (public only).
3. **`SOP-10` Author-Graph Scan:** Enumerate ALL public repos (`isPrivate==false`) of GitHub user `jacksonjp0311-gif` via `gh api users/jacksonjp0311-gif/repos` — flag any sibling quant/tensor/KV/kernel/diagnostics repos!
4. Read the actual code, math, metrics, and tests in `tensor-xray` (not just the README!). Identify:
   - What exact tensor diagnostics / outlier / spectral / quantization / precision / layout invariants `tensor-xray` computes.
   - Any concrete bugs, math/precision edge cases, missing guards, or high-value upstream PR opportunities (`SOP-23` — do NOT open any PR yet; log concrete candidate PRs with exact file:line & minimal repro!).
   - Concrete transfer to our `SphereMap-v2` / `SiliQuant` (`Spark-X2.6-4B` & `Nanbeige4.3-3B` final-layer `down_proj` outlier failure in unrotated `LUT4`!) and `Moissanite-Labs/{quant,sense,kernels}`!

## Portal B — Local Paper `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-26/228_Last_Layer_Key_Value_Cache.pdf` (`SOP-18`, `SOP-19`, `SOP-27`)
1. Extract the FULL text of `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-26/228_Last_Layer_Key_Value_Cache.pdf` (using `pdftotext` or `pypdf`/`pymupdf` in `$HOME/.venvs/aletheia-gpu/bin/python -I -B` if needed) into `raw_t0/228_Last_Layer_Key_Value_Cache.txt` so ZERO pages, equations, tables, or ablations are skimmed!
2. Record verbatim: title, authors, venue/date, exact problem formulation, EVERY core equation/algorithm for "Last Layer Key Value Cache" (how/why last-layer KV relates to or replaces/compresses earlier layers' KV, or how last-layer KV caching/reuse/sharing works!), exact memory/compute/throughput savings, exact accuracy/PPL numbers, baselines, failure modes, and any code/repo links (`SOP-18` depth-1 link triage if public repo linked!).
3. **CRITICAL CONVERGENCE CHECK:** Compare explicitly against:
   - Our **`CDQI` (`Moissanite-Labs/holosphere#31`)** & **`WD-CSD` exact-safe KV pruning (`77%/95%`)**!
   - Our **`SphereMap-v2` (`Dory-2.0-4B`, `Spark-X2.6-4B`, `Nanbeige4.3-3B` 22L×2 dual-loop 44-slot KV, `Gemma-4` KV-shared layers)**!
   - Our **`Loyal Puli 1.5`** 4-bit KV cache allocation & **`SiliKernels` / M1 Max `orda-aska`**!

## Mandatory `SOP-19` Exact-Operator Interposition & `SOP-27` Why-Peel
1. Strip all branding/vocabulary (`Stage A -> B`) to raw mathematical operators (e.g., cross-layer KV projection/sharing, rank/subspace collapse, spectral outlier diagnostics, cache-memory-vs-attention-error tradeoff) and run:
   ```bash
   python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "..." --text "..." --json > interpose/<name>.json
   ```
   for BOTH portals (and save exact JSON outputs in `interpose/`).
2. Run a crisp **`SOP-27` Retrodictive Why-Peel** with the mandatory **T1–T4 False-Bedrock Sieve** (`SOP27_WHY_PEEL_DEC26_PORTALS.md`) on BOTH portals:
   - Why does last-layer KV caching work (or where does it break — e.g. needle-in-a-haystack, multi-hop overwrite, induction heads, dual-loop models like `Nanbeige4.3-3B` & `Dory 2.0` where layers loop back)?
   - What is the true structural invariant behind `tensor-xray`'s diagnostic signals, and does it predict our exact observed `L35.down_proj` (`Spark-X2.6-4B`) and `L21.down_proj` (`Nanbeige4.3-3B`) `LUT4` cliff BEFORE quantizing?!
   - Explicitly propose **top-3 immediately testable, falsifiable Stage-1 experiments** (with exact kill gates!) combining these portals with our active stack!

## Deliverables (in THIS directory)
- `PORTAL_EXCAVATION_REPORT.md` (full evidence-backed report covering Portal A + Portal B + author graph + interpositions + `SOP-23` candidates)
- `SOP27_WHY_PEEL_DEC26_PORTALS.md` (complete T1–T4 Why-Peel + falsifiable Stage-1 experiments)
- `FINDINGS.md` (`<=25` lines, ultra-dense executive summary with verbatim numbers, equations, top-3 immediate actions, and honest Law-4 caveats)

Zero edits to any git repo outside `raw_t0/`, zero `/home/` paths inside deliverables (`FINDINGS.md`, reports).
