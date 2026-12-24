# Ephemeral Worker Brief: `arxiv-2611-41809-scout` (Full Anti-Skim Deep Portal Excavation of `arXiv:2611.41809v1`, `SOP-1/9/10/12/16/18/19/22/K-11`)

## Portal URL
`https://arxiv.org/html/2611.41809v1` (also check abstract/PDF/source on `https://arxiv.org/abs/2611.41809` or `alphaxiv` MCP tools if HTML is partial or truncated — **ZERO skimming, `K-11` full-depth read!**).

## Strict Governance & Isolation Rules
- **`$0` paid spend:** No Modal/cloud GPU or paid API calls; CPU/exact-$\mathbb{Q}$ local tests `< 30s` & `< 500 MiB` RSS only (respect `MemAvailable`!).
- **Strict `H4` (`0` Claude)** if any ML/RL/inference/quant/WSP content appears in the paper.
- **Strict Privacy Isolation:** Do NOT read, touch, or mention any private `ahrazzle/halo-private` or `Foundation-0/wc-*` repo details in public `cartography/` files or `FINDINGS_ARXIV_2611_41809_DEC09.md`! (3 Plan-A HALO Modal workers are running concurrently — do NOT touch any Modal apps, git worktrees in `halo-private`, or `wc-*` repos.)
- **Hygiene:** `PYCACHE=0`, `WEIGHTS=0`, `0` raw `/home/<user>` paths in committed/ledger files, clean up any temp files in `$HOME/.cache/arxiv-2611-41809/`.

## Exact Deep-Read & Interposition Checklist (All Required)
1. **Full-Paper Anti-Skim Read (`SOP-1`, `K-11`):**
   - Fetch the complete HTML of `https://arxiv.org/html/2611.41809v1` (save to `$HOME/.cache/arxiv-2611-41809/paper.html` and parse cleanly with Python into structured sections/equations/tables/links so nothing is truncated!).
   - Extract verbatim: title, authors, affiliations, date, exact problem statement, ALL core definitions/equations/theorems/proof mechanisms, algorithms, empirical results/baselines/ablations, limitations/failure modes, and appendices!
2. **Nested-Link, Repo & Author-Graph Excavation (`SOP-9`, `SOP-10`, `SOP-18`):**
   - Enumerate ALL outbound GitHub, Hugging Face, project-page, and companion-paper links from the paper (depth 1 -> 2, cycle-safe, public-only, 0 CAPTCHA bypass).
   - For any linked GitHub repo: inspect code structure, non-`main` branches, and open PRs (`SOP-9`), plus scan key authors' public GitHub/HF profiles (`isPrivate==false`, `SOP-10`). Save compact link DAG to `$HOME/Projects/expedition/scratch/ARXIV_2611_41809_LINK_DAG.json`.
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`, `SOP-16`, `Law 5` `Stage A -> B`):**
   - Strip all domain vocabulary/marketing labels (`Stage A`) into raw mathematical/computational primitives (`Stage B` bare form: exact operators, spaces, invariants, obstructions, scaling regimes).
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "<exact paper title>" --text "<Stage-B domain-stripped primitive summary>" --json` (save JSON or inspect top hits across all 7 pillars: `SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma` `SOP-16`).
   - Also check exact-operator seams against our latest tracks (`LPI-14` Continuum Pulsed Waves, `LPI-15` Causal-Currents, `PC-WSC` Wishart–Möbius, `Caelis`, `U-1`/`U-2`/`U-3`/`U-5`, `math0#82/#83`, `silikernels#25`, `siliquant#146`, `pc-wsc#7`). Apply **Own-Terms-First** & **4-Step Bare-Form Transfer Test** (0 vocabulary smuggling!).
4. **Steelman, Exact-$\mathbb{Q}$/CPU Sanity Probe & Unlock Horizon (`Laws 2-5`, `SOP-22`):**
   - Steelman the paper's strongest claim AND isolate any hidden assumptions, edge cases, counterexamples, or sharpness walls.
   - If the paper introduces a clean mathematical identity, operator, inequality, or small algorithm, write a fast (`<15s`) exact-$\mathbb{Q}$ / `fractions.Fraction` / NumPy probe in `$HOME/Projects/expedition/scratch/probe_arxiv_2611_41809.py` (run with `python3 -I -B`) to verify or stress-test the bare operator directly on synthetic/edge inputs!
   - Identify top `U-1..U-5` unlocks, `N0/N1/N2` novelty status, and concrete falsifiable next experiments + kill gates.
5. **Disk-Backed Portal & Ledger Capture (`SOP-7`, `SOP-12`):**
   - Check the last `id` in `$HOME/Projects/expedition/cartography/PI_INBOX.jsonl` (via `tail -n 1`) and append one compact JSONL line for this PI portal (`LPI-<next>`).
   - Append a structured portal section to `$HOME/Projects/expedition/cartography/frontier_portals.md` and a living conceptual thread to `$HOME/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (`ALIVE`, with verbatim equations, `SOP-19` bare-form seams, and kill gates — strictly ZERO private WC/HALO info, `0` `/home/` paths!).
   - Clean up `$HOME/.cache/arxiv-2611-41809/` after finishing (`PYCACHE=0`).

## Output & Completion Protocol (`SOP-17`)
- Write a dense, equation-rich `<=35L` receipt to `$HOME/Projects/expedition/scratch/FINDINGS_ARXIV_2611_41809_DEC09.md` (with title/authors, core verbatim equations/theorems, empirical highlights, linked repos/PRs/author graph, `SOP-19`/`SOP-16` exact-operator seams, exact-$\mathbb{Q}$/CPU probe result, `U-1..U-5` unlocks, ledger IDs updated, and falsifier).
- Compute `sha256sum "$HOME/Projects/expedition/scratch/FINDINGS_ARXIV_2611_41809_DEC09.md"`.
- In your FINAL turn, call BOTH `post_message` (`<=8` lines, `<=1,500 B`, `@coordinator [done]`, summarizing title/core mechanism, key exact-operator seams, probe result, top unlock, ledger IDs, and receipt SHA-256) AND `swarm_wait(since=7381)`. Never end with `tool_calls=[]`.
