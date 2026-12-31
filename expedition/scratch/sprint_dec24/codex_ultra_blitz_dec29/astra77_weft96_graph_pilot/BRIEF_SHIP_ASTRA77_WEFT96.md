# Ship `weft-loom#96` Graph Wiring vs MoE Pilot & Exact Theory PR + Coordinated `kernels#103` Diagnostic Update

You are packaging and shipping the verified study in the current working directory (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra77_weft96_graph_pilot`) to **`Moissanite-Labs/weft-loom`** as a clean PR referencing `#96`, posting a concise summary comment on **`Moissanite-Labs/weft-loom#96`**, and posting a coordinated diagnostic update linking our two bounded findings to **`Moissanite-Labs/kernels#103`**.

## Mandatory Reading First
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` (mandatory external writing gate).
2. Read `ASTRA77_WEFT96_REPORT.md` and `SHA256SUMS.txt` in the current directory.
3. Also read lines 1–60 of `../astra76_semcal_noisecancel/ASTRA76_SEMCAL_NOISECANCEL_REPORT.md` ONLY to cite accurate numbers for the `kernels#103` diagnostic comment (do NOT modify anything in `../astra76_semcal_noisecancel/`).

## Strict Hygiene & Public-Repo Rules
- **ZERO internal IDs** anywhere in staged files, README, PR title/body, or GitHub comments: NO `ASTRA`, `OPUS`, `VIBE`, `LPI-`, `SOP-`, `EXP-`, `KG-`, `CS-`, `AUDIT-`, `PREREG-`, `MGC3`, or internal filenames containing `ASTRA77`/`ASTRA76`.
  - Rename the public report inside the staged PR directory from `ASTRA77_WEFT96_REPORT.md` -> `REPORT.md` (and strip `ASTRA-77` / `ASTRA-76` / `KG-1..4` labels from `REPORT.md` ONLY in the staged clone, replacing them with clean plain terms like `Integrity gate`, `OOD generalization gate`, `Attribution gate`, `Adaptation gate`, `companion 512K context-calibration run`; do NOT alter any `.py`, `.c`, or `.json` computational logic, OR if `run_r4.py` / `SHA256SUMS.txt` hashes the report filename, check `run_r4.py` first — keep ALL `.py`/`.c`/`.json` functional & `run_r4.py --check` RC=0!).
  - Check `run_r4.py` and `PREREGISTRATION_ASTRA77.json` carefully: if renaming `PREREGISTRATION_ASTRA77.json` would break the pinned SHA-256 or `run_r4.py`, keep `preregistration` filename only if free of banned tokens — wait: `ASTRA77` IS an internal ID! So in the **staged clone ONLY**, check where `ASTRA77` appears in `.py`/`.c`/`.json`; if renaming `PREREGISTRATION_ASTRA77.json` -> `PREREGISTRATION.json` and `ASTRA77_WEFT96_REPORT.md` -> `REPORT.md` in the staged clone keeps all math/results bit-identical and `run_r4.py --write` + `run_r4.py --check` + `mutate_weft96.py` (`70/70`) + `verify_weft96_theory.py` ALL pass `RC=0` with identical numerical results (`512/512`, `70/70`, `0` overlap), do that clean public-hygiene rename in the staged clone ONLY (NEVER edit the source directory!).
- **ZERO model/vendor/CLI names** (`codex`, `openai`, `claude`, `anthropic`, `gemini`, `mistral`, `vibe`, `qwen`, `astra`, `opus`).
- **ZERO `/home/` paths**, **ZERO `__pycache__`**, **ZERO `*.pyc`**, **ZERO em/en dashes (`—`, `–`)** in drafted README / PR body / comments, **ZERO `@`-mentions**.
- **Exact footer** at the end of the PR body and EVERY GitHub comment:
  `Posted via an automated research workflow on behalf of ahrazzle.`
- **Mandatory `apros` gate:** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` on `README.md`, staged PR body, `#96` comment, and `kernels#103` comment — ALL must return `0 failure(s), 0 warning(s)` BOTH before posting AND after re-fetching live from GitHub!

## Step-by-Step Execution
1. **Stage Clone in `$HOME/.cache/pr_stage/weft_loom_graph_wiring_pilot/`:**
   - Clone `https://github.com/Moissanite-Labs/weft-loom.git` cleanly into `$HOME/.cache/pr_stage/weft_loom_graph_wiring_pilot/` and create branch `study/graph-wiring-vs-moe-pilot` off `main`.
   - Create `studies/graph-wiring-vs-moe-pilot/` containing clean public copies of the deliverables (`README.md`, `REPORT.md`, `PREREGISTRATION.json`, `PREREGISTRATION.sha256`, `PILOT_RESULTS.json`, `DISJOINTNESS_AUDIT.json`, `THEORY_LEDGER.json`, `MUTATIONS.json`, `R4_RECEIPT.json`, `SHA256SUMS.txt`, `weft_cpu.c`, `run_weft96_pilot.py`, `verify_weft96_theory.py`, `mutate_weft96.py`, `run_r4.py`) — NO `BRIEF_*`, NO `*.log`, NO internal names/IDs anywhere!
   - Re-run with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`:
     - `python3 -I -B run_r4.py --write` (only if public-rename touched paths) then `python3 -I -B run_r4.py --check` (`3x R4` byte-identical, `0` stderr, `70/70` mutants killed)
     - Verify `PILOT_RESULTS.json` still matches exact source scores (`512/512` `111`/`MoE`/`Oracle`, `0` Fixed/Retrieval, `2` Plan, `1` Random, `+255/256` cue F-W, `-255/256` operator F-W)
     - Regenerate `SHA256SUMS.txt` (relative paths only) and verify `sha256sum -c SHA256SUMS.txt` exits `0`.
   - Run full leak scan across ALL staged files (`OPUS|opus|ASTRA|astra|codex|openai|claude|anthropic|gemini|mistral|vibe|qwen|/home/|aletheia|LPI-|EXP-|SOP-|KG-|CS-|AUDIT-|PREREG-` -> 0 hits!) and check `0` `__pycache__`.
2. **Push Branch & Open PR on `Moissanite-Labs/weft-loom`:**
   - Push `study/graph-wiring-vs-moe-pilot` and open PR referencing `Moissanite-Labs/weft-loom#96` with `apros 0/0` body.
   - Keep claims 100% honest: **`NO PROMOTION`** — learned wiring solved `512/512` beating 4 controls (`p=1/128`, Holm `5/128`) yet tied a fixed-interconnect MoE (`512/512`) via exact fixed-bus emulation; fast wiring won cue shifts (`+255/256`) while weight adaptation won operator shifts (`+255/256`) with `0/128` source retention; includes exact finite decision procedure $T\setminus L$ for DAG-vs-fold separation, minimal `LR`/`LRG` bilinear greedy-rank counterexamples + universal `<=1/4` local-probe bound, and global-closure + singleton-admission threshold impossibility theorem (`1/4 < 1/2 < 3/4`).
3. **Post Coordinated Issue Comments (`apros 0/0` staged & live):**
   - Post concise summary comment on **`Moissanite-Labs/weft-loom#96`** linking the new PR URL.
   - Post concise coordinated diagnostic comment on **`Moissanite-Labs/kernels#103`** summarizing:
     - Our bounded 512K context-subtraction & semantic-calibration run (`NO PROMOTION` overall, yet secondary `Δφ` context subtraction improved all 5 held-out populations: `+12` DOC `20/72`, `+61` T1–T3 `234/648`, `+13` Edit `67/216`, `+40` OOD-58 `93/360`, `+5` OOD-512K `17/72`, and primary achieved `72/72` DOC competing choices with `30` FP32 params / `120 B`),
     - The three isolated failure modes (single global threshold dropping `52/52` DOC and `255/267` OOD uncontested singletons; non-additive genre logit shift; BF16 batch-size drift `27->9` flipping margins upstream of deterministic ordering), and
     - How the exact singleton-admission threshold impossibility theorem (`1/4 < 1/2 < 3/4`) proved in the new `weft-loom` PR explains the `52`-singleton collapse and points directly to separating closure-verified singleton eligibility from contested margin thresholding!
4. **Fresh-Clone Verification & Cleanup:**
   - Fresh-clone the pushed branch into `$HOME/.cache/pr_stage/weft_loom_graph_wiring_pilot_verify/`, verify `sha256sum -c SHA256SUMS.txt` RC=0, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check` RC=0, `70/70` mutants killed, and re-fetch live PR body, live `README.md`, live `#96` comment, and live `kernels#103` comment through `verify_apros_gate.py --dupes --strict` (`0/0` on all 4!).
   - Delete `$HOME/.cache/pr_stage/weft_loom_graph_wiring_pilot*` and any `/tmp` drafts cleanly (`STAGING_DELETED_OK`).
5. **Write `SHIP_PR_RECEIPT.md` (`<= 75` lines)** in the current source directory with PR URL, commit SHA, both comment URLs, fresh-clone `SHA256SUMS`/`R4`/`70/70` results, staged+live `apros 0/0` confirmations, `0` leaks, and `STAGING_DELETED_OK`.
