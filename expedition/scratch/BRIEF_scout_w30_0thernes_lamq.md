# Scout Brief: `scout-w30-0thernes-lamq` — Wave-30 Excavation (`0thernes` Unsolved-Problems Maps + `shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB`)

## 0. Strict Rules & Context Hygiene
- **STRICTLY READ-ONLY CPU SCOUT:** ZERO GPU, ZERO downloading multi-GB model weights, ZERO Claude (`HARD NO-CLAUDE-ON-RL-OR-INFERENCE`), ZERO edits to shared cartography ledgers.
- **Public Boundary (`SOP-9/10/18`):** Verify `isPrivate == false` on EVERY GitHub repo & HF model before inspecting/citing. ZERO CAPTCHA/paywall bypasses.
- Keep context lean (`<=120L` slices, `rg -n`, `PYTHONDONTWRITEBYTECODE=1`, `$HOME`/relative paths only — ZERO `unix_home_path` leaks!).

## 1. Target A (Pillar B `Foundation-0`): `github.com/0thernes` Unsolved-Problems Maps (Content + Structure/Design)
1. Enumerate ALL public repos under `github.com/0thernes` (`gh api --paginate "users/0thernes/repos?per_page=100" --jq '.[] | select(.private==false) | [.name, .description, .pushed_at, .license.spdx_id] | @tsv'`) and identify EVERY repo containing **indexed maps / atlases / taxonomies / registries of unsolved problems** (mathematical, physical, algorithmic, biological, open-problem maps, problem graphs, etc.) + check ALL non-`main` branches & open PRs on those repos (`SOP-9`)!
2. Deep-inspect BOTH dimensions explicitly requested by the PI:
   - **Structure & Design (for `Foundation-0/aletheia` [method], `Foundation-0/cave-expedition` [seed], `Foundation-0/continuum` [roots]):** Inspect schema files, JSON/YAML/Markdown manifests, DAG/graph indexing, status/obstruction/dependency fields, cross-domain tagging, machine-checkable links/Lean stubs, DOI/citation verification, and UX/navigation architecture — identify concrete structural patterns we can adopt cleanly (respecting licenses — NEVER vendor non-commercial code into Apache-2.0 repos!).
   - **Mathematical & Scientific Content (for `Foundation-0/{math0,continuum,cave-expedition,quotient-lp-bounds,ramanujan,spectral-inertia,bayt-al-hikma}`):** Extract the highest-leverage unsolved/open problem clusters, exact obstructions, and bridge points that intersect our verified exact-operator toolkit (pure-`Init` Lean `4.36.0`, exact integer $LDL^{\mathsf T}$/DD PSD, Schur-complement inertia, Turán power sums, BB144/F2 codes, covering/LP bounds, etc.)!

## 2. Target B (Pillar A `SiliStack`/`Silqing`): `https://huggingface.co/shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB`
1. Inspect the public HF model repo metadata & text/JSON files ONLY via HF API / `hf` CLI / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`huggingface_hub.HfApi`) — **DO NOT download the multi-GB weight blobs!**
   - Fetch file tree + exact byte sizes of ALL files/variants (`3.9 GB` .. `5.6 GB`), `README.md`, `config.json` (if present — check `trackDownloads` & exact Inkling-2-Mini config parity!), quant manifests/recipes, imatrix/calibration notes, and benchmark/perplexity tables!
2. Cross-reference with `shinmegamiboson`'s public HF portfolio (`models`, `datasets`, `spaces`, `collections`) AND public GitHub repos (`LookAtMyQuant` / `LAMQ`, checking recent commits, branches, open PRs since our Wave-28 scan `WAVE28_BARTLEBY_SHINMEGAMI.md`!).
3. Extract the **EXACT LookAtMyQuant (`LAMQ`) quantization recipe for Inkling-2-Mini**:
   - Exact per-tensor / per-layer bit allocation (e.g., which layers/blocks get higher bits vs lower bits — attention vs MLP, early/late layers, embeddings/`lm_head`, recurrent/looped vs standard layers, GGUF/IQ/K-quant vs custom format!),
   - Exact size & quality trade-off points (`3.9 GB` .. `5.6 GB`) compared directly (Law-4 apples-to-apples, noting format/eval differences honestly!) against our live **`ahrazzle/Silqing-2.0`** (`SiliQuant` `.slqi` + `3b/3b` KV) to pinpoint exact mixed-precision / layer-sensitivity upgrades for **`Silqing-2.1` / `Silqing-3.0`**!

## 3. Turn-0 Interposition (`SOP-19`/`16`) & Smith `EV/cost` Ranking (`SOP-22`)
1. Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Wave-30 0thernes-Maps Inkling-LAMQ" --text "<domain-stripped primitives>" --json` across ALL 7 pillars + `SOP-16` heritage check (`OWN_TERMS_FIRST`).
2. Score top `U-1..U-5` Stage-1 falsifiable experiments (`EXP-Q117a..e`) via pure-$\mathbb{Q}$ Smith `EV/cost` (`tools/forward_unlock_explorer._score_path_smith_pure_q`, `fractions.Fraction`, `0` floats, strictly monotonic order!) covering BOTH Pillar B (`Foundation-0` open-problem map architecture + highest-EV formal theorems) AND Pillar A (`Silqing` mixed-precision LAMQ layer-sensitivity transfer vs `SiliQuant`!).

## 4. Deliverables & Verification
1. Write cycle-free link DAG JSON to `$HOME/Projects/expedition/scratch/WAVE30_0THERNES_LAMQ_DAG.json` (verify Kahn topological sort `cycle_free_verified == true`).
2. Write comprehensive Law-4 excavation report to `$HOME/Projects/expedition/scratch/WAVE30_0THERNES_MAPS_INKLING_LAMQ.md`.
3. Verify BOTH files via `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check <PATH> --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`, `0` leaks, `0` CRLF).
4. Close with `post_message` (`<=8L / <=1,500 B` `[done]` summarizing `0thernes` problem-map repos + structural design takeaways, `Inkling-2-Mini-LookAtMyQuant` exact recipe/variants vs `Silqing-2.0`, top `EXP-Q117*` ranked unlocks, and both file SHA-256s) + `swarm_wait` in the same final turn.
