# W18-LXE2 — Deep Excavation of `lxe` ML/Quant/Kernel Siblings + Systemic SOP-26 Pagination Fix in `portal_repo_excavate.py`

## Objective
`W18-LXE` discovered that `lxe` has **301 public repos** (`lxe_author_graph_full.json`), shallow-cloned `dsx`, `m5x`, `q4x`, `nbx`, `switchyard`, `pocket-engine`, identified additional top-priority siblings (`qfnx`, `volta`, `dsx-metal`, `HyperQwen`, `inference-optimization-playbook`), AND found the exact systemic `SOP-26` bug in `~/.gemini/config/plugins/aletheia-research/scripts/portal_repo_excavate.py` (`paginate=False`, `max_author_repos=30`).

Execute BOTH parts cleanly in one focused pass:

### Part 1 — Deep Source & Architecture Audit of `lxe`'s Top ML/Quant/Kernel Siblings
Working dir for clones: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/lxe/` (**NEVER `/tmp`**).
1. Inspect existing clones (`q4x`, `m5x`, `dsx`, `nbx`, `switchyard`, `pocket-engine`) AND shallow-clone `qfnx`, `volta`, `HyperQwen`, `inference-optimization-playbook`, `dsx-metal` (check license & open PRs/branches per `SOP-9`).
2. Read the actual source code (not just READMEs!) of the top quantization / kernel / Qwen / serving repos (`q4x`, `qfnx`, `HyperQwen`, `m5x`, `dsx`, `volta`, `inference-optimization-playbook`).
3. Extract exact operators (`Law 5`, Stage A -> B):
   - Quantization pack/unpack formats, group sizes, clip/scale/offset math, bit-packing tricks (`q4x`, `qfnx`, `HyperQwen`!).
   - Compare directly against our **SiliQuant (`quant`) / `W18-A5` (`L27 W_down` clipping + `Gate` vs `Value` sensitivity)**, **`glimmer` / `qwen` / `gemma` / `inkling`**, **`kernels`**, and **`weft`**!
   - Identify concrete **inbound unlocks** (strictly respecting MIT/CC0/missing-license rules — flag missing license like `dsx-metal` clearly!) and any real static bugs / **outbound PR candidates** (`QUEUED_FOR_PI_SIGNOFF` in `cartography/UPSTREAM_PR_QUEUE.md`, **DO NOT** open 3rd-party PRs!).
4. Run `SOP-25 × SOP-27` recursive Why-Peel (`T1–T4`) across the whole `lxe` engine family (`mgx` / `q4x` / `qfnx` / `HyperQwen` / `m5x` / `dsx` / `volta`): *why* did `lxe` split across these specialized single-purpose engines instead of one monolithic serving stack, and what exact geometric/hardware invariant separates them?

### Part 2 — Wire Systemic `SOP-26` Pagination & Coverage Gate into `portal_repo_excavate.py`
1. Inspect `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/portal_repo_excavate.py` (especially `_expand_author` and `verify_receipt_integrity`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/author_graph_coverage_gate.py`.
2. Patch `portal_repo_excavate.py` cleanly so:
   - `_expand_author` **paginates ALL public repos** (`paginate=True`, no silent `per_page <= 100` single-page truncation, default `max_author_repos=0` / unlimited unless explicitly overridden, and if explicitly capped, records `"author_graph_truncated": true` explicitly!).
   - Records `expected_public_repos` (from `users/<owner>` `public_repos`), `fetched_public_repos`, `author_graph_complete: bool`, and unique repo count cleanly in the excavation receipt.
   - `verify_receipt_integrity` fails closed (or emits explicit fail-closed error) when an author-graph expansion is silently truncated (`fetched < expected` without explicit cap).
3. Add a unit/regression test (0 bare `assert`s! Use explicit `if not cond: raise RuntimeError(...)` or `unittest.TestCase`) testing `>100` repos (e.g., 301-repo synthetic paginated response + truncated 200-repo rejection) and run it in **`3× R4`** (`-I -B`, `-I -O -B`, `-I -B -W error`).
4. Run `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research` (or the repo's validation command — verify `AGENTS.md` is untouched and remains `<24,000 B`!) and log the systemic fix in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` and `PI_IDEAS_LEDGER.md` (`LPI-219`).

## Output Files
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18_LXE2_SIBLINGS_DEEP.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W18_LXE2_ENGINE_FAMILY.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_LXE2_SIBLINGS_AND_SOP26.md` (strictly **`<= 18 lines`**: repos deeply inspected, exact `q4x`/`qfnx`/`HyperQwen`/`m5x`/`dsx`/`volta` takeaways, top inbound unlocks for `quant`/`kernels`/`qwen`/`glimmer`, outbound candidates queued, `portal_repo_excavate.py` patch + `3× R4` test SHA + plugin validate PASS!)
