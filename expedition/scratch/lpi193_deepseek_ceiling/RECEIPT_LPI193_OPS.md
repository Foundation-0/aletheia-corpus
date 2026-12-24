# RECEIPT — LPI-193 Fast Ops (2026-12-20T06:00Z)

## Step 1 — Hermes per-turn run limit bumped (backups first)
- `~/.hermes/config.yaml` `agent.max_turns`: **150 -> 300** (Hermes default 500; backup `config.yaml.bak.lpi193`).
- `ext_worker_run.py` (aletheia-research) hermes invocation `--max-turns`: **48 -> 200** (backup `scratch/lpi193_deepseek_ceiling/ext_worker_run.py.bak`).
- Verified: `py_compile` PASS, YAML load PASS, `hermes chat --help` OK; no API tokens burned.

## Step 2 — Ledgers persisted (all 6 files)
- `PI_INBOX.jsonl`: LPI-193 appended (valid JSON, ACTIVE, ts 2026-12-20T06:00:00Z).
- `PI_IDEAS_LEDGER.md`: LPI-193 ALIVE entry (waterfall + ladder + standing 1337isnot1337 PR approval).
- `EXPERIMENTATION_QUEUE.md`: row `EXP-Q-LPI193-RUNG1` (rank 38, IN_PROGRESS) added; **WIP 21/25 -> 22/25** (cap respected; no math0#287-#290 rows present, nothing to archive).
- `verification/AUDIT_LOG.md`: PREREG entry, SHA-256 `643726e95583af43b1ec45e7d2ca8749530ae9d1a77f9850b06a0387099af5ae` (`PROMPT_LPI193_RUNG1_VPVNP_LEAN.md`).
- `MODEL_CAPABILITY_ATLAS.md`: §10 added — waterfall `commandcode`#1 -> `opencode-go`#2 -> `hermes`#3 + ladder table (Rung 0 `math0#289` PASS 135; Rung 0.5 `math0#290` PASS 115; Rung 1 IN_PROGRESS).
- `frontier_portals.md`: LPI-140 watcher iter 7 logged (0 collisions; formal-conjectures 17 updated/4 new; atlas-lean 1 merged #61221, 100 updated).

## Step 3 — Forks & remotes
- `ahrazzle/solved-conjectures`: already exists (isFork=true). `ahrazzle/bsd-further`: **was missing -> forked** via `gh repo fork 1337isnot1337/bsd-further --clone=false` (now isFork=true). (`ahrazzle/cops` still missing — outside bounded scope, flagged.)
- `scratch/portals/bsd_further_1337/repo`: `fork` remote added -> `https://github.com/ahrazzle/bsd-further.git` (origin stays upstream). Branches `refactor/c15-small-polynomial-mass` + `refactor/tensor-rate-triangle-behrend` exist; on `main`, only untracked `lake-manifest.json` (untouched).

## Step 4 — solved-conjectures PR rules & issue #1726
- No CONTRIBUTING.md; rules in `AGENTS.md` + README + CI. Branches: `main` (publication, ruleset-protected, PR-only, requires `markdown`+`github-math` checks) and `research`; short-lived `review/<topic>` PRs usually target `research`; <=1 open PR per campaign. Pre-merge gates: `check_readme_verification.py`, `check_lean_docs.py`, `check_github_math.py --changed-since origin/main`, `test_build_site.py`, `build_site.py`, `check_site.py`; update README/CONTENTS.md/lean-status/HISTORY together.
- Toolchain: `lean/lean-toolchain` = `leanprover/lean4:v4.35.0`. CI workflows: `lean.yml`, `lean-prebuild.yml`, `lean-docs.yml`, `prove2me.yml`, `site.yml`, `verify-clique-ratio.yml`, `verify.yml`.
- `lean/Conjectures/FastJohnsonLindenstrauss.lean` **does NOT exist** (checked main + research + local clone). Fast-JL result lives at `results/fast-johnson-lindenstrauss/` (README/embedding/power/audit.md + check.py), status ⬜ no Lean verification.
- Issue **#1726 CLOSED**: "Unrestricted fast Johnson–Lindenstrauss embeddings in O(d log d) time"; partial publication #1544; result now at `results/fast-johnson-lindenstrauss/`.
