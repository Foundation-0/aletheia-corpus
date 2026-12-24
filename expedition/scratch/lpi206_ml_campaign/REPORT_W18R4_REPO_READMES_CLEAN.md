# W18-R4 — GitHub READMEs & Cross-Link Naming Cleanup

**Scope:** all active, non-archived, public `Moissanite-Labs` repositories except
`interp` (owned by `W18-P5B`) and `exo` (large fork), per `LPI-218` + `LPI-223`.
**Ground truth:** `RENAME_EXECUTION_LOG_W18R2.json`.
**Staging area:** `scratch/pr_stage_w18r4/<repo>` (fresh `origin/main` clones).
**Date:** 2026-12-21.

## Result

| Metric | Value |
| --- | --- |
| Org repos inventoried | 139 |
| Active public repos cloned and audited | 40 |
| Repos updated with PRs | 12 |
| Repos skipped | hone (sealed preregistration), interp (other worker), exo (fork), qwen/tok (archived), 6 private |
| Repos audited with no stale README/docs references | 27 |
| Residual stale GitHub/HF links in modified READMEs | **0** |

## Updated repositories

| Repo | Old name | What changed | PR |
| --- | --- | --- | --- |
| `.github` | — | Org profile + site: `SiliStack`→`Stack`, old repo URLs → `stack`/`quant`/`kernels`/`loop`/`train`/`sense`/`gemma`/`qwen`/`qing`, HF collection → `Best in Class (Custom Stack)`, stack catalog page releases repointed to live `-mlabs` slugs | [#14](https://github.com/Moissanite-Labs/.github/pull/14) |
| `gemma` | `siligemma` | README + 5 docs: `SiliGemma`→`Gemma`, `Gemma-4-…-mlabs` HF slugs, `quant`/`kernels`/`sense`/`qwen` URLs, collection URL | [#8](https://github.com/Moissanite-Labs/gemma/pull/8) |
| `glimmer` | `siliglimmer` | README title `# siliglimmer` → `# Glimmer` | [#2](https://github.com/Moissanite-Labs/glimmer/pull/2) |
| `holosphere` | — | README + manifesto + index: `Holosphere-v2…v6` HF slugs, `kernels`/`sense` URLs, collection URL, removed `SiliSphere` display brand | [#30](https://github.com/Moissanite-Labs/holosphere/pull/30) |
| `kernels` | `silikernels` | README + docs index: title `Kernels`, `quant`/`sense` PR links, `kernels-main` labels, HF collection URL | [#39](https://github.com/Moissanite-Labs/kernels/pull/39) |
| `loop` | `sililoop` | README title `# SiliLoop (Moissanite-Labs/sililoop)` → `# Loop (Moissanite-Labs/loop)` | [#3](https://github.com/Moissanite-Labs/loop/pull/3) |
| `qing` | `silqing` | README + 3 docs: `Silqing`→`Qing`, `Inkling-2-Mini … v1/v2-mlabs` HF slugs, `qing`/`gemma`/`quant`/`kernels`/`sense` URLs, collection URL | [#7](https://github.com/Moissanite-Labs/qing/pull/7) |
| `quant` | `siliquant` | README + 10 docs/pages: `siliquant`→`Quant`, `quant` URLs and Pages path, 67 HF ids repointed, collections remapped, `transverse-interp`→`interp`, `Goedel-Prover-V3.2` naming | [#206](https://github.com/Moissanite-Labs/quant/pull/206) |
| `sense` | `silisense` | README + docs: `SiliSense`→`Sense`, `kernels` URLs/PRs, `sense` repo URL | [#21](https://github.com/Moissanite-Labs/sense/pull/21) |
| `stack` | `silistack` | README + Stack Explorer: `SiliStack`→`Stack`, DAG layer labels, all repo URLs, Pages URL, HF release links, collection URL; `silistack` CLI and manifest keys kept | [#15](https://github.com/Moissanite-Labs/stack/pull/15) |
| `train` | `silitrain` | README: `SiliTrain`→`Train`, cross-repo links, clone URL/`cd train` | [#5](https://github.com/Moissanite-Labs/train/pull/5) |
| `vertical` | `sili-vertical` | README + docs index + share card: `Vertical` naming, Pages URL, GitHub tree links; `sili_vertical` package paths kept | [#5](https://github.com/Moissanite-Labs/vertical/pull/5) |

Every branch is named `docs/simplify-naming-and-links`, was checked for an existing
open PR on the same branch first (none existed), and is committed as
`Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.

## Deliberately kept

- **Code identifiers and paths:** `sililoop/`, `sililoop_core.hpp`, `silisense/*.py`,
  `silitrain/`, `silistack` CLI, `siliquant/` package, `silqing_arena.hpp`,
  `sili_vertical/`, `siligemma_bench_sm86`, `SilikernelsV2ActQ22`,
  `SiliGemmaArenaLayout`, `SiliSenseValueError`, `siliquant-hf-v1` format name.
- **Functional data:** `stack_manifest.json` keys, `data-repo` attributes, internal
  anchor ids (`#silistack`, `#r-silquant`), asset file names (`siliquant.css`,
  `og-siliquant.png`, PDFs), and pinned receipt JSONs.
- **Historical/legal material:** `NOTICE_UPSTREAM_LICENSE.txt`, archived result
  pages, study directories, and nested `runtimes/siliqwen/` documentation.

## Verification

- Post-edit audit over all 12 modified `README.md` files: **0** stale
  `Moissanite-Labs/sili*` or `transverse-interp` URLs, **0** residual `Sili*` display
  brands, **0** pre-rename HF ids, **0** unknown `ahrazzle/...` HF links. Every HF link
  is either a live renamed `-mlabs` slug or one of the six live collection slugs.
- Collection remap confirmed by HTTP redirect: `siliquant-flagships-…` →
  `best-in-class-custom-stack-…`; `siliquant-stratified-lattice-quantized-llms-…` →
  `best-in-class-standard-stack-…`; `ahrazzle/Silqing(-2.0)` → the Inkling-2-Mini
  v1/v2 `-mlabs` repos.
- No new `/home/` paths, secrets or weights were added; no binary files changed.
  Lines touched in `gemma/docs/*` and `quant/docs/hub.html` keep pre-existing
  research track identifiers (`Track S184`, `AUDIT-*`) that were already public.
- Hygiene checks: `kernels` `make verify-readme-figures` **PASS** (181 figures);
  `sense` `make audit-hygiene` **PASS**; `stack` `make test-site` **PASS** (27 checks);
  `.github` `scripts/check_site.py` **PASS** (6 pages). `holosphere`
  `make audit-hygiene` was attempted but its suite imports `torch`, which is not
  installed in this environment; the failure is environmental, not caused by this diff.

## Skipped

| Repo | Reason |
| --- | --- |
| `hone` | `docs/PREREGISTRATION.md` is byte-sealed (`docs/SEALS.json` + `tools/verify_seal.py`, full file covered); editing would break the seal. Its README is clean. |
| `interp` | Owned by `W18-P5B`; not touched. |
| `exo` | Large fork, irrelevant. |
| `qwen`, `tok` (+ 89 other archived repos) | Archived. |
| 6 private repos (`pc-wsc`, `siliconcordat-site`, `hillclimb`, `mlx`, `[REDACTED_SECRET:private_org_ref]`, `[REDACTED_SECRET:private_org_ref]`) | Not public. |
| 27 audited public repos | No stale README/docs references (MDE, abios, ethos, excalibur, exo-cli, exo-desktop, exo-os, exo-site, exo-tui, exofab, exoframe, exorien, exyber, heedle, holoemit, ml-os, nullmodem, scry, siliconcordat, spliceware, synbios, synmerit, tokenpage, warp-drive, weft, weft-eido, weft-loom). |
