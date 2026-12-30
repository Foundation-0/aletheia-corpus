# HF Ship Receipt: ahrazzle/grothendieck-exact-certificates

Date: 2026-12-30 13:06:59 UTC (07:06:59 CST)
Staging dir: `$HOME/hf-releases/grothendieck-exact-certificates/` (outside `expedition/`, per invariant)
Receipt target: this file.

## Live publication

- Live HF URL: https://huggingface.co/datasets/ahrazzle/grothendieck-exact-certificates
- Commit SHA on HF Hub: `e7f27087b81a592f76f97d7984dde66efc5da69b`
- Visibility: public (`private: False` confirmed via `hf datasets info`)
- Auth identity: `hf auth whoami` -> `user=ahrazzle orgs=M-Labs`; `hf` version 2.4.0
- File count: 47 files uploaded (46 entries in top-level `SHA256SUMS` + the top-level `SHA256SUMS` itself). Live repo lists 48 siblings = 47 uploaded + 1 HF-auto-generated `.gitattributes`.
- Total size: 2,558,786 bytes (2.6M). Per dir: `grothendieck_kg3_werner_threshold/` 448K, `grothendieck_kg4_kg8_lower_bounds/` 1.1M, `grothendieck_real910_complex_ceilings/` 1.1M.

## Source PRs (Foundation-0/math0, all OPEN at fetch time; pulled from head commits)

| PR | Branch | Head commit | Source dir | Staged as |
|---|---|---|---|---|
| #502 | `feat/grothendieck-kg-4-to-8-exact-bounds` | `cf5c5997e9d989eb7142a209a27f365d3103d03a` | `studies/grothendieck-kg-4-to-8-exact-bounds` | `grothendieck_kg4_kg8_lower_bounds/` |
| #504 | `feat/grothendieck-real-9-10-complex-radial` | `a7442e9629f8340921ca4c7d2d57e3cc67f7ce11` | `studies/grothendieck-real-9-10-complex-radial` | `grothendieck_real910_complex_ceilings/` |
| #506 | `feat/grothendieck-kg3-werner-threshold` | `902a96c65341ccf30507c5c91e9a1236154f3d15` | `studies/grothendieck-kg3-werner-threshold` | `grothendieck_kg3_werner_threshold/` |

Contents copied verbatim via `git archive` of the exact head commits; per-directory `SHA256SUMS` unchanged from the committed files.

## SHA256SUMS verification counts

Per-directory manifests (run inside each staged dir, `sha256sum -c SHA256SUMS`):
- `grothendieck_kg4_kg8_lower_bounds`: 11/11 OK
- `grothendieck_real910_complex_ceilings`: 20/20 OK
- `grothendieck_kg3_werner_threshold`: 10/10 OK

Top-level manifest (covers all 46 files except itself, including the three per-dir `SHA256SUMS`, `LICENSE`, `README.md`):
- Staged tree: 46/46 OK (re-confirmed after verifier runs; tree byte-identical)
- Live re-fetch (fresh `hf download` to a clean dir): 46/46 OK
- Live top-level `SHA256SUMS` file sha256 `3007ea81468572ceae98c7a7007c8b901ead6f7222b4264baffa013b1c362640` == local (byte-identical)

## Primary verifier PASS receipts (staged tree, `python3 -I -B`, pure stdlib)

- PR502 `grothendieck_kg4_kg8_lower_bounds/verify_grothendieck.py`: exit 0. Certified K_G(4)>1.506178283344, K_G(5)>1.552402662600, K_G(6)>1.586313126012, K_G(7)>1.611161921979, K_G(8)>1.630132150095. "Mutations 76/76 rejected, 0 survived."
- PR504 `grothendieck_real910_complex_ceilings/verify_complex_grothendieck.py`: exit 0. "PASS 11 certificates, exact rational arithmetic." real 9 >1.645078777822548, real 10 >1.657152619501032, complex 2..6 lower bounds + single-radial ceilings, global K_G^C>1.355846325973233 and K_G^R>1.696629879162431.
- PR506 `grothendieck_kg3_werner_threshold/verify_kg3_werner.py`: exit 0. Output ends "VERIFIED". v_c lower bound 0.691985551485010; claimed v_cert 13839711/20000000; K_G(3) <= 20000000/13839711 < 1.445116881414649. Certificate gzip sha256 `b46cc5d6...ccd356` matches manifest.

All three verifiers are read-only (no file-write operations); the staged tree hash set was unchanged after the runs (47 files, no `__pycache__`/`.pyc` because of `-B`).

## apros external-writing gate (`verify_apros_gate.py --dupes --strict`)

- Local `README.md`: PASS, 0 failures / 0 warnings, exit 0.
- Re-fetched live `README.md` (from HF): PASS, 0 failures / 0 warnings, exit 0.
- Live `README.md` sha256 `607c675434b2449774e94222b06836502eeaffacf3f6330c9e5c9a5e2953c429` == local (byte-identical).

## Zero-leak confirmation (full staged tree, text files)

0 hits for every pattern: `/home/` host paths; internal IDs `Track S*`, `EXP-`, `KG-`, `SOP-`, `CS-<digit>`, `LPI-`, `AUDIT-`, `OPUS-`, `ASTRA-`, `W18-`, `W19-`, `EXP-Q`; 4-digit `#NNNN` refs; secrets (`api_key`/`secret`/`password`/`hf_...`/`ghp_...`/private keys); vendor/CLI/model names (claude/openai/gpt-/anthropic/cursor/copilot/codex/sonnet); `__pycache__`/`.pyc`.

## License

Apache License 2.0, copied verbatim from `Foundation-0/math0` (repo `licenseInfo` = Apache-2.0). `LICENSE` sha256 `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`. Dataset card YAML frontmatter declares `license: apache-2.0`.

## Cleanup

- `$HOME/.cache/pr_stage/hf_grothendieck_src/` (temporary PR clones): deleted, confirmed absent.
- `$HOME/.cache/hf_live_verify_grothendieck/` (live re-fetch verify dir): deleted, confirmed absent.
- No weights or large artifacts were placed inside `$HOME/Projects/expedition/`.

## Discrepancies vs. the brief (flagged for the record)

1. License: the brief guessed "MIT / CC-BY-4.0"; `Foundation-0/math0` is actually Apache-2.0. Apache-2.0 was used (verified via GitHub API).
2. Prior-art citations: the brief cited "Hirsch et al. 2017, Designolle et al. 2023/2024". Neither appears anywhere in the committed files (grep-confirmed). The dataset card uses only citations verbatim from the committed `PRIOR_ART_KG3.md` / `REPORT.md`: Acín-Gisin-Toner (arXiv:quant-ph/0606138), Krivine (1977, 1979), Porto-Designolle-Quintino (arXiv:2612.28059), Heilman-Jones-Malavolta (arXiv:2609.25462), Friedland-Lim-Zhang (arXiv:1711.10595), Bene-Vértesi, Marseille Team Maths, Guo-Fang-Lu (arXiv:2609.07000), Saha et al. (arXiv:2608.11158). No citation was invented.
3. PR506 bound decimal: the brief wrote `K_G(3) < 1.4451168815`; the committed verifier/README state `< 1.445116881414649` (primary) and `< 1.4451166451` (independent, also the PR title). The card uses the exact committed values.
4. All three source PRs are OPEN (not merged); contents were taken from the head commits listed above, not from `main`.
