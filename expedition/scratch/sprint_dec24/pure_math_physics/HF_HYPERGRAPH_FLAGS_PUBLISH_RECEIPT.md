# HF publish receipt: hypergraph Turan & K4 Ramsey flag algebra certificates

Date: 30 December 2026. Environment for all verification runs: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.

## Live dataset

- URL: https://huggingface.co/datasets/ahrazzle/hypergraph-flag-algebra-certificates
- Repo: `ahrazzle/hypergraph-flag-algebra-certificates` (type: dataset)
- `private: False` (confirmed live via `hf datasets info`)
- Live commit SHA: `4acfeafa83a3ae575d7d13766de4b3355892e80e`
- Commit message: `v1: publish audited 16-certificate hypergraph Turan and K4 Ramsey flag algebra suite (math0 PR #510)`
- Live file count: 37 (36 uploaded files plus the Hub-auto-generated `.gitattributes`)
- Live size: 1,657,242 bytes (staged tree: 36 files, 1,654,738 bytes)
- Auth identity: `hf auth whoami` -> `user=ahrazzle orgs=M-Labs`

## Source verification

- Cloned `Foundation-0/math0` branch `feat/hypergraph-turan-ramsey-flags` into `$HOME/.cache/pr_stage/hf_hypergraph_flags_src/`.
- `git rev-parse HEAD` = `4da3ec5cf87277baa7c3b25276c38328fd66c370`, exact match to the verified HEAD SHA.
- Source directory `studies/hypergraph-turan-ramsey-flags/`: 32 files, 1,626,128 bytes; inner `sha256sum -c SHA256SUMS` exit 0, 31/31 OK before staging.
- Upstream PR: https://github.com/Foundation-0/math0/pull/510

## Staging

- Staging root (kept post-upload per SOP-13): `$HOME/hf-releases/hypergraph-flag-algebra-certificates/`
- `hypergraph_turan_ramsey_flags/`: the 32 source files copied byte-identical; inner `SHA256SUMS` intact, `sha256sum -c SHA256SUMS` exit 0, 31/31 OK (staged and live).
- `certificates_summary.jsonl`: 16 rows (one per certificate) with certificate_id, problem_family, title, sense, bound_exact, bound_decimal, sharp, unlabeled_classes, labelled_instances, psd_blocks, positive_pivots, zero_pivots, novelty, file. Cross-checked totals: 6,584 unlabeled classes, 4,615,193 labelled instances, 122 PSD blocks, 3,191 positive / 42 zero pivots, 6 sharp, 16x N0.
- `README.md`: dataset card with YAML frontmatter (`license: apache-2.0`, `dataset_info` pointing at `certificates_summary.jsonl` with full feature schema, 16-example split), source/commit/PR link, contents, headline counts, 16-row certificate table, reproduction commands, honest novelty accounting.
- `LICENSE`: Apache License 2.0 copied from the math0 repo root.
- Root `SHA256SUMS`: 35 entries, generated with `LC_ALL=C sort`, excluding only root `SHA256SUMS`, `.git`, `.cache`, `__pycache__`. `sha256sum -c SHA256SUMS` exit 0, 35/35 OK (staged and live).

## License deviation (flagged)

The task text said "MIT/CC-BY-4.0 license matching Foundation-0/math0", but the actual upstream `LICENSE` in Foundation-0/math0 is Apache License 2.0. Per SOP-13 fail-closed license inheritance, the dataset card declares `license: apache-2.0` and ships the upstream `LICENSE` verbatim. No MIT or CC-BY-4.0 relicensing was applied.

## Pre-upload verification battery (staged tree)

- `verify_hypergraph_flags.py` (`-I -B`): rc=0, 0 stderr bytes, 16/16 PASS, `all_pass: true`, `python_floats_used: false`, 6,584 models, 122 blocks, 6 sharp.
- `independent_recheck.py` (`-I -B -W error`): rc=0, 0 stderr bytes, 16/16 PASS, `all_pass: true`.
- `independent_audit_hypergraph_flags.py` (`-I -B`): rc=0, 0 stderr bytes, 16/16 PASS, 6,584 models, 4,615,193 labelled, 122 blocks.
- `adversarial_probe_hypergraph_flags.py` (`-I -B`): rc=0, 0 stderr bytes, total 90, caught 90, escape 0, crash 0 (90/90).
- 3x R4 on `verify_hypergraph_flags.py`: modes `-I -B`, `-I -O -B`, `-I -B -W error`, all rc=0, 0 stderr, byte-identical stdout sha256 `b12626c3eeac0938e31914f207492663706984fc1e28cd727c6d38afbe88d77c` (matches the math0 ship receipt).
- 3x R4 on `independent_audit_hypergraph_flags.py`: all 3 modes rc=0, 0 stderr, byte-identical stdout sha256 `7ce7397aaedac8a00d361b8224e1919e8ebf66a1c3207f1f0c049b0f97b829a0` (matches the ship receipt).
- Post-battery re-check: root `sha256sum -c SHA256SUMS` exit 0; inner exit 0 (31/31); 0 `__pycache__`, 0 `.pyc`.

## apros gate (SOP-24)

- Staged root `README.md` body (YAML frontmatter stripped), `python3 -I -B verify_apros_gate.py --dupes --strict`: PASS, 0 failures, 0 warnings, exit 0.
- Live `README.md` body (re-downloaded from the Hub, frontmatter stripped), same command: PASS, 0 failures, 0 warnings, exit 0.

## Zero-leak scan (staged and live, every file)

| Pattern group | Staged hits | Live hits |
|---|---|---|
| Host paths (`/home/<user>/`, `/Users/<user>/`, `.venvs`) | 0 | 0 |
| Internal IDs (ASTRA-*, OPUS-*, LPI-*, SOP-*, CS-<digit>, EXP-Q*, Track S*, AUDIT-*, W18-*, W19-*) | 0 | 0 |
| Model/vendor/CLI names (claude, opus, anthropic, codex, astra, openai, gemini, neon, carbon, helium, vibe, mistral, hermes, opencode, qwen, deepseek, devin, chatgpt, gpt, sonnet, haiku, copilot, cursor, llama, grok; word-boundary, case-insensitive) | 0 | 0 |
| Em dashes (U+2014) | 0 | 0 |
| Spaced en dashes (U+2013 with spaces) | 0 | 0 |
| @-mentions in prose (md/jsonl/txt) | 0 | 0 |
| `WEIGHTS` token | 0 | 0 |
| `__pycache__` / `.pyc` | 0 | 0 |
| Bare `assert` in committed Python | 0 | 0 |

Notes on two scan categories, both verified benign:

- Unspaced en dashes (U+2013): 42 hits, all inside `hypergraph_turan_ramsey_flags/PRIOR_ART.md`, all in author-name compounds (for example Dvorak-Lidicky) and page ranges (for example 381-389). Gate rule A2 explicitly permits unspaced en dashes in numeric ranges and compound names; the files were kept byte-identical so the required inner `SHA256SUMS` 31/31 check passes. Em dashes and spaced en dashes are 0.
- `@` characters: 7 hits, all in Python source (`@cache` decorators in `independent_audit_hypergraph_flags.py` and a `@@F@@` mutation sentinel in `mutate_hypergraph_flags.py`). These are code tokens, not @-mentions in prose; prose @-mentions are 0.

## Live post-upload verification

- Live metadata via `hf datasets info`: `private: False`, sha `4acfeafa83a3ae575d7d13766de4b3355892e80e`, 37 siblings.
- Downloaded the live repo to `$HOME/.cache/pr_stage/hf_hypergraph_flags_live/`; `diff -r` against the staging tree (excluding `.gitattributes` and the download `.cache`) reported no differences: live files are byte-identical to the staged files.
- Live root `sha256sum -c SHA256SUMS`: exit 0, 35/35 OK. Live inner `sha256sum -c SHA256SUMS`: exit 0, 31/31 OK.
- Live `README.md` body apros gate `--dupes --strict`: PASS, 0 failures, 0 warnings.
- Live leak scan over all files: 0 hits in every category listed above.
- Live `verify_hypergraph_flags.py` (`-I -B`): rc=0, 0 stderr, 16/16 PASS, `all_pass: true`, `python_floats_used: false`, stdout sha256 `b12626c3eeac0938e31914f207492663706984fc1e28cd727c6d38afbe88d77c` (identical to staged).
- Live `independent_audit_hypergraph_flags.py` (`-I -B`): rc=0, 0 stderr, 16/16 PASS, 6,584 models, 4,615,193 labelled, stdout sha256 `7ce7397aaedac8a00d361b8224e1919e8ebf66a1c3207f1f0c049b0f97b829a0` (identical to staged).

## Cleanup confirmation

- `$HOME/.cache/pr_stage/hf_hypergraph_flags_src/` (source clone): deleted, verified absent.
- `$HOME/.cache/pr_stage/hf_hypergraph_flags_live/` (live download): deleted, verified absent.
- Temporary scratch outputs under `/tmp`: deleted.
- `$HOME/hf-releases/hypergraph-flag-algebra-certificates/` (staging root): KEPT, 36 files present, per SOP-13.
- No staging directory was placed in `/tmp`; all working clones lived under `$HOME/.cache/pr_stage/`.
