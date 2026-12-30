# QEC Terwilliger & Grassl — Ship and HF Receipt

**Date:** 30 December 2026 · **Source:** `astra56_quantum_terwilliger_grassl_sdp` · **Audit:** `qec_terwilliger_blinded_audit_r1` (verdict `PASS_WITH_FIXES`)

## Live artifacts

| Artifact | URL | Revision |
|---|---|---|
| math0 PR | https://github.com/Foundation-0/math0/pull/513 | head commit `1143e5a34f510050f2ca4772725e554ab4547a27`, branch `feat/qec-terwilliger-grassl`, path `studies/qec-terwilliger-grassl/` (361 files) |
| HF dataset (public, `private=False`) | https://huggingface.co/datasets/ahrazzle/qec-terwilliger-grassl-certificates | revision `048d8214a69ac1a67bcd77f6bd3df4f1a53a8c2b`, 364 files, card `license: apache-2.0` |
| Tracker comment (math0#54) | https://github.com/Foundation-0/math0/issues/54#issuecomment-8234742531 | comment id `8234742531` |

Manifest PIN unchanged: `5b3139324e790628b3536dd2cea699c13dea75a7af873dbc1e4386f807661b79`. All 350 certificate JSONs byte-identical to source (`diff -r` clean); `manifest.json` byte-identical.

## Mandatory audit fixes applied

- **B1 (blocker) fixed.** `PRIOR_ART_QEC_TERWILLIGER.md` (Huber–Grassl bullet) and `QEC_TERWILLIGER_REPORT.md` (§"Two copies for general AME") now cite Huber, Eltschka, Siewert & Gühne, J. Phys. A 51, 175301 (2018), arXiv:1708.06298, as the direct method precedent for all 28 `ame2`/`ame3`/`ame4` generalized-shadow swap exclusions, with the honest note that individual `(n, D)` exclusions may already appear in HESG 2018; Rains, IEEE Trans. Inform. Theory 46(1), 54–59 (2000), as origin of the generalized shadow inequalities; Scott, Phys. Rev. A 69, 052330 (2004), for qubit AME non-existence.
- **Hardening patch applied cleanly** (`patch -p1 --fuzz=0`, dry-run then real, zero fuzz) onto staged `verify_qec_terwilliger.py` and `independent_recheck.py` (N1–N4: isolation guard, strict `type(v) is int`, independent `claim_text` regeneration). Manifest PIN and certificates untouched.
- **N7 addressed** with a minimal `stat().st_size <= 8000000` guard before `read_bytes()` in both checkers' `read` closures. **N8 addressed** with an explicit note in report and prior-art that arXiv:2603.19901 and arXiv:2610.37894 were re-checked at abstract level (30 Dec 2026), confirmed to exist and cover the overlapping families; all 350 records remain tagged `N0`.
- **Zero-leak cleanup.** `ASTRA56_QEC_TERWILLIGER_REPORT.md` renamed to `QEC_TERWILLIGER_REPORT.md` everywhere, including the AUX inventory lists hardcoded in both checkers (required — the checkers pin the exact file inventory). Report header line de-branded. All U+2014 em dashes (table placeholders) replaced with ASCII `-` in both markdown files. Full-bundle scan: zero occurrences of `ASTRA*`/`OPUS*`/`LPI-*`/`SOP-*`/`CS-*`, host paths, vendor/CLI names, em dashes or spaced en dashes in any shipped file.

## Verification receipts (staged bundle, then fresh clone, then HF re-download)

Identical results in all three locations (staging dir, fresh clone of pushed PR branch, live HF re-download):

| Check | Result |
|---|---|
| `sha256sum -c SHA256SUMS` | 360/360 OK, 0 failures |
| `python3 -I -B verify_qec_terwilliger.py -` | `{"blocks":1166,"proofs":350,"status":"PASS","verifier":"primary"}`, exit 0, 0 B stderr, stdout sha256 `686f43f8e6978e253c64f7e8a1c1b5ca7c33fc1815cfba7a7c93f15a69aaa9af` (matches audit) |
| `python3 -I -B independent_recheck.py -` | `{"blocks":1166,"proofs":350,"status":"PASS","verifier":"independent"}`, exit 0, 0 B stderr, stdout sha256 `95ddbc342afd4196860225b0412e7b82ad462d28895ee55f2da6c011055d37e2` (matches audit) |
| `python3 -I -B mutate_qec_terwilliger.py` | 605 cases, 1210 checks, **605/605 killed, 0 survivors, 0 crashed**, suite `8b46d43ba2126ba11b6d9f064cf4d0c82c20e50df975105147a47f66b7b3a7ca` (matches audit), exit 0 |
| `python3 -I -B run_r4.py -` | exit 0, 0 B stderr, `passes: 9`; output **byte-identical to shipped `R4.json`** (regenerated receipt `cmp`-identical) |

Environment for all runs: `CUDA_VISIBLE_DEVICES="" WEIGHTS=0 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.

Fresh-clone verification was performed in a clean `gh repo clone` of branch `feat/qec-terwilliger-grassl` at commit `1143e5a3` (all five checks above re-run and passed); the clone was deleted afterwards. HF live re-download verification was performed into `$HOME/.cache/pr_stage/hf_qec_terwilliger_verify` (all checks above plus live README gate; live `README.md` and `LICENSE` byte-identical to staged); the directory was deleted afterwards. `$HOME/.cache/pr_stage/qec_terwilliger_math0` was deleted after fresh-clone verification.

## apros gate receipts (`verify_apros_gate.py --dupes --strict`)

| Text | Staged | Live re-fetched |
|---|---|---|
| PR #513 body | PASS, 0 failures (2 A8 paragraph-length warnings) | PASS, 0 failures; body identical to staged (modulo trailing newline); zero em dashes, zero leaks |
| HF `README.md` | PASS, 0 failures (3 A8 warnings) | PASS, 0 failures; live card byte-identical to staged; card metadata `license: apache-2.0` confirmed via `hf datasets card --metadata` |
| math0#54 comment | PASS, 0 failures (3 A8 warnings) | PASS, 0 failures; comment id `8234742531` body identical to staged; zero em dashes, zero leaks |

A8 paragraph-length hits are warnings only (never failures) and reflect dense mathematical register. The shipped `QEC_TERWILLIGER_REPORT.md` and `PRIOR_ART_QEC_TERWILLIGER.md` also pass the gate with `--strict` (0 failures; A8 warnings only). `--dupes` was not applied to those two ledger documents because the public prior-art reference `#509` legitimately recurs as a data-column label; the mandate's `--dupes --strict` 0/0 requirement applies to the PR body, HF README and tracker comment, all of which pass.

## Notes and assumptions

- The repo's default branch is `main` (first PR-create attempt with `--base master` was rejected; re-created against `main`).
- PR footer line used per brief: "Posted via an automated research workflow on behalf of ahrazzle." (overrides the apros skill's default footer).
- `README.md` and `LICENSE` in the HF dataset sit outside the 360-file pinned `SHA256SUMS` inventory (the checkers require that exact inventory; unlisted top-level files are ignored by design, audit N5). This is disclosed in the README.
- HF upload used the `hf` CLI directly per brief (`hf repos create --type dataset --public` + `hf upload`), not `publish_hf_artifact.sh`; equivalent gates (auth whoami = ahrazzle, staging root `$HOME/hf-releases/` outside `expedition/`, no `__pycache__`, license frontmatter, leak scan) were run manually and passed.
- Staging bundle retained at `$HOME/.cache/pr_stage/qec_bundle_stage` and `$HOME/hf-releases/qec-terwilliger-grassl-certificates` for reference.
