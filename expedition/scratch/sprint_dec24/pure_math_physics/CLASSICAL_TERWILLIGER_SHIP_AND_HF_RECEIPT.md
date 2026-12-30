# Classical Codes Terwilliger SDP: Ship and HF Receipt

Date: 2026-12-30. Artifact: exact-rational Terwilliger SDP certificates for 101 classical code bounds.

## GitHub PR

- URL: https://github.com/Foundation-0/quotient-lp-bounds/pull/53
- Branch: `feat/classical-codes-terwilliger-sdp`
- HEAD SHA: `a998ebff4e67577aaf7e9ab5c2cc2fa8d3283a5d`
- State: OPEN
- Title: "Exact-rational Terwilliger SDP certificates for 101 classical code bounds"
- Fresh-clone verification (completed earlier): clean clone, `apros --dupes --strict` 0/0, 0 leaks, staging dirs deleted.
- Live PR body re-checked this session: `apros --dupes --strict` 0 failures / 0 warnings, 0 leaks (no host paths, internal IDs, em/en dashes, or @-mentions), ends with `Posted via an automated research workflow on behalf of ahrazzle.`

## Hugging Face Dataset (published this session)

- URL: https://huggingface.co/datasets/ahrazzle/classical-codes-terwilliger-certificates
- Live commit SHA: `97677ef947424a60cca7f7078de1294ecc15b4ca`
- Visibility: `private: False` (confirmed via `hf datasets info`)
- License: Apache-2.0, matches `Foundation-0/quotient-lp-bounds` root license (`apache-2.0`)
- Files uploaded: 118 (119 siblings on Hub including `.gitattributes`)
- Auth identity: `ahrazzle` (orgs: M-Labs)

## Checksum Verification

Staging directory `$HOME/hf-releases/classical-codes-terwilliger-certificates/` (kept intact per SOP-13):

- Root `SHA256SUMS`: 117/117 OK
- Inner `classical-codes-terwilliger-sdp/SHA256SUMS`: 114/114 OK

Live re-download into `$HOME/.cache/pr_stage/hf_recheck_classical_terwilliger/`:

- Root `SHA256SUMS`: 117/117 OK, 0 failures
- Inner `SHA256SUMS`: 114/114 OK, 0 failures
- Live `README.md` and all inner markdowns: `apros --dupes --strict` 0 failures / 0 warnings on all 4 markdown files
- Leak scan on live copy: 0 hits (no `/home/` paths, no `ASTRA-*`/`OPUS-*`/`LPI-*`/`SOP-*`/`CS-*`/`EXP-` IDs, no em/en dashes, no @-mentions)
- Recheck directory deleted after verification; staging directory left intact.

## Pre-Upload Gates (staging, this session)

- `apros --dupes --strict` on root `README.md` and all 3 inner markdowns: 0 failures / 0 warnings each
- Leak scan: 0 hits across md/py/json/txt
- Root `README.md` links PR #53 at commit `a998ebff...` accurately; LICENSE is Apache-2.0 verbatim

## Tracker Comment (SOP-15)

- Open breakthrough tracker issue found: issue #13 "[Breakthrough Tracker] Active Exact-Q Quotient-LP, Delsarte, & Time-Cut Duality Milestones"
- Comment posted: https://github.com/Foundation-0/quotient-lp-bounds/issues/13#issuecomment-8233077583
- Records PR #53 (`a998ebff`) and the live HF dataset URL; ends with `Posted via an automated research workflow on behalf of ahrazzle.`
- Live re-fetched comment: byte-identical to staged file (modulo trailing newline), `apros --dupes --strict` 0/0, leak scan 0 hits

## Notes

- Pre-existing `.gguf` files exist under `~/Projects/expedition/publish/mcproof-hardening/` from an unrelated project; not touched by this task.
- The HF dataset README declares tag N0 (no novelty claimed) and discloses the December 2026 Zenodo release (DOI 10.5281/zenodo.25627414) reporting lower ceilings for four strengthened nonbinary floors.
