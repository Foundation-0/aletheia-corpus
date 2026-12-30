# Publish Hugging Face Dataset Update v2: `ahrazzle/quantum-error-detection-certificates`

## Authorization (EXECUTE AUTONOMOUSLY)
**PI ALREADY PRE-APPROVED PUBLIC HUGGING FACE PUBLISHING — EXECUTE AUTONOMOUSLY WITHOUT WAITING FOR FURTHER CONFIRMATION.**

## Goal
Update the existing public Hugging Face dataset `https://huggingface.co/datasets/ahrazzle/quantum-error-detection-certificates` to **v2**, preserving ALL existing v1 distance-2 quantum error-detection certificates untouched at root while adding the independently audited, hardened **23-certificate higher-distance ($d \ge 3$) QEC exact LP Farkas & Terwilliger-SDP exclusion suite** (live on `https://github.com/Foundation-0/math0/pull/509`, commit `55cb41b855d23af0c30338d5c253f6edb6235f03`, directory `studies/qec-higher-distance-exact-sdp/`).

Staging directory (MUST stay inside `$HOME/hf-releases/` — DO NOT delete `$HOME/hf-releases/quantum-error-detection-certificates` after upload!):
`STAGE_HF=[REDACTED_SECRET:unix_home_path]/hf-releases/quantum-error-detection-certificates`

Temporary source clone (NEVER `/tmp` — DELETE after copying!):
`TMP_CLONE=[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0-qec-hd-for-hf`

Receipt output path:
`RECEIPT=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HF_QEC_V2_PUBLISH_RECEIPT.md`

Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.

## Mandatory Skills to Read First
Read these three skill files before making edits or uploading:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

Note: Use the `hf` CLI (or `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` if invoking `huggingface_hub`; NEVER `/usr/bin/python3` for `huggingface_hub`).

## Step-by-Step Execution
1. **Fetch Audited Source Snapshot from Live `Foundation-0/math0#509`:**
   - Shallow-clone `Foundation-0/math0` branch `feat/qec-higher-distance-exact-sdp` into `$TMP_CLONE`, verify `HEAD == 55cb41b855d23af0c30338d5c253f6edb6235f03`.
   - Verify `studies/qec-higher-distance-exact-sdp/` passes `sha256sum -c SHA256SUMS`, `python3 -I -B verify_qec_higher_distance.py`, and `python3 -I -B independent_audit_qec_hd.py`.
2. **Stage v2 Layout in `$STAGE_HF` (Preserve v1 Completely!):**
   - First inspect `$STAGE_HF` (and confirm existing v1 files/hashes match the current live HF repo `ahrazzle/quantum-error-detection-certificates` so we don't clobber or accidentally lose any v1 file!).
   - Copy the 62 verified files of `studies/qec-higher-distance-exact-sdp/` into `$STAGE_HF/higher_distance_exact_sdp/`.
   - Remove `$TMP_CLONE` immediately after copying and verifying.
   - Verify inside `$STAGE_HF/higher_distance_exact_sdp/`:
     - `sha256sum -c SHA256SUMS` (`61/61` OK)
     - `python3 -I -B verify_qec_higher_distance.py` (`23/23` PASS, `23 N0 / 0 N1 / 0 N2`)
     - `python3 -I -B independent_audit_qec_hd.py` (PASS)
     - `python3 -I -B mutate_qec_higher_distance.py` (`302/302` killed)
     - `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout, `0` stderr.
   - Also verify existing v1 scripts in `$STAGE_HF/` still pass cleanly!
   - Add a companion `higher_distance_summary.jsonl` (or update `certificates_summary.jsonl` carefully while preserving every v1 schema field — check whether HF dataset viewer reads `certificates_summary.jsonl`! If the schemas differ between v1 and v2, keep `certificates_summary.jsonl` schema-clean or add a uniform `suite` column cleanly without breaking HF parquet viewer; best practice is to keep v1 `certificates_summary.jsonl` intact and add `higher_distance_exact_sdp/higher_distance_summary.jsonl` or match exact columns!).
   - Regenerate root `$STAGE_HF/SHA256SUMS` cleanly covering the full v2 tree (sorted, `LC_ALL=C`, excluding `SHA256SUMS` itself and any `.cache` / `.git` dirs) and verify `sha256sum -c SHA256SUMS` exits `0`.
3. **Update HF Dataset Card (`$STAGE_HF/README.md`) & Gate Strictly (`apros 0/0` + Zero Leaks):**
   - Preserve valid YAML frontmatter (license, tags, pretty_name, size_categories, task_categories, etc.).
   - Document both suites clearly in Raz's voice (`apros` compliant):
     - Suite 1 (v1): distance-2 quantum error-detection exact certificates (`Foundation-0/math0#505/#506` as cited in v1).
     - Suite 2 (v2): `higher_distance_exact_sdp/` — 23 exact-rational higher-distance ($d \ge 3$) QEC nonexistence certificates (`20` LP Farkas + `3` Terwilliger SDP, `23 N0 / 0 N1 / 0 N2`), `302/302` mutation kills, `35/35` adversarial probes rejected, zero-shared-code `independent_audit_qec_hd.py`, `3x R4` verified, linked to `https://github.com/Foundation-0/math0/pull/509` (`55cb41b8`). Include honest scope notes (`((7,3,3))_2`, `((9,13,3))_2`, `((11,7,4))_2` LP-feasible controls with inconclusive SDP scans; exact prior-art attribution including Angles Munne & Huber `arXiv:2603.19901`).
   - Run `verify_apros_gate.py --dupes --strict` on the markdown body of `$STAGE_HF/README.md` (strip YAML frontmatter when passing to `verify_apros_gate.py` if needed, or test both) -> MUST pass **`0 failures, 0 warnings`**!
   - Run leak scan across `$STAGE_HF`: **0** `/home/<user>` host paths, **0** em dashes (`—`), **0** en dashes (`–`), **0** `@`-mentions, **0** internal IDs (`ASTRA-*`, `OPUS-*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `Track S*`), **0** model/vendor/CLI names, **0** secrets, `WEIGHTS=0`, **0** `__pycache__`/`*.pyc`.
4. **Upload to Public Hugging Face & Live-Verify:**
   - Upload `$STAGE_HF` to `ahrazzle/quantum-error-detection-certificates` (`--repo-type dataset`) via `hf upload` (with a clean commit message, e.g., `"v2: add audited 23-certificate higher-distance QEC LP/Terwilliger-SDP exclusion suite (math0 PR #509)"`).
   - Record the exact live HF commit SHA and dataset URL (`https://huggingface.co/datasets/ahrazzle/quantum-error-detection-certificates`).
   - Re-fetch the live `README.md` and `SHA256SUMS` from Hugging Face (using `hf download` into a temporary dir under `$HOME/.cache/pr_stage/hf-qec-v2-livecheck/`), verify:
     - Live `README.md` body passes `verify_apros_gate.py --dupes --strict` **`0/0`** and `0` leaks!
     - Live `higher_distance_exact_sdp/verify_qec_higher_distance.py` + `SHA256SUMS` match staged hashes!
   - Delete `$HOME/.cache/pr_stage/hf-qec-v2-livecheck/` (KEEP `$STAGE_HF`!).
5. **Write `$RECEIPT`:**
   - Include live HF URL, live commit SHA, total file count & size, v1 + v2 verification receipts, staged & live `apros 0/0` receipts, `0` leaks table, and cleanup confirmation.
