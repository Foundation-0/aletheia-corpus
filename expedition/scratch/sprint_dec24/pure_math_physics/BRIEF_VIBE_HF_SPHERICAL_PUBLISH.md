# Hugging Face Dataset Publish Brief: `ahrazzle/spherical-codes-exact-certificates`

**AUTHORIZATION:** PI ALREADY PRE-APPROVED PUBLIC HUGGING FACE PUBLISHING WITHOUT WAITING FOR CONFIRMATION — EXECUTE AUTONOMOUSLY FROM START TO FINISH!

Publish the audited, verified exact-rational 3-point Bachoc-Vallentin SDP spherical-code certificate and infinite-degree Delsarte LP obstruction dataset (paired with live PR `https://github.com/Foundation-0/quotient-lp-bounds/pull/52`, commit `8a6970252fce62cd122ed7bcfdbbbf0882359768`) to public Hugging Face at:
**`https://huggingface.co/datasets/ahrazzle/spherical-codes-exact-certificates`**

## 1. Mandatory Skills to Read First
Read these three skill files BEFORE drafting the dataset card or uploading:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## 2. Paths & Source
- **Authoritative source:** Clone `https://github.com/Foundation-0/quotient-lp-bounds.git` branch `feat/spherical-codes-exact-3pt-sdp` (verify commit `8a6970252fce62cd122ed7bcfdbbbf0882359768`) into a temporary clone under `$HOME/.cache/pr_stage/hf-spherical-src/`, copy `studies/spherical-codes-exact-3pt-sdp/` cleanly into the staging directory, and delete the temporary git clone afterward.
- **Persistent HF staging directory (KEEP on disk per SOP-13 — NEVER delete!):**
  `$HOME/hf-releases/spherical-codes-exact-certificates/`
- **Target HF repo:** `ahrazzle/spherical-codes-exact-certificates` (`repo_type="dataset"`, public, `license: apache-2.0`)
- **Receipt output file:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HF_SPHERICAL_PUBLISH_RECEIPT.md`

## 3. Dataset Package Requirements
1. **Contents in `$HOME/hf-releases/spherical-codes-exact-certificates/`:**
   - All verified study files from `studies/spherical-codes-exact-3pt-sdp/` (`certificates/*.json` [18], `seeds/*.json` [16], `portfolio.json`, `lp_obstructions.json`, `charts.json`, `verify_spherical_codes.py`, `mutate_spherical_codes.py`, `check_known_codes.py`, `generate_spherical_codes.py`, `reproduce.py`, `REPORT.md`, `PRIOR_ART_SPHERICAL_CODES.md`, `verification.txt`, `mutation_audit.txt`, `point_checks.txt`, `parity.txt`).
   - Add clean `LICENSE` (Apache-2.0 full text) and Hugging Face dataset card `README.md` with valid HF YAML frontmatter (`license: apache-2.0`, `tags:` e.g. `mathematics`, `spherical-codes`, `semidefinite-programming`, `exact-arithmetic`, `formal-verification`, `optimization`, `pretty_name: Exact-Rational 3-Point SDP Spherical Code Certificates`).
   - Keep `README.md` accurate, dense, and honest per `apros`:
     - Cite live PR `https://github.com/Foundation-0/quotient-lp-bounds/pull/52` (commit `8a6970252fce62cd122ed7bcfdbbbf0882359768`).
     - State exact portfolio counts: **`18` exact-rational certificates (`11x N2_provisional`, `7x N0`, `0x N1`)** + **`11/11` infinite-degree Delsarte LP obstructions**, `0` floats, `0` bare `assert`s, `75/75` mutations killed, `0` known-code violations, `3x R4` byte-identical, plus the full 18-row table (including the 11 `N2_provisional` bounds from $A(4,27/100)\le 12$ through $A(7,12/25)\le 118$ vs all-degree LP $\ge 123$).
     - Explain clearly what `N2_provisional` means (beats all checked primary literature and proven strictly below all-degree Delsarte pair LP via exact-rational obstruction measures, subject to revision if unpublished numerical 3-point tables exist).
     - Note: DO NOT overwrite `verify_spherical_codes.py` behavior — check whether `verify_spherical_codes.py --seal` checks `SHA256SUMS` against all files or ignores `LICENSE`! If `verify_spherical_codes.py` checks strict file-set equality against `SHA256SUMS`, make sure `SHA256SUMS` is regenerated for the final HF staging directory (`LC_ALL=C sort`, including `README.md` and `LICENSE`, excluding `SHA256SUMS` itself) AND confirm BOTH `sha256sum -c SHA256SUMS` AND `verify_spherical_codes.py --seal` exit `0`! (If `verify_spherical_codes.py --seal` checks an explicit whitelist that doesn't include `LICENSE`, check its code first — keep `verify_spherical_codes.py` passing `3x R4` AND `--seal` cleanly!)
2. **Strict `apros` & Zero-Leak Gates:**
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md` (body after YAML frontmatter if needed — verify how `apros` checks HF cards, matching `ahrazzle/quantum-error-detection-certificates` and `ahrazzle/frustrated-quantum-magnet-certificates`!), `REPORT.md`, and `PRIOR_ART_SPHERICAL_CODES.md` -> **`0/0` findings**!
   - Zero internal IDs (`ASTRA`, `LPI-`, `SOP-`, `EXP-Q`, `CS-[0-9]`, `AUDIT-`, `KG-`, `Track S*`), zero host paths (`/home/`), zero model/vendor/CLI names, zero em/en dashes, zero `@`-mentions, zero secrets, `WEIGHTS=0`.
   - Run **3x R4 parity** (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_spherical_codes.py`, `mutate_spherical_codes.py`, and `check_known_codes.py` inside `$HOME/hf-releases/spherical-codes-exact-certificates/`: all 9 runs exit `0`, `0` stderr, byte-identical stdout!
3. **Upload & Live Post-Upload Verification:**
   - Use `hf` CLI or `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`huggingface_hub.HfApi`) — NEVER `/usr/bin/python3` for `huggingface_hub`!
   - Create public dataset repo `ahrazzle/spherical-codes-exact-certificates` (if not existing) and upload the clean staging folder (`upload_folder` or `hf upload`).
   - **Live verification:** Download/verify `SHA256SUMS` and `README.md` directly from the live Hugging Face commit (`hf download` into `$HOME/.cache/pr_stage/hf-spherical-live-verify/`), verify **`sha256sum -c SHA256SUMS` 100% OK on the live downloaded snapshot**, run `apros --dupes --strict` `0/0` on the live re-fetched `README.md`, confirm public visibility (`private == false`), and delete ONLY the temporary `$HOME/.cache/pr_stage/hf-spherical-*` folders (KEEP `$HOME/hf-releases/spherical-codes-exact-certificates/` intact!).
4. **Write Concise Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HF_SPHERICAL_PUBLISH_RECEIPT.md` (<= 55 lines) recording: live HF URL, commit SHA, public status, Apache-2.0 license, file count, total bytes, linked PR `Foundation-0/quotient-lp-bounds#52` (`8a697025`), `SHA256SUMS` live pass count, `3x R4` & `75/75` mutation confirmation, `apros 0/0` staged + live, `0` leaks, staging path preserved.
