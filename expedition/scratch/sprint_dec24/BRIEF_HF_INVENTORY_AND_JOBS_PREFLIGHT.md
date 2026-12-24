# Brief: HF HALO Inventory + HF Jobs Preflight (Read-Only)

## Instructions
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md` first (especially `hf jobs`, `hf buckets`, `hf repo`, and auth/delete/visibility commands).
2. Run `hf auth whoami` and check `hf jobs --help` and `hf jobs run --help` (and `hf buckets --help` if available).
3. Using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `huggingface_hub.HfApi()` (do NOT delete or modify anything yet — strictly READ-ONLY inventory!), list ALL repos owned by `ahrazzle` (and any orgs `ahrazzle` belongs to from `whoami()`):
   - `list_models(author=...)`
   - `list_datasets(author=...)`
   - `list_spaces(author=...)`
   - `list_collections(owner=...)` (if supported)
   - Also check `hf buckets ls` or `api.list_buckets()` if supported, and check if `ahrazzle` has any HF Posts/Articles/Blog items via `huggingface_hub` or `https://huggingface.co/api/posts?author=ahrazzle` / `https://huggingface.co/api/users/ahrazzle/overview` (public API only, zero CAPTCHA bypass).
   - Flag EVERY item matching `halo` (case-insensitive) across models, datasets, spaces, collections, buckets, and posts, showing: type, exact repo/slug ID, private/public, created/lastModified, and brief description/title.
4. Check `ls -lh [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalline_context_s1/` and `ls -lh [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/hermitian_weft_s1/` to see exact scripts/manifests ready to package for HF Jobs.
5. Write a concise `<=40L` summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/HF_INVENTORY_AND_JOBS_PREFLIGHT.md` containing:
   - `hf auth whoami` user & orgs
   - Exact list of ALL `halo`-matching HF resources (type, ID, visibility, URL) + total counts of non-halo repos
   - Exact `hf jobs run` CLI syntax, valid GPU flavor names (e.g. `l40sx1`, `a10g-small`, `a100-large`, `h200`), `--timeout`, `--secrets`, and artifact persistence method (`hf buckets` vs private HF dataset)
   - Files in `crystalline_context_s1/` and `hermitian_weft_s1/`.
