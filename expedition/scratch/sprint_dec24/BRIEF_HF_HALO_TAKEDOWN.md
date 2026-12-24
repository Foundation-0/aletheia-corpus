# Brief: Archive & Take Down HF HALO Writeup Space + Verify Jobs Image

## Instructions
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md` first.
2. Check active/recent HF Jobs via `hf jobs ps` and `hf jobs ps -a` (capture exact recent job IDs, flavors, statuses, and Docker image names used!). Confirm ZERO jobs are currently running; if any stale running job exists, DO NOT kill it blindly — list it prominently so coordinator can inspect.
3. Inspect the HALO writeup Space `ahrazzle/Halo-OrthTriad-Writeup-mlabs` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HfApi().get_space_runtime("ahrazzle/Halo-OrthTriad-Writeup-mlabs")` and `space_info(...)`) to record its stage, hardware flavor, and metadata.
4. Download a full local backup of `ahrazzle/Halo-OrthTriad-Writeup-mlabs` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/halo_space_backup/` using `snapshot_download("ahrazzle/Halo-OrthTriad-Writeup-mlabs", repo_type="space", local_dir="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/halo_space_backup")` and verify non-empty backup (`ls -la`).
5. Permanently take down ONLY the HALO writeup Space `ahrazzle/Halo-OrthTriad-Writeup-mlabs` (`HfApi().delete_repo("ahrazzle/Halo-OrthTriad-Writeup-mlabs", repo_type="space")`). Do NOT touch any other models, datasets, collections, or buckets!
6. Verify deletion cleanly: confirm `HfApi().repo_exists("ahrazzle/Halo-OrthTriad-Writeup-mlabs", repo_type="space")` returns `False`.
7. Check `hf buckets ls hf://buckets/ahrazzle/jobs-artifacts` (top-level only, bounded `head -n 20`) to verify bucket access, and inspect `hf jobs run --help` for the exact `-v` volume mount syntax and `--secrets HF_TOKEN` syntax.
8. Write a concise `<=35L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/HF_HALO_TAKEDOWN_AND_IMAGE_RECEIPT.md` with:
   - Pre-delete runtime/hardware flavor of `ahrazzle/Halo-OrthTriad-Writeup-mlabs`
   - Local backup path + file count
   - Post-delete verification (`repo_exists == False`)
   - Active/recent HF Jobs (`hf jobs ps -a`, exact Docker images + flavors that succeeded!)
   - Confirmed `hf jobs run` command template with `-v hf://buckets/ahrazzle/jobs-artifacts:/mnt` and `--timeout`.
