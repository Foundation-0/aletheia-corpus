# Brief: Publish Audited `ahrazzle/init-lean-437-sft-v2` Dataset to Hugging Face + Fix 3 Deliverable Leaks for Future PR

## Role & Standing Approval
You are an independent release publisher and hygiene engineer (standing PI approval active for public `ahrazzle/...` HF uploads).
- First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`.
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES=""`) or `hf` CLI for all HF Hub operations. Never use `/usr/bin/python3` for `huggingface_hub`.

## Part 1: Publish Untouched, Verified HF Dataset `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/`
The independent blinded audit (`BLINDED_AUDIT_INIT_LEAN_SFT_V2.md`, SHA `b290f2fcc09c`) confirmed `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` passed EVERY SINGLE release gate (`123/123 SHA256SUMS OK`, `0` leaks including decoded JSON and decompressed Parquet cells, `6,054/6,054` byte-exact reconstructions, `0` split leakage, live Lean 4.37.1 cold builds + axiom policy `{propext, Quot.sound}`, `apros 0/0`). Do NOT edit any file inside `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/`.
1. Verify `sha256sum -c SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` (`123/123 OK`) and `verify_apros_gate.py --dupes --strict README.md` (`0/0`).
2. Create public dataset repo `ahrazzle/init-lean-437-sft-v2` (`repo_type="dataset"`, `private=False`) and upload `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` cleanly with commit message `"Upload init-lean-437-sft-v2 (6,054 Init-only Lean 4.37.1 exercises across 7 zero-Classical.choice math0 studies)"`.
3. Verify live remote repo via `dataset_info("ahrazzle/init-lean-437-sft-v2", files_metadata=True)`:
   - Confirm `private == False`, record live commit SHA and exact file count.
   - Download `README.md`, `SHA256SUMS`, `verification_receipt.json`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, and verify remote hashes (via LFS metadata + downloaded files) cover `123/123` `SHA256SUMS OK` (or download into `hf_verify_tmp/`, check all hashes, verify live `README.md` == local `README.md`, run `verify_apros_gate.py --dupes --strict hf_verify_tmp/README.md` `0/0`, and delete `hf_verify_tmp/` completely!).

## Part 2: Fix the 3 Deliverable-Side Hygiene Leaks Found in Blinded Audit
Fix ONLY the 3 leaks reported in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/BLINDED_AUDIT_INIT_LEAN_SFT_V2.md` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/deliverable/`:
1. `miner/verify.py:15` and `tests/test_corpus.py:23`: remove all hardcoded `.gemini` and split `ale`+`theia` paths! Instead, read an optional environment variable `LEAN_GUARD_BIN` (if unset or missing, run `lake` / `lean` directly with no external guard wrapper).
2. `miner/pins.json`: remove every internal directory path containing `opus56` (including `\u006fpus56` escapes!) — replace any local snapshot directory path with clean neutral relative/symbolic provenance (e.g. `source_kind: "public_pr"` or `"local_excluded_snapshot"` with repo/PR/SHA only, zero model/codename paths!).
3. `miner/seal.py`: remove hardcoded `~/.agents/skills/apros/...` paths (accept optional CLI arg `--prose-gate <path>` or env var `PROSE_GATE_BIN`), AND upgrade `seal.py`'s leak scanner so it scans `.py`, `.sh`, `.md`, `.txt`, `.log`, AND decoded JSON (`json.loads` recursive string scan!) for `[REDACTED_SECRET:unix_home_path]`, `.gemini`, `aletheia`, `opus`, `claude`, `astra`, `glm`, `hy4`, `codex`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `Track S`, `AUDIT-`, `Co-Authored-By`.
4. Re-run `bash miner/test.sh` (all 3 R4 modes: `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) -> confirm `27/27 PASS`, zero `__pycache__`, and run the upgraded decoded-JSON + `.py` leak scan across ALL deliverable files -> confirm `0` hits!
5. Re-seal `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK) and confirm `verify_apros_gate.py --dupes --strict deliverable/README.md` (`0/0`).

## Output
Write a compact receipt (<= 28 lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/HF_PUBLISH_INIT_LEAN_SFT_V2_RECEIPT.md`
Include: live HF dataset URL, live commit SHA, `private=False`, remote file count, `123/123 SHA256SUMS OK`, live `README.md` `apros 0/0`, `hf_verify_tmp/` deleted, AND confirmation of all 3 deliverable fixes + upgraded leak scan `0` hits + `27/27` R4 tests + re-sealed `deliverable/SHA256SUMS` SHA-256.
