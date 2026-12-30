# Finalize `Foundation-0/physics0#44` Fresh-Clone Receipt & Publish Hugging Face Dataset v3 (`ahrazzle/frustrated-quantum-magnet-certificates`)

## Authorization (EXECUTE AUTONOMOUSLY)
**PI ALREADY PRE-APPROVED PUBLIC HUGGING FACE PUBLISHING — EXECUTE AUTONOMOUSLY WITHOUT WAITING FOR FURTHER CONFIRMATION.**

## Context
1. `https://github.com/Foundation-0/physics0/pull/44` is ALREADY OPEN on branch `feat/frustrated-3d-quantum-magnets-lti` at commit `1f7b44c9c0afa04e3af7d6f21241187da9d6ecff` (`35` files, `328 KiB`, `studies/frustrated-3d-quantum-magnets-lti/`). The previous worker hit its 30m deadline while waiting on a long `3x R4` background run on the fresh clone (`$HOME/.cache/pr_stage/physics0_3d_magnets_verify`).
2. **CRITICAL TIMING NOTE:** `verify_3d_magnets.py` is fast (seconds), whereas the full zero-shared-code `independent_audit_3d_magnets.py` takes ~23 minutes per run (and already completed full re-proof in the blinded audit!). Therefore:
   - Run `sha256sum -c SHA256SUMS` and full `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, byte-identical stdout) on `verify_3d_magnets.py` (and `mutate_3d_magnets.py` if it completes in `< 90s` per pass — test `-I -B` timing first!).
   - Do **NOT** run 3x 23-minute passes of `independent_audit_3d_magnets.py` inside this shipping run! Instead verify its SHA-256 matches the audited file `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/magnets_3d_blinded_audit_r1/independent_audit_3d_magnets.py` (and run `python3 -I -B -W error -m py_compile independent_audit_3d_magnets.py` cleanly, citing the audited receipt in the ship receipt).

Staging HF directory (MUST stay inside `$HOME/hf-releases/` — DO NOT delete after upload!):
`STAGE_HF=[REDACTED_SECRET:unix_home_path]/hf-releases/frustrated-quantum-magnet-certificates`

Existing PR staging dirs to verify then CLEAN UP:
`PR_STAGE=[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/physics0_3d_magnets`
`PR_VERIFY=[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/physics0_3d_magnets_verify`

Receipts to write:
- `RECEIPT_PR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_3D_MAGNETS_SHIP_RECEIPT.md`
- `RECEIPT_HF=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HF_MAGNETS_V3_PUBLISH_RECEIPT.md`

Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.

## Mandatory Skills to Read First
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

Use the `hf` CLI (or `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` for `huggingface_hub`; NEVER `/usr/bin/python3`).

## Part A — Finalize & Record `Foundation-0/physics0#44` Receipt
1. Confirm `PR_VERIFY` is at exact HEAD `1f7b44c9c0afa04e3af7d6f21241187da9d6ecff` matching `gh pr view 44 --repo Foundation-0/physics0 --json state,headRefOid,url,body`.
2. Inside `$PR_VERIFY/studies/frustrated-3d-quantum-magnets-lti/`:
   - Run `sha256sum -c SHA256SUMS` (must exit 0).
   - Run `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_3d_magnets.py` -> confirm exit 0, `0` stderr, byte-identical stdout, record stdout SHA-256.
   - Run `python3 -I -B mutate_3d_magnets.py` (confirm `688/688` or shipped mutant kill count, exit 0, `0` stderr; run `3x R4` if `< 60s`).
   - Confirm live PR `#44` body passes `verify_apros_gate.py --dupes --strict` (`0/0`), ends with `Posted via an automated research workflow on behalf of ahrazzle.`, and has `0` leaks (use word boundary `\b` when scanning so physicist surname `Astrakhantsev` is NOT falsely flagged!).
3. Write `$RECEIPT_PR` with live PR URL, branch, commit SHA `1f7b44c9c0afa04e3af7d6f21241187da9d6ecff`, `35` files (`328 KiB`), fresh-clone verification digests, live `apros 0/0` receipt, `0` leaks table, and cleanup confirmation.
4. Before deleting `$PR_VERIFY`, copy `$PR_VERIFY/studies/frustrated-3d-quantum-magnets-lti/` into `$STAGE_HF/frustrated_3d_quantum_magnets/` for Part B! Then delete `$PR_STAGE`, `$PR_VERIFY`, `$HOME/.cache/pr_stage/capture`, and `$HOME/.cache/pr_stage/capture_fresh`, and verify all four are absent.

## Part B — Stage & Publish HF Dataset v3 (`ahrazzle/frustrated-quantum-magnet-certificates`)
1. **Preserve v1 & v2 Completely:**
   - Keep `heisenberg_2d_frustrated/`, `kagome_kitaev/`, `quantum_spin_liquids/`, `LICENSE`, and `LICENSE-CC-BY-4.0` completely intact inside `$STAGE_HF/`.
   - Confirm `$STAGE_HF/frustrated_3d_quantum_magnets/` passes `sha256sum -c SHA256SUMS` and `python3 -I -B verify_3d_magnets.py` (`24` certs / `40` proofs, `7 N0 + 17 N1_provisional / 0 N2`, `0` floats).
2. **Update `certificates_summary.jsonl` & Root `SHA256SUMS`:**
   - Inspect the exact JSONL column schema of `$STAGE_HF/certificates_summary.jsonl` first so appending rows for the 24 new 3D magnet certificates matches every field cleanly (and verify every line parses as valid JSON with uniform keys so the HF dataset viewer stays unbroken!).
   - Regenerate root `$STAGE_HF/SHA256SUMS` cleanly (`LC_ALL=C`, sorted, covering all files under `$STAGE_HF` except `SHA256SUMS` itself and any `.cache`/`.git`), and verify `sha256sum -c SHA256SUMS` exits `0`.
3. **Update HF Dataset Card (`$STAGE_HF/README.md`) & Gate (`apros 0/0` + Zero Leaks):**
   - Preserve valid YAML frontmatter.
   - Document v3 cleanly in Raz's voice (`apros` compliant): now spanning **10 1D/2D/3D frustrated quantum magnet lattices** across 4 subdirectories (`heisenberg_2d_frustrated/`, `quantum_spin_liquids/`, `kagome_kitaev/`, and the newly added `frustrated_3d_quantum_magnets/` covering Pyrochlore, Breathing Pyrochlore, $J_2$ Pyrochlore, Hyperkagome, SC $J_1$-$J_2$, and FCC — `24` certs / `40` exact-rational proofs, `455` blocks, `15,737` pivots, `0` floats, `688/688` mutations, `68/68` adversarial probes, linked to `https://github.com/Foundation-0/physics0/pull/44`, commit `1f7b44c9`).
   - Run `verify_apros_gate.py --dupes --strict` on the markdown body of `$STAGE_HF/README.md` -> MUST be **`0 failures, 0 warnings`**!
   - Run leak scan across `$STAGE_HF` (using `\b` word boundaries so `Astrakhantsev` is preserved): **0** `/home/<user>` paths, **0** em/en dashes, **0** `@`-mentions, **0** internal IDs (`ASTRA-*`/`OPUS-*`/`LPI-*`/`SOP-*`/`CS-*`/`EXP-Q*`/`Track S*`), **0** model/vendor/CLI names, **0** secrets, `WEIGHTS=0`, **0** `__pycache__`/`*.pyc`.
4. **Upload to Hugging Face & Live-Verify:**
   - Upload `$STAGE_HF` to `ahrazzle/frustrated-quantum-magnet-certificates` (`--repo-type dataset`) via `hf upload` with commit message `"v3: add audited 3D frustrated quantum magnets LTI suite (24 certs / 40 proofs across 6 3D lattices, physics0 PR #44)"`.
   - Record the exact live HF commit SHA and URL (`https://huggingface.co/datasets/ahrazzle/frustrated-quantum-magnet-certificates`).
   - Download live `README.md` and `SHA256SUMS` into `$HOME/.cache/pr_stage/hf-magnets-v3-livecheck/`, verify live `README.md` passes `verify_apros_gate.py --dupes --strict` **`0/0`** and `0` leaks, and confirm live `SHA256SUMS` matches staged SHA-256!
   - Delete `$HOME/.cache/pr_stage/hf-magnets-v3-livecheck/` (KEEP `$STAGE_HF`!).
5. **Write `$RECEIPT_HF`** with live HF URL, commit SHA, file count & size, v1+v2+v3 verification summary, staged & live `apros 0/0` receipts, `0` leaks table, and cleanup confirmation.
