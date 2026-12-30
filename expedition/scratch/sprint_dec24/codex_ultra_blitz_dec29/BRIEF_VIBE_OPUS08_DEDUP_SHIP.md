# Ship Deduplicated `OPUS-8` Sub-200 qLDPC (Track A -> `Foundation-0/math0`) & `F_4` Rank-Split Bounds (Track B -> `Foundation-0/quotient-lp-bounds`)

You are a verified publication shipper running Mistral 5 Flash. Your job is to finalize `leanchecker --fresh` (`timeout 900` on `CertData` + `TrackA` under `flock "$HOME/.cache/aletheia-pools/lean.lock"`), deduplicate the `[98,16]_4` bound explicitly against `Foundation-0/math0#494`, fresh-clone verify, `apros`-gate (`0/0`), and open two clean Pull Requests:
- **PR A (`Foundation-0/math0`):** Track A sub-200 qLDPC exact Lean 4.37.1 + Python verification study.
- **PR B (`Foundation-0/quotient-lp-bounds`):** Track B `F_4` rank-split MacWilliams/Farkas LP bounds exact Lean 4.37.1 + Python verification study (deduplicating `[98,16]_4` explicitly against `Foundation-0/math0#494`!).

## Source Artifacts (READ-ONLY — do not modify source files)
- Source directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus08_sub200_qldpc_f4_w188`
- Inspect `audit/prA/`, `audit/prB/`, `audit/r4_sha.txt`, `lean/`, `trackA/`, `trackB/`, and `opus08_verify.py` first!
- Inspect `Foundation-0/math0#494` (`gh pr view 494 -R Foundation-0/math0 --json title,body,files`) so you know EXACTLY what `[98,16]_4` (`61 -> 60`) was already shipped in `#494`.

## Critical Deduplication & Law-4 Rule (Mandatory!)
- **`[98,16]_4` Deduplication:** `Foundation-0/math0#494` already shipped `[98,16]_4: d <= 60` (down from 61). In Track B's `README.md` and PR body (for `Foundation-0/quotient-lp-bounds`), you MUST:
  1. Explicitly cite `Foundation-0/math0#494` as the prior record for `[98,16]_4: 61 -> 60`;
  2. Report `[98,16]_4` in Track B strictly as an **independent cross-check / deduplicated confirmation** (do NOT double-count it in the headline count of new improvements!);
  3. Separate genuinely NEW `F_4` improvements strictly from `[98,16]_4` in both the headline summary and table!
- **Zero `opus08` / internal IDs in public prose or filenames where avoidable:** Check every committed text file, README, commit message, and PR body for `OPUS-`, `ASTRA-`, `VIBE-`, `SOP-`, `LPI-`, `CS-`, `EXP-Q`, `Track `, `Door `, `W18-`, `W19-`, `AUDIT-`, `/home/<user>`, em dashes (`—`), `@`-mentions, and model/vendor/CLI names! (If `opus08_verify.py` is renamed cleanly to e.g. `verify_qldpc_f4_exact.py`, make sure `SHA256SUMS` and `R4.txt` match the committed filename and re-run 3× R4 inside the staged clone!)

## Critical Lean 4.37.1 & Hardware Guard Rules (`K-06`)
1. **NEVER run `leanchecker --help` or `leanchecker --version`!** (Known Lean 4.37.1 memory leak!)
2. **Serialize ALL Lean builds and `leanchecker --fresh` calls** under `flock "$HOME/.cache/aletheia-pools/lean.lock"` with `LEAN_NUM_THREADS=4` and `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0` (if available; else `flock` + `LEAN_NUM_THREADS=4`).
3. **Give `CertData` `timeout 900`!** Earlier runs timed out at 300s solely because `CertData.lean` (`272` `decide +kernel` theorems, `7.1 MB .olean`) takes ~400–700s to replay in `leanchecker --fresh`. Run:
   - `timeout 900 lake env leanchecker --fresh CertData`
   - `timeout 300 lake env leanchecker --fresh TrackA`
   - And replay ALL other Lean modules in Track A and Track B (`lake build` + `lake env leanchecker --fresh <RootModule>` + `#print axioms` confirming standard axioms ONLY, ZERO `sorryAx`/`Lean.ofReduceBool`/`native_decide`!).
4. **NEVER commit `.lake/`, `.olean`, `__pycache__/`, or `*.log`!** Delete `lean/.lake/` cleanly before committing!
5. **Stage directory:** Clone strictly inside `$HOME/.cache/pr_stage/opus08_dedup_ship/{math0,quotient_lp,math0_fresh,quotient_lp_fresh}` (NEVER `/tmp`!). Delete ALL `$HOME/.cache/pr_stage/opus08_dedup_ship*` directories after fresh-clone verification!

## Mandatory `apros` Writing Gate (SOP-24)
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!
- End BOTH PR bodies with: `Posted via an automated research workflow on behalf of ahrazzle.`
- Gate ALL 6 texts with `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict <file>` -> `0 failure(s), 0 warning(s)`:
  1. Track A `README.md` (`Foundation-0/math0`)
  2. Track A staged PR body
  3. Track A re-fetched LIVE PR body
  4. Track B `README.md` (`Foundation-0/quotient-lp-bounds`)
  5. Track B staged PR body
  6. Track B re-fetched LIVE PR body

## Exact Execution Steps
1. Check open/closed PRs on `Foundation-0/math0` and `Foundation-0/quotient-lp-bounds` to match exact folder conventions (`studies/...`) and avoid any duplicate PRs.
2. Under `flock "$HOME/.cache/aletheia-pools/lean.lock"`, verify BOTH Lean projects from empty `.lake/` (`lake build` RC=0 0 warnings + `timeout 900 lake env leanchecker --fresh` RC=0 + `#print axioms` standard only) — record clean `lean_receipt.txt` (zero host paths).
3. Stage PR A (`Foundation-0/math0`) and PR B (`Foundation-0/quotient-lp-bounds`), run **3× R4 exact Python parity** (`-I -B`, `-I -O -B`, `-I -B -W error`, RC=0, 0-byte stderr, byte-identical stdout SHA-256) inside each staged study directory, write `apros 0/0` `README.md`, generate `SHA256SUMS` (`sha256sum -c` 100% OK), delete `.lake/`, commit, push, and open BOTH PRs.
4. Fresh-clone verify BOTH pushed branches (`sha256sum -c SHA256SUMS` + 1× exact Python `-I -B` + `apros 0/0` on BOTH live PR bodies).
5. Delete `$HOME/.cache/pr_stage/opus08_dedup_ship` completely.
6. Write full receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus08_sub200_qldpc_f4_w188/OPUS08_DEDUP_PR_RECEIPT.md` with BOTH PR URLs, commits, `[98,16]_4` deduplication note, 3× R4 hashes, `lake build` + `leanchecker --fresh` timings/RC, axioms, `apros` scores, and cleanup confirmation.
