# Worker Brief: `meta-p2b-design` (Design & Stage Meta Wave-2 Phase-2b: `100% muse-ember-1.0`, `$33.50` Hard Cap of `$35.009188` Remaining Expiring `2026-12-09 15:00 PST`)

**Mission:** Prepare **Meta Wave-2 Phase-2b** (`$0` spent during design/staging!) to convert the remaining **`$35.009188`** Meta credit balance (expiring `2026-12-09 15:00 PST`) into **`~35,000+` additional `leanchecker --fresh RC=0` Pure-`Init` Lean `4.36.0` theorems** using **`100% muse-ember-1.0`** (`1,138.13 thms/USD` empirically in Option A1 `#7051`, `11.38x` spark!).

**Read First (Bounded `<=120L` slices):**
- `$HOME/Projects/expedition/scratch/META_WAVE2_P2_A1_LIVE_RECEIPT.md`
- `$HOME/Projects/expedition/studies/meta-wave2-p2/` (or exact directory referenced in the receipt; inspect `run_meta_wave2.py` + `test_meta_wave2.py` — DO NOT mutate `staged/` or `staged_phase2/` raw Option A1 files!)

## Strict Privacy, Budget & Safety Rules (`HOLD_PRIVATE_TOS`, `SOP-11`)
- **ZERO LIVE META API CALLS IN THIS WORKER (`$0.00` spend)!** Dry-run / staging / unit tests ONLY — live execution waits for blinded 2-arch H4 audit `CLEAR_FOR_LIVE_SPEND`!
- **NEVER read or print `chabi/*` or `credentials.toml`.**
- **STRICT `HOLD_PRIVATE_TOS`:** ALL Meta raw/verified outputs stay strictly local `chmod 600` (`staged_phase2b/`), **NEVER** uploaded to HF, **NEVER** pushed to git, **NEVER** included in `aletheia-corpus`!
- **HARD CAP:** `--max-usd 33.50` (`$1.509` safety buffer below `$35.009188` actual balance), **`100% muse-ember-1.0`** (`--exclude-models muse-wonder-1.0,muse-spark-1.3`), exact prompt-count sizing calibrated directly from Option A1's observed `$0.001858/row` on `ember` (`$14.8665 / 8,000` rows -> `~17,000–18,000` fresh non-overlapping rows across `20–24` clean shards!).
- **ZERO DUPLICATE SEEDS:** Deduplicate ALL Phase-2b prompt IDs / theorem seeds strictly against BOTH Phase-1 (`staged/`) AND Phase-2 Option A1 (`staged_phase2/`) so `0%` of the `$33.50` repeats existing prompts!
- **High-Value Domain Mix (`20`+ domains):** Expand cleanly across Pure-`Init` discrete math, number theory, coding theory / constant-weight codes, exact rational inequalities & iterative contractions, matrix/subspace/nullspace & Gram identities, spectral/Hadamard/Feistel bit-packing invariants, DAG/CAS concurrency invariants, and combinatorics!

## Deliverables
1. Phase-2b shard manifest + generator (`staged_phase2b/` `chmod 600` metadata, `0` raw API outputs yet!) with exact deduplication proof against `staged/` & `staged_phase2/` (`overlap == 0`).
2. Clean Phase-2b support in `run_meta_wave2.py` (or dedicated `run_meta_wave2_p2b.py` leaving verified Option A1 `run_meta_wave2.py` SHA `89125640` untouched — **PREFERRED: leave `run_meta_wave2.py` untouched** or keep full backward compatibility with all `41/41` existing tests passing!) + `test_meta_wave2_p2b.py` covering:
   - `$33.50` hard cap + worst-case cost estimator (`<= $33.50`)
   - `100% muse-ember-1.0` lock (`wonder`/`spark` blocked)
   - `0` seed overlap vs Phase-1 & Phase-2 A1
   - `chmod 600` enforcement + `leanchecker --fresh` offline verifier test + `3x -I` bit-exact dry-run!
3. Run `$HOME/.local/bin/aletheia audit-check` (`--safety-scan --include-host-hygiene`) on scripts + receipt (`PASS`, `PYCACHE=0`, `0` `/home/` leaks, `NON600=0`).
4. Save receipt to `$HOME/Projects/expedition/scratch/META_WAVE2_P2B_DESIGN_RECEIPT.md`.

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, Phase-2b shard/row count, worst-case & expected USD vs `$33.50` cap, expected verified theorem yield, `0`-overlap check, `3x -I` UT + `audit-check PASS`, SHA-256s, and receipt path, then call `swarm_wait(since=...)` in the SAME final turn.
