# Live Meta Wave-2 R8 Unicode Scanner Fix & `$0.00` Local Phase-2 Lean `4.36.0` `leanchecker --fresh` Victory Receipt

- **Date (UTC):** `2026-12-05T20:15Z`
- **Worker / Assignment:** `metaw2-r8-phase2` (`#6824` brief; `$HOME/Projects/expedition/scratch/BRIEF_metaw2_r8_unicode_and_phase2.md`)
- **Prior Baseline:** R7 Phase-1 HTTP & Track A receipt (`$HOME/Projects/expedition/scratch/LIVE_META_WAVE2_R7_HTTP_PHASE1_RECEIPT.md`, `sha256:18858542...`; `5,604/5,604` HTTP rows persisted on disk, Track A `7/7` verified, Track B blocked on `:3230` Unicode `α` infinite loop).
- **Updated Runner & Regression Suite:**
  - `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` (`9,086` L, `382,338 B`, `sha256:de532bfa044bf451f80b368503758a9f155bf69f66058d8f20e91d623e2a0269`)
  - `$HOME/Projects/expedition/scratch/meta_wave2_synth/test_meta_wave2.py` (`6,667` L, `309,597 B`, `sha256:5fefa56f4b44489dd78e17615433429c63ed771415421f46035eda400e648715`)
- **Zero-Spend / Zero-Network Guarantee (`$0.00` New Spend):**
  - Executed strictly offline via new fail-closed `--mode chat --verify-chat-offline --run-live-lean --key-path /nonexistent_offline_zero_http_guard`: **`network_calls=0`**, **`rows_dispatched_this_run=0`**, **`rows_skipped_already_completed=5,604`**, **`live_spend_usd="$0.000000"`**, **`run_reconciled_usd="$0.000000"`** (`0/1`), API key file never read (`0600`, `52 B` untouched).
  - **Cumulative Spend Bit-Exact Unchanged:** **`$30.517319`** (`305173191/10000000` USD vs `$60.00` cap; Track A `$6.988661` [`6988661/1000000`], Track B cumulative `$23.528658` [`235286581/10000000`] incl. R6 archived `$0.005215` [`52151/10000000`]; cap headroom `$29.482681`; estimated remaining expiring Meta credits **`~$62.852681`** of `$93.37` expiring `2026-12-09 15:00 PST` / `2026-12-09T23:00:00Z`).
- **Outcome Summary (`13/13` Shards Verified, `overall_pass=true`, `verified_all=true`, `RC=0`):**
  - **Grand Total Canonical Verified Rows (`13/13` Shards):** **`4,709 / 5,604`** (`84.03%`) across `13/13` `staged/verified_outputs/*_verified.jsonl` (`0` failures, `0` ambiguous rows).
  - **Track A (`7/7` Shards `verified`, `verification_reused=true`):** **`3,191 / 3,192`** (`99.97%`, bit-exact preserved from R7).
  - **Track B STEM (`2/2` Shards `verified`):** **`899 / 900`** (`99.89%`; `1` exact duplicate dropped).
  - **Track B Lean `4.36.0` `leanchecker --fresh` Kernel-Verified (`4/4` Shards `verified_lean_kernel`, `leanchecker_fresh_rc=0`):** **`619 / 1,007`** static candidates (**`61.47%`** kernel pass rate; `619 / 1,512` raw rows), yielding **`2,251` `leanchecker --fresh`-verified Lean `4.36.0` theorems** (`756` strictly `[]` zero-axiom, `0` forbidden axioms, `0` vacuous theorems, ONLY `{propext, Quot.sound, Classical.choice}` + `[]`, including `6/6` surviving Unicode `α`/`β` rows led by `track_b_wonder_lean_hard:0007`!).

---

## 1. R8 Root-Cause Closure & Regression Matrix (`31/31` PASS, `5/5` Bit-Exact)

1. **Unicode Scanner & Monotonic Progress Hardening (`run_meta_wave2.py @ de532bfa`):**
   - Eliminated ALL `.isalpha()` / `.isalnum()` scanner mismatches (`0` remaining `.isalpha`/`.isalnum` calls in `run_meta_wave2.py`, `0` bare `assert`s).
   - Added Unicode-aware Lean 4 identifier & French-quote (`«...»`) helpers: `_is_lean_ident_start_char` (`_` + ASCII/Unicode `L*` letters: `α, β, ℝ, ℕ, ...`), `_is_lean_ident_rest_char` (ASCII/Unicode letters, digits `Nd`, combining marks `Mn`/`Mc`, sub/superscripts `₀..₉`), `_read_lean_ident_segment` (handling unquoted Unicode and `«...»` cleanly, treating `«theorem»` as identifier not keyword), `_split_lean_dotted_name`, and `_normalize_lean_name_segs`.
   - Restricted Lean keywords in `_extract_lean_theorems_and_check_scopes` strictly to ASCII word tokens (`word.isascii()`) and fixed `_read_lean_dotted_ident`, `_find_top_level_delim` (`word_boundary=True` + guillemet skipping), `_split_top_level_app_args`, `strip_lean_comments_and_literals` (combining marks/guillemets before `'`/`r"`), `_lean_axiom_decl_matches`, `verify_lean4_batch_victory`, `_AUDIT_META_PREAMBLE` (`nameToSegs`/`parseExpectedSegs` + UTF-8 string literals), and `validate_track_b_record`.
   - Added fail-safe monotonic loop progress invariants (`last_i` strictly increasing + `j = j if j > word_start else word_start + 1`, zero bare `assert`s) across all scanner `while` loops so no input string can ever infinite-loop.
   - Added fail-closed zero-network `--verify-chat-offline` mode (`client=None`, refuses any pending rows with `ERR_OFFLINE_VERIFY_PENDING_ROWS`, never touches API key, sets `network_calls=0`, `live_spend_usd="0.000000"`).
2. **Regression Test `t31` (`test_meta_wave2.py @ 5fefa56f`):**
   - Tests Unicode `α`/`β` top-level signatures, `ℝ`/`ℕ`/`∀`/`∃`/`whereα`, French quotes `«α»`/`«NS.α».«β»`/`«theorem»`/unclosed `«`, combining marks (raw + `«x̄»`), anti-cheat negative controls (`«_proof_0»`, `«sorry»`, vacuous `∀ _, True`, unbalanced `namespace α`), exact `track_b_wonder_lean_hard:0007` (`5` theorems) + `4/4` live batched Lean `4.36.0` `leanchecker --fresh`, and fail-closed `--verify-chat-offline`.
   - **5-Run Bit-Exact Determinism Matrix (ALL with live `leanchecker --fresh`, `0` stderr bytes):**

| Run | Command Flags | RC | Tests | Stderr Bytes | Duration | Full Output SHA-256 |
| :--- | :--- | ---: | :---: | ---: | ---: | :--- |
| `run1_IB` | `python3 -I -B test_meta_wave2.py` | `0` | `31/31` | `0` | `287.6s` | `7439ec84b5ddc802c4b79511da80fbb4e386c3c92273b3dd2ef61ec972dd2c4f` |
| `run2_IB` | `python3 -I -B test_meta_wave2.py` | `0` | `31/31` | `0` | `279.9s` | `7439ec84b5ddc802c4b79511da80fbb4e386c3c92273b3dd2ef61ec972dd2c4f` |
| `run3_IB` | `python3 -I -B test_meta_wave2.py` | `0` | `31/31` | `0` | `290.1s` | `7439ec84b5ddc802c4b79511da80fbb4e386c3c92273b3dd2ef61ec972dd2c4f` |
| `run4_IOB` | `python3 -I -O -B test_meta_wave2.py` | `0` | `31/31` | `0` | `305.2s` | `7439ec84b5ddc802c4b79511da80fbb4e386c3c92273b3dd2ef61ec972dd2c4f` |
| `run5_IBW` | `python3 -I -B -W error test_meta_wave2.py` | `0` | `31/31` | `0` | `300.1s` | `7439ec84b5ddc802c4b79511da80fbb4e386c3c92273b3dd2ef61ec972dd2c4f` |

---

## 2. Complete `13/13` Shard Verification & Live Lean `4.36.0` `leanchecker --fresh` Totals

Command executed (`$0.00`, `0` HTTP calls):
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I -B \
  "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py" \
  --mode chat --verify-chat-offline --run-live-lean \
  --key-path /nonexistent_offline_zero_http_guard \
  --output-dir "$HOME/Projects/expedition/scratch/meta_wave2_synth/staged"
```

| Shard (`batch_key`) | Track | Model (`Effort`/`MaxTok`) | `state.json` Status | Verified / Total Rows | Static Lean Cands | `leanchecker --fresh` Records (`RC=0`) | Verified Theorems (`[]` Zero-Ax) | Bisect Splits | Rejections / Notes |
| :--- | :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `track_a_wonder_flagship` | `track_a` | `muse-wonder-1.0` (`med`/`6144`) | **`verified`** | **`72/72`** | `—` | `—` | `—` | `—` | `verification_reused=true` |
| `track_a_spark_boundary_p1` | `track_a` | `muse-spark-1.3` (`low`/`4096`) | **`verified`** | **`360/360`** | `—` | `—` | `—` | `—` | `verification_reused=true` |
| `track_a_spark_boundary_p2` | `track_a` | `muse-spark-1.3` (`low`/`4096`) | **`verified`** | **`360/360`** | `—` | `—` | `—` | `—` | `verification_reused=true` |
| `track_a_ember_calib_p1` | `track_a` | `muse-ember-1.0` (`low`/`4096`) | **`verified`** | **`599/600`** | `—` | `—` | `—` | `—` | `verification_reused=true` (`1` `ERR_SECRET_IN_OUTPUT`) |
| `track_a_ember_calib_p2` | `track_a` | `muse-ember-1.0` (`low`/`4096`) | **`verified`** | **`600/600`** | `—` | `—` | `—` | `—` | `verification_reused=true` |
| `track_a_ember_calib_p3` | `track_a` | `muse-ember-1.0` (`low`/`4096`) | **`verified`** | **`600/600`** | `—` | `—` | `—` | `—` | `verification_reused=true` |
| `track_a_ember_calib_p4` | `track_a` | `muse-ember-1.0` (`low`/`4096`) | **`verified`** | **`600/600`** | `—` | `—` | `—` | `—` | `verification_reused=true` |
| **Track A Subtotal (`7` shards)** | **`track_a`** | `1` med / `6` low | **`7/7 verified`** | **`3,191/3,192`** (`99.97%`) | `—` | `—` | `—` | `—` | `$6.988661` (`6988661/1000000`) |
| `track_b_wonder_lean_hard` | `track_b` | `muse-wonder-1.0` (`med`/`6144`) | **`verified_lean_kernel`** | **`34/72`** | `47` | **`34/47`** (`72.3%`) | **`146`** (`49` `[]`) | `34` | `14` empty, `11` JSON, `13` compile-fail; Unicode `:0007,:0043,:0055` PASS |
| `track_b_spark_lean_corpus` | `track_b` | `muse-spark-1.3` (`med`/`6144`) | **`verified_lean_kernel`** | **`88/540`** | `103` | **`88/103`** (`85.4%`) | **`273`** (`70` `[]`) | `45` | `388` empty, `49` JSON, `15` compile-fail; Unicode `:0358` PASS |
| `track_b_ember_lean_p1` | `track_b` | `muse-ember-1.0` (`low`/`6144`) | **`verified_lean_kernel`** | **`253/450`** | `431` | **`253/431`** (`58.7%`) | **`944`** (`341` `[]`) | `329` | `5` empty, `9` JSON, `1` `sorry`, `3` vacuous, `1` mismatch, `178` compile-fail; `:0726` PASS |
| `track_b_ember_lean_p2` | `track_b` | `muse-ember-1.0` (`low`/`6144`) | **`verified_lean_kernel`** | **`244/450`** | `426` | **`244/426`** (`57.3%`) | **`888`** (`296` `[]`) | `345` | `14` empty, `5` JSON, `3` `sorry`, `1` `partial`, `1` vacuous, `182` compile-fail; `:1082` PASS |
| `track_b_ember_stem_p1` | `track_b` | `muse-ember-1.0` (`low`/`5120`) | **`verified`** | **`449/450`** | `0` | `—` | `—` | `0` | `1` dedup; stale `_canary_5_verified.jsonl` removed |
| `track_b_ember_stem_p2` | `track_b` | `muse-ember-1.0` (`low`/`5120`) | **`verified`** | **`450/450`** | `0` | `—` | `—` | `0` | `0` rejects, `0` dups |
| **Track B Lean Subtotal (`4` shards)** | **`track_b`** | `2` med / `2` low | **`4/4 verified_lean_kernel`** | **`619/1,512`** | **`1,007`** | **`619/1,007`** (`61.5%`) | **`2,251`** (`756` `[]`) | `753` | `0` forbidden axioms (`propext:1495`, `Quot.sound:1210`, `Classical.choice:33`) |
| **Track B STEM Subtotal (`2` shards)** | **`track_b`** | `2` low | **`2/2 verified`** | **`899/900`** (`99.89%`) | `0` | `—` | `—` | `0` | `1` dedup |
| **Track B Total (`6` shards)** | **`track_b`** | `2` med / `4` low | **`6/6 verified*`** | **`1,518/2,412`** (`62.9%`) | **`1,007`** | **`619/1,007`** | **`2,251`** (`756` `[]`) | `753` | `$23.523443` new R7 / `$23.528658` cum (incl. R6 `$0.005215`) |
| **Grand Total (`13/13` Active Shards)** | **All** | `3` ZDR models | **`13/13 verified*`** | **`4,709/5,604`** (`84.03%`) | **`1,007`** | **`619`** (`619/619` `leanchecker_fresh`) | **`2,251`** (`756` `[]`) | `753` | **`$0.00` R8 new / `$30.517319` cum (`~$62.852681` remaining)** |

- **Axiom & Kernel Integrity Audit Across All `619` Verified Lean Records:**
  - `619/619` records carry `victory_audit.passed == true`, `stage == "leanchecker_fresh"`, `lean_rc == 0`, `leanchecker_rc == 0` (`0` bad records).
  - `2,251` total theorems verified under Lean `4.36.0` `leanchecker --fresh` + kernel `whnf` non-vacuity audit: `756` strictly `[]` zero-axiom, remainder using strictly allowed standard axioms only (`propext`: `1,495`, `Quot.sound`: `1,210`, `Classical.choice`: `33`; **`0` `sorryAx` / `0` forbidden axioms / `0` timeouts**).

---

## 3. Hygiene, Checksums & Single-Path `aletheia audit-check` Inventory (`PASS`)

- **Checksums & Sync:**
  - `staged/SHA256SUMS`: **`14/14 OK`** (`sha256sum -c SHA256SUMS` PASS).
  - `staged/chat_dryrun_manifest.json` resynced via `$0.00` `--mode chat --dry-run` (`RC=0`, `total_selected_rows=5604`, `total_completed_rows_in_scope=5604`, `total_pending_rows=0`, `pending_worst_case_usd="0.000000"`, `already_committed_usd="30.517319"`).
- **Host & Security Hygiene:** `staged/state.json` mode **`0600`** (`27,103 B`), `$HOME/Documents/aletheia/setup/chabi/meta.txt` untouched **`0600`** (`52 B`), **`PYCACHE=0`**, **`0` stray processes**, **`0` bare `assert`s**, **`0` secrets**.
- **Single-Path `aletheia audit-check --safety-scan --include-host-hygiene`:** **`PASS` (`RC=0`, `0` findings)** on:
  - `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` (`1` file, `0` findings)
  - `$HOME/Projects/expedition/scratch/meta_wave2_synth/test_meta_wave2.py` (`1` file, `0` findings)
  - `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged/state.json` (`1` file, `0` findings)
  - `$HOME/Projects/expedition/scratch/meta_wave2_synth/staged/verified_outputs/` (`13` files, `0` findings)
  - `$HOME/Projects/expedition/scratch/LIVE_META_WAVE2_R8_PHASE2_VICTORY_RECEIPT.md` (verified post-write)

| Artifact (`$HOME/Projects/expedition/scratch/meta_wave2_synth/...`) | Mode | Lines | Bytes | Full 64-Char SHA-256 Digest |
| :--- | :--- | ---: | ---: | :--- |
| `run_meta_wave2.py` | `0644` | `9,086` | `382,338` | `de532bfa044bf451f80b368503758a9f155bf69f66058d8f20e91d623e2a0269` |
| `test_meta_wave2.py` | `0644` | `6,667` | `309,597` | `5fefa56f4b44489dd78e17615433429c63ed771415421f46035eda400e648715` |
| `staged/SHA256SUMS` (`14/14 OK`) | `0644` | `14` | `1,421` | `b82924769f35f61ee77f99be2b1c51c058eb354d4dda4fd678e8cca3283cf8a8` |
| `staged/dryrun_manifest.json` | `0644` | `1` | `9,710` | `533d0125c705cbb072ec47061995fe46759df3bf9b53b76d14c694c4d6bec767` |
| `staged/chat_dryrun_manifest.json` | `0644` | `1` | `8,928` | `e87726c1d09ca849a8ccf0c13154f4fdaceeffbff01456399501221fe3bdf54f` |
| `staged/state.json` | `0600` | `686` | `27,103` | `df27436d13242d57d4191374e62848f8f25f16579a4045fbd1bfb1d7da0c89e2` |
| `staged/verified_outputs/track_a_wonder_flagship_verified.jsonl` | `0644` | `72` | `92,288` | `3f3fd8a58632f32bd5bd41dca82a3817015e92cfd7115c95ccb8285eef8c9e08` |
| `staged/verified_outputs/track_a_spark_boundary_p1_verified.jsonl` | `0644` | `360` | `363,707` | `3722da2ac4829ec4eca264d43d211a1799b1fec74ab65e55118ea5d9f5d128af` |
| `staged/verified_outputs/track_a_spark_boundary_p2_verified.jsonl` | `0644` | `360` | `368,768` | `0dde09ba1c29bba7f48d32bf71ee8038cb16b21f90015229742d4b3a5dda0f23` |
| `staged/verified_outputs/track_a_ember_calib_p1_verified.jsonl` | `0644` | `599` | `787,761` | `fc2564065af6ca95076a5f1312230e06b3639e08cd0b519e0fe7d3034cf0ce74` |
| `staged/verified_outputs/track_a_ember_calib_p2_verified.jsonl` | `0644` | `600` | `794,858` | `99dcb443a07eb6fcc8d47689ce2fe2ad811c15b5bb6db0447dea47b2b800edce` |
| `staged/verified_outputs/track_a_ember_calib_p3_verified.jsonl` | `0644` | `600` | `794,272` | `9236e6669fcc4a75c4eb83b7ad5e713099f0366c246c422dd4b51741d0b81d7e` |
| `staged/verified_outputs/track_a_ember_calib_p4_verified.jsonl` | `0644` | `600` | `791,188` | `794b56a442d8cb6bf9de475ead716bb5a3c7a76b2ba95ff1af7f8ebfb78dcef3` |
| `staged/verified_outputs/track_b_wonder_lean_hard_verified.jsonl` | `0644` | `34` | `116,513` | `21ee22a2a69e032e905aa255b5d432876caf13e2f67ba1240ca92791e8202048` |
| `staged/verified_outputs/track_b_spark_lean_corpus_verified.jsonl` | `0644` | `88` | `187,752` | `af808cab8c1a301d68d1a0ab74d1792c870b24b3385e79e7a7e7c2c803af5850` |
| `staged/verified_outputs/track_b_ember_lean_p1_verified.jsonl` | `0644` | `253` | `635,033` | `cc39a2eaa937a729e6641ff091852eb8fc8c719654a77ca551b14c03083a3f1a` |
| `staged/verified_outputs/track_b_ember_lean_p2_verified.jsonl` | `0644` | `244` | `620,423` | `7b114386b09fb2cdae09e2b7ed301db88c0d65f7f6d705e7b6af0e00140dd2d8` |
| `staged/verified_outputs/track_b_ember_stem_p1_verified.jsonl` | `0644` | `449` | `457,168` | `85a6daa8cf97915c4cd8c8c73f528b7c1e256fc9f8746e85f2c000b7f4c28cab` |
| `staged/verified_outputs/track_b_ember_stem_p2_verified.jsonl` | `0644` | `450` | `464,398` | `52b34b447ce429c020670312dc532e2568d29ed4fa9a263a8a1d30b209522d6f` |
