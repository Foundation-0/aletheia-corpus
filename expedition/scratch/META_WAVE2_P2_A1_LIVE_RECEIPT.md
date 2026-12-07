# Meta Wave-2 Phase-2 Option A1 Live 15-Shard Harvest & `$0` Offline Lean `4.36.0` + `leanchecker --fresh` Verification Receipt

- **Date (UTC):** `2026-12-06T08:05Z`
- **Worker / Assignment:** `meta-p2-a1-exec` (`#6958`, `$HOME/Projects/expedition/scratch/BRIEF_META_P2_A1_EXEC.md`)
- **Pre-Spend Clearance Anchor:** Blinded 2-arch H4 R3 Audit **`CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 5)`** (`$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2_R3_DEC05.md`, `sha256:046b0311c046940bd7f3a89881a304a5a7a409747e621f8697d86c41c5d2178d`; R3 Option A1 receipt `$HOME/Projects/expedition/scratch/META_WAVE2_P2_R3_A1_RECEIPT.md`, `sha256:ea481a01dd978f62e006af98a737de9c64021b17ef136bb08621afeeb92256be`).
- **Execution Mode & Guardrails (`ZERO EXCEPTIONS`):**
  - **Audited Script Hash Lock (Untouched):** `$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2.py` (`sha256:89125640bfcbb779f86949800b5b2763b4b5efb2adbc6a1b2a49b81ea4c1f2b0`, `0` edits).
  - **Zero `muse-wonder-1.0` Billing (`--exclude-models muse-wonder-1.0`):** **`0` new API calls (`$0.000000`)**. `staged_phase2/results_chat/track_b_p2_wonder_frontier.{jsonl,ledger.json}` remained 100% byte-identical (`835bcaa18238...`, `1953b9d3dc9d...`, `5/80` canary rows, `$0.583700` sunk).
  - **Zero Key Reads / Zero Secret Leaks:** Never read, `cat`ed, `echo`ed, or logged `$HOME/Documents/aletheia/setup/chabi/meta.txt` (default audited key-file loader only; `0` key reads in dry-run and offline verification).
  - **Strict `HOLD_PRIVATE_TOS` (`dev.meta.ai` ToS §10.1(ix)/(v)):** All `32` files in `staged_phase2/results_chat/`, all `15` files in `staged_phase2/verified_outputs/`, `staged_phase2/state.json`, and `staged_phase2/meta_wave2.lock` are strictly local with **`chmod 600` (`0600`)** permissions (`NON600=0`; parent dirs `0700`), **`0` Hugging Face uploads**, **`0` git commits of raw outputs**.
  - **Strict `H4` (0-Claude) & Bounded Host RAM:** `0` Claude invocations. Offline Lean `4.36.0` + `leanchecker --fresh` pass ran CPU-pinned via `taskset -c 0-3` (`nproc=4`, observed ~`0.6 GiB` RSS `<< 4 GiB` cap).

---

## 1. Exact Execution Timeline & Commands

| Stage | Window (UTC) | Duration | Exact Audited Command | Exit / Stderr / Outcome |
| :--- | :--- | ---: | :--- | :--- |
| **Pre-Flight Hash Lock** | `01:58Z` | `<1s` | `sha256sum` + `sha256sum -c` on `run_meta_wave2.py`, `staged/`, `staged_phase2/` | **PASS:** `run_meta_wave2.py` `89125640...`, `staged/` `14/14 OK` (`b8292476...`, `df27436d...`), `staged_phase2/` `17/17 OK` (`d67b7678...`, `state.json` `0600` `5d053dbc...`), `PYCACHE=0` |
| **Step 1 (`$0` Dry-Run)** | `01:58Z` | `<2s` | `PYTHONDONTWRITEBYTECODE=1 python3 -I -B .../run_meta_wave2.py --phase2 --mode chat --dry-run --exclude-models muse-wonder-1.0 --output-dir .../staged_phase2 --phase1-dir .../staged --max-budget-usd 58.00` | **`RC=0` / `0 B` stderr:** `15` active shards (`15/17` `SHA256SUMS` verified), `8,710` pending (`10` canary rows resumed), `0` `wonder`, `$45.491588` pending / `$46.175714 <= $58.00` cumulative wc, `0` HTTP |
| **Step 2 (Live Harvest)** | `01:59:43Z`–`05:01:31Z` | `3h01m48s` | `PYTHONDONTWRITEBYTECODE=1 python3 -I -B .../run_meta_wave2.py --phase2 --mode chat --live --confirm-live-spend --exclude-models muse-wonder-1.0 --concurrency 8 --output-dir .../staged_phase2 --phase1-dir .../staged --max-budget-usd 58.00` | **`RC=0` / `0 B` stderr:** `8,710/8,710` dispatched & completed (`8,720/8,720` active total), `0` failures, `0` ambiguous tombstones, `0` usage fallbacks, `1` HTTP retry, **`$27.159368`** new reconciled spend |
| **Step 3 (`$0` Lean + `leanchecker --fresh`)** | `05:02:29Z`–`08:01:15Z` | `2h58m46s` | `PYTHONDONTWRITEBYTECODE=1 taskset -c 0-3 python3 -I -B .../run_meta_wave2.py --phase2 --mode chat --verify-chat-offline --run-live-lean --exclude-models muse-wonder-1.0 --output-dir .../staged_phase2 --phase1-dir .../staged --max-budget-usd 58.00` | **`RC=0` / `0 B` stderr:** `0` HTTP, `0` key reads, **`15/15` shards `verified_lean_kernel`**, **`15/15` `leanchecker --fresh RC=0`**, **`4,121` verified files**, **`18,160` unique verified Pure-`Init` Lean `4.36.0` theorems**, `0` disallowed axioms |

---

## 2. Exact `Fraction` Spend & Remaining Meta Balance Ledger

| Budget Line Item | Rows | Exact Rational USD (`Fraction`) | Decimal USD | Notes |
| :--- | ---: | :--- | ---: | :--- |
| Pre-Phase-2 Meta Credit Balance | — | `62852681/1000000` | `$62.852681` | Credit expires `2026-12-09 15:00 PST` (`23:00Z`) |
| Prior Canary Sunk (`muse-wonder-1.0`, excluded) | `5` | `5837/10000` | `$0.583700` | `verification_failed`; `0` new calls (`$0.000000`) |
| Prior Canary Sunk (`muse-spark-1.3`, resumed) | `5` | `73391/800000` | `$0.091739` | Resumed at `$0` duplicate cost |
| Prior Canary Sunk (`muse-ember-1.0`, resumed) | `5` | `5429/625000` | `$0.008686` | Resumed at `$0` duplicate cost |
| **Total Pre-Flight Canary Sunk** | **`15`** | **`13682503/20000000`** | **`$0.684125`** | Matches `staged_phase2/state.json @ 5d053dbc` |
| **Pre-Flight Remaining Meta Balance** | — | `62168556/1000000` *(est. `62.16855585`)* | **`$62.168556`** | Starting balance per brief |
| Option A1 Live New Spend — `muse-spark-1.3` | `715` new | `49206233/4000000` | `$12.301558` | `544,224` total prompt / `2,756,004` total compl. tok (`720` rows) |
| Option A1 Live New Spend — `muse-ember-1.0` | `7,995` new | `74289047/5000000` | `$14.857809` | `6,059,743` total prompt / `28,521,043` total compl. tok (`8,000` rows) |
| Option A1 Live New Spend — `muse-wonder-1.0` | **`0` new** | **`0/1`** | **`$0.000000`** | Provably excluded (`track_b_p2_wonder_frontier.*` byte-identical) |
| **Total New Option A1 Live Run Spend** | **`8,710` new** | **`543187353/20000000`** | **`$27.159368`** | `$18.332221` below `$45.491588` worst-case pending estimate |
| **Full Active-Family Spend (`spark` + `ember`)** | **`8,720`** | **`34074741/1250000`** | **`$27.259793`** | `$12.393297` `spark` + `$14.866496` `ember` |
| **Cumulative Phase-2 Spend (incl. `wonder` sunk)** | **`8,725`** | **`17402183/625000`** | **`$27.843493`** | **`<= $58.00` hard cap (`$30.156507` headroom; `0` overrun)** |
| **Post-Run Remaining Meta Credit Balance** | — | **`700183767/20000000`** *(equiv. `175045941/5000000`)* | **`$35.009188`** | `$62.168556 - $27.15936765 = $35.009188` (`$62.852681 - $27.8434928`) |

---

## 3. Honest Law-4 Yield Table (Per Family & Combined)

All verified files passed clean-room Pure-`Init` Lean `4.36.0` compilation (`lake build`), exact-line `#print axioms` firewall (`0` `sorryAx`, `0` custom axioms, `0` disallowed axioms), and **`leanchecker --fresh` (`RC=0`, `15/15` shards)** with `0` intra-shard, `0` cross-shard, and `0` cross-family duplicates. Every one of the `15/15` active shards cleared the Phase-2 `>= 25%` post-kernel acceptance floor (`26.39%`–`66.67%`).

### 3.1 Family Summary (`muse-spark-1.3` vs `muse-ember-1.0`)

| Model Family | Shards | Completed Rows | Valid JSON (`%`) | Truncated (`finish_reason=length`) | Empty Content | Failed Static/Lean Total (`JSON`/`Empty`/`Static`/`Lean`) | `leanchecker --fresh` Verified Files (`%` of Comp / `%` of JSON) | Unique Verified Theorems (`_main` / `_aux` / other) | Actual Family USD (`Fraction`) | Verified Files / USD | Verified Thms / USD (`_main` / USD) |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| **`muse-spark-1.3`** (`low @ 6144`) | `5` | `720 / 720` | `619` (`85.97%`) | `90` (`12.50%`) | `41` (`5.69%`) | `365` (`49` / `41` / `11` / `264`) | **`355`** (`49.31%` / `57.35%`) | **`1,240`** (`355` / `885` / `0`) | `$12.393297` (`12393297/1000000`) | `28.64` | **`100.05`** (`28.64`) |
| **`muse-ember-1.0`** (`low @ 6144`) | `10` | `8,000 / 8,000` | `7,373` (`92.16%`) | `594` (`7.42%`) | `159` (`1.99%`) | `4,234` (`435` / `159` / `33` / `3,607`) | **`3,766`** (`47.08%` / `51.08%`) | **`16,920`** (`3,766` / `13,138` / `16`) | `$14.866496` (`74332479/5000000`) | `253.32` | **`1,138.13`** (`253.32`) |
| **Active A1 Combined (`spark`+`ember`)** | **`15`** | **`8,720 / 8,720`** | **`7,992`** (`91.65%`) | **`684`** (`7.84%`) | **`200`** (`2.29%`) | **`4,599`** (`484` / `200` / `44` / `3,871`) | **`4,121`** (`47.26%` / `51.56%`) | **`18,160`** (`4,121` / `14,023` / `16`) | **`$27.259793`** (`34074741/1250000`) | **`151.18`** | **`666.18`** (`151.18`) |
| **Total Phase-2 (incl. `wonder` sunk)** | `15` active + `1` excl. | `8,720` active (`+5` excl.) | `7,992` | `684` | `200` | `4,599` active | **`4,121`** | **`18,160`** | **`$27.843493`** (`17402183/625000`) | `148.01` | **`652.22`** (`148.01`) |

*Law-4 Rejection Breakdown (Exact Partition `accepted + rejected == completed`):*
- `muse-spark-1.3` (`365` rejected): `ERR_LEAN_COMPILE_FAIL=264`, `ERR_JSON_PARSE=49`, `ERR_EMPTY_CONTENT=41`, `ERR_LEAN_FORBIDDEN_TOKEN:sorry=6`, `ERR_LEAN_VACUOUS_TRUE=3`, `ERR_LEAN_MISSING_THEOREM_BODY=2`.
- `muse-ember-1.0` (`4,234` rejected): `ERR_LEAN_COMPILE_FAIL=3,605`, `ERR_JSON_PARSE=435`, `ERR_EMPTY_CONTENT=159`, `ERR_LEAN_VACUOUS_TRUE=13`, `ERR_LEAN_FORBIDDEN_TOKEN:sorry=6`, `ERR_TRACK_B_TARGET_THM_MISMATCH=6`, `ERR_LEAN_NO_THEOREM=4`, `ERR_LEAN_MISSING_THEOREM_BODY=4`, `ERR_LEAN_TIMEOUT=1`, `ERR_LEAN_MISSING_AXIOM_LINE:w2p2_hbri_inte_03724_aux2_roundtrip'=1`.
- *Economic Headline:* `muse-ember-1.0` delivers **`11.38x`** higher kernel-verified theorem yield per dollar than `muse-spark-1.3` (`1,138.13` vs `100.05` `thms/USD`) at nearly identical per-row Lean pass rates (`47.08%` vs `49.31%`), spanning all **20/20** Phase-2 pure-`Init` domains.

### 3.2 Exact `#print axioms` Firewall Distribution (`18,160 / 18,160` Clean, `0` Disallowed)

| Axiom Footprint (`#print axioms`) | `muse-spark-1.3` | `muse-ember-1.0` | Combined (`18,160`) |
| :--- | ---: | ---: | ---: |
| `[]` *(literal zero axioms)* | `221` (`17.82%`) | `3,939` (`23.28%`) | **`4,160`** (`22.91%`) |
| `[propext]` | `143` (`11.53%`) | `1,718` (`10.15%`) | **`1,861`** (`10.25%`) |
| `[Quot.sound]` | `0` (`0.00%`) | `9` (`0.05%`) | **`9`** (`0.05%`) |
| `[propext, Quot.sound]` | `854` (`68.87%`) | `10,583` (`62.55%`) | **`11,437`** (`62.98%`) |
| `[Classical.choice, propext, Quot.sound]` | `22` (`1.77%`) | `671` (`3.97%`) | **`693`** (`3.82%`) |
| Disallowed (`sorryAx`, custom axioms, etc.) | **`0`** | **`0`** | **`0`** |

### 3.3 Per-Shard Verification & Digest Table (`15/15` `verified_lean_kernel`, `15/15` `leanchecker --fresh RC=0`)

| Shard | Model | Comp | Valid JSON | Trunc | Empty | Lean Pass (Files) | Floor (`>=25%`) | `_main` Thms | Total Unique Thms | `lc` RC | Actual USD | Thms/USD | Verified JSONL SHA-256 (12) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | ---: | ---: | :--- |
| `track_b_p2_spark_pure_init` | `muse-spark-1.3` | `144/144` | `134` | `7` | `3` | `74` | `51.39%` PASS | `74` | `253` | `0` | `$2.397263` | `105.54` | `c72a73910173` |
| `track_b_p2_spark_hbri_plato` | `muse-spark-1.3` | `144/144` | `119` | `22` | `10` | `66` | `45.83%` PASS | `66` | `238` | `0` | `$2.662613` | `89.39` | `933d5b5df518` |
| `track_b_p2_spark_flow_packed24` | `muse-spark-1.3` | `144/144` | `95` | `47` | `24` | `38` | `26.39%` PASS | `38` | `145` | `0` | `$3.051411` | `47.52` | `1ea5e38bb5a7` |
| `track_b_p2_spark_thermo_reality` | `muse-spark-1.3` | `144/144` | `135` | `7` | `2` | `96` | `66.67%` PASS | `96` | `331` | `0` | `$2.172082` | `152.39` | `0b7c949b31af` |
| `track_b_p2_spark_adv_falsify` | `muse-spark-1.3` | `144/144` | `136` | `7` | `2` | `81` | `56.25%` PASS | `81` | `273` | `0` | `$2.109929` | `129.39` | `a6f81df84536` |
| `track_b_p2_ember_pure_init_p1` | `muse-ember-1.0` | `800/800` | `767` | `30` | `10` | `421` | `52.62%` PASS | `421` | `1,855` | `0` | `$1.339932` | `1,384.40` | `427d86f30aae` |
| `track_b_p2_ember_pure_init_p2` | `muse-ember-1.0` | `800/800` | `779` | `19` | `5` | `418` | `52.25%` PASS | `418` | `1,840` | `0` | `$1.335328` | `1,377.94` | `d4c9143b02f2` |
| `track_b_p2_ember_hbri_plato_p1` | `muse-ember-1.0` | `800/800` | `712` | `85` | `22` | `308` | `38.50%` PASS | `308` | `1,483` | `0` | `$1.669630` | `888.22` | `e2f0e0c2f7e4` |
| `track_b_p2_ember_hbri_plato_p2` | `muse-ember-1.0` | `800/800` | `698` | `98` | `21` | `307` | `38.38%` PASS | `307` | `1,463` | `0` | `$1.666017` | `878.14` | `58b245814261` |
| `track_b_p2_ember_flow_packed24_p1` | `muse-ember-1.0` | `800/800` | `663` | `134` | `40` | `285` | `35.62%` PASS | `285` | `1,305` | `0` | `$1.771473` | `736.68` | `425e084d80d6` |
| `track_b_p2_ember_flow_packed24_p2` | `muse-ember-1.0` | `800/800` | `640` | `159` | `46` | `291` | `36.38%` PASS | `291` | `1,329` | `0` | `$1.823984` | `728.62` | `5844afec9017` |
| `track_b_p2_ember_thermo_reality_p1` | `muse-ember-1.0` | `800/800` | `772` | `22` | `9` | `452` | `56.50%` PASS | `452` | `1,975` | `0` | `$1.381851` | `1,429.24` | `8258bc68d533` |
| `track_b_p2_ember_thermo_reality_p2` | `muse-ember-1.0` | `800/800` | `758` | `39` | `4` | `451` | `56.38%` PASS | `451` | `1,966` | `0` | `$1.432077` | `1,372.83` | `f141ecfdaf6c` |
| `track_b_p2_ember_adv_falsify_p1` | `muse-ember-1.0` | `800/800` | `794` | `3` | `1` | `413` | `51.62%` PASS | `413` | `1,839` | `0` | `$1.238270` | `1,485.14` | `da0f0e95848c` |
| `track_b_p2_ember_adv_falsify_p2` | `muse-ember-1.0` | `800/800` | `790` | `5` | `1` | `420` | `52.50%` PASS | `420` | `1,865` | `0` | `$1.207933` | `1,543.96` | `acefd18d10bf` |

---

## 4. Immutability, Permissions (`HOLD_PRIVATE_TOS 0600`), & Hygiene Sign-Off

| Artifact (`$HOME/Projects/expedition/scratch/meta_wave2_synth/...`) | Mode | Status | Full 64-Char SHA-256 Digest |
| :--- | :---: | :--- | :--- |
| `run_meta_wave2.py` | `0644` | Untouched (hash-locked to R3) | `89125640bfcbb779f86949800b5b2763b4b5efb2adbc6a1b2a49b81ea4c1f2b0` |
| `test_meta_wave2.py` | `0644` | Untouched | `c2742cc1e76569a321a72195411abf1c250228c099aa938a6f528b60749a720d` |
| `staged/SHA256SUMS` | `0644` | **`14/14 OK`** (Phase-1 untouched) | `b82924769f35f61ee77f99be2b1c51c058eb354d4dda4fd678e8cca3283cf8a8` |
| `staged/state.json` | `0600` | Phase-1 untouched | `df27436d13242d57d4191374e62848f8f25f16579a4045fbd1bfb1d7da0c89e2` |
| `staged_phase2/SHA256SUMS` | `0644` | **`17/17 OK`** (inputs untouched) | `d67b7678f18c74849d90f54ec6ca5f88b71354bd872ce8682bde1053f928fdf5` |
| `staged_phase2/state.json` | `0600` | Final post-Lean verified state | `0f50b4d3e5b8abe58a67a556d5dcafc5423acf2d8d99cca0bd22a591fe115353` |
| `staged_phase2/results_chat/track_b_p2_wonder_frontier.jsonl` | `0600` | Untouched (`5` canary rows, `0` new) | `835bcaa18238f536a1fa9d63ea48c10ac55309a35a34f8d09f1866a0b5047b4c` |
| `staged_phase2/results_chat/track_b_p2_wonder_frontier.ledger.json` | `0600` | Untouched (`$0.583700` sunk, `0` new) | `1953b9d3dc9dee035b46d1811d22550fa3a5f39a7dc40f014ba2bb08ca4dc561` |
| `staged_phase2/results_chat/*` (`32` files) | `0600` | All `32/32` `0600` (dir `0700`) | Local private only (`HOLD_PRIVATE_TOS`) |
| `staged_phase2/verified_outputs/*` (`15` files) | `0600` | All `15/15` `0600` (dir `0700`) | Local private only (`HOLD_PRIVATE_TOS`; per-shard SHA-256 in §3.3) |

- **Hygiene & Privacy Gates:** `NON600=0`, `PYCACHE=0`, `0` Hugging Face uploads, `0` git commits of raw outputs, `0` key reads, `0` secrets/host-path leaks, `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors PASS`.
- **Remaining Credit Follow-Up Note:** **`$35.009188`** remains on the Meta API account (expires `2026-12-09 15:00 PST`). At observed `muse-ember-1.0` yield (`$14.866496` for `8,000` rows -> `16,920` kernel-verified Pure-`Init` Lean `4.36.0` theorems, `1,138.13 thms/USD`), a future Wave-2 Phase-3 `ember`-only expansion could safely convert the remaining `$35.00` into an estimated `~39,000+` additional `leanchecker --fresh` theorems before credit expiry if authorized.
