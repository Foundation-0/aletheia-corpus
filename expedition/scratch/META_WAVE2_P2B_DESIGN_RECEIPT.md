# Meta Wave-2 Phase-2b Design & Zero-Spend Staging Receipt (`100% muse-ember-1.0`, `$33.50` Hard Cap)

- **Date (UTC):** `2026-12-06T09:27Z` *(remediated post-audit `AUDIT_META_WAVE2_P2B_DEC06.md`; originally staged `2026-12-06T08:31Z`)*
- **Worker / Assignment:** `meta-p2b-design` (`#7052`) -> remediated by `meta-p2b-fixer` (`#7062`, `$HOME/Projects/expedition/scratch/BRIEF_META_P2B_FIXER.md`)
- **Spend, Privacy & Immutability Guardrails (`HOLD_PRIVATE_TOS`, `SOP-11`):**
  - **Live Meta API Spend:** **`$0.000000`** (`0` HTTP calls to `api.meta.ai`; `0` reads of `$HOME/Documents/aletheia/setup/chabi/meta.txt` — metadata-only `os.lstat` in `--dry-run`; live execution remains **HELD** pending blinded 2-arch H4 re-audit `CLEAR_FOR_LIVE_SPEND`).
  - **Option A1 & Phase-1 Untouched (`100%` Immutable):**
    - `run_meta_wave2.py`: `sha256:89125640bfcbb779f86949800b5b2763b4b5efb2adbc6a1b2a49b81ea4c1f2b0` (`0` edits)
    - `test_meta_wave2.py`: `sha256:c2742cc1e76569a321a72195411abf1c250228c099aa938a6f528b60749a720d` (`0` edits)
    - `staged/SHA256SUMS`: `14/14 OK` (`staged/state.json`: `df27436d13242d57d4191374e62848f8f25f16579a4045fbd1bfb1d7da0c89e2`)
    - `staged_phase2/SHA256SUMS`: `17/17 OK` (`staged_phase2/state.json`: `0f50b4d3e5b8abe58a67a556d5dcafc5423acf2d8d99cca0bd22a591fe115353`)
  - **Strict `HOLD_PRIVATE_TOS` (`0700`/`0600`):** `staged_phase2b/` + subdirs (`inputs/`, `results_chat/`, `verified_outputs/`) are `0o700`, all `29/29` staged files are `0o600` (`NON600=0`), `0` files in `results_chat/` & `verified_outputs/`, `0` HF uploads, `0` git raw commits.

---

## 1. Delivered Artifacts & Cryptographic Digests (`$HOME/Projects/expedition/scratch/meta_wave2_synth/...`)

| Artifact | Mode | Full 64-Char SHA-256 Digest | `audit-check --safety-scan --include-host-hygiene` |
| :--- | :---: | :--- | :--- |
| `run_meta_wave2_p2b.py` | `0644` | `9562f8939411836550b62a54cd9f01d38a2e013ebb5f7a58f698c0b7cfb0784d` | **`PASS`** (`0` leaks, `0` bare asserts, `PYCACHE=0`) |
| `test_meta_wave2_p2b.py` | `0644` | `3e1da627ab78d86f11cdf55f0107fdc0fb20b3b0f8228415eca1e362a018c989` | **`PASS`** (`0` leaks, `0` bare asserts, `PYCACHE=0`) |
| `staged_phase2b/SHA256SUMS` (`25/25 OK`) | `0600` | `22b08521438827d24bbd47e8255e2692d5266a3feef2156b68f29994192151a9` | **`PASS`** (dir `staged_phase2b/`: `29` files, `0` leaks, `NON600=0`) |
| `staged_phase2b/phase2b_manifest.json` | `0600` | `9518081228933bd7cc942fb1457ae903cefdaf12112f7a0cafa4494796af66b0` | **`PASS`** (`NON600=0`) |
| `staged_phase2b/chat_dryrun_manifest.json` | `0600` | `5b9e2feadbb29f93e70c92212cc6d6b1e7a010e8a69e74bf9a2178c2227c53f8` | **`PASS`** (`NON600=0`) |

---

## 2. Budget Sizing, Model Lock & Adaptive Worst-Case Wave Schedule

| Metric | Exact Value (`Fraction` / Decimal) | Notes |
| :--- | :--- | :--- |
| Remaining Meta Credit Balance | `$35.009188` (`35009188/1000000`) | Expires `2026-12-09 15:00 PST` (`2026-12-09T23:00:00Z`) |
| Phase-2b Hard Cap (`--max-usd`) | **`$33.500000`** (`67/2`) | `$1.509188` safety buffer under `$35.009188`; Track A cap `$0.000000` |
| Model Lock (`100%`) | **`muse-ember-1.0`** (`low @ 6144`) | `muse-wonder-1.0` & `muse-spark-1.3` hard-blocked (`ERR_PHASE2B_MODEL_LOCK`) |
| Staged Catalog Size | **`24` shards / `17,280` rows** | `8` pillars x `3` domains = `24` distinct domains (`720` rows/shard; `1.93–1.97 MB` `< 2 MiB`) |
| Calibrated Expected USD (Option A1 rate) | **`$32.111631`** (`12543606/390625`) | At A1 `ember` actual `$0.001858312/row` (`$14.866496 / 8,000`); `$1.388369` under `$33.50` |
| Expected Verified Yield (Option A1 rate) | **`~36,547` unique Pure-`Init` thms** | `~8,135` `leanchecker --fresh RC=0` files (`2.115 thms/row`, `1,138.13 thms/USD`) |
| Full Catalog Theoretical `6144` Worst-Case | `$55.156354` (`27578177/500000`) | Exceeds `$33.50` in single shot -> adaptive worst-case-bounded waves used |
| **Wave 1 Active Strict Worst-Case (`--wave-mode auto`)** | **`14` shards / `10,080` rows -> `$32.173642` wc** | `160868211/5000000` `<= $33.50` (`$1.326358` headroom); covers all `8/8` pillars (`14` domains) |
| Deferred Shards (`Wave 2..5`, unlocked post-Wave 1) | `10` shards / `7,200` rows | `5` adaptive waves total (`14 -> 6 -> 2 -> 1 -> 1`, `4` re-runs after W1) at A1 rate (`$32.111631 <= $33.50`) |
| Phase-2b Canary Hard Cap (`--phase2b-canary`) | `$0.100000` (`1/10`) | `<= 5` `muse-ember-1.0` rows (`ERR_PHASE2B_CANARY_REQUIRED` pre-key-read) |

---

## 3. Strict Zero-Overlap Proof vs Phase-1 (`staged/`) & Phase-2 A1 (`staged_phase2/`)

- **Prior Prompts Audited (`14,404` total):** `5,604` Phase-1 rows (`13/13` disk `.jsonl` + `ALL_BATCH_SPECS`) + `8,800` Phase-2 Option A1 rows (`16/16` disk `.jsonl` + `PHASE2_BATCH_SPECS`), prompt set digest `93f9cfcd8fdaa73d7b63f5da99ea62bd177054ea33278b4fb8fa6c9153c519d5`.
- **Phase-2b Prompts Audited (`17,280` total):** `17,280` unique `custom_id`s (`seed_offset` `10,000..27,279`), `17,280` unique normalized prompt hashes (`8487434a98383441f66f432c7a22963ccf1451a3979dc84edf22bc97fc665e5b`), `312` unique `(domain, angle)` skeletons (`24` domains x `13` coprime proof angles), `17,280` unique `w2p2b_*` theorem prefixes.
- **Overlap Counts:** `custom_id_overlap_count = 0`, `literal_prompt_overlap_count = 0`, `skeleton_overlap_count = 0`, `thm_prefix_overlap_count = 0`, `intra_phase2b_duplicate_count = 0`, **`total_overlap_count = 0`**.
- **Output-Stage Dedup:** Post-harvest verification also cross-deduplicates verified Lean records against `staged/verified_outputs/` and `staged_phase2/verified_outputs/` (`_enforce_phase2a1_verified_output_dedup`).

---

## 4. Staged `24`-Shard Domain Catalog (`100% muse-ember-1.0`, `low @ 6144`)

| Wave | # | Shard (`track_b_p2b_ember_*`) | Pillar | Domain (`p2b_*`) | Rows | Seeds | Bytes | Worst-Case USD | Exp. USD | Exp. Thms | Input SHA-256 (12) |
| :---: | ---: | :--- | :--- | :--- | ---: | :--- | ---: | ---: | ---: | ---: | :--- |
| W1 | 1 | `discrete_group_ring` | `discrete_math_algebra` | `p2b_finite_group_ring_cancellations` | 720 | `10000..10719` | `1,952,203` | `$2.298167` | `$1.337985` | `1,522.8` | `7b804e446adc` |
| W1 | 2 | `nt_bezout_gcd` | `number_theory_crt` | `p2b_bezout_euclidean_gcd` | 720 | `10720..11439` | `1,931,280` | `$2.297501` | `$1.337985` | `1,522.8` | `3e95104565c1` |
| W1 | 3 | `coding_const_weight` | `coding_constant_weight` | `p2b_constant_weight_hamming` | 720 | `11440..12159` | `1,954,378` | `$2.298251` | `$1.337985` | `1,522.8` | `126fc8f79b7d` |
| W1 | 4 | `ineq_cauchy_amgm` | `rational_ineq_contractions` | `p2b_cauchy_holder_amgm` | 720 | `12160..12879` | `1,951,539` | `$2.298224` | `$1.337985` | `1,522.8` | `b683b68e868b` |
| W1 | 5 | `matrix_trace_transp` | `matrix_subspace_gram` | `p2b_matrix_trace_transpose` | 720 | `12880..13599` | `1,953,658` | `$2.298223` | `$1.337985` | `1,522.8` | `1f8fee5bee34` |
| W1 | 6 | `spectral_walsh_hadamard` | `spectral_hadamard_feistel` | `p2b_walsh_hadamard_parseval` | 720 | `13600..14319` | `1,965,109` | `$2.298564` | `$1.337985` | `1,522.8` | `cc541325c876` |
| W1 | 7 | `conc_dag_toposort` | `dag_cas_concurrency` | `p2b_dag_toposort_acyclic` | 720 | `14320..15039` | `1,947,878` | `$2.298051` | `$1.337985` | `1,522.8` | `a3381498ce45` |
| W1 | 8 | `comb_catalan_dyck` | `combinatorics_bijections` | `p2b_catalan_dyck_bijections` | 720 | `15040..15759` | `1,952,974` | `$2.298252` | `$1.337985` | `1,522.8` | `08f9e2fa54e3` |
| W1 | 9 | `discrete_poset_galois` | `discrete_math_algebra` | `p2b_poset_closure_galois` | 720 | `15760..16479` | `1,950,068` | `$2.298024` | `$1.337985` | `1,522.8` | `fcd634a8dba7` |
| W1 | 10 | `nt_crt_inverses` | `number_theory_crt` | `p2b_crt_modular_inverses` | 720 | `16480..17199` | `1,941,352` | `$2.297844` | `$1.337985` | `1,522.8` | `89ba3a7200fe` |
| W1 | 11 | `coding_syndrome_gf` | `coding_constant_weight` | `p2b_linear_parity_syndrome` | 720 | `17200..17919` | `1,946,437` | `$2.297961` | `$1.337985` | `1,522.8` | `6a7ca084e1b5` |
| W1 | 12 | `ineq_banach_contr` | `rational_ineq_contractions` | `p2b_banach_contraction_iter` | 720 | `17920..18639` | `1,955,828` | `$2.298368` | `$1.337985` | `1,522.8` | `124c758a32b6` |
| W1 | 13 | `matrix_gram_psd` | `matrix_subspace_gram` | `p2b_gram_psd_orthogonality` | 720 | `18640..19359` | `1,941,421` | `$2.297847` | `$1.337985` | `1,522.8` | `e676036c9c3a` |
| W1 | 14 | `spectral_feistel_arx` | `spectral_hadamard_feistel` | `p2b_feistel_arx_bijection` | 720 | `19360..20079` | `1,957,968` | `$2.298367` | `$1.337985` | `1,522.8` | `044a6a2cff0c` |
| W2+ | 15 | `conc_cas_epoch` | `dag_cas_concurrency` | `p2b_cas_linearizability_aba` | 720 | `20080..20799` | `1,943,516` | `$2.297960` | `$1.337985` | `1,522.8` | `51238d1d5b37` |
| W2+ | 16 | `comb_stirling_derang` | `combinatorics_bijections` | `p2b_stirling_derangement_rec` | 720 | `20800..21519` | `1,962,291` | `$2.298538` | `$1.337985` | `1,522.8` | `f8d57815925f` |
| W2+ | 17 | `discrete_poly_horner` | `discrete_math_algebra` | `p2b_polynomial_eval_horner` | 720 | `21520..22239` | `1,955,859` | `$2.298280` | `$1.337985` | `1,522.8` | `ce1c8d6ce0d8` |
| W2+ | 18 | `nt_totient_padic` | `number_theory_crt` | `p2b_totient_fermat_divisibility` | 720 | `22240..22959` | `1,947,185` | `$2.298052` | `$1.337985` | `1,522.8` | `95fb85ffadf1` |
| W2+ | 19 | `coding_gray_cyclic` | `coding_constant_weight` | `p2b_gray_cyclic_crc_codes` | 720 | `22960..23679` | `1,950,711` | `$2.298132` | `$1.337985` | `1,522.8` | `d1b619032a99` |
| W2+ | 20 | `ineq_interval_mono` | `rational_ineq_contractions` | `p2b_interval_newton_monotone` | 720 | `23680..24399` | `1,953,633` | `$2.298250` | `$1.337985` | `1,522.8` | `f9a74741bfd2` |
| W2+ | 21 | `matrix_nullspace_schur` | `matrix_subspace_gram` | `p2b_nullspace_rank_kernel` | 720 | `24400..25119` | `1,955,856` | `$2.298225` | `$1.337985` | `1,522.8` | `f5a44d30370f` |
| W2+ | 22 | `spectral_bitpack_morton` | `spectral_hadamard_feistel` | `p2b_bitpack_morton_varint` | 720 | `25120..25839` | `1,962,316` | `$2.298456` | `$1.337985` | `1,522.8` | `0f3d62f5437a` |
| W2+ | 23 | `conc_merkle_mvcc` | `dag_cas_concurrency` | `p2b_merkle_mvcc_snapshot` | 720 | `25840..26559` | `1,949,990` | `$2.298164` | `$1.337985` | `1,522.8` | `adf151444da2` |
| W2+ | 24 | `comb_hall_matching` | `combinatorics_bijections` | `p2b_hall_pigeonhole_matching` | 720 | `26560..27279` | `1,963,708` | `$2.298654` | `$1.337985` | `1,522.8` | `4971f08b0d5a` |

---

## 5. Verification Matrix (`$0.00` Spend, `0` Key Reads, `PYCACHE=0`, `NON600=0`)

| Check | Modes / Scope | Outcome & Digest |
| :--- | :--- | :--- |
| **`staged_phase2b/` Dry-Run Staging** | `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **3/3 Bit-Exact PASS (`RC=0`, `0 B` stderr):** `sha256:455a0f655eec9450e7bbc230f5745437ae61c6cb4c9bb8beceed46acf5ddabf7`; `25/25` `SHA256SUMS OK` (`entries_verified=25`); `NON600=0` (`29` files `0600`, `4` dirs `0700`); `24/24` staged `.jsonl` untouched |
| **`test_meta_wave2_p2b.py` (Live `leanchecker --fresh`)** | `python3 -I -B` (`taskset -c 0-3`, `7m13s`) | **9/9 PASS (`RC=0`, `0 B` stderr):** live Lean `4.36.0` + `#print axioms` + `leanchecker --fresh RC=0`, loopback `$33.50` halt, `--max-rows` decoupled (`40`/`45`/`720` + partial cap), `W1..W5` handoff (`0` canary lockouts, `6` negative canary controls), A1 dedup SHA-256 sync + non-zero `verification_failed`, crash-path `0600` guard (`NON600=0`), P1-5 drift block, `0`-overlap vs `14,404` prior prompts, `3x -I` temp dry-run (`1668f5ed...`) |
| **`test_meta_wave2_p2b.py --skip-leanchecker`** | `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **3/3 Bit-Exact PASS (`RC=0`, `0 B` stderr):** `9/9` each, identical `sha256:5e30e8c9a4e2ab6721faff6d36f7f8aec05de9a778b2f3f4e94c57ea14567370` |
| **`aletheia audit-check --safety-scan --include-host-hygiene`** | `run_meta_wave2_p2b.py`, `test_meta_wave2_p2b.py`, `staged_phase2b/`, & receipts | **PASS:** `PYCACHE=0`, `0` `/home/` leaks, `0` bare `assert`s, `0` CRLF, `0` symlinks, `NON600=0` |

---

## 6. Post-Audit Execution Sequence (HELD Pending Blinded H4 Audit `CLEAR_FOR_LIVE_SPEND`)

1. **Zero-Spend Pre-Flight Verify (`$0.00`):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2_p2b.py" \
     --dry-run --mode chat --max-usd 33.50 --exclude-models muse-wonder-1.0,muse-spark-1.3
   ```
2. **Canary Gate (`<= $0.10`, `5` `muse-ember-1.0` rows, `~$0.009` actual):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2_p2b.py" \
     --phase2b-canary --mode chat --live --confirm-live-spend --run-live-lean \
     --exclude-models muse-wonder-1.0,muse-spark-1.3
   ```
3. **Adaptive Worst-Case Waves (`Wave 1..5`: `14 -> 6 -> 2 -> 1 -> 1` shards at A1 rate; strict `committed + wave_wc <= $33.50`):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 taskset -c 0-3 python3 -I -B "$HOME/Projects/expedition/scratch/meta_wave2_synth/run_meta_wave2_p2b.py" \
     --mode chat --live --confirm-live-spend --run-live-lean --concurrency 8 \
     --max-usd 33.50 --exclude-models muse-wonder-1.0,muse-spark-1.3
   ```
   *(Iterate Step 3 until `wave_summary.deferred_rows == 0` and `catalog_complete == true` — projected **`5` waves / `4` re-runs after Wave 1** `[14, 6, 2, 1, 1]` totaling `24` shards / `17,280` rows / `~$32.111631 <= $33.50 < $35.009188`. Each wave emits `wave_summary` with `selected_shard_names`, `deferred_shards`, `deferred_rows`, `remaining_headroom_after_wave_wc_usd`, and `post_wave_remaining_budget_usd`. Run `--verify-chat-offline --run-live-lean` if re-verifying offline at `$0.00`.)*
