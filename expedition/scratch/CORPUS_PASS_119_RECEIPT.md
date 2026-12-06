# Corpus Pass #119 Receipt (`HBRI` + Reality Spelunking `Wave-A/B` `89 -> 106` Card Merge & `aletheia-corpus` Sync)

- **Swarm Brief:** `#6805` (`scratch/BRIEF_corpus_pass_119.md`), executed by `corpus-pass-119`.
- **Date / Cutoff:** `2026-12-05`, swarm cutoff `seq 6812` (`6,808` archived swarm messages across `track-s19a..s19d` + main expedition).

## 1. Blinded-Certified (`PASS 0|0`) Card Sources & `89 -> 106` Merge

`P474` was already assigned in `cartography/frontier_portals.md` (`ahrazzle/soko`), so all `17` blinded-certified cards were merged sequentially as `P475..P491` via `scratch/merge_dec05_pass119_cards.py` (`sha256:382cc96e149c2d64ef920ff22ccb43b77e6f90940be5b735c09f88767c3b8406`) with `0` duplicate IDs, `0` smuggled `cancels_locks`, and `0` fabricated status tags:

1. **Pre-Merge Baseline:** `cartography/operator_cards.json` (`89` cards, `ingested_cli_cards: 30`, `sha256:9700b8eead7ba978ca597fb88a5f563f8551cf0de1fa775f56c56036510d4b43`, deterministic payload `b2c0db35897c9356cabcd6ff1aa23f870de9733897f4b014d6e12f55049ce530`).
2. **`HBRI` Portal + Plato's Key (`4` cards -> `P475..P478`):** `scratch/CARDS_PORTAL_PLATOS_KEY.json` (`sha256:fd05a6c3b5941343ad7fc1225e19e57b622779a3b304a84b234bcc481b12a916`), audited by `verification/reports/AUDIT_HBRI_STAGE1_R3_DEC05.md` (`sha256:7430ea5270f0aaaa5b73ea1a21e8ec489b57db7165e0cfb9e52ddee3335cfd05`, `PASS`, `P0:0 | P1:0 | P2:11`).
3. **Reality Spelunking `Wave-A` `R1..R7` (`7` cards -> `P479..P485`):** `scratch/CARDS_REALITY_FRONTIER_CANDIDATES.json` (`sha256:1529475c94588fc4092cb2007a7ed1f55c5d1889273ab3dd66ffe44d1ed5a8b5`), audited by `verification/reports/AUDIT_REALITY_WAVEA_R3_DEC05.md` (`sha256:52c3a196d6210f3084842a2032b68995ee406bc46fb13ef22e6d8f8a4f3d6831`, `PASS`, `P0:0 | P1:0 | P2:0`).
4. **Reality Spelunking `Wave-B` `R8..R13` (`6` cards -> `P486..P491`):** `scratch/CARDS_REALITY_WAVEB_CANDIDATES.json` (`sha256:4269e9f6c466298fe0c141928a2b899d666e50a03d970346ebe3903dfb277837`), audited by `verification/reports/AUDIT_REALITY_WAVEB_R3_DEC05.md` (`sha256:1bb47fc3ae6f82dbaeb81d341e5bb5c57e7947be9f018ad5a471c31f82062359`, `PASS`, `P0:0 | P1:0 | P2:9`).
5. **Post-Merge Replay Determinism:**
   - Run 1 (`scratch/merge_dec05_pass119_run1.json`): `pre_count=89 -> post_count=106` (`added=17`, `skipped=0`, `ingested_cli_cards: 30 -> 47`).
   - Run 2 (`scratch/merge_dec05_pass119_run2.json`): `added=0`, `skipped=17` (idempotent).
   - Updated `cartography/operator_cards.json`: `sha256:592ae5cb9fb93cf66d6abab0b75c8d3d7524e936c0b886dd0cf57ca1ea699118`, deterministic payload `5a1aa5c24ad28793168b8554be3fdc80ef266eec0cb432a951ece12f9c004430`.
   - Non-resurrecting `1/1` evidence tags (`STAGE1_EXACT_Q`, `STAGE1_15_SEED_EXACT_Q`, `META_AUDIT_EXACT_Q`) added to `tools/braid_matcher.py` (`sha256:0407884b1defe80c20990324f7fc1b2d36cfbb17aae0ddc952f0bd6e108c7507`) and `scratch/sili_standby_accel/bench_native_kernels.py` (`20/20`, `sha256:c52002003925e23060ccab224e514ecda43fb16cfc53c5f83da4e382252bedba`). `Wave-B` retains `BLIND_15_SEED`.

## 2. Whole-`106` `braid_matcher` & C11 Native `braid_hypergraph` Parity (`3x -I` Bit-Exact)

| Metric | `89` Baseline | `106` Merged | Delta | Notes |
| --- | ---: | ---: | ---: | --- |
| Pairwise Unlocks | `328` | `353` | `+25` | `+23` HBRI (`P478 +12`, `P477 +7`, `P475 +3`, `P476 +1`), `+2` Wave-A (`P480`) |
| Cross-Pillar Unexplored Pairs | `231` | `252` | `+21` | `#1` `P478 -> P454` (`3096/65 = 47.6308`), `#2` `P477 -> P476` (`548/15 = 36.5333`) |
| Triplewise Unlocks | `484` | `553` | `+69` | `+47` HBRI + `+22` Wave-A (`P480`) + `+0` Wave-B |
| Cross-Pillar Unexplored Triples | `387` | `453` | `+66` | `#1` global `P478+P463 -> P472` (`11517/325 = 35.4369`) |
| Transitive 2-Hop / 3-Hop | `689` / `1319` | `754` / `1475` | `+65` / `+156` | Cross-pillar unexplored `609` / `1223` |
| Firewall Rejections | `20` | `24` | `+4` | `P476` x2 on `P465`, `P478` x2 on `EVAL_AWARENESS_STEALTH` |
| Permanently Firewall-Blocked | `5` | `7` | `+2` | `P465` nullspace & unwhitened ill-conditioning locks |
| Unresolved Locks (`--match-all`) | `49` | `63` | `+14` | Open walls (`--resurrect-kills`): `44 -> 68` (`+24`) |
| Resurrection Candidates | `58` | `58` | `+0` | Non-resurrecting `1/1`; transitive 2-hop `20 -> 20` |
| DI-Flagged Braids | `2029` | `2346` | `+317` | Full guard propagation across new braids |

- **3-Mode Python Determinism (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `tools/braid_matcher.py --selftest` (`14/14` R5 PASS): `8acc77284d67aa6f7a3a18b78092d4408d9709fb2b52828a0d474550dd761b30` (`scratch/braid_matcher_106_selftest.json`)
  - `--match-all`: `8286bb1c208f218565ae98b4ed1a9c6e533adb3d02dd4f8acce3da4d143a65de` (`scratch/braid_matcher_106_match_all.json`)
  - `--resurrect-kills`: `90461284998c6dabb7dcabd0a857bde49921b06a2e853c2c16692c3fd49d566a` (`scratch/braid_matcher_106_resurrect.json`)
  - `--emit-top-braids 5`: `7cefaeb6c7e5c9fe30dd16aa792444aa9252d23d979442d1cd378766438184eb` (`scratch/braid_matcher_106_top5.json`)
  - `tools/forward_unlock_explorer.py --self-test --json`: `77decefa3a57b824668e42a51f510a36eccf7e9f328509cc6b03ddfb1a8cab62`
- **Native C11 AVX2 `braid_hypergraph` Parity (`3x -I` exact SHA `0392a03c8898be18e6fd6ec986aca3faef4c2a9f92cf2c5aae96c4cabc80d526`):**
  - `checksum_fnv1a: 0x49042ddeb33660f7`, `exact_set_and_q_parity_c11: true`, `0.1037 ms` C11 AVX2 vs `14.791 ms` Python pair+triple (`142.63x` speedup; full `--match-all` `116.87 ms`), plus `./scratch/sili_standby_accel/build/test_braid_san` (`ASan+UBSan`) `PASS` (`8/8` R5 controls, `pairs=2 triples=1 rejs=1`).
- **Updated Cartography Ledgers:**
  - `cartography/REALITY_SPELUNKING_ATLAS.md` (`sha256:dc359f06f523c9e8f255afaa6b7fe79bc75f7c141be1e87a65e844b79e949134`): `106`-card baseline, `R1..R13` set to `STAGE1_BLINDED_PASS` with exact audit report SHAs (`52c3a196`, `1bb47fc3`), `[x] M5`.
  - `cartography/UNLOCK_FRONTIER.md` (`sha256:cda98083b86e2dc538fd6e3fb69e26b7abae95689faa483823acefe3a14673a3`): appended `§33`.
  - `cartography/frontier_portals.md` (`sha256:6ec55b2baa858764a10c7acf3e81c10d42333231433b56acb18f4d1b8b73e282`): appended `Portals 475–491`.

## 3. `SOP-8` Secret-Scrubbed `Foundation-0/aletheia-corpus` Pass #119 Push (`PR #1`)

- **Compiler Updates (`publish/aletheia-corpus/tools/compile_aletheia_corpus.py`, `sha256:b13d8174677f83d7d80280c316dec4b0aa72a9a8f52f004373b290e01929e4de`):** Added `.bundle` exclusion (keeping `sili_vertical_prepub_backup.bundle` out of the public corpus), excluded active concurrent WIP dirs (`hbri_lean4`, `soko_packed24_transfer`, `meta_wave2_synth/staged/{results_chat,archive_r6_canary}`), and registered stage label `sync-dec05-hbri-reality-r13-pass119`.
- **Self-Test & Compile & Verify Determinism (`3x -I` `-B`, `-O -B`, `-B -W error`):**
  - `--self-test` (`3x` identical): `91cf20bbbedba64f68fa169b3496112a17ccdc78db5ef30a02f0475abeb611cc`
  - Build: `--include-torus --stage-label sync-dec05-hbri-reality-r13-pass119` (`15,074` tracked files, `15,072` in `CORPUS_MANIFEST.json`, `2,197,613,961` manifest bytes / `2,203,725,424` total bytes, max single file `86,691,506` B `< 95 MiB`, `0` deletions).
  - `--verify-only` (`3x` identical): `df392fa097af2935f939f6334b3ccb16d4a1023c37b87461855f5ca5f3f45c70` (`live_secrets_remaining: 0`).
  - `sha256sum -c SHA256SUMS --quiet`: `SHA256SUMS_OK`.
  - `SECRET_SCRUB_RECEIPT.json` (`sha256:00e82b0255a1f3b33a240bff44dc9bb2e5d97f40c9d5084695522cca74d53c08`): `live_secrets_remaining: 0`, `total_redactions: 602,406` across `1,220` files (`unix_home_path: 586,351`, `private_org_ref: 15,860`, `bearer_token: 92`, `macos_users_path: 29`, `sk_api_key: 22`, `github_ghp: 16`, `private_key_block: 12`, `jwt_token: 9`, `env_secret: 8`, `authorization_header: 3`, `aws_access_key: 3`, `github_ghu: 1`).
  - Corpus Hygiene: `WEIGHTS=0`, `BUNDLES=0`, `ELF=0`, `PYCACHE=0`, `DOTLAKE=0`, `DELETED=0`.
- **Root Artifact SHA-256 Digests (`publish/aletheia-corpus/`):**
  - `README.md`: `b7d416fa5bd988cd474ff14a10a1e52102a4c1775c12564527a002ad59c6c4fe`
  - `SECRET_SCRUB_RECEIPT.json`: `00e82b0255a1f3b33a240bff44dc9bb2e5d97f40c9d5084695522cca74d53c08`
  - `CORPUS_MANIFEST.json`: `2aa8b869691fcede73ccfd184c0864779649ed73023fd9e55fd2b92b6751c218`
  - `SHA256SUMS`: `8e83faef8325c0512ea5991c9fcd47df7e15914057b99c6a6da7e0ec18026a58`
- **Remote Push & PR Verification (`Foundation-0/aletheia-corpus`):**
  - Fast-forward commit on `corpus/bulk-initial-import`: `2660ca88 -> 2ec5921b1f46e6d7a78dc90b35dbe598210e8875` (`503 files changed, +113531/-5940`).
  - `PR #1` (`corpus/bulk-initial-import` -> `main`): `state: OPEN`, `mergeable: MERGEABLE`, `mergeStateStatus: CLEAN`, `merge-tree` vs `origin/main` `da146018d4544c3bca586291333bdc0d2d7c5acf` (`0` conflicts).
  - `origin/main`: strictly untouched at `e63ac7cf01d8f6543daa8136838fc7b0a76a4730`.
  - `PR #2` (`outside/pulse-check-prereg`): strictly untouched at `425ab56f49b903f0aad92a00d0d248928f64a115` (`state: OPEN`, `mergeable: MERGEABLE`, `mergeStateStatus: CLEAN`).

## 4. Single-Path `aletheia audit-check --safety-scan` Verification

- `PASS` on `cartography/operator_cards.json`, `cartography/REALITY_SPELUNKING_ATLAS.md`, `cartography/UNLOCK_FRONTIER.md`, `tools/braid_matcher.py`, `scratch/sili_standby_accel/bench_native_kernels.py`, `scratch/merge_dec05_pass119_cards.py`, `scratch/analyze_braid106.py`, and `publish/aletheia-corpus/{README.md,SECRET_SCRUB_RECEIPT.json,CORPUS_MANIFEST.json,SHA256SUMS,tools/compile_aletheia_corpus.py,expedition/cartography/frontier_portals.md,expedition/cartography/operator_cards.json,expedition/scratch/analyze_braid106.py}`.
- `PASS --safety-scan --include-host-hygiene` on `scratch/CORPUS_PASS_119_RECEIPT.md`. (Note: live `cartography/frontier_portals.md` carries `5` pre-existing host-path citations in earlier portals `L5-6`, `L112`, `L121`, `L786`, all scrubbed cleanly in `publish/aletheia-corpus/expedition/cartography/frontier_portals.md` which passes `audit-check` with `0` leaks.)
