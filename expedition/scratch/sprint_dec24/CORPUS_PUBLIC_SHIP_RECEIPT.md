# Corpus Public Ship Receipt (`Foundation-0/aletheia-corpus`)

- **Branch / Commit:** `corpus/sync-2026-12-24-clean` @ `19c481811c392a82fb335966c7fe6ecb68edba5f` (base `main` `1e85ffe71`; 1 commit; `67,685` files changed, `+69,720,411/-258,770`; local worktree clean).
- **New PR (Option A):** https://github.com/Foundation-0/aletheia-corpus/pull/6 (`OPEN`, `MERGEABLE`, `no CI configured`).
- **Closed PR #5:** https://github.com/Foundation-0/aletheia-corpus/pull/5 (`CLOSED`, comment https://github.com/Foundation-0/aletheia-corpus/pull/5#issuecomment-8047046990).
- **Visibility Flip (`gh api repos/Foundation-0/aletheia-corpus`):** `{"full_name":"Foundation-0/aletheia-corpus","private":false,"visibility":"public"}`.
- **Digests:** `CORPUS_MANIFEST.json` `0a2e6c0485b638c551544ff03fdb92de44ff5ef03883eda510427074640a2352`, `SECRET_SCRUB_RECEIPT.json` `7fe0af321fdab564f82ab395c673f6f9cba1a69330ce69d2546ae6650249dbfc`, `SHA256SUMS` `340ef5b5d47e0fd5ae22f4b0c6e877ffd6ab7437f6097c57cd0bfd21b9bd72d2`, `README.md` `7489384d5b7d20fdd7caf71c921efa592a804bdcc4c3c85b3ee0bf588a585983`.
- **Compile & Verify (`SOP-8`/`SOP-11b`):** `--self-test` `RC=0`; `--include-torus` `RC=0` (`83,890` tracked files, `83,889` `SHA256SUMS` entries, `0` missing/`0` extra/`0` nested-ignored, `11,286,084,133` B, max `94,371,840` B = `90.00 MiB < 95 MiB`, `swarm_cutoff_seq=8283`, includes `LPI-334`/`LPI-335`/`math0#325`/`LPI-335b`/`KG-335E`/`DAUGHTER_SITE_FORENSICS.md`/`outside/pulse-check/`); `3x --verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`) `RC=0` byte-identical (`2.24-2.32s`); `sha256sum -c --quiet SHA256SUMS` `RC=0`.
- **Compiler Fixes:** Upgraded to `449d98806` incremental multiprocess compiler; excluded `.env` suffix and `cache-ruff`/`ruff-corrected`/`ruff-initial`/`.cache`/`.pytest_cache`/`graph-env`/`expedition/cockpit-native/{build,build-tests}`/`expedition/scratch/portal_rattle/cargo_home`; added chained `/home/` self-test.
- **`SECRET_SCRUB_RECEIPT.json`:** `live_secrets_remaining=0`, `passed=true`, `1,304,119` redactions across `7,434` files (`unix_home_path`: `1,270,071`, `private_org_ref`: `32,846`, `macos_users_path`: `955`, `bearer_token`: `92`, `jwt_token`: `53`, `sk_api_key`: `32`, `github_ghp`: `17`, `private_key_block`: `15`, `env_secret`: `13`, `aws_temp_key`: `5`, `authorization_header`: `5`, `aws_access_key`: `4`, `google_api_key`: `4`, `pypi_token`: `2`, `url_credentials`: `2`, `github_ghs`: `1`, `github_ghu`: `1`, `slack_token`: `1`); `0` `chabi/*`/`.env`/`HOLD_PRIVATE_TOS`/weights/DBs/merge conflicts in tracked tree.
- **`apros` Gate (`verify_apros_gate.py --dupes`):** `RC=0` (`0` fail, `0` warn) on staged & live PR `#6` body, staged & live `#5` closing comment, PR title, and commit message.
- **History Audit Notes:** `79,185` blobs `<=5 MB` (`0` hits) + `2,688` blobs `>5 MB` (`68,104.3 MB`, `0` hits); `04aa1fcd5` (not on `main`) held `mcp_session.env` (unauthenticated `mcp.autoprize.org` `Mcp-Session-Id` header, excluded from `#6`); `7188c80339:.envrc` is `0 B`.

## `#8281` Audit: All 20 `>5 MB` NUL-Header Blobs Across `--all --remotes` (`hits=[]` on 20/20)

| # | OID | Size | `file(1)` Magic Type | Hits | Path |
| --- | --- | --- | --- | --- | --- |
| 1 | `b5843169878a` | 90.00 MiB | `data` | `[]` | `expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20/cpp20_B2.bin.part006` |
| 2 | `4e0e43dfa18b` | 90.00 MiB | `data` | `[]` | `expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20/cpp20_B2.bin.part004` |
| 3 | `96eb3d4fa9be` | 90.00 MiB | `data` | `[]` | `expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20/cpp20_B2.bin.part003` |
| 4 | `ea07f2792d44` | 90.00 MiB | `data` | `[]` | `expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20/cpp20_B2.bin.part007` |
| 5 | `f7d8797e279e` | 90.00 MiB | `OpenPGP Secret Key` (FP64 `94bc3e57...`, FP) | `[]` | `expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20/cpp20_B2.bin.part002` |
| 6 | `5aef91069282` | 90.00 MiB | `data` | `[]` | `expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20/cpp20_B2.bin.part005` |
| 7 | `bc8d83b91020` | 90.00 MiB | `data` | `[]` | `expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20/cpp20_B2.bin.part001` |
| 8 | `7ea2553d37cf` | 89.93 MiB | `data` | `[]` | `expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20/cpp20_A.bin.part001` |
| 9 | `74d2a1c9df7f` | 72.65 MiB | `Zstandard compressed data (v0.8+)` | `[]` | `expedition/scratch/wave2_hexagon_lean_verify/proof_archive/proof/solve.ndjson.zst` |
| 10 | `92e1abdd84f6` | 22.50 MiB | `PDF document, version 1.4` | `[]` | `expedition/scratch/lpi271_claude56/claude56_model_card.pdf` |
| 11 | `c3494286fe9b` | 18.33 MiB | `Zstandard compressed data (v0.8+)` | `[]` | `expedition/scratch/wave2_hexagon_lean_verify/proof_archive/proof/statement.ndjson.zst` |
| 12 | `654c24c8ff9e` | 14.55 MiB | `XZ compressed data, checksum CRC64` | `[]` | `expedition/scratch/teorth_c1b_replay/upper/parent.bin.xz` |
| 13 | `4ad4c3961fd9` | 14.30 MiB | `data` | `[]` | `expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20/cpp20_B2.bin.part008` |
| 14 | `0df6dce47e0c` | 11.33 MiB | `Adobe Photoshop Color swatch` (int array `00000001...`, FP) | `[]` | `expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20/cpp20_A.bin.part002` |
| 15 | `072a2b1409f4` | 9.36 MiB | `PDF document, version 1.7` | `[]` | `expedition/scratch/lpi206_ml_campaign/batch_e_sources/2612.11920.pdf` |
| 16 | `3b7e11fdef25` | 7.65 MiB | `data` | `[]` | `expedition/scratch/portals/math0_pr291/.bsd-parity/OAI/NumberTheory/RankCircuits/EC/Disk.olean.private` |
| 17 | `fb6431a30658` | 7.61 MiB | `PNG image data, 780 x 73092` | `[]` | `expedition/scratch/lpi206_ml_campaign/site_previews_v2/home_mobile.png` |
| 18 | `dbba4111f38d` | 7.52 MiB | `PNG image data, 780 x 72924` | `[]` | `expedition/scratch/lpi206_ml_campaign/site_previews/home_mobile.png` |
| 19 | `b38b9f92231d` | 7.52 MiB | `PNG image data, 780 x 72924` | `[]` | `expedition/scratch/lpi206_ml_campaign/site_previews/home_mobile.png` |
| 20 | `364c5667ca82` | 6.90 MiB | `PDF document, version 1.7` | `[]` | `expedition/scratch/formal_papers_work/2611.16433v1.pdf` |
