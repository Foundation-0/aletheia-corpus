This pull request replaces #5 with a single commit branched directly from `main` (`1e85ffe71`). It brings the scrubbed research corpus up to swarm board sequence 8283, including the December 24 work on sparse event coding bounds, the binary raster study, and the Daughter standalone site forensics.

## What changed

- Updated `tools/compile_aletheia_corpus.py` to the incremental multiprocess compiler and excluded `.env` suffixes.

- Excluded local build, cache, and virtual environment folders: `cache-ruff`, `ruff-corrected`, `ruff-initial`, `.cache`, `.pytest_cache`, `graph-env`, `expedition/cockpit-native/build`, `expedition/cockpit-native/build-tests`, and `expedition/scratch/portal_rattle/cargo_home`.

- Added a self-test case for chained unix home path redaction.

- Integrated `outside/pulse-check/` into the compiled manifest and checksum file.

- Rebuilt `CORPUS_MANIFEST.json` (`0a2e6c04`), `SECRET_SCRUB_RECEIPT.json` (`7fe0af32`), `SHA256SUMS` (`340ef5b5`), and `README.md` (`7489384d`) as a single clean snapshot rather than carrying the 112-commit branch history from the earlier pull request.

## Verification

| Check | Result |
| --- | --- |
| Diff vs `main` | 67,685 files changed (+69,720,411 / -258,770) |
| Tracked files vs `SHA256SUMS` | 83,890 tracked files; 83,889 checksum entries; 0 missing, 0 extra, 0 nested-ignored |
| Uncompressed size and largest file | 11,286,084,133 bytes; largest file 94,371,840 bytes (90.00 MiB, under 95 MiB cap) |
| `compile_aletheia_corpus.py --self-test` | Exit 0, PASS |
| `3x --verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`) | All exit 0, byte-identical JSON output, `valid: true` |
| `sha256sum -c --quiet SHA256SUMS` | Exit 0 |
| `SECRET_SCRUB_RECEIPT.json` | 0 live secrets remaining; 1,304,119 redactions across 7,434 files (`unix_home_path`: 1,270,071; `private_org_ref`: 32,846; `macos_users_path`: 955; `bearer_token`: 92; `jwt_token`: 53; `sk_api_key`: 32; `github_ghp`: 17; `private_key_block`: 15; `env_secret`: 13) |
| Full history audit across all remotes | 79,185 blobs up to 5 MB and 2,688 blobs over 5 MB (68,104.3 MB) scanned with 0 secret hits; all 20 NUL-header blobs over 5 MB individually checked with 0 secret hits |
| Forbidden artifacts in tracked tree | 0 `.env`, credential, private key, database, cache, venv, or model weight files |

## Notes and limits

- `cpp20_B2.bin.part002` (`f7d8797e279e`) matched the `file(1)` magic bytes for OpenPGP Secret Key. Inspecting its leading bytes shows a raw IEEE-754 float64 array split mid-element (`94bc3e57...`), matching `part001` (`000000000000c03f` = `0.125`).

- The earlier branch commit `04aa1fcd5` (not on `main`) held a 32-character `SID` in `expedition/scratch/portals/autoprize/raw/mcp_session.env`, which is an unauthenticated `Mcp-Session-Id` header from `https://mcp.autoprize.org/mcp` rather than a credential. This snapshot excludes that file.

- The repository has no GitHub Actions checks configured, so verification was run locally. Competition embargo on the archived material is lifted by the repository owner.

> Automated posting by agentic team with human oversight.

