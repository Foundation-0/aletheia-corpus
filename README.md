# Foundation-0 / aletheia-corpus

Lossless, secret-scrubbed archival corpus of the Aletheia v2.0.0 multi-agent research swarm (`Incremental Sync Snapshot (21 Agents + Track S19a..S19d + Track S20a..S87 + S89..S92 + S94 incl. S86 RTX3080 8GiB Stack, S91 Al-Tusi/K26, S94 Wave-6 + Portal 104 + Living Docs)`).

> **Visibility:** `INTERNAL` (`private: true`). All raw research logs, swarm messages, and transcripts are preserved verbatim except for deterministic `[REDACTED_SECRET:<kind>]` scrubbing of credential patterns and unrelated private-org identifiers to ensure GitHub Push Protection compliance and strict cross-org privacy isolation. Unrelated private-org data, `private-publish/` workspaces, `local_raw_av/` raw audio/video captures, `.lake/` build artifacts, and `.safetensors`/model checkpoints are strictly excluded.

## Snapshot Summary

- **Swarm Cutoff Seq:** `#2441` (`2441` board messages)
- **Agents Archived:** `21` (`transcript.jsonl` + `transcript_full.jsonl` each)
- **Compiled Corpus Files:** `3819` (`864.80 MiB` uncompressed, excluding root receipts/tooling)
- **Max Single File Size:** `58.71 MiB` (`transcripts/verifier/transcript_full.jsonl`, strictly `< 95 MiB`)
- **Secret Scrubbing:** `12565` tokens/fixtures redacted across `65` files; **`0` live secrets remaining** (verified by independent post-scrub scan in `SECRET_SCRUB_RECEIPT.json`)
- **Torus-Knot Analysis Integrated:** `track-s19a-torus-activity-tomography, track-s19b-torus-content-weaving, track-s19c-zone-b-fuzzer, track-s19d-aletheia-v21-magnetic-field-upgrades`

## Directory Layout

| Directory | Files | Uncompressed MiB | Contents |
| --- | ---: | ---: | --- |
| `swarm/` | `3` | `7.99` | Verbatim `board.jsonl`, `members.json`, `swarm.json` at recorded cutoff seq |
| `transcripts/` | `42` | `695.58` | Both `transcript.jsonl` and `transcript_full.jsonl` for all archived swarm agents |
| `tasks/` | `370` | `13.55` | All coordinator `task-*.log` runs (incl. East-Asia DeepSeek/GLM/Muse Zone-B runs) + `learning_proposal` |
| `expedition/` | `3005` | `98.11` | All authored expedition tracks (`track-s15c..s18`, `track-s20a..s87`, `track-s89..s92`, `track-s94` incl. `S84` $K_{16}$, `S85` Braess Unmasking, `S86` RTX 3080 4th-Order `8 GiB` Stack & `CCE-Det`, `S87` R2, `S89`–`S90` Heritage, `S91` Al-Tusi `CircularEP` Cure & $K_{26}$, `S92` Raw-Arabic $K_{12}$, `S94` Wave-6 Convergence), publications (`PUBLISHED_REGISTRY.json` + Papers #1-#9), `tools/{alphaxiv_mcp.py,tricontinent_vibe_audit.py}`, primary portal snapshots (`portals/wave4-20261124/`, `portals/wave4b-20261124/`), living docs (`EXPEDITION_LIVING_LEDGER.md`, `docs/`, `peer-web/`, `verification/AUDIT_LOG.md`, `verification/reports/`, `cartography/` incl. `UNIFIED_OPERATOR_ATLAS.md`, `PUBLIC_GITHUB_LANDING_PLAN.md`, Portals 1-104), public reviews, `aletheia-v2`, `aletheia-v21-proposals`, and `aletheia-research` plugin (strictly excluding `private-publish/`, `local_raw_av/`, third-party portal clones, `.lake/`, `.safetensors`/weights, `hf-datasets/`, ELF/Mach-O binaries, private-org files/identifiers, and credential files) |
| `publish-branches-index/` | `379` | `49.08` | Exact `git diff <base>...HEAD` patches & commit metadata for every public local PR branch in `publish/` (strictly excluding `private-publish/` & private-org remotes) |
| `torus-knot-analysis/` | `20` | `0.49` | Reflexive magnetic-field / torus-knot tracks (`track-s19a`..`track-s19d`) |

## Verification & Reproducibility

```bash
# Verify SHA-256 integrity of every file in the corpus
sha256sum -c SHA256SUMS

# Run independent fail-closed corpus, manifest, size-cap, and post-scrub verification
python3 -I -B tools/compile_aletheia_corpus.py --verify-only
python3 -I -O -B tools/compile_aletheia_corpus.py --verify-only
python3 -I -B -W error tools/compile_aletheia_corpus.py --verify-only
```
