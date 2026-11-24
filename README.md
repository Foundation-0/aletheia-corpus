# Foundation-0 / aletheia-corpus

Lossless, secret-scrubbed archival corpus of the Aletheia v2.0.0 multi-agent research swarm (`Incremental Sync Snapshot (20 Agents + Track S19a..S19d + Track S20a..S47 + Unified Operator Atlas + Portals 53-58 + Gemma 12B/E4B + Living Docs)`).

> **Visibility:** `INTERNAL` (`private: true`). All raw research logs, swarm messages, and transcripts are preserved verbatim except for deterministic `[REDACTED_SECRET:<kind>]` scrubbing of credential patterns and unrelated private-org identifiers to ensure GitHub Push Protection compliance and strict cross-org privacy isolation. Unrelated private-org data and `private-publish/` workspaces are strictly excluded.

## Snapshot Summary

- **Swarm Cutoff Seq:** `#1793` (`1793` board messages)
- **Agents Archived:** `20` (`transcript.jsonl` + `transcript_full.jsonl` each)
- **Compiled Corpus Files:** `3068` (`645.50 MiB` uncompressed, excluding root receipts/tooling)
- **Max Single File Size:** `51.65 MiB` (`transcripts/verifier/transcript_full.jsonl`, strictly `< 95 MiB`)
- **Secret Scrubbing:** `10955` tokens/fixtures redacted across `68` files; **`0` live secrets remaining** (verified by independent post-scrub scan in `SECRET_SCRUB_RECEIPT.json`)
- **Torus-Knot Analysis Integrated:** `track-s19a-torus-activity-tomography, track-s19b-torus-content-weaving, track-s19c-zone-b-fuzzer, track-s19d-aletheia-v21-magnetic-field-upgrades`

## Directory Layout

| Directory | Files | Uncompressed MiB | Contents |
| --- | ---: | ---: | --- |
| `swarm/` | `3` | `5.71` | Verbatim `board.jsonl`, `members.json`, `swarm.json` at recorded cutoff seq |
| `transcripts/` | `40` | `506.66` | Both `transcript.jsonl` and `transcript_full.jsonl` for all archived swarm agents |
| `tasks/` | `347` | `13.27` | All coordinator `task-*.log` runs (incl. East-Asia DeepSeek/GLM/Muse Zone-B runs) + `learning_proposal` |
| `expedition/` | `2397` | `83.03` | All authored expedition tracks (`track-s15c..s18`, `track-s20a..s47`), publications (`PUBLISHED_REGISTRY.json` + Papers #1-#9), `tools/alphaxiv_mcp.py`, living docs (`EXPEDITION_LIVING_LEDGER.md`, `docs/`, `verification/AUDIT_LOG.md`, `cartography/` incl. `UNIFIED_OPERATOR_ATLAS.md` & `PUBLIC_GITHUB_LANDING_PLAN.md` & Portals 1-58), public reviews (incl. `SILIQUANT_GEMMA12B_E4B_TOMOGRAPHY.md`), `aletheia-v2`, `aletheia-v21-proposals`, and `aletheia-research` plugin (strictly excluding `private-publish/`, private-org files/identifiers, and credential files) |
| `publish-branches-index/` | `261` | `36.34` | Exact `git diff <base>...HEAD` patches & commit metadata for every public local PR branch in `publish/` (strictly excluding `private-publish/` & private-org remotes) |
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
