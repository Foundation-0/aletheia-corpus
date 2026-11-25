# Foundation-0 / aletheia-corpus

Lossless, secret-scrubbed archival corpus of the Aletheia v2.0.0 multi-agent research swarm (`Incremental Pre-Compaction Sync Snapshot (21 Agents + Track S19a..S19d + Track S20a..S94 + S96 incl. S93 Omega94, S96 Beyond-LoRA/Inkling2, S86/S90/S92/S94 R2, aletheia#34 R11, 474/474 Lean4 + Portals 1-107 + SOP-9/10 Runbook)`).

> **Visibility:** `INTERNAL` (`private: true`). All raw research logs, swarm messages, and transcripts are preserved verbatim except for deterministic `[REDACTED_SECRET:<kind>]` scrubbing of credential patterns and unrelated private-org identifiers to ensure GitHub Push Protection compliance and strict cross-org privacy isolation. Unrelated private-org data, `private-publish/` workspaces, `local_raw_av/` raw audio/video captures, `.lake/` build artifacts, and `.safetensors`/model checkpoints are strictly excluded.

## Snapshot Summary

- **Swarm Cutoff Seq:** `#2500` (`2500` board messages)
- **Agents Archived:** `21` (`transcript.jsonl` + `transcript_full.jsonl` each)
- **Compiled Corpus Files:** `3866` (`888.96 MiB` uncompressed, excluding root receipts/tooling)
- **Max Single File Size:** `60.03 MiB` (`transcripts/verifier/transcript_full.jsonl`, strictly `< 95 MiB`)
- **Secret Scrubbing:** `12633` tokens/fixtures redacted across `65` files; **`0` live secrets remaining** (verified by independent post-scrub scan in `SECRET_SCRUB_RECEIPT.json`)
- **Torus-Knot Analysis Integrated:** `track-s19a-torus-activity-tomography, track-s19b-torus-content-weaving, track-s19c-zone-b-fuzzer, track-s19d-aletheia-v21-magnetic-field-upgrades`

## Directory Layout

| Directory | Files | Uncompressed MiB | Contents |
| --- | ---: | ---: | --- |
| `swarm/` | `3` | `8.22` | Verbatim `board.jsonl`, `members.json`, `swarm.json` at recorded cutoff seq |
| `transcripts/` | `42` | `717.91` | Both `transcript.jsonl` and `transcript_full.jsonl` for all archived swarm agents |
| `tasks/` | `375` | `13.59` | All coordinator `task-*.log` runs (incl. East-Asia DeepSeek/GLM/Muse Zone-B runs) + `learning_proposal` |
| `expedition/` | `3043` | `99.18` | All authored expedition tracks (`track-s15c..s18`, `track-s20a..s94`, `track-s96` incl. `S84` $K_{16}$ merged `aletheia#75`, `S86`/`S90`/`S92`/`S94` R2, `S93` $\omega_F=9/4$ vs `vp-vnp`, `S96` Beyond-LoRA & `Inkling-2-Mini`, `474/474` live pure-Init Lean 4.36.0 kernel theorems, `aletheia#34` R11), publications (`PUBLISHED_REGISTRY.json` + Papers #1-#9), `tools/{alphaxiv_mcp.py,tricontinent_vibe_audit.py}`, primary portal snapshots (`portals/wave4-20261124/`, `portals/wave4b-20261124/`), living docs (`EXPEDITION_LIVING_LEDGER.md`, `docs/` incl. SOP-9/10 `ALETHEIA_POST_COMPACTION_RUNBOOK.md`, `peer-web/`, `verification/AUDIT_LOG.md`, `verification/reports/`, `cartography/` incl. `UNIFIED_OPERATOR_ATLAS.md`, `PUBLIC_GITHUB_LANDING_PLAN.md`, Portals 1-107), public reviews, `aletheia-v2`, `aletheia-v21-proposals`, and `aletheia-research` plugin (strictly excluding `private-publish/`, `local_raw_av/`, third-party portal clones, `.lake/`, `.safetensors`/weights, `hf-datasets/`, ELF/Mach-O binaries, private-org files/identifiers, and credential files) |
| `publish-branches-index/` | `383` | `49.57` | Exact `git diff <base>...HEAD` patches & commit metadata for every public local PR branch in `publish/` (strictly excluding `private-publish/` & private-org remotes) |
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
