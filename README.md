# Foundation-0 / aletheia-corpus

Lossless, secret-scrubbed archival corpus of the Aletheia v2.0.0 multi-agent research swarm (`Incremental PI-Requested Pre-Compaction Sync Snapshot (24 Agents + Complete Contiguous Track S20a..S105 incl. Frozen S95/S97/S98 + 695/695 Live Lean 4.36.0 Thms [aletheia#90] + notes/sphere_pi_forces_2026_11_25/ [10 files incl. PREREG V1/H5/H6] + SOP-12 EXPERIMENTATION_QUEUE + Fold Pass 28 Portal 111 + Living Docs)`).

> **Visibility:** `INTERNAL` (`private: true`). All raw research logs, swarm messages, and transcripts are preserved verbatim except for deterministic `[REDACTED_SECRET:<kind>]` scrubbing of credential patterns and unrelated private-org identifiers to ensure GitHub Push Protection compliance and strict cross-org privacy isolation. Unrelated private-org data, `private-publish/` workspaces, `local_raw_av/` raw audio/video captures, `.lake/` build artifacts, and `.safetensors`/model checkpoints are strictly excluded.

## Snapshot Summary

- **Swarm Cutoff Seq:** `#2772` (`2772` board messages)
- **Agents Archived:** `24` (`transcript.jsonl` + `transcript_full.jsonl` each)
- **Compiled Corpus Files:** `4238` (`971.80 MiB` uncompressed, excluding root receipts/tooling)
- **Max Single File Size:** `61.88 MiB` (`transcripts/verifier/transcript_full.jsonl`, strictly `< 95 MiB`)
- **Secret Scrubbing:** `12721` tokens/fixtures redacted across `68` files; **`0` live secrets remaining** (verified by independent post-scrub scan in `SECRET_SCRUB_RECEIPT.json`)
- **Torus-Knot Analysis Integrated:** `track-s19a-torus-activity-tomography, track-s19b-torus-content-weaving, track-s19c-zone-b-fuzzer, track-s19d-aletheia-v21-magnetic-field-upgrades`

## Directory Layout

| Directory | Files | Uncompressed MiB | Contents |
| --- | ---: | ---: | --- |
| `swarm/` | `3` | `8.93` | Verbatim `board.jsonl`, `members.json`, `swarm.json` at recorded cutoff seq |
| `transcripts/` | `48` | `785.21` | Both `transcript.jsonl` and `transcript_full.jsonl` for all archived swarm agents |
| `tasks/` | `456` | `13.68` | All coordinator `task-*.log` runs (incl. East-Asia DeepSeek/GLM/Muse Zone-B runs) + `learning_proposal` |
| `expedition/` | `3260` | `102.91` | All authored expedition tracks (`track-s15c..s18`, complete contiguous `track-s20a..s105` incl. newly frozen `S95` Specialist Foundry, `S97` Recursive Weight-Space Hill-Climb `aletheia#90`, `S98` 5-Org Trust-Boundary Unification, `S101`..`S105` Dual Chow Matroid, `695/695` live pure-Init Lean 4.36.0 kernel theorems, `Foundation-0/aletheia#79-#90` & shipped 5-org public Ready PRs), research notes (`notes/sphere_pi_forces_2026_11_25/` [10 files] incl. immutable SHA-256 locked `PREREG_SPHERE_PI_FORCES_V1.md`, `AMENDMENT1_H5.md`, `AMENDMENT2_H6.md`, scripts & benchmark logs), publications (`PUBLISHED_REGISTRY.json` + Papers #1-#9), `tools/{alphaxiv_mcp.py,tricontinent_vibe_audit.py}`, primary portal snapshots (`portals/wave4-20261124/`, `portals/wave4b-20261124/`), living docs (`EXPEDITION_LIVING_LEDGER.md`, `docs/` incl. `SOP-12` `ALETHEIA_POST_COMPACTION_RUNBOOK.md`, `peer-web/`, `verification/AUDIT_LOG.md`, `verification/reports/` incl. 12-family council `COLLAB-*`/`AUDIT-*`/`BULK-*`/`REDTEAM-R12-*`/`REVIEW-*`, `cartography/` incl. `EXPERIMENTATION_QUEUE.md` `EXP-Q01..Q07`, `UNIFIED_OPERATOR_ATLAS.md`, `PUBLIC_GITHUB_LANDING_PLAN.md`, Fold Pass 28 Portals 1-111), public reviews, `aletheia-v2`, `aletheia-v21-proposals`, and `aletheia-research` plugin (strictly excluding active WIP `track-s106*`, `private-publish/`, `local_raw_av/`, third-party portal clones, `.lake/`, `.safetensors`/weights, `hf-datasets/`, ELF/Mach-O binaries, private-org files/identifiers, and credential files) |
| `publish-branches-index/` | `451` | `60.58` | Exact `git diff <base>...HEAD` patches & commit metadata for every public local PR branch in `publish/` (strictly excluding `private-publish/` & private-org remotes) |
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
