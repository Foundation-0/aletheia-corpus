# Foundation-0 / aletheia-corpus

Lossless, secret-scrubbed archival corpus of the Aletheia v2.0.0 multi-agent research swarm (`Incremental Rule-8 Sync Snapshot (25 Agents + Complete Contiguous Track S20a..S167, S168b..S176 incl. S171 [EXP-Q61a/b], S174 Stage-1 [EXP-Q60a/b], S175 [EXP-Q55] & S176 [EXP-Q52a/b] [active WIP S168-aletheia/S174-stage2/S175b excluded] + Hyperspheric Fold Passes 71-72 [Portals 1-211, 869 Web Nodes, 93,354 Cross-Org Edges, VALUE_CAPTURE_LEDGER v1.2.66, UNIFIED_OPERATOR_ATLAS sec 6.74-6.75, KAIZEN_CHANGELOG Cycle #3 & kaizen_watermark] + AUDIT-S168-EXP-Q56A-DELTA2 + Living Docs)`).

> **Visibility:** `INTERNAL` (`private: true`). All raw research logs, swarm messages, and transcripts are preserved verbatim except for deterministic `[REDACTED_SECRET:<kind>]` scrubbing of credential patterns and unrelated private-org identifiers to ensure GitHub Push Protection compliance and strict cross-org privacy isolation. Unrelated private-org data, `private-publish/` workspaces, `local_raw_av/` raw audio/video captures, `.lake/` build artifacts, and `.safetensors`/model checkpoints are strictly excluded.

## Snapshot Summary

- **Swarm Cutoff Seq:** `#4410` (`4410` board messages)
- **Agents Archived:** `25` (`transcript.jsonl` + `transcript_full.jsonl` each)
- **Compiled Corpus Files:** `6702` (`1478.06 MiB` uncompressed, excluding root receipts/tooling)
- **Max Single File Size:** `64.94 MiB` (`transcripts/verifier/transcript_full.jsonl`, strictly `< 95 MiB`)
- **Secret Scrubbing:** `15842` tokens/fixtures redacted across `113` files; **`0` live secrets remaining** (verified by independent post-scrub scan in `SECRET_SCRUB_RECEIPT.json`)
- **Torus-Knot Analysis Integrated:** `track-s19a-torus-activity-tomography, track-s19b-torus-content-weaving, track-s19c-zone-b-fuzzer, track-s19d-aletheia-v21-magnetic-field-upgrades`

## Directory Layout

| Directory | Files | Uncompressed MiB | Contents |
| --- | ---: | ---: | --- |
| `swarm/` | `3` | `13.52` | Verbatim `board.jsonl`, `members.json`, `swarm.json` at recorded cutoff seq |
| `transcripts/` | `50` | `1154.36` | Both `transcript.jsonl` and `transcript_full.jsonl` for all archived swarm agents |
| `tasks/` | `486` | `13.93` | All coordinator `task-*.log` runs (incl. East-Asia DeepSeek/GLM/Muse Zone-B runs) + `learning_proposal` |
| `expedition/` | `5548` | `214.75` | All authored expedition tracks (`track-s15c..s18`, `track-s20a..s167`, `track-s168b..s176` incl. `S166` [`aletheia#132` `15/15` CI GREEN, Delta-6 `PASS 0/0/0`], `S167` [Delta-2 `PASS 0/0/8`, `siliquant#128` `5/5` CI GREEN], `S168b` [`EXP-Q56b`], `S169`/`S169b` [Stage-1 EEG Kills + `94.35%` Krein], `S170` [`EXP-Q62a..c` `3/3 PROMOTE`], `S171` [`EXP-Q61a/b`], `S172` [`KG-A1` `3.0 bpw` KL `rho=+0.7339` & `EXP-Q63b` `PROMOTE`], `S173` [`EXP-Q64a/b` `2/2 PROMOTE`], `S174` Stage-1 [`EXP-Q60a/b` `2/2 PROMOTE`], `S175` [`EXP-Q55` `KG-3 PASS`], `S176` [`EXP-Q52a/b` `PROMOTE`], `track-s21h` & `S160`, `S106`–`S113` [raw `local_raw_av/`, `.npz`/`.npy`/`.s32le`/`.yuyv`/`.grey` and binaries strictly excluded], and shipped public Ready PRs), research notes (`notes/sphere_pi_forces_2026_11_25/`..`notes/portals_wave20_2026_11_26/`, `notes/portal_{a,b}_*`), Wave-22 dossiers, portals & specs (`scratch/wave22/pod_{a,b,c,d}/`, `scratch/wave22/portal_*` incl. `Portal 208` `DOSSIER_THEOPHYSEVAL.md`, `Portal 209` `DOSSIER_GALACTIC_ALGORITHMS.md`, `Portal 210` `DOSSIER_FLOW_CONTROL.md`, `Portal 211` `DOSSIER_PLC_FLOW_CODE.md` [`BINARY_PDF=0` on marked portals], `scratch/wave22/PROFILE_RESET_ARCHITECTURE.md`, `scratch/pass65_manifest.txt`..`scratch/pass68_manifest.txt`), preregistrations (`verification/prereg/`), publications (`PUBLISHED_REGISTRY.json` + Papers #1-#9 + `s161-affine-zpoly-counterexample`), `tools/`, primary portal snapshots (`portals/wave4-20261124/`, `portals/wave4b-20261124/`), living docs (`EXPEDITION_LIVING_LEDGER.md`, `docs/`, `peer-web/`, `verification/AUDIT_LOG.md`, `verification/reports/` incl. `AUDIT-*` through Pass 72 / `S166` D6 / `S167` D2 / `S168` D2), `cartography/` incl. `SHARED_WORKSPACE.md`, `EXPERIMENTATION_QUEUE.md`, `VALUE_CAPTURE_LEDGER.json` (`v1.2.66`), `KAIZEN_CHANGELOG.md` (Cycles `#1-#3`), `kaizen_watermark.json`, `UNIFIED_OPERATOR_ATLAS.md` (`§6.75`), `EPISTEMIC_WEB_INDEX.json/.md` (Hyperspheric Fold Pass 72 Portals 1-211, `869` nodes / `93,354` cross-org edges), `aletheia-v2`, `aletheia-v21-proposals`, and `aletheia-research` plugin (incl. `SOP-18..21` & `profiles/`, strictly excluding active mutating `track-s168-aletheia-*`/`track-s174-galactic-shadow-stage2`/`track-s175b-*`, `.sqlite`/`.db`, `private-publish/`, `local_raw_av/`, third-party portal clones, `.lake/`, `.safetensors`/weights, `hf-datasets/`, raw EEG/neuro binaries, ELF/Mach-O binaries, archives, private-org files/identifiers, and credential files) |
| `publish-branches-index/` | `595` | `81.01` | Exact `git diff <base>...HEAD` patches & commit metadata for every public local PR branch in `publish/` (strictly excluding `private-publish/` & private-org remotes) |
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
