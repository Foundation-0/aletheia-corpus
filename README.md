# Foundation-0 / aletheia-corpus

Lossless, secret-scrubbed archival corpus of the Aletheia v2.0.0 multi-agent research swarm (`Incremental Rule-8 Sync Snapshot (25 Agents + Complete Contiguous Track S20a..S167, S168b..S181, & S183 incl. S174 Stage-2 [EXP-Q60a/b Delta-3 PASS 0/0/5, continuum#13 6/6 CI GREEN], S175d [1.5B LoRA-ES 2/2 PROMOTE, 126.6% Mid-Stack Super-Retention], S175e [PARTIAL_PROMOTE_SELECTIVE, KG-S1 PASS / KG-S2 KILL], S179 [LoRA-A16 Tomography C1 +0 B 101.8%, BLOCKH4=CONFIRMED, D1 10.16%, Gemini-clean], S180/S180b [SiliNative/HoloSphere-V5 3/3 PROMOTE, 16/16 0 B-spill, 4.38e-8 Woodbury, 1,443.55 tok/s sm_86, 0.6687 ms boot], S181 [2I 11-design, 240/240 E8, 0.0 ES var, Phi_d QMC], & S183 [Inkling-2-Mini CPU Excavation & Pure-Q Roofline] [active WIP S168-aletheia/S180c/S182/S183b excluded] + SOP-22/CS-31 [forward_unlock_explorer.py, UNLOCK_FRONTIER.md, UNLOCK_TREE.json, 1,000 cards, 336 paths] + Kaizen #5-#6 + NO-CLAUDE-ON-RL & FORENSIC-CLAUDE-SWITCH-POLLUTION-AUDIT.md + Hyperspheric Fold Passes 74-75 [Portals 1-222, 891 Web Nodes, 97,277 Cross-Org Edges, VALUE_CAPTURE_LEDGER v1.2.69, UNIFIED_OPERATOR_ATLAS sec 6.77-6.78, KAIZEN_CHANGELOG Cycles #5-#6 & kaizen_watermark] + AUDIT-S168-EXP-Q56A-DELTA4 + AUDIT-S174-EXP-Q60-S2-DELTA2/3 + Living Docs)`).

> **Visibility:** `INTERNAL` (`private: true`). All raw research logs, swarm messages, and transcripts are preserved verbatim except for deterministic `[REDACTED_SECRET:<kind>]` scrubbing of credential patterns and unrelated private-org identifiers to ensure GitHub Push Protection compliance and strict cross-org privacy isolation. Unrelated private-org data, `private-publish/` workspaces, `local_raw_av/` raw audio/video captures, `.lake/` build artifacts, and `.safetensors`/model checkpoints are strictly excluded.

## Snapshot Summary

- **Swarm Cutoff Seq:** `#4498` (`4498` board messages)
- **Agents Archived:** `25` (`transcript.jsonl` + `transcript_full.jsonl` each)
- **Compiled Corpus Files:** `6805` (`1487.20 MiB` uncompressed, excluding root receipts/tooling)
- **Max Single File Size:** `64.94 MiB` (`transcripts/verifier/transcript_full.jsonl`, strictly `< 95 MiB`)
- **Secret Scrubbing:** `15851` tokens/fixtures redacted across `116` files; **`0` live secrets remaining** (verified by independent post-scrub scan in `SECRET_SCRUB_RECEIPT.json`)
- **Torus-Knot Analysis Integrated:** `track-s19a-torus-activity-tomography, track-s19b-torus-content-weaving, track-s19c-zone-b-fuzzer, track-s19d-aletheia-v21-magnetic-field-upgrades`

## Directory Layout

| Directory | Files | Uncompressed MiB | Contents |
| --- | ---: | ---: | --- |
| `swarm/` | `3` | `13.75` | Verbatim `board.jsonl`, `members.json`, `swarm.json` at recorded cutoff seq |
| `transcripts/` | `50` | `1157.40` | Both `transcript.jsonl` and `transcript_full.jsonl` for all archived swarm agents |
| `tasks/` | `487` | `13.93` | All coordinator `task-*.log` runs (incl. East-Asia DeepSeek/GLM/Muse Zone-B runs) + `learning_proposal` |
| `expedition/` | `5648` | `220.31` | All authored expedition tracks (`track-s15c..s18`, `track-s20a..s167`, `track-s168b..s181`, `track-s183` incl. `S166` [`aletheia#132` `15/15` CI GREEN, Delta-6 `PASS 0/0/0`], `S167` [Delta-2 `PASS 0/0/8`, `siliquant#128` `5/5` CI GREEN], `S168b` [`EXP-Q56b`], `S169`/`S169b` [Stage-1 EEG Kills + `94.35%` Krein], `S170` [`EXP-Q62a..c` `3/3 PROMOTE`], `S171` [`EXP-Q61a/b`], `S172` [`KG-A1` `3.0 bpw` KL `rho=+0.7339` & `EXP-Q63b` `PROMOTE`], `S173` [`EXP-Q64a/b` `2/2 PROMOTE`], `S174` Stage-1/Stage-2 [`EXP-Q60a/b` Delta-3 `PASS 0/0/5`, `continuum#13` `6/6` CI GREEN], `S175` [`EXP-Q55` `KG-3 PASS`], `S175b` [`EXP-Q55b` `KG-E3 PASS`], `S175c` [`EXP-Q55c` `KG-L1 PASS` zero-backprop `7/7`], `S175d` [`EXP-Q55d` `2/2 PROMOTE`, `126.6%` mid-stack], `S175e` [`EXP-Q55e` `PARTIAL_PROMOTE_SELECTIVE`, `KG-S1 PASS`/`KG-S2 KILL`], `S176` [`EXP-Q52a/b` `PROMOTE`], `S177` [`EXP-Q71a/b/c` `3/3 PROMOTE` fluid/PLC flow engine], `S178` [`EXP-Q72a/b/c` `3/3 PROMOTE` `20/20` Convergence Engine + `ULTIMATE_FORM_BLUEPRINT.md`], `S179` [`EXP-Q73a..d` tomography `C1` `+0 B` `101.8%`, `BLOCKH4=CONFIRMED`, `D1` `10.16%`, Gemini-clean], `S180`/`S180b` [`EXP-Q74a..d` `SiliNative`/`HoloSphere-V5` `16/16` `0 B`-spill, `4.38e-8` Woodbury, `1,443.55 tok/s` `sm_86`, `0.6687 ms` boot], `S181` [`EXP-Q75a..c` `2I` 11-design, `240/240` `E_8`, `0.0` ES var, `Phi_d` QMC], `S183` [`EXP-Q77` `Inkling-2-Mini` pure-`Q` roofline], `track-s21h` & `S160`, `S106`–`S113` [raw `local_raw_av/`, `.npz`/`.npy`/`.s32le`/`.yuyv`/`.grey` and binaries strictly excluded], and shipped public Ready PRs), research notes (`notes/sphere_pi_forces_2026_11_25/`..`notes/portals_wave20_2026_11_26/`, `notes/portal_{a,b}_*`), Wave-22 dossiers, portals & specs (`portal_vixhal_baraiya/`, `portal_riemann_rev/`, `portal_a105720_maymin/`, `portal_batch_216_222/` covering `Portals 212–222` [`BINARY_PDF=0`], `scratch/wave22/pod_{a,b,c,d}/`, `scratch/wave22/portal_*` incl. `Portal 208`..`211` [`BINARY_PDF=0` on marked portals], `scratch/wave22/PROFILE_RESET_ARCHITECTURE.md`, `scratch/pass65_manifest.txt`..`scratch/pass68_manifest.txt`), preregistrations (`verification/prereg/`), publications (`PUBLISHED_REGISTRY.json` + Papers #1-#9 + `s161-affine-zpoly-counterexample`), `tools/` & `tests/` (incl. `SOP-22`/`CS-31` `forward_unlock_explorer.py`), primary portal snapshots (`portals/wave4-20261124/`, `portals/wave4b-20261124/`), living docs (`EXPEDITION_LIVING_LEDGER.md`, `docs/`, `peer-web/`, `verification/AUDIT_LOG.md`, `verification/reports/` incl. `AUDIT-*` through Pass 75 / `S168` D4 / `S174` D2–D3 / `FORENSIC-CLAUDE-SWITCH-POLLUTION-AUDIT.md`), `cartography/` incl. `SHARED_WORKSPACE.md`, `EXPERIMENTATION_QUEUE.md`, `VALUE_CAPTURE_LEDGER.json` (`v1.2.69`), `UNLOCK_FRONTIER.md` & `UNLOCK_TREE.json` (`SOP-22`/`CS-31`, `1,000` cards, `336` paths), `KAIZEN_CHANGELOG.md` (Cycles `#1-#6`), `kaizen_watermark.json`, `UNIFIED_OPERATOR_ATLAS.md` (`§6.78`), `EPISTEMIC_WEB_INDEX.json/.md` (Hyperspheric Fold Pass 75 Portals 1-222, `891` web nodes / `97,277` cross-org edges; `epistemic_rag.sqlite` `944` RAG nodes strictly excluded as `.sqlite`), `aletheia-v2`, `aletheia-v21-proposals`, and `aletheia-research` plugin (incl. `SOP-18..22`, `NO-CLAUDE-ON-RL`, & `profiles/`, strictly excluding active mutating `track-s168-aletheia-*`/`track-s180c-*`/`track-s182-*`/`track-s183b-*`, `.sqlite`/`.db`, `private-publish/`, `local_raw_av/`, third-party portal clones, `.lake/`, `.safetensors`/weights, `hf-datasets/`, raw EEG/neuro binaries, ELF/Mach-O binaries, archives, private-org files/identifiers, and credential files) |
| `publish-branches-index/` | `597` | `81.31` | Exact `git diff <base>...HEAD` patches & commit metadata for every public local PR branch in `publish/` (strictly excluding `private-publish/` & private-org remotes) |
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
