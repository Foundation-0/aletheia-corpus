# Aletheia Ethos Update Receipt (`aletheia-ethos-updater`, `#7130` + `#7132`)

- **Date (UTC):** `2026-12-06` (`12:07Z`)
- **Mandate:** Formally bake all three PI standing architectural directives into `$HOME/.gemini/config/plugins/aletheia-research/`:
  1. **Build-in-Public PR-First Ethos (`SOP-11b` / `SOP-14` / `SOP-15` / `SOP-23`):** All 6 org repos (`siliconcordat`, `aska-physical`, `Foundation-0`, `Moissanite-Labs`, `Proven-Commons`, `ahrazzle`) are public ("build in public") and branch-protected (PR + peer review before merge). Push branches and open PRs freely as we work — focus cycles on real technical/scientific quality (real proofs, kernels, math/ML experiments, honest Law-4 reporting, passing tests, `lake build` + `leanchecker --fresh RC=0`, natural `apros` prose) and cut multi-round verification/sanitization meta-theater while keeping lean non-negotiables (`0` secrets/`chabi/*`, `0` host paths, `0` Meta `HOLD_PRIVATE_TOS` raw API outputs, `WEIGHTS=0`, `0` quarantined code). Reserve strict pre-spend / multi-arch blinded gates for real paid cloud/API spend (Modal H200, Brev, expiring Meta credits), public HF releases (`SOP-13`), and 3rd-party external repo PRs (`SOP-23`, PI sign-off required). Laws 1–5 scientific rigor stays 100% intact.
  2. **Active External-CLI Peer Collaboration & Cost-Quality Model Diversity (`SOP-11`, 8 CLIs / 13+ Families):** Elevate all 8 external CLIs (`devin`, `qwen`, `commandcode`, `vibe`, `hermes`, `opencode`, `muse`, `claude`) from read-only post-hoc auditors to first-class active peer collaborators for research, co-design, Lean theorem proving, code/kernel implementation, debugging, synthesis, and cross-family peer review (`H4` 0-Claude-on-RL/post-training/ES/LoRA-ES/quant/model-arch/inference/WSP 100% intact). Preserved all prior cost-quality harness research links (`scratch/CLI_PRICING_MASTER_MATRIX.md`, `CLI_PRICING_SCOUT_OPENCODE.md`, `CLI_PRICING_SCOUT_HERMES.md`, `SCOUT_PRICING_COMMANDCODE_OUT.md`, `docs/EXTERNAL_HARNESS_DELEGATION_MANUAL.md`, `cartography/COMPUTE_CREDITS.md`, `scripts/select_pareto_model.py`, `scripts/ext_worker_run.py`) and documented concrete RW + RO invocation patterns in `QUICK_REFERENCE.md` §6 and `profiles/engineer.md`.
  3. **Erlang/OTP Supervision Tree & Host Resource Admission Control (`SOP-20` / `K-06`, Addendum `#7132`):** Codified `poolboy`-style bounded concurrency pools on `31 GiB` RAM / `8 GiB` VRAM — (1) Heavy Model/GPU Pool max `1` slot (`heavy_model_loader.lock`, `MemAvailable >= 12 GiB`), (2) Lean Build/`leanchecker` Pool max `2` concurrent slots, (3) External CLI Harness Pool max `3` concurrent peers, (4) Active Swarm Worker Cap target `<= 5–6` workers (backpressure to `EXPERIMENTATION_QUEUE.md` at `MemAvailable < 8 GiB` or `load > 12`, draining/retiring `[done]` before admitting new ones) — plus Erlang/OTP `one_for_one` isolation (`let it crash` + clean teardown, `0` zombies), bounded `max_restarts`, explicit timeouts, and immediate `swarm kill` on `[done]`.
- **Spend:** `$0.00` (`0` paid API calls, `0` cloud GPU calls, `0` `/home/<user>` literals, `PYCACHE=0`)

## 1. Pre-Edit Backup (Rollback Anchor)
- **Backup Dir:** `$HOME/Projects/expedition/scratch/aletheia_ethos_backup_dec06/`
- **Pre-Edit Manifest:** `$HOME/Projects/expedition/scratch/aletheia_ethos_backup_dec06/SHA256SUMS_PRE_EDIT.txt` (`9` files snapshotted before any edits)

## 2. Modified Plugin Files, Byte Counts & SHA-256 Checksums

| File (`$HOME/.gemini/config/plugins/aletheia-research/...`) | Pre-Edit Bytes | Post-Edit Bytes | Cap / Headroom | Post-Edit SHA-256 |
|---|---:|---:|---|---|
| `rules/AGENTS.md` | `20,617` | **`21,374`** | `< 24,000 B` (`+2,626 B`) | `3803abf8c7c59387ade67efccbdbb0ed3cf614e3e067ea6f4f39241a33e5b40a` |
| `skills/aletheia-research/SKILL.md` | `23,362` | **`22,849`** | `< 24,000 B` (`+1,151 B`) | `8593e6a35a0dcccfb8e01dd116a989e056a2fff2cff0e90345a92f5c1eb5a520` |
| `skills/aletheia-research/references/QUICK_REFERENCE.md` | `27,483` | **`34,587`** | ref doc (no hard cap) | `be279bf7b3b7b390242a9c3077c082b465c1f669b812b5acc3129ddfbf8494a6` |
| `profiles/engineer.md` | `8,136` | **`8,755`** | `< 12,107` / `< 16,384 B` | `2ac3fc9673b10437dc85cd9d90a74163052d0c4a7e094d362bbc6cc9dee79df5` |
| `profiles/shipper.md` | `12,107` | **`7,839`** | `< 12,107` / `< 16,384 B` (`-4,268 B`) | `4e4273e4a7de2cb100087547e06355300f489c79c86d9d12b3bef94b9f0d917d` |
| `profiles/verifier.md` | `6,452` | **`5,279`** | `< 12,107` / `< 16,384 B` (`-1,173 B`) | `769262c05b63d9ac9a7d4806a7c236aad4751ffafd02ea7ae31902fe58eae3f1` |
| `profiles/council-router.md` | `10,273` | **`8,775`** | `< 12,107` / `< 16,384 B` (`-1,498 B`) | `f0e07641faa24588c500711ce23a051bb8d2d0cb0f2e45266183879ab27c3007` |
| `profiles/probe.md` | `8,863` | **`7,950`** | `< 12,107` / `< 16,384 B` (`-913 B`) | `df5aa65d562678c3dc29a11abe6d60ab0147fc9d5f528541566a2d6ce50863f5` |
| `profiles/README.md` | `6,852` | **`6,945`** | ref doc | `daee524d29c5b9fd490670d28690f37763e7d0aff299e43158753f2648e79077` |

*(All `11/11` shipped role profiles sit at `<= 8,775 B`, well under both `< 12,107 B` and `MAX_PROFILE_BYTES = 16,384 B`.)*

## 3. Validation & Verification Gates

- **`agy plugin validate --strict "$HOME/.gemini/config/plugins/aletheia-research"`:** **`PASS` (`RC=0`)** — `skills 1 · agents 0 · rules 1 · hooks 3 · mcpServers 0 · sidecars 0`.
- **`aletheia diagnose "$HOME/Projects/expedition" --check-sop12 --check-law2b --json`:** **`HEALTHY` (`health_score: 100.0`, `alert_count: 0`, `warning_count: 0`)**.
- **`scripts/reanchor_receipt.py --no-net`:** **`PASS`** (`AGENTS.md: 21374 B (headroom 2626 B of <24000)`, `diagnose: HEALTHY health=100.0 alerts=0 warn=0`).
- **Per-file `aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene`:** **`9/9` plugin files `PASS`** (`0` leaks, `0` safety findings, `0` CRLF, `0` `/home/<user>` literals, `PYCACHE=0`).
- **`3x -I` bit-exact script self-tests (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `worker_profile_loader.py --self-test` (`11/11` live profiles): `c3e3eabe7a45c24b` (bit-exact `3/3`).
  - `select_pareto_model.py --selftest` (`17` R5 controls): `e828ebd47e067691` (bit-exact `3/3`).
  - `post_compaction_reanchor.py --self-test`: `05e983a762d07f9d` (bit-exact `3/3`).
  - `host_resource_guard.py --self-test`: `03fbcfb49d13b2d4` (bit-exact `3/3`).
  - `ext_worker_run.py --dry-run`: **`8/8` CLIs verified** (`devin/fusion`, `qwen/qwen4-max`, `commandcode/thinkingmachines/inkling-2-mini`, `vibe/mistral-large-4-0`, `hermes/deepseek-v4.1-flash-1017`, `opencode/opencode/deepseek-v4.1-flash-free`, `muse/muse-wonder-1.0`, `claude/claude-opus-5-5 --scope systems`) + **`H4` fail-closed `RC=3`** on Claude RL prompt.
- **Unit test suites (`3x -I`):**
  - `tests/test_sop12_guard.py`: **`4/4 x 3 OK`** (`AGENTS.md < 24,000 B` + `SKILL.md < 24,000 B` verified).
  - `publish/aletheia-s168-velocity-engine/tests/test_aletheia_cli.py`: **`41/41 OK`** (`52.807s`).
  - `tests/test_context_hygiene.py` (`hooks/*.py` untouched): **`65/66` functional tests `PASS` across all `3x -I` modes** (`TestRobustness.test_latency_budget` wall-clock benchmark measured `29.4 ms / 25.7 ms / 29.2 ms` vs `25 ms` threshold strictly due to concurrent live host load `load average: 26.37`, `MemAvailable: 3.6 GiB`, `13` active swarm workers — exact contention motivating `#7132`'s Erlang/OTP admission-control directive; reported honestly per Law 4).

## 4. Changelog & Audit Log Updates
- Appended Kaizen card **`Kaizen #72`** to `$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md`.
- Appended permanent audit row **`ALETHEIA-ETHOS-UPDATE-DEC06`** to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
