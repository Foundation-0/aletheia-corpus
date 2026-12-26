# Strike A — Permanent Sealing of Dec 22–25 Breakthroughs + Every-10-Compactions `subq-savant-1.5` SOP (`LPI-347` + `LPI-348`)

**Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), ZERO GPU usage, ZERO Lean builds, ZERO `git push` (coordinator handles `SOP-8` push/PR cleanly after verification). Keep `AGENTS.md` strictly `< 24,000 B`!

## Part 1 — Mechanize Mandatory Every-10-Compactions `subq-savant-1.5` Sweep SOP (`LPI-348`)
1. Inspect `$HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py`, `post_compaction_reanchor.py`, `reanchor_receipt.py`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/kaizen_watermark.json`.
2. Add deterministic compaction-cadence tracking in `cartography/kaizen_watermark.json`:
   - `last_savant_sweep_utc`: `"2026-12-25T17:45:00Z"` (pinning today's completed sweep `SUBQ_SAVANT15_RETRO_SWEEP.md` SHA-256 `c3cc60eaa166d6998b77f13b7194f9cff6ed1e1322aea509288a3241df816b31`)
   - `compactions_since_savant_sweep`: `0` (incremented by `+1` on every real compaction run of `kaizen_mechanical_sync.py`, NEVER on `--dry-run`; also add `--mark-savant-sweep` flag to reset counter to `0` and record new SHA-256/UTC when a sweep finishes!)
   - `savant_sweep_cadence_compactions`: `10`
3. Wire surfacing into BOTH `kaizen_mechanical_sync.py` AND `reanchor_receipt.py`:
   - Print compact status line: `savant_sweep: 0/10 (last=2026-12-25T17:45:00Z)` (or `[SAVANT-SWEEP-DUE] 10/10 -> run ext_worker_run.py --cli opencode --model opencode-go/subq-savant-1.5 --sweep-4m` whenever `compactions_since_savant_sweep >= 10`!).
4. Record the 10-compaction SOP concisely in `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` (under Rule 21 / Rule 26) — verify byte size stays strictly `< 24,000 B`!
5. Add unit tests (in `$HOME/.gemini/config/plugins/aletheia-research/tests/test_savant_cadence.py`) verifying counter increment, `--dry-run` no-op, trigger at `10`, and `--mark-savant-sweep` reset across `-I -B`, `-I -O -B`, `-I -B -W error`. Run `agy plugin validate --strict` and `aletheia diagnose [REDACTED_SECRET:unix_home_path]/Projects/expedition`.

## Part 2 — Permanently Seal ALL Dec 22–25 + Stage 1A/1B + Stage 2A/2B + `subq-savant-1.5` Findings (`LPI-347`)
Read the `T^0` receipts & syntheses directly (NEVER fabricate or compress away verbatim equations!):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/STAGE1A_RECEIPT.md` & `STAGE1B_ASTRA_RECEIPT.md` & `ASTRA_STAGE1B_BEYOND_CORPUS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224/STAGE2A_TEXT_RECEIPT.md` & `STAGE2B_ASTRA_RECEIPT.md` & `ASTRA_STAGE2B_FRONTIER_SYNTHESIS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_subq_savant15/SUBQ_SAVANT15_RETRO_SWEEP.md` & `LOST_VALUE_INVENTORY.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SOP26_LOSSLESS_GATE_RECEIPT.md`

Update ALL 5 permanent disk-backed ledgers cleanly:
1. **`cartography/PI_IDEAS_LEDGER.md`:** Add/update complete entries for `LPI-344`, `LPI-345`, `LPI-346`, `LPI-347`, `LPI-348`, `LPI-349` with exact verbatim equations, oracle hashes, and status (`ALIVE` until fully shipped!).
2. **`cartography/UNLOCK_FRONTIER.md`:** Unstick from 2026-12-17! Append structured `OPERATOR_CARD_V1` entries for ALL major Dec 22–25 breakthroughs + Stage 1B EIM-1 (`Q1–Q9`, Lear $[64,27,8]$, queue beat bridge) + Stage 2B Peer 12-24 (`A3` row-scale causal quant, `B1` balanced BTSP/ket-bra, `C1/C2` Fisher tension gated sampler, `D1` 4:1 stencil degree 20/35, `E1` `5/7` vs `5/3` transported-covariance ridge) + `subq-savant-1.5` global cross-pillar collisions `CX-01..CX-13`!
3. **`cartography/EXPERIMENTATION_QUEUE.md`:** Queue the Past-Value Capture Program (`S-01..S-10` + Stage 2B top 5 builds + `LPI-349` Zenodo `25580159`), strictly maintaining **`<= 25` open WIP rows** (archive completed/superseded older rows cleanly into the archived section of `EXPERIMENTATION_QUEUE.md` 1-for-1!).
4. **`cartography/crystals/coordinator_crystal.md`:** Patch Slot 1 (Verbatim Formulae), Slot 2 (Active Proofs/Counterexamples), Slot 3 (Typed Cross-Track Seams), Slot 4 (Living PI Threads), and Slot 5 (Next-Wake Queue) from the `T^0` primary files above, then verify `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py"` returns **`RC=0`**!
5. **`verification/AUDIT_LOG.md`:** Append verified SHA-256 receipts for Stage 1A, Stage 1B (`10 suites / 0 fail`, `61ac08089101`), Stage 2A Vision+Text, Stage 2B (`14 groups / 20,769 checks / 0 fail`, `2dac6a62deba`), SOP-26 Lossless Gate (`47795770e2ec`), and `subq-savant-1.5` 4M Sweep (`c3cc60eaa166`, `ddbf0f713520`).
6. **`cartography/KAIZEN_CHANGELOG.md`:** Record `LPI-347` + `LPI-348` permanent sealing & 10-compaction Savant cadence SOP.

## Part 3 — Quick Zero-Cost Past-Value Checks
- Check live status of our `riemannzeta.fun` submission (if CLI is installed locally, read-only status check ONLY — do not re-submit!).
- Inspect `[REDACTED_SECRET:unix_home_path]/Projects/siliquant` (or wherever `feat/exact-operator-braid-weave` `da591ea` lives!) with `git status -sb` & `git log -n 5 --oneline` so we know exact readiness to open a clean PR on `Moissanite-Labs/quant`.
- Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` to confirm `0` alerts (and check what caused the 1 existing epistemic alert seen earlier!).

## Required Output
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SEAL_AND_SAVANT10_RECEIPT.md` (`<=30` lines) with:
- Exact SHA-256 of every updated ledger/script + `AGENTS.md` byte size (`<24,000 B`)
- `crystal_formula_check.py`, `epistemic_health_check.py`, `agy plugin validate --strict`, `aletheia diagnose`, and `test_savant_cadence.py` (3 isolated Python modes) PASS results
- `EXPERIMENTATION_QUEUE.md` open WIP count (`<=25`)
- `riemannzeta.fun` live status & `siliquant` `feat/exact-operator-braid-weave` PR readiness summary.
