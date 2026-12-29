# Finish Pass: End-of-Wave Ledger, Crystal, Kaizen Mechanical Sync & SOP-8 `aletheia-corpus` Sync (2026-12-29 00Z)

A prior sync worker (`BRIEF_WAVE_SYNC_DEC29_00Z.md`) already completed part of the ledger updates before hitting a turn cap. Inspect current state quickly (`tail` / `rg` — do NOT read giant files in full!) and cleanly finish any remaining items without duplicating already-recorded entries.

## Exact Checklist (Check First, Finish Only What Is Missing, Then Verify & Sync)
1. Check via `rg -n` whether these 5 shipped items and 3 completed/in-progress items are already recorded in `cartography/PI_IDEAS_LEDGER.md`, `cartography/EXPERIMENTATION_QUEUE.md`, `verification/AUDIT_LOG.md`, `cartography/UPSTREAM_PR_QUEUE.md`, and `cartography/crystals/coordinator_crystal.md`:
   - `LFM3-1.7B-SphereMap-LUT4-Deconv` HF (`87ea768a`) + `Moissanite-Labs/kernels#81` (`84ef1792`, 25/25 CI) + `#52` update (`issuecomment-8168078641`)
   - `ahrazzle/init-lean-437-sft-v2` HF (`8453673f`) + `Foundation-0/math0#447` (`529735bd`, 3/3 CI)
   - `Foundation-0/math0#448` (`QldpcHolonomy`, `72bb3512`, 3/3 CI, `313` theorems)
   - `GPU_STRIKE19` (`W3_FALSIFIED` + `M2` discovery) & `GPU_STRIKE20` (`M2` `PROMOTE_V2`, pending blinded audit) & `GPU_STRIKE21` (`IN_PROGRESS`)
   - `LubellMulticolour` (`85` new theorems, sporadic `n=6, k=4` `41/10`, fix pass -> re-audit pending) & `QldpcHook` (`IN_PROGRESS`)
   - Queued `#12705` correction (`isitsolved/lean-receipts` credit + `LubellMulticolour` link, pending blinded audit)
   Add ONLY what is missing (zero duplicates!). Verify `EXPERIMENTATION_QUEUE.md` open WIP `<= 25`.
2. Run and confirm `RC=0` on ALL 4 health/mechanical checks:
   - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py"`
   - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"`
   - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py"`
   - `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md --safety-scan --safety-max-file-bytes 33554432` (skip `--include-host-hygiene` per SOP-11)
3. Run the `SOP-8` `Foundation-0/aletheia-corpus` secret-scrubbed compiler into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus`:
   - Find the compiler script in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/` (e.g. `compile_aletheia_corpus.py` or `build_aletheia_corpus.py`), run it, verify `3x -I --verify-only`, `sha256sum -c SHA256SUMS` inside `publish/aletheia-corpus`, and `SECRET_SCRUB_RECEIPT.json` (`0` secrets, `0` conflicts).
   - If clean (`0` secrets, `0` conflicts) and `git status --porcelain` has changes in `publish/aletheia-corpus`: commit with `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "SOP-8 sync: math0#447-448, kernels#81, LFM3/Lean-SFT HF, Strike 19-20 & LubellMulticolour"` (ZERO `Co-Authored-By`) and `git push origin main`!
   - If ANY secret hit or conflict occurs, DO NOT push — log exact cause cleanly.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/WAVE_SYNC_DEC29_00Z_RECEIPT.md` (`<= 25` lines) with exact check RCs, WIP count, `SECRET_SCRUB_RECEIPT` secret count, and `publish/aletheia-corpus` commit SHA / push status.
