# Brief: Final Seal for `LPI-362` + `Foundation-0/math0#345` + 2 Peer Posts + `aletheia-corpus` Sync

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition` (DO NOT hardcode user home paths in committed text; DO NOT `git push` — coordinator pushes standalone).

## Verified Facts & Receipts (T0 on disk)
- **PR #6:** `https://github.com/Foundation-0/math0/pull/345` (`feat/tripod-schur-reflection-wall`, commits `ebc313429acb02b5fd753e9feb50570a21f1b644` + `d925a2e`): 125 pure-`Init` Lean 4 theorems, `leanchecker --fresh Math0.TripodSchurReflectionWall` EXIT 0 in 43.761s, standard axioms `{propext, Classical.choice, Quot.sound}` only, 0 `sorry`/`axiom`/`native_decide`, 3-mode verifier byte-identical (`140f8ed48ce8e57a...`), `lossless_coverage_gate` `0` silently dropped, `apros` `0/0`. Receipt: `scratch/sprint_dec24/portals_1225/MATH0_TRIPOD_REFLECTION_RECEIPT.md`.
- **Peer Contributions Posted (PI-approved):**
  1. `https://github.com/1337isnot1337/solved-conjectures/issues/2932#issuecomment-8083206367` (`math0#343` verified tightenings).
  2. `https://github.com/Symbolia-Assurance/hybrid-cls-v2/issues/4` (2 verified boundary counterexamples on `v0.6.1`, strict `H4` zero-Claude).
- **Deep Why-Peel + Blinded Multi-Arch Audit Receipts:**
  - `scratch/sprint_dec24/portals_1225/PORTALS_1_TO_6_UNIFIED_WHY_PEEL.md` (`e8b28ecceadb`)
  - `scratch/sprint_dec24/portals_1225/DEEP_WHY_PEEL_AND_MISSED_CONVERGENCE_AUDIT.md` (`63ff99f56c58`)
  - `scratch/sprint_dec24/portals_1225/QWEN4_WHY_PEEL_AUDIT.md` (blinded independent audit catching GW scaling normalization, star vs Buneman tree codim, `b=1` Pisot restriction + Siegel bound, `dim>=4`, plus `M1` $H^2(A_5;C_2)=\mathrm{Out}(A_5)=C_2$, `M2` Galois trace + 5-coset $2T\subset 2I \Rightarrow 5395 = 5\cdot 167 + 4560$, `M3` rank-1 $P_\perp$ exact saturation + depth-only bypass $\sum\tau_i\sin\theta_i$).

## Tasks (In Order)
1. Update `cartography/PI_IDEAS_LEDGER.md` with `LPI-362` (all 6 portals + `math0#345` + peer posts + `M1`–`M3`; keep ML transfer threads `ALIVE` for `LPI-357`).
2. Update `cartography/PI_INBOX.jsonl` (`LPI-362` status/pointers; verify 100% valid JSONL).
3. Update `cartography/UPSTREAM_PR_QUEUE.md`: mark `Symbolia-Assurance/hybrid-cls-v2` Cycle 139 bugs as `POSTED` (`https://github.com/Symbolia-Assurance/hybrid-cls-v2/issues/4`) and note `1337isnot1337/solved-conjectures#2932#issuecomment-8083206367` `POSTED`.
4. Append `math0#345` + blinded multi-arch audit + `math0#344` fresh-kernel EXIT 0 update to `verification/AUDIT_LOG.md`.
5. Patch `cartography/crystals/coordinator_crystal.md` minimally (preserving Slot 1 verbatim equations; verify `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py"` RC 0!).
6. Verify `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` (`HEALTHY`, alerts=0, WIP `<=25`).
7. Run `compile_aletheia_corpus.py --include-torus` (`3x -I --verify-only`, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` `0` secrets) and DCO-commit (`git commit -s`) in `publish/aletheia-corpus` (DO NOT push!).
8. Write compact `<=20L` receipt to `scratch/sprint_dec24/portals_1225/LPI362_FINAL_SEAL_RECEIPT.md`.
