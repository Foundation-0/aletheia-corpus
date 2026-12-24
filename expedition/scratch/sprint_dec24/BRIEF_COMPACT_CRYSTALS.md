# Task: Compact Oversized Mind Crystals (`coordinator_crystal.md` & `definition-root.md`) + Clean `/tmp/hk_work`

`kaizen-delta-5` caught a P0 crystal-cap alert:
- `~/Projects/expedition/cartography/crystals/definition-root.md` = `35,572 B` (`> 32,768 B` -> `WARN(2/3)`)
- `~/Projects/expedition/cartography/crystals/coordinator_crystal.md` = `32,764 B` (`4 B` headroom!)

Write a compact `<=15L` receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_CRYSTAL_COMPACT.md`

---

## Steps
1. Read both crystals (`cartography/crystals/coordinator_crystal.md` and `cartography/crystals/definition-root.md`) and run `python3 -I -B ~/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py` first to see exact current checks and line/byte thresholds.
2. Compact BOTH files strictly below **`26,000 B`** (`< 26 KiB`, giving `> 6.7 KiB` headroom under the `32,768 B` ceiling) while obeying SOP-17:
   - Keep all 5 required slots (`Verbatim Formulae`, `Active Proofs/Counterexamples`, `Typed Cross-Track Seams`, `Living PI Threads`, `Next-Wake Queue`).
   - **NEVER** drop or paraphrase verbatim equations / exact rational constants (`32761/20736`, `1/2`, `TV=1/2`, `W4A16_g128`, `17.94/20.29/23.64`, `2.035x/0.638x`, `90.84%/99.77%`, `10,561.77`, `H_a=H+aI`, `S_d`, `P537/P538`, etc.) — compress ONLY verbose prose, redundant completed-history bullets, and stale closed items!
   - Update `Next-Wake Queue` and `Living PI Threads` to reflect Dec 24 current state cleanly (`LPI-325d`, `LPI-327`, `aletheia-corpus` Option A).
3. Run `python3 -I -B ~/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py` and confirm **ALL crystals PASS (`3/3 PASS`, `0 WARN`, `RC=0`)** and both files are `< 26,000 B`.
4. Safely check whether any process is using `/tmp/hk_work` (`fuser` / `lsof` or `pgrep -f hk_work`); if idle and unused, remove `/tmp/hk_work` to reclaim `303M` of `/tmp` RAM.
5. Also inspect `~/Projects/expedition/scratch/kaizen_delta/KAIZEN_EPHEMERAL_REPORT_2026-12-24T1712Z.md` and confirm no crystal-related regression remains.

Write exact before/after byte sizes and `crystal_formula_check.py` exit output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_CRYSTAL_COMPACT.md`.
