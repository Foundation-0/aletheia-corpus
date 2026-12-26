# LPI-170 Strike S4 Finalize (<= 150s): Run axiom_audit.lean & Write Reports

Everything is ALREADY built in `/tmp/d3lefts_audit` and `/tmp/lpi170_s4_olean`, including `/tmp/d3lefts_audit/axiom_audit.lean`!
DO NOT recompile the whole closure!

## Strict 3-Step Finish (<= 150s total)
1. Run pinned Lean `v4.36.0` on `/tmp/d3lefts_audit/axiom_audit.lean` (using the exact `LEAN_PATH` from `/tmp/d3lefts_audit/build_closure2.sh` + `/tmp/lpi170_s4_olean`) and inspect the printed axioms + check the last outputs of `s4_vibe_finish.log` (or `/tmp/d3lefts_audit/*.log`) so you have the exact compiled module list and axiom verdicts.
2. Immediately write BOTH:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S4_D3LEFTS_HARVEST_REPORT.md` (verbatim theorem signatures from `d3lefts`, exact `#print axioms` output, exact compiled modules vs any uncompiled/failed, honest Law-4 `N0/N1/N2` delta vs `lsernau/abc-lean` & `Foundation-0/math0`, and SOP-27 peel verdict on degree-3 obstruction & `Q2 < 100` wall).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S4_SUMMARY.md` (`<=25` lines).
3. Clean up `/tmp/d3lefts_audit` and `/tmp/lpi170_s4_olean` AFTER capturing the outputs and writing the reports. Do NOT touch any git repos or push to GitHub.
