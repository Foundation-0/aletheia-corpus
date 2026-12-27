You are performing a fast, bounded (< 360 seconds total; cap EVERY single shell command to <= 45 seconds!) independent cross-family audit of the Solid-State Battery Dendrite Tightening (R3) deliverable in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/r3_deliverable/`

Write your complete verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/AUDIT_FLASH_R3_VERDICT.md`

### Bounded Independent Checklist (target total runtime ~120-240s!)
1. **Checksums:** Run `sha256sum -c SHA256SUMS` inside `r3_deliverable/`. Report exact count passed/failed.
2. **Static Hygiene & Bare-Assert Scan:**
   - Grep all `.py` files in `r3_deliverable/` for bare `assert` (`rg -n '^\s*assert\b'`).
   - Grep all files in `r3_deliverable/` for forbidden strings (`/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, U+2014 em-dashes `—`, and model/vendor/CLI names).
3. **3-Mode Python Parity:** Run the deliverable's verification script(s) in all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, each capped under 45s) and verify byte-identical outputs, 40 certified continuous-depth designs, 15 upper-bound weights, and 18/18 tampered controls rejected!
4. **Independent Lean 4 Audit (FAST & RIGOROUS):**
   - Inspect all `.lean` files in `r3_deliverable/` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`, or vacuous hypotheses. Count named `theorem`s.
   - Inside a temp copy `/tmp/audit_v8_r3_lean`, run `timeout 60 lake build` + `timeout 60 lake env $HOME/.local/bin/leanchecker --fresh <Module>` + a quick `#print axioms` check on all named theorems (confirm ZERO `sorryAx` and ZERO custom axioms!), then delete `/tmp/audit_v8_r3_lean` immediately so `r3_deliverable/` stays pristine!
   - Spot-check the key mathematical claims: bare LLZO `8.19/8.36` ceiling at `0.1 mm` both-face skins, LLZO+contact `10.78/10.99`, flat far face removing bending penalty ($\Phi = 1.883 \to 1.009$, bare LLZO `13.82 mA/cm^2`), and exact reverse-pulse crossover $((1+\zeta)^3 - 1)(1-r)(1-2D)/D < 3$ across 24/24 field cases.
5. **External Prose Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every Markdown file in `r3_deliverable/`. Report exact pass/fail and line numbers of any failures.
6. **Final Verdict:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/AUDIT_FLASH_R3_VERDICT.md` cleanly well before the 600s deadline with top-line verdict (`PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`), check table, mathematical spot-audit notes, and exact itemized pre-ship fixes (if any).
