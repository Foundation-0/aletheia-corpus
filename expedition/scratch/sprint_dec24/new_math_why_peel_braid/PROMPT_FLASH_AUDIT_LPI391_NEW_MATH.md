You are performing a fast, bounded (< 360 seconds total; cap EVERY single shell command to <= 45 seconds!) independent cross-family mathematical, formal-verification, and hygiene audit of the New Math Classification & Synthesis deliverable in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_math_why_peel_braid/deliverable/`

Write your complete verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_math_why_peel_braid/AUDIT_FLASH_VERDICT.md`

### Bounded Independent Checklist (target runtime ~150-240s!)
1. **Checksums:** Run `sha256sum -c SHA256SUMS` inside `deliverable/`. Report exact count passed/failed.
2. **Static Hygiene & Bare-Assert Scan:**
   - Grep all `.py` files in `deliverable/` for bare `assert` (`rg -n '^\s*assert\b'`).
   - Grep all files in `deliverable/` for forbidden strings (`/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `why-peel`, `Why-Peel`, `WHY_PEEL`, U+2014 em-dashes `—`, and model/vendor/CLI names). Also flag any internal scratch/sibling directory paths!
3. **3-Mode Python Parity:** Run the verification script(s) in `deliverable/` in all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, each capped <= 45s) inside isolated temp copies or clean read-only mode, confirming byte-identical outputs, `1,046,902` exact checks, and `22/22` negative controls rejected!
4. **Independent Lean 4 Audit (CRITICAL):**
   - Scan all `.lean` files in `deliverable/` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`. Count unique named `theorem`s (confirm 42!).
   - In a temp copy `/tmp/audit_lpi391_lean`, run `timeout 60 lake build`, `timeout 60 lake env $HOME/.local/bin/leanchecker --fresh <Module>`, AND `#print axioms` on EVERY single named theorem (confirm ZERO `sorryAx` and ZERO custom axioms!), then delete `/tmp/audit_lpi391_lean` immediately so `deliverable/` stays pristine!
   - **Mathematical spot-audit of headline theorems:** Verify non-vacuity and exact statements of:
     (a) Binary factorial zero-padded language classification (ONLY free binary & Zeckendorf achieve peak = count for all cutoffs),
     (b) Ostrowski effective digit cap = 1 classification & first failing cutoff,
     (c) Noncentral affine involution realizability & spanning line-all-even sets of size `16d - 14` in EVERY dimension `d >= 3` (verify explicit `d=3 -> 34`, `d=4 -> 50`, `d=5 -> 66` and independently check line-all-even parity on `d=4` if small enough!),
     (d) Vertex-gauge invariance & independent Reed-Muller obstruction coordinates for spectral lifting.
5. **External Prose Gate (`apros`):** Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on every Markdown file in `deliverable/`. Report exact pass/fail and line numbers of any failures.
6. **Final Verdict:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_math_why_peel_braid/AUDIT_FLASH_VERDICT.md` cleanly well before the 600s deadline with top-line verdict (`PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`), check table, mathematical spot-audit notes, and itemized pre-ship fixes (if any).
