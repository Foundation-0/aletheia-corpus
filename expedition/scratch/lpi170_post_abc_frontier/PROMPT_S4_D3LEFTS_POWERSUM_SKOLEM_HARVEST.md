# S4 — Pinned Lean `v4.36.0` Harvest & Deep Audit of `d3lefts/d3lefts @ 6b1a33c` (`PowerSum.LowerBound`, `PolynomialMaps`, `Skolem`)

In our excavation of `d3lefts` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals_20261219/EXCAVATION_d3lefts.md` and `SOP27_WHY_PEEL_PORTALS_3X.md`), we discovered that `d3lefts/d3lefts` ingested `lsernau/abc-lean` (`@6b1a33c` or latest public commit) and added `PowerSum.LowerBound`, `PolynomialMaps`, and `Skolem` (root-of-unity class collapse, base-height-independent thresholds, finite-alphabet weighted injection) — which even `d3lefts`'s own audit noted had NOT been independently compiled!

**Concrete Mandate (READ-ONLY on GitHub; local `/tmp` staging only):**
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals_20261219/EXCAVATION_d3lefts.md` for the exact branch/commit/file paths of `PowerSum`, `PolynomialMaps`, `Skolem`, and `abc-lean` inside `d3lefts/d3lefts`.
2. Fetch those specific public Lean files (via `gh api` or shallow read-only checkout into `/tmp/d3lefts_audit` — clean up `/tmp/d3lefts_audit` afterwards!) and inspect every theorem, axiom, and `sorry`.
3. **Pinned Lean `v4.36.0` Compilation Test:** Attempt to compile `PowerSum.LowerBound`, `PolynomialMaps`, and `Skolem` against our local cached Lean `v4.36.0` + Mathlib `fc4f59e` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo`)! Record exact compile outcome (PASS / exact error lines / `leanchecker -v` / `#print axioms`).
4. **Delta vs `Foundation-0/math0#199` (`studies/abc-improved/`) & Unconditional Unlock Check:**
   - Separate genuinely NEW verified lemmas (root-of-unity class collapse, base-height-independent thresholds, finite-alphabet injection, Skolem zero bounds) from broken/uncompiled stubs (`T1` friction vs `T4` mathematical gold).
   - Check license compatibility (`EXCAVATION_d3lefts.md`) and outline the exact clean-room or properly-attributed integration path into `Foundation-0/math0` `studies/abc-improved/` `v2`!

Lean v4.36.0 toolchain recipe (if compiling Lean):
  BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
  PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)
  export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
  OUT="/tmp/lpi170_s4_olean"; rm -rf "$OUT" && mkdir -p "$OUT"
  export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"
  Compile via "$LEAN_SYSROOT/bin/lean" -o "$OUT/<Mod>.olean" <file.lean> and verify via "$LEAN_SYSROOT/bin/leanchecker" -v <Mod>.
  Clean up "$OUT" when finished. ZERO sorry/admit/axiom/native_decide/unsafe; ONLY [propext, Classical.choice, Quot.sound].

**Outputs (MUST WRITE BOTH):**
- Full audit & harvest report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S4_D3LEFTS_HARVEST_REPORT.md`
- Compact summary (`<= 25 lines`!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi170_post_abc_frontier/S4_SUMMARY.md`
Do NOT modify any git repo or post anything to GitHub.
