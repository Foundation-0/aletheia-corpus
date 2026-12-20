# Task: Focused `math0#291` Strike 1 — `HasseWeilRat.lean` vs Pinned `formal-conjectures` `HasseWeil` Statement Bridge & CI Check (`<= 300s`)

Do NOT crawl all 14,016 files (`verify_pr291.py` already verified them!). Stay laser-focused on these 4 exact checks:

1. **Live PR `#291` CI checks:** Run `gh pr checks 291 --repo Foundation-0/math0` and record exact status/duration of every check job (`bridge`, `hasse-weil`, etc.).
2. **Exact symbol-by-symbol comparison:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/pr291_repo/hasse-weil/HasseWeilRat.lean` (in full) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/pr291_repo/bridge/WeakBSDBridge.lean`.
   - Read the pinned upstream `HasseWeil` file already fetched in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/fetch/` (or fetch via `gh api` if not there).
   - Compare EVERY symbol, type, hypothesis, quantifier, conductor, sign, Gamma factor, and `LFunction` definition between `HasseWeilRat.lean` and pinned `formal-conjectures` `HasseWeil`!
   - Also check whether `Mathlib`'s definitions beneath `LFunction.lean` (`WeierstrassCurve`, `LSeries`, `completedLFunction`, etc.) changed between `v4.33.1` and `v4.34.1` / `bsd-further`'s pin.
3. **Warm-cache `.olean` inventory (STRICTLY READ-ONLY!):**
   - Check how many of the 1,405 Hasse–Weil modules (list from `pr291_repo/hasse-weil/` or `verify_pr291.py`) already have `.olean` files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo/.lake/build/lib/lean/` (DO NOT write to or build inside that directory!).
4. **Bridge feasibility verdict:**
   - State cleanly: `EXACT_MATCH` / `BRIDGEABLE_EQUIV` (with exact bridge lemma statement!) / `STATEMENT_MISMATCH` (with exact line-by-line mismatch!).
   - If `BRIDGEABLE_EQUIV` and trivially checkable against the existing Lean environment in `pr291_repo/bridge` (Lean `v4.33.1`), verify it without triggering a fresh 1,405-module build!

## Output
Write a crisp `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_PR291_STRIKE1_HW_BRIDGE.md` (and detailed comparison in `STRIKE1_HW_BRIDGE_REPORT.md`).
