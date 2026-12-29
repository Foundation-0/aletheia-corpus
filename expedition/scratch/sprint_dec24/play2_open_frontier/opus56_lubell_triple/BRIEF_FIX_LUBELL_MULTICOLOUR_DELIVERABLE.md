# Surgical Fix Pass for `LubellMulticolour` Deliverable (Addressing All 4 Blinded-Audit FAIL Gates)

Apply ONLY the exact fixes flagged in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/BLINDED_AUDIT_LUBELL_MULTICOLOUR.md` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/deliverable/`.

## Strict Non-Mutation Rule
- Do **NOT** touch any `.lean`, `.py`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, or `axiom_audit.txt` file! Record their SHA-256 digests BEFORE and AFTER and verify all 20 non-README, non-SHA256SUMS files are **byte-for-byte identical**!

## Exact 6 Required Steps
1. Read `BLINDED_AUDIT_LUBELL_MULTICOLOUR.md` and `deliverable/README.md`.
2. **Delete `.lake/` completely** from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/deliverable/.lake` using `python3 -I -B` (`shutil.rmtree`) and confirm `.lake` is absent (`0` stray files, `0` `__pycache__`).
3. **Update `deliverable/README.md` ONLY** to fix EVERY precision/provenance item flagged in Gates 3, 6, and 7 (in clean Raz voice, zero em dashes, zero internal IDs):
   - **Zero-colour precision (`Splits`):** State plainly that all main theorems quantify over positive colour counts $k \ge 1$ (`k = 1`, `2 <= k`, etc.), and explicitly note that `Splits k F` is encoded via a total colouring `c : Sub n → Fin k` (`LubellMulticolour/Upper.lean`), so `Splits 0 F` is uninhabited even for `F = []`, while for every $k \ge 1$ it agrees exactly with unions/covers of $k$ legal families.
   - **Exhaustive search scope:** Clarify that `verify/check_multicolour.py` exhaustively checks all legal families for $n = 4, 5$ through $k = 1, \dots, n - 1$ (and verifies explicit witnesses for higher $k$, where the full-lattice maximum $n - 1$ follows by containment and padding).
   - **Equality-case limitation (`n >= 5`):** Explicitly state in Limitations that equality cases for `k = n - 2` with `n >= 5` are unclassified (while the `n = 4, k = 2` case IS classified by `multicolour_equality`), alongside unclassified weight-1 legal classes.
   - **`pair_gap` standalone scope & prior art:** State `pair_gap`'s standalone scope explicitly for legal families in sizes `[2, n - 2]` missing a pair ($j = 2$) or co-pair ($j = n - 2$) and note its prior-art status honestly alongside `anti_gap` (closely related to LYM stability results).
   - **Complete prior-art attribution:** Credit `LyLyTM/lubellposet-lab` (earlier finite computations and census of `F_M`) alongside `Matthew-Eucaristo`, `Infinilux`, `isitsolved/lean-receipts`, and `Foundation-0/math0#439` (`LubellRigidity`), and note that the source paper states its Ramsey bound $R_k = k + 2$ for $k \ge 2$.
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> MUST pass **`0/0`** (`RC=0`)!
5. Regenerate `deliverable/SHA256SUMS` (sorted cleanly, listing all 22 payload files, excluding `SHA256SUMS` itself), verify `sha256sum -c SHA256SUMS` (`22/22 OK`, `0` stray files in the entire `deliverable/` directory tree!).
6. Run a full directory leak scan across EVERY file remaining inside `deliverable/` confirming **`0` hits** for `/home/`, `/Users/`, `/tmp/`, `shahid`, `sprint_dec24`, `play2_open_frontier`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, and confirm all 20 non-README, non-SHA256SUMS files kept identical SHA-256 digests.

## Output Requirement
Write a compact receipt (`<= 20` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_lubell_triple/FIX_LUBELL_DELIVERABLE_RECEIPT.md`
confirming `.lake/` deleted, `20/20` non-README payload files byte-identical, all 5 README items fixed, `apros --dupes --strict 0/0`, `0` leaks across all files, `22/22 SHA256SUMS OK`, `0` strays, and new `SHA256SUMS` digest.
