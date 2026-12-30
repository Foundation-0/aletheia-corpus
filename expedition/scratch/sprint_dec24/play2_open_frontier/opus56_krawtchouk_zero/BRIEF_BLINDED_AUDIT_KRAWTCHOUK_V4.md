SINGLE agent; 0 workflow tools.

# Blinded 7-Gate Independent Audit (v4) of `KrawtchoukZero` Deliverable & Peer Comment

Audit the deliverable directory and companion comment draft in complete isolation without modifying any source files.

Inputs (READ-ONLY — NEVER edit):
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/deliverable`
- Comment draft: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/FORMAL_CONJECTURES_12691_COMMENT.md`
- Optional external PARI/GP 2.19.1 binary & libs (for Gate 4 full replay check):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/work/.pari-tmp/usr/bin/gp-2.19`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/work/.pari-tmp/usr/lib`

Working copy for isolated audit ONLY:
- Copy `deliverable/` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/.audit_snap_v4/deliverable` (`cp -a`).
- Delete `.audit_snap_v4/` completely (`chmod -R u+w` then `rm -rf`) BEFORE exiting.

## 7 Gates (ALL MUST PASS for `# VERDICT: PASS`)
1. **Gate 1 — Manifest, Links & Hygiene:**
   - Inside `.audit_snap_v4/deliverable`, run `sha256sum -c --strict SHA256SUMS` (verify exit 0, sorted unique entries, self-excluding, full file coverage, 0 strays/symlinks/`.lake/`/`__pycache__`).
   - Verify EVERY relative link in `README.md` resolves inside `deliverable/` (`0` escaping `../` links).
   - Scan all files in `deliverable/` and `FORMAL_CONJECTURES_12691_COMMENT.md` for `/home/`, `/Users/`, internal IDs (`Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`), secrets, or em dashes (`—`).
2. **Gate 2 — Lean 4.37.1 Kernel & Axiom Audit (Guarded `--pool lean`):**
   - Check 0 `sorry`, `admit`, custom `axiom`, `native_decide`, or `Mathlib` imports.
   - Inside `.audit_snap_v4/deliverable`, run guarded builds via:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- lake build --wfail`
     and `... -- lake env leanchecker --fresh KrawtchoukZero`
     and `KRAWTCHOUK_AUDIT_ALLOW_CHOICE=1 lake env lean AxiomAudit.lean` (plus verify default `lake env lean AxiomAudit.lean` fails strictly as README states).
3. **Gate 3 — Verbatim Theorem & Scope Alignment:**
   - Confirm README mathematical claims and `FORMAL_CONJECTURES_12691_COMMENT.md` claims match the Lean signatures and Python scripts accurately (including `m=0..8`, `m=7` external Thue scope, bounded search ranges, and open status for `A, m >= 9`).
4. **Gate 4 — Independent Python / Oracle / PARI-GP Verification (R4 3-Mode Parity):**
   - Confirm 0 bare `assert` statements across all `.py` files in `deliverable/search/`.
   - Run `krawtchouk_oracle.py`, `root_search.py` (self-test + both documented grids), `curve_factor.py` (both documented ranges, using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` if SymPy is needed, or system `python3` if SymPy is installed — note which interpreter has SymPy), and `thue_seven.py` (BOTH without `gp` on PATH: default + `--require-gp`, AND with `gp-2.19` + `LD_LIBRARY_PATH`: `--require-gp --gp ...`) across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Verify `thue_seven.py` with PARI/GP 2.19.1 reproduces `(2,47,21)` and `(3,14,5)`.
5. **Gate 5 — Prior Art & Scope Honesty:**
   - Verify accurate citations in `deliverable/README.md` for MathOverflow 515696, Habsieger–Stanton (1993), Krasikov–Litsyn (1996), and `google-deepmind/formal-conjectures#12691`.
6. **Gate 6 — External Prose Gate (`apros`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on BOTH `deliverable/README.md` AND `FORMAL_CONJECTURES_12691_COMMENT.md` -> BOTH must exit 0 with `0 failure(s), 0 warning(s)`.
7. **Gate 7 — Clean Teardown & Source Immutability:**
   - Delete `.audit_snap_v4/` completely (`chmod -R u+w` then `rm -rf`).
   - Re-verify `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/deliverable && sha256sum -c --strict SHA256SUMS` exits 0 with 0 extra/modified files.

## Output
Write a concise report (`<= 25 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_krawtchouk_zero/BLINDED_AUDIT_KRAWTCHOUK_ZERO_V4.md`
First line MUST be `# VERDICT: PASS` or `# VERDICT: FAIL`. Include exact numbers/exit codes for all 7 gates and `SHA256SUMS` SHA-256.
