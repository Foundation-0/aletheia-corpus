ALETHEIA-SCOPE: pure-lean

# Brief (`OPUS-9c`): Final Kernel Build, `leanchecker --fresh`, 3× R4 Verification & Report for World-Record Infinite 2D Doped Hubbard Bound (`-0.864008912617`)

## Context — Almost Done!
Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867`

All the hard work is ALREADY on disk:
- Exact rational certificate `cert_main80.json.gz` (166 KB, `-0.864008912616969980... > -0.867`, shattering Han's floating-point $K=7$ bound by `+0.00299` with zero floating-point trust).
- Segmented pure-`Init` Lean 4.37.1 formalization (`lean/Hubbard.lean`, `lean/Hubbard/{Algebra,State,Walk,Check}.lean`, `lean/Hubbard/Data/*`, `lean/Hubbard/Run/*`, `lean/dev/chain.sh`, `lean/dev/mkrun.py`).
- Independent zero-shared-code exact Python verifier `verify_hubbard_doped_beat_han.py` (33.5 KB), which already reproduces `-0.864008912616969980...` and only had one minor mutation edge case (Seed 12 `(0,0) -> (0,0)` symmetry) left to adjust!
- **Host resources are now completely clear** (`MemAvailable = 14+ GiB`, no conflicting heavy jobs running).

## HARD RULES
1. **NEVER run `leanchecker --help` or `leanchecker --version`** (known 15+ GiB RAM leak in Lean 4.37.1).
2. Always serialize Lean under `flock "$HOME/.cache/aletheia-pools/lean.lock"` and cap memory (`systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0` or `ulimit` / `lean/guard.sh`) so peak RSS stays `<= 8 GiB` and every segment builds/checks cleanly.
3. Verify zero `sorryAx`, zero `Lean.ofReduceBool`, zero `native_decide` via `#print axioms` on the final headline theorem(s) (only standard axioms `propext`, `Classical.choice`, `Quot.sound` — or even fewer!).
4. Make sure the exact rational theorem statement in `Hubbard.lean` explicitly proves the **FULL** headline bound (e.g. `>= -867/1000` / exact rational `-0.864008912617...` via segmented `Run/*` composition — NO unverified gap between Lean and the `-0.8640089` headline!). Clearly state in the report what Lean proves directly (the exact SOS/Ward/symmetry/l1-residual certificate positivity and rational bound) vs what the independent Python verifier checks (translation-invariant fermionic table reduction).

## Exact Checklist (Target < 15 Minutes!)
1. Inspect `lean/Hubbard.lean`, `lean/dev/chain.sh`, and `verify_hubbard_doped_beat_han.py`.
2. Execute the segmented Lean build (`lake build Hubbard`) + `#print axioms` + independent fresh replay (`timeout 600 lake env "$HOME/.local/bin/leanchecker" --fresh Hubbard` — or per-module `leanchecker --fresh` if needed so each call is `< 300s` and `<= 8 GiB`, plus final `leanchecker --fresh Hubbard`!). Save exact receipts (`lean_receipt.txt` with wall seconds, maxrss, exit codes, and `#print axioms` output).
3. Fix the Seed-12 mutation edge case in `verify_hubbard_doped_beat_han.py` so ALL `>= 40` adversarial mutations are strictly rejected (zero bare `assert`s, zero floats, `RuntimeError` on failure), and run **3× R4 parity**:
   - `python3 -I -B verify_hubbard_doped_beat_han.py`
   - `python3 -I -O -B verify_hubbard_doped_beat_han.py`
   - `python3 -I -B -W error verify_hubbard_doped_beat_han.py`
   Confirm byte-identical stdout SHA-256 and 0-byte stderr across all 3 runs; save receipt to `R4.txt`.
4. Generate `SHA256SUMS` covering all deliverable files (`cert_main80.json.gz`, `verify_hubbard_doped_beat_han.py`, `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/Hubbard.lean`, `lean/Hubbard/**/*.lean`, `lean_receipt.txt`, `R4.txt`).
5. Write **`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867/OPUS09_HUBBARD_BEAT_HAN_REPORT.md`** summarizing:
   - Exact rational lower bound fraction & decimal (`-0.864008912617...` vs Han's `-0.867` float bound and `physics0#31` `-0.88336`),
   - Exact Lean 4.37.1 theorem names, `#print axioms`, `lake build` wall/RSS, `leanchecker --fresh` RC=0 wall/RSS,
   - Exact 3× R4 SHA-256, 0-byte stderr, and `k/k` adversarial mutation rejections,
   - Honest Law-4 scope boundary (Lean-certified algebraic certificate + exact bound vs independent zero-float Python fermionic table reduction),
   - Ready-to-ship manifest for `Foundation-0/physics0`.
