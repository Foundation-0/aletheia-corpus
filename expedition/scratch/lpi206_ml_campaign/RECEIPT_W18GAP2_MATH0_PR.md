# W18-GAP2 · `Foundation-0/math0` PR receipt

- **PR:** https://github.com/Foundation-0/math0/pull/300 (OPEN, ready, `MERGEABLE`)
- **Branch:** `results/daze-and-holospheric-bundle` → `Foundation-0/math0:main`
- **Commit:** `535a3214fd08b7c35380853947b46fd8d5f79564`
- **Bundle (14 files):**
  - `results/daze-artifact3-exact/` (3): `README.md`, `ANALYSIS.md`, `verify_daze_artifact3.py`
  - `results/daze-halflog-holonomy-lean/` (8): `README.md`, `FINDINGS.md`, `DazeHintOperators.lean`, `verify_daze_hint.py`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `.gitignore`
  - `results/holospheric-recursion-shots/` (3): `README.md`, `RECEIPT.md`, `verify_holospheric_shots.py`
- **Lean 4.36.0:** `lake build` RC=0; `leanchecker --fresh` RC=0; **51 theorems**, **0 sorry**, **0 admit**, **0 axiom**; axiom audit ⊆ {`propext`, `Classical.choice`, `Quot.sound`}.
- **Python 3× R4** (`-I -B`, `-I -O -B`, `-I -B -W error`; all RC=0, identical stdout per verifier):
  - artifact3 `1d688f8c…` · hint `6b829d88…` (**2,217** checks) · holospheric `eaecb879…` (**374,799** checks).
- **Hygiene:** 0 internal IDs · 0 `/home/` paths · 0 bare asserts · 0 private/peer files · WEIGHTS=0.
