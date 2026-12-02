Task: Build the runnable MVP of the 3-Plane Synbios x Spliceware x Aletheia Collaboration Hub directly from `$HOME/Projects/expedition/scratch/NEON_SPLICEWARE_CONTINUUM_OPTION2_BLUEPRINT.md` into `$HOME/Projects/expedition/synbios-hub/` (plus `$HOME/Projects/expedition/tools/fluid_cell_backup.py` and `$HOME/Projects/expedition/tools/spliceware_orchestrator.py`).

Read the Hub & Spliceware sections of `$HOME/Projects/expedition/scratch/NEON_SPLICEWARE_CONTINUUM_OPTION2_BLUEPRINT.md` and check `$HOME/.cache/synbios-mirror/experiments/local-collaboration/dashboard/` for aesthetic/Crystal-Lattice alignment.

Deliverables (100% stdlib Python 3 + clean zero-dependency HTML/CSS/JS, 0 bare asserts, 0 floats in exact-Q scoring, 0 raw home paths, 0 secrets):
1. `$HOME/Projects/expedition/tools/fluid_cell_backup.py` (Plane B): Debounced WAL-safe `sqlite3.backup()` + immutable SHA-256 content-addressed cell packs + `--rclone-remote` encrypted Google Drive hook with honest local-stage fallback when `rclone` is absent.
2. `$HOME/Projects/expedition/tools/spliceware_orchestrator.py` (Plane A): Content-addressed Synbios SQLite store (`synbios_hub.sqlite`), exact-Q `fractions.Fraction` Triangular-Sum adaptive priors, Honeybee waggle EV / `STOP_SIGNAL` / `>=2`-family quorum check, Ant stigmergy + `7/8` mirage evaporation, and fail-closed policy guards (hard no-Claude-on-ML/RL/inference, zero-Grok, zero monoculture).
3. `$HOME/Projects/expedition/synbios-hub/` (`server.py`, `static/index.html`, `static/app.js`, `static/style.css`, `seed_wave33.py`, `test_hub_r5.py`):
   - Live Crystal Lattice Research Hub web UI (served cleanly on localhost port, e.g. `127.0.0.1:8787`, read+write API):
     - **Active Working Vectors** panel
     - **4-Lane Epistemic Discovery Pipeline:** `Exploring Lead` -> `Pending Verification` -> `Proven / Quorum-Crystallized` -> `Killed Mirage / Obstruction`, displaying Axiom Tier (`Tier-0` / `Tier-1`), R5 kill %, `3x -I`, and blinded multi-family quorum badges
     - **Multi-Agent Slice Assignment Drawer (`POST /api/slices/assign`):** assign `PI_NOTE`, `NEON_INSIGHT_POD`, `CLI_PEER`, or `MITOSIS_TOURNAMENT` with live exact-Q prior recommendations & fail-closed policy enforcement
     - **One-Click Backup Status (Plane B)** & **Quorum-Gated GitHub Export Preview (Plane C)**
   - `seed_wave33.py`: seeds the live SQLite hub from our actual Wave-33 receipts (`STRIKE-0..6`, `arXiv:2611.36584v1`, `aquariuslab`, `Portal x/pi` Dichotomy, killed mirages) so opening the UI immediately shows our real live expedition!
   - `test_hub_r5.py`: comprehensive tests passing `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts, 0 `__pycache__`) covering SQLite WAL backup, exact-Q priors, quorum crystallization, fail-closed policy guards, and HTTP API endpoints!
4. Write a <=15-line receipt to `$HOME/Projects/expedition/scratch/EXT_SYNBIOS_HUB_MVP_RECEIPT.md`.
