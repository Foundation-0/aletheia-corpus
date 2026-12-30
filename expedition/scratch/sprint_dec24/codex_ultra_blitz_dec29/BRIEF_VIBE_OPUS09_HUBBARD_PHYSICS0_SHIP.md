# Ship OPUS-9c Exact Lean-Certified 2D Doped Hubbard Bound (`e >= -0.864008912617`) to `Foundation-0/physics0`

You are a verified publication shipper running Mistral 5 Flash. Your job is to stage, independently fresh-clone verify, `apros`-gate, and open a clean Pull Request on `Foundation-0/physics0` for our exact machine-checked lower bound on the infinite 2D square-lattice doped Hubbard model (`t = 1, U = 8, n = 7/8`), improving on Han 2020 (`K = 7`, `-0.867`, arXiv:2006.06002) by `+0.002991087383` and `Foundation-0/physics0#31` (`-0.88336`) by `+0.019351087383`.

## Source Artifacts (READ-ONLY — do not modify source files)
- Source directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867`
- Key report to read first: `OPUS09_HUBBARD_BEAT_HAN_REPORT.md`
- Files to include in `studies/doped-2d-hubbard-u8-n78-exact-bound/`:
  - `cert_main80.json.gz`
  - `verify_hubbard_doped_beat_han.py`
  - `lean/lakefile.toml`
  - `lean/lean-toolchain`
  - `lean/Hubbard.lean`
  - `lean/Hubbard/**` (all `.lean` modules ONLY — NO `.lake/` build artifacts, NO `.olean` binaries!)
  - `lean/dev/Neg.lean` (and optional `lean/dev/mkrun.py`, `search/mklean.py` if clean and zero host paths/internal IDs — verify!)
  - `lean_receipt.txt` (scrubbed of any host paths or internal IDs — or regenerate cleanly from fresh-clone build!)
  - `R4.txt` (regenerated cleanly inside fresh clone!)
  - `README.md` (newly written in Raz's voice per `apros` skill!)
  - `SHA256SUMS` (regenerated for ALL committed study files!)
- EXCLUDE: all `*.log` files (`opus09*.log`), `.lake/`, `__pycache__/`, any file containing `/home/` or internal IDs.

## Hard Constraints & Safety Rules
1. **Stage directory:** Clone `Foundation-0/physics0` STRICTLY inside `$HOME/.cache/pr_stage/physics0_hubbard_u8_n78` (NEVER `/tmp`!). Delete `$HOME/.cache/pr_stage/physics0_hubbard_u8_n78` completely after PR creation and live verification.
2. **NO Lean 4.37.1 CLI crashes:** NEVER run `leanchecker --help` or `leanchecker --version`!
3. **Serialize Lean via `lean.lock` & 8 GiB cap:** Wrap BOTH `lake build Hubbard` AND `lake env leanchecker --fresh Hubbard` inside:
   `flock "$HOME/.cache/aletheia-pools/lean.lock" bash -c 'ulimit -v ... || true; ...'` (or `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0` if available, else direct under `flock` with `LEAN_NUM_THREADS=4`).
4. **Honest Law-4 Scope (follow Section 4 of `OPUS09_HUBBARD_BEAT_HAN_REPORT.md` strictly!):**
   - Headline exact rational: `e >= -4178090731359259806605745 / 4835703278458516698824704 = -0.864008912616969980...` (denominator `2^82`).
   - Use exact wording: **"improves on Han's K = 7 bound (-0.867, arXiv:2006.06002) by +0.002991087383, with an exact, machine-checked certificate"** (DO NOT claim unproven global "world record", because Anderson-type ED bounds on larger clusters were not exhaustively audited; also note Han's `-0.77(3)` is a `K -> infinity` extrapolation, not a rigorous bound, and DMET quotes `-0.749(7)`).
   - Explicitly state what Lean proves from CAR anticommutation relations (product rule, Pauli/Ward identities, D4 averaging, translation invariance, positivity of the averaged form, norm bounds `|w(E(D))| <= 2^p`, Hamiltonian identification) AND explicitly disclose the 3 non-Lean boundaries: (1) thermodynamic-limit ground-state averaging over translation-invariant states, (2) textbook existence of a CAR algebra and density-7/8 state, and (3) `leanchecker` replays declarations with Lean's own kernel (not an independent kernel implementation), backed by the zero-float independent Python verifier.
5. **Mandatory `apros` Writing Gate (SOP-24):**
   - First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
   - Zero internal IDs anywhere in committed files, commit messages, or PR body: NO `OPUS-09`, `OPUS-9`, `OPUS-9c`, `ASTRA`, `VIBE`, `SOP-`, `LPI-`, `CS-`, `Track `, `EXP-Q`, `Door `, `KG-`, `AUDIT-`, model/vendor/CLI names, or `/home/<user>` paths!
   - Zero em dashes (`—`), zero `@`-mentions.
   - End the PR body with exact footer: `Posted via an automated research workflow on behalf of ahrazzle.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict <file>` and require `0/0` PASS on:
     (a) `studies/doped-2d-hubbard-u8-n78-exact-bound/README.md`,
     (b) staged PR body file, AND
     (c) re-fetched LIVE GitHub PR body (`gh pr view <num> --repo Foundation-0/physics0 --json body -q .body`).
   - Run `grep -rnE '/home/|OPUS-|ASTRA-|SOP-|LPI-|CS-|EXP-Q|claude|codex|mistral|gemini|anthropic|openai' studies/doped-2d-hubbard-u8-n78-exact-bound/` and require 0 matches!

## Exact Execution Steps
1. Check existing PRs/branches on `Foundation-0/physics0` (`gh pr list --repo Foundation-0/physics0 --state all --limit 20`) to verify naming and link cleanly to `#31` (`-5521/6250 = -0.88336`).
2. Clone `https://github.com/Foundation-0/physics0.git` into `$HOME/.cache/pr_stage/physics0_hubbard_u8_n78`, checkout new branch `feat/doped-2d-hubbard-u8-n78-exact-bound`.
3. Copy study artifacts into `studies/doped-2d-hubbard-u8-n78-exact-bound/`, checking every `.py`/`.lean`/`.toml` file for any forbidden internal IDs (`OPUS-09`, etc.) or host paths and cleaning comments/docstrings only if needed (verify certificate & proofs remain byte-equivalent / pass all checks!).
4. Inside the staged repo study directory, run:
   - **3× R4 exact Python parity:**
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_hubbard_doped_beat_han.py`
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_hubbard_doped_beat_han.py`
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_hubbard_doped_beat_han.py`
     Confirm RC=0, 0-byte stderr, byte-identical stdout SHA-256 `2734cb4d067c97753bbdd7b51272f9d1a25b70b4189158faaccaeb4190b17654`, 63/63 mutations rejected. Write clean `R4.txt` with relative paths only.
   - **Serialized pure-`Init` Lean 4.37.1 verification (under `flock "$HOME/.cache/aletheia-pools/lean.lock"`):**
     From clean `lean/` (no `.lake/`):
     - `lake build Hubbard` -> RC=0, 0 warnings
     - `lake env leanchecker --fresh Hubbard` -> RC=0 (DO NOT run `--help`/`--version`!)
     - `#print axioms` check on `Hubbard.energy_exact`, `Hubbard.energy_ge_exact`, `Hubbard.energy_ge_decimal`, `Hubbard.energy_ge`, `Hubbard.energy_gt_han`, `Hubbard.Cert.run_sound` -> ONLY `propext, Classical.choice, Quot.sound`
     - Run `lean/dev/Neg.lean` -> RC=0, 6/6 negative controls false
     Write clean `lean_receipt.txt` with zero host paths and then DELETE `lean/.lake/` before committing!
   - Write `README.md` (Raz voice, `apros --dupes --strict` `0/0`), generate `SHA256SUMS` over all committed study files (`sha256sum -c SHA256SUMS` 100% OK), verify `git status` shows ZERO `.lake/`, `__pycache__/`, or `.log` files.
5. Commit with a clean descriptive message (no internal IDs), push `feat/doped-2d-hubbard-u8-n78-exact-bound`, open PR on `Foundation-0/physics0` with an `apros 0/0` body.
6. **Fresh-clone verification:** Re-clone `feat/doped-2d-hubbard-u8-n78-exact-bound` into a fresh sibling dir `$HOME/.cache/pr_stage/physics0_hubbard_fresh`, verify `sha256sum -c SHA256SUMS`, run 1× exact Python check (`-I -B`), verify live PR body passes `verify_apros_gate.py --dupes --strict` `0/0`.
7. Delete BOTH `$HOME/.cache/pr_stage/physics0_hubbard_u8_n78` and `$HOME/.cache/pr_stage/physics0_hubbard_fresh`.
8. Write concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867/PHYSICS0_HUBBARD_PR_RECEIPT.md` containing: PR URL, branch, commit SHA, `SHA256SUMS` count/status, 3× R4 SHA-256, `lake build` + `leanchecker --fresh` RC/wall, axiom list, `apros` scores (README / staged / live), and staging cleanup confirmation.
