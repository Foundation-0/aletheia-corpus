# Mission: SOP-8 Corpus Push Closer + Ledger Update for PRs #116/#117 & OPUS-13

Work strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), low RAM, zero Lean builds, zero GPU access.

## Context
A prior SOP-8 run already executed `compile_aletheia_corpus.py` cleanly at `2026-12-29 21:39:35 -0600` (`SECRET_SCRUB_RECEIPT.json` and `SHA256SUMS` are freshly written in `$HOME/Projects/expedition/publish/aletheia-corpus`), and then hit its wall-clock deadline before running `3x --verify-only`, `sha256sum -c SHA256SUMS`, commit, and push.

## Strict Execution Steps

### Step 1 — Push the Already-Compiled Clean Corpus FIRST (Zero Wasted Time)
1. Inspect `$HOME/Projects/expedition/publish/aletheia-corpus/SECRET_SCRUB_RECEIPT.json` using a short Python one-file script (never print the whole 3.5 MB file) to confirm zero unredacted live secrets (`unredacted_live_secrets == 0` or equivalent clean receipt summary).
2. Run `3x` verify-only passes of `compile_aletheia_corpus.py` with `python3 -I -B` (`--verify-only`, check exact CLI flag via `--help` first) on `$HOME/Projects/expedition/publish/aletheia-corpus`.
3. Run `sha256sum -c SHA256SUMS --quiet` inside `$HOME/Projects/expedition/publish/aletheia-corpus` (must exit 0).
4. In `$HOME/Projects/expedition/publish/aletheia-corpus`:
   - Check `git diff --stat` / `git status --short | wc -l`.
   - Stage all changes (`git add -A`), commit with a clean factual message (zero internal IDs or host paths in commit message; e.g., `"Sync verified research wave (Dec 29-30): quantum arithmetic, condensed-matter, and portal records"`), and push to `origin main` (standalone `git push` command, no chaining).
   - Record the pushed commit SHA.

### Step 2 — Update Local Ledgers for Newly Landed PRs #116, #117 & OPUS-13
Read the relevant receipts (short slices only) from `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/`:
- `opus09_hubbard_beat_han_867/PHYSICS0_HUBBARD_PR_RECEIPT.md` (`Foundation-0/physics0#33`, commit `6b708ac5173b508921665cb25b9deaa5c5dec4d0`, exact lower bound `-4178090731359259806605745 / 2^82 = -0.864008912616969980... > -0.867`, full pure-Init Lean 4.37.1 `leanchecker --fresh Hubbard` RC=0)
- `opus11_kagome_heisenberg_sos/PHYSICS0_OPUS11_KAGOME_PR_RECEIPT.md` (`Foundation-0/physics0#32`, commit `faa5fe7`, 14-site exact lower bound `-447865601/10^9 = -0.447865601`, 80-thm pure-Init Lean torus bound `-0.4781` `leanchecker --fresh KagomeHeisenberg` RC=0, honest Law-4 note on float PR `#382474` `-0.446080`)
- `opus13_clifford_t_lean/OPUS13_CLIFFORD_T_LEAN_REPORT.md` (5-circuit pure-Init Lean 4.37.1 unitary Clifford+T formalization: `adder10_79_20_208_exact`, `com7_67_16_120_exact`, `gf4_39_4_138_exact`, `u14_adder_exact`, `u14_com_exact`; clean `lake build` `39.85s`, `leanchecker --fresh CliffordT` `129.63s`, 24/24 negative controls rejected, staged for `Foundation-0/math0` PR `#118`)

Append concise, accurate entries to:
1. `$HOME/Projects/expedition/verification/AUDIT_LOG.md`
2. `$HOME/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (under the active thread — do NOT remove existing text)
3. `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (verify open WIP count <= 25; close/archive completed items 1-for-1 if needed).

### Step 3 — Verify Watermark Cadence & Write Receipt
1. Verify `"savant_sweep_cadence_compactions": 5` in `$HOME/Projects/expedition/cartography/kaizen_watermark.json` (do not lower or overwrite if already 5).
2. Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/SOP8_CORPUS_PUSH_CLOSER_RECEIPT.md` (`<= 35` lines) containing:
   - Pushed `Foundation-0/aletheia-corpus` commit SHA and `3x --verify-only` + `sha256sum -c` RC=0 status + secret scrub summary
   - Updated local ledger line numbers & SHA-256 hashes
   - Open WIP count in `EXPERIMENTATION_QUEUE.md`
   - Confirmed `savant_sweep_cadence_compactions` value.
