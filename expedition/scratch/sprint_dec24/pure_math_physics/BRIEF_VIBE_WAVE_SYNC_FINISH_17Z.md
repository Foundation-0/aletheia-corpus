# Finish-Only Brief: SOP-7/8 Wave Sync & Foundation-0/aletheia-corpus Push (Dec 30 17:25Z)

## 0. Fast-Finish Mandate
An earlier wave-sync pass already updated `cartography/{EXPERIMENTATION_QUEUE.md,PI_IDEAS_LEDGER.md,frontier_portals.md,crystals/coordinator_crystal.md}`, `verification/AUDIT_LOG.md`, and compiled `$HOME/Projects/expedition/publish/aletheia-corpus`, hitting turn cap just before final verification & push.
Your job is to finish cleanly in **under 15 turns** — batch shell commands, do NOT over-read giant files (use targeted `tail`/`rg` or tiny Python patch scripts).

## 1. Quick Delta Updates in `$HOME/Projects/expedition/`
Add/update only the three brand-new items from `17:15Z–17:25Z` (keeping open WIP in `cartography/EXPERIMENTATION_QUEUE.md` strictly `<= 25` by closing/archiving completed rows 1-for-1, and keeping `cartography/crystals/coordinator_crystal.md` strictly `< 24,000 B`):
1. **`Moissanite-Labs/kernels#102` LIVE (`0a2cc32b10804bd37a740a11b05b2189da7592cd`):** `studies/pretrained-graph-epigate-256k/` (`52` files, `1.11 MiB < 2 MiB`, `WEIGHTS=0`, `352/352` mutations, `3x R4`, `apros 0/0`, fresh-clone verified). Frozen `SmolLM2-360M` rescues poisoned 256K `161/576 -> 533/576` (`0/4,520` decoys, `0.9700` OOD AUROC, `824.73 MiB` flat vs Full-KV OOM at `112,237` tok); `Qwen2.5-0.5B` `0.9427` OOD AUROC / `357/576` exact octets; learned pointer `256K` `15/72` (`215/216` Block-8 pointer first misses). Receipt: `scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_PRETRAINED_EPIGATE_256K_SHIP_RECEIPT.md`.
2. **`OPUS-46` Complete & Blinded Snapshot Sealed:** `scratch/sprint_dec24/pure_math_physics/opus46_hypergraph_turan_flag_algebras/` — `16/16` exact-rational plain Flag Algebra certs (`6` graph, `10` 3-graph, `6` sharp incl. `pi(F5)=2/9` & `ind(K4-,K4-free)=16/27`, `16x N0`), `259/259` mutations killed, `R4_pass=True`, `SHA256SUMS` verified, anonymized zero-leak blinded snapshot `$HOME/.cache/aletheia-snaps/hypergraph_flags_blinded_r1/` sealed (`0` leaks) queued for `ASTRA-46-AUDIT`.
3. **`CLAUDE-OPUS-50` Launched (Orthogonal Pure-Math / Quantum Foundations Pillar):** `scratch/sprint_dec24/pure_math_physics/opus50_noncommutative_sos_bell_npa/` — exact-rational zero-trust-surface noncommutative Sum-of-Squares (`NC-SOS` / `NPA`) certificates for Bell inequalities (`I_{3322}`, `CGLMP_3/4`, `I_{4422}`, sharp Pythagorean Tilted-CHSH `20/7` & `52/17`, `Mermin-3`, `GYNI`, `Peres-Mermin`, `KCBS`, `Elegance`, `Hardy`, `BC_3/4`) and sharp Pythagorean Device-Independent Randomness (`DIQRNG`) min-entropy bounds (`S in {46/17, 14/5, 82/29} => P_guess in {12/17, 3/5, 15/29}`).

Also record in `verification/AUDIT_LOG.md` (append-only, compact entry) the exact commit SHA for `Moissanite-Labs/kernels#102` (`0a2cc32b10804bd37a740a11b05b2189da7592cd`) and `OPUS-46` `R4_pass=True` + `SHA256SUMS` + `hypergraph_flags_blinded_r1` zero-leak seal, and verify `cartography/crystals/kaizen-core.md` size warning is noted (do NOT truncate `kaizen-core.md` blindly; only ensure `coordinator_crystal.md` stays `< 24,000 B` and passes `crystal_formula_check.py`).

## 2. SOP-8 Secret-Scrubbed Corpus Compile, Verify & Push
1. Locate and run the expedition corpus compiler script (`$HOME/Projects/expedition/scripts/` — check exact script name via `ls scripts/*corpus*` or `ls publish/aletheia-corpus/`), compiling into `$HOME/Projects/expedition/publish/aletheia-corpus`.
2. Inspect `$HOME/Projects/expedition/publish/aletheia-corpus/SECRET_SCRUB_RECEIPT.json` and confirm `0` remaining secrets (record exact keys and counts).
3. Run `3x` verify-only passes (`-I -B`, `-I -O -B`, `-I -B -W error` or the compiler's `--verify-only` flag `3x` under `-I`) AND `(cd $HOME/Projects/expedition/publish/aletheia-corpus && sha256sum -c --quiet SHA256SUMS)`.
4. Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` (or check `$HOME/Projects/expedition/scripts/epistemic_health_check.py`) and `crystal_formula_check.py` to confirm WIP `<= 25` and `coordinator_crystal.md` PASS.
5. In `$HOME/Projects/expedition/publish/aletheia-corpus` (note: `$HOME/Projects/expedition` itself is NOT a git repo; `publish/aletheia-corpus` IS the git repo for `Foundation-0/aletheia-corpus`):
   - Check `git status`, `git diff --stat`, stage all intended corpus updates, commit cleanly with a concise message (no internal host paths or secrets), and run `git push origin main` as a standalone command!
   - Confirm `git status` is clean and `git rev-parse HEAD` matches `origin/main`.

## 3. Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/WAVE_SYNC_DEC30_17Z_RECEIPT.md` with:
- Exact `Foundation-0/aletheia-corpus` pushed commit SHA and branch,
- `SECRET_SCRUB_RECEIPT.json` exact fields confirming `0` secrets,
- `3x --verify-only` & `sha256sum -c SHA256SUMS` pass confirmation,
- `EXPERIMENTATION_QUEUE.md` open WIP count (`<= 25`), `coordinator_crystal.md` byte size & `crystal_formula_check.py` result, `epistemic_health_check.py` summary.
