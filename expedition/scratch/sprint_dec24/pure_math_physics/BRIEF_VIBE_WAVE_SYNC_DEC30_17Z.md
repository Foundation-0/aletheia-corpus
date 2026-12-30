# Wave Sync & SOP-8 Corpus Compilation (`WAVE_SYNC_DEC30_17Z`)

You are executing a clean SOP-7 / SOP-8 / SOP-12 wave synchronization and `Foundation-0/aletheia-corpus` sync inside `$HOME/Projects/expedition`.
Use `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1` throughout. Never expose `/home/<user>` paths in any committed document, receipt, or corpus artifact.

## 1. Living Disk-Backed Updates (`$HOME/Projects/expedition/`)

Update the five living records accurately and concisely (verify existing formatting before editing):

1. `cartography/frontier_portals.md`:
   - Record shipped live PRs & HF datasets from this wave:
     - `https://github.com/Foundation-0/quotient-lp-bounds/pull/52` (`8a6970252fce62cd122ed7bcfdbbbf0882359768`, `studies/spherical-codes-exact-3pt-sdp/`, 18 exact-rational Bachoc-Vallentin 3-point SDP + Putinar/Schmuedgen SOS certs, `11x N2_provisional / 7x N0 / 0x N1`, `11/11` infinite-degree Delsarte LP obstructions, independent blinded cross-audit `PASS_WITH_FIXES`, `B1`-`B4` + nits applied, `75/75` mutations killed, `3x R4` clean, `apros 0/0`, fresh-clone verified).
     - `https://github.com/Moissanite-Labs/kernels/pull/100` (`f341bcbc5b66fc9161fb709235cc97c6fe5d5c3e`, `studies/complexspinor-span-confidence-256k/`, `SPANCONF-32` / `TAU-SPANCONF-32` zero-retraining `640 B`/seq parity with unlimited NL5 through `256K`: `95.40% / 95.57% / 93.92%`, `542x` prose suppression, `349K-350K tok/s`, `58.6x` speedup / `79.4x tok/J` at `B=128`, `178/178` mutations killed, `apros 0/0`).
     - `https://github.com/Moissanite-Labs/kernels/pull/101` (`15f4d7445545914e09c6b293f4b4fc6a152701ad`, `studies/complexspinor-epistemic-polarity-256k/`, `EPIGATE-SPAN-32` SOP-25 falsification: clean `95.31%/95.40%/95.57%/93.92%` vs key-poisoned `25.95%/26.82%/26.13%/27.95%`, `4,520/4,520` decoys committed, `2,755/2,755` exposed clean hits lost, OOD AUROC `0.6283-0.7658` vs clause-length control `0.7073`, oracle OOD FPR `63.02%-80.54%`, `0/288` learned retractions, `613/613` mutations killed, `apros 0/0`).
     - Ensure `Foundation-0/physics0#41/#42`, `Foundation-0/math0#508`, `Moissanite-Labs/kernels#98/#99`, HF `ahrazzle/quantum-error-detection-certificates` (`f7bedee3`), and HF `ahrazzle/frustrated-quantum-magnet-certificates` v2 (`6585a3e1`, 54 certs across 6 lattices) are recorded if not already present.
     - Note active frontier strikes in flight: higher-distance & qutrit QEC SDP (`opus43_qec_higher_distance_sdp`), 3D frustrated spin-1/2 quantum magnets LTI (`astra45_3d_quantum_magnets_lti`), 3-uniform hypergraph Turan & K_4 Ramsey Flag Algebras (`opus46_hypergraph_turan_flag_algebras`), pretrained `SmolLM2-360M` + `O(1)` 3-way epistemic graph co-processor `256K` (`astra47_gpu_pretrained_graph_epigate_256k`), and HF publication of `ahrazzle/spherical-codes-exact-certificates`.

2. `verification/AUDIT_LOG.md`:
   - Append concise, verified entries (no secrets, no `/home/<user>` paths) for:
     - Blinded spherical-code cross-audit (`PASS_WITH_FIXES`, `0` soundness defects, `30,000` Bareiss-vs-LDL^T fuzz cases, `16` mutation families, snapshot deleted) and `Foundation-0/quotient-lp-bounds#52` (`8a697025`).
     - `Moissanite-Labs/kernels#100` (`f341bcbc`, `178/178` mutations killed, `3x R4` byte-identical).
     - `ASTRA-44-GPU` decisive SOP-25 falsification and `Moissanite-Labs/kernels#101` (`15f4d744`, `613/613` mutations killed, `3x R4` byte-identical).

3. `cartography/PI_IDEAS_LEDGER.md`:
   - Update `LPI-428` with the shipped PRs (`quotient-lp-bounds#52`, `kernels#100`, `kernels#101`), keeping `ALIVE` status honest (never close a living thread merely because sub-tasks shipped).
   - Add `LPI-429 (ALIVE)` recording the SOP-25 causal inversion from the `kernels#101` epistemic-polarity falsification to pretrained-Transformer `O(1)` 3-way `ASSERT/NON_ASSERT/RETRACT` graph co-processing (`SmolLM2-360M` `256K`, zero `256K` KV cache) plus the orthogonal pure-math/physics frontier wave (3D frustrated quantum magnets LTI, 3-uniform hypergraph Turan & K_4 Ramsey Flag Algebras, higher-distance & qutrit QEC exact SDP).

4. `cartography/EXPERIMENTATION_QUEUE.md`:
   - Update statuses for shipped studies and **archive/close completed or stale open rows so the total open WIP count is strictly `<= 22` (comfortably below the `25` WIP cap!)**. Verify the exact open row count cleanly.

5. `cartography/crystals/coordinator_crystal.md`:
   - Update Slot 4 (`Living PI Threads`) and Slot 5 (`Next-Wake Queue`) concisely (do NOT alter Slot 1 verbatim equations!).
   - Verify via the exact plugin script path:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py"`
     Confirm exit code `0`.

## 2. Diagnose & Cleanly Fix the `POST_SCRUB_SECRETS_REMAIN` Blocker

Prior sync run caught three concrete blockers:
- Blocker 1: `EXPERIMENTATION_QUEUE.md` had `26` open rows (`> 25`). Fixed in §1.4 above.
- Blocker 2: `crystal_formula_check.py` lives under `$HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py` (not `$HOME/Projects/expedition/scripts/`). Fixed in §1.5 above.
- Blocker 3: `compile_aletheia_corpus` previously hit `POST_SCRUB_SECRETS_REMAIN` on a `.patch` file under `quantum_codes_blinded_audit_r1/` and left an uncommitted modification in `tools/compile_aletheia_corpus.py`.
  - Inspect `git status` and `git diff tools/compile_aletheia_corpus.py` in `$HOME/Projects/expedition`.
  - Inspect the exact flagged line(s) in `quantum_codes_blinded_audit_r1/` (do NOT print any actual secret value if one exists!).
  - Determine cleanly whether it is a false positive (e.g., long hex/hash/token-like string in a diff patch) or a genuine secret:
    - If genuine secret: redact/remove it immediately and document the class (not the value).
    - If benign non-secret scratch diff/patch or false positive: keep or refine a clean, documented, narrow rule in `tools/compile_aletheia_corpus.py` (or clean up the transient scratch `.patch` artifact if it is already superseded by the live merged/shipped study) and commit cleanly if modifying tracked scripts in `expedition` (only touch tracked files in `expedition` that belong to this fix; never touch unrelated dirty files).

## 3. SOP-8 `Foundation-0/aletheia-corpus` Compilation, 3x Verify & Push

1. Run the canonical secret-scrubbed corpus compiler (`tools/compile_aletheia_corpus.py` — check its exact CLI flags and existing `publish/aletheia-corpus` git history first).
2. Run **three independent `--verify-only` passes** with `python3 -I -B`, confirming on all three passes:
   - exit code `0`
   - `SECRET_SCRUB_RECEIPT.json` reports `live_secrets_remaining == 0` (zero live secrets!)
   - `sha256sum -c --quiet SHA256SUMS` exits `0`
   - zero `/home/<user>` path leaks
   - zero merge/git conflicts
3. Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` (or check if `scripts/epistemic_health_check.py` is in plugin vs expedition) to verify WIP cap (`<= 25`) and crystal health are green.
4. Commit and push the updated `Foundation-0/aletheia-corpus` cleanly (verify `git status` clean and remote HEAD matches local HEAD).

## 4. Required Output Receipt

Write a compact receipt (`<= 65` lines, zero host paths, zero secrets) to:
`$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/WAVE_SYNC_DEC30_17Z_RECEIPT.md`

Include:
- `Status: PASS` (or `FAIL` with exact cause if any gate fails — fail closed, never push if any verify gate fails!)
- `EXPERIMENTATION_QUEUE.md` open WIP count (`X/25`) and list of rows closed/archived
- `crystal_formula_check.py` exit code & summary
- Root cause & clean resolution of `POST_SCRUB_SECRETS_REMAIN`
- `3x --verify-only` pass results, `SECRET_SCRUB_RECEIPT.json` `live_secrets_remaining`, and `sha256sum -c` status
- `Foundation-0/aletheia-corpus` commit SHA, branch, and remote push confirmation
- Short checklist of updated files in `expedition/`
