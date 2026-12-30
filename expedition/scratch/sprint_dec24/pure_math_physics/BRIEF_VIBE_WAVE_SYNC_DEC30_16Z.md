# SOP-7/8 Closed-Wave Ledger, Crystal & aletheia-corpus Sync (`WAVE_SYNC_DEC30_16Z`)

## Mission (Execute Autonomously)

Perform a complete, clean SOP-7 + SOP-8 closed-wave sync in `$HOME/Projects/expedition/` and compile + push **`Foundation-0/aletheia-corpus`**, writing the final receipt to:
`$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/WAVE_SYNC_DEC30_16Z_RECEIPT.md`

---

## Verified Closed-Wave Shipments to Record (Read exact hashes from receipts on disk — never invent!)

Verify all details directly from the receipts on disk before updating ledgers:
1. **`Foundation-0/physics0#41`** (`feat/quantum-spin-liquids-lti-bounds`, commit `f57be0a7c9148fed352513d2e7ea122e88ac38d3`, `14` certs, `5x N2 / 3x N1 / 6x N0`, Claude `PASS`) — receipt: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_SPIN_LIQUIDS_SHIP_RECEIPT.md`
2. **`Foundation-0/physics0#42`** (`feat/kagome-kitaev-lti-bounds`, commit `336f43c9bc2a1eacc088f972fabb529c7659eb6d`, `20` certs, `11x N1 / 9x N0 / 0x N2`, Claude `PASS`) — receipt: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_KAGOME_KITAEV_SHIP_RECEIPT.md`
3. **`Foundation-0/math0#508`** (`feat/quantum-error-detection-bounds`, commit `e9d46a85fca8ba3bbf878aa4de4d7def317d9e0c`, `14` certs, `3x N2_provisional` at `n=21,23,25`, `11x N0`, Claude `PASS_WITH_FIXES` all applied) — receipt: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/MATH0_QEC_SHIP_RECEIPT.md`
4. **`Moissanite-Labs/kernels#98`** (`feat/complexspinor-precast-bf16-64k`, commit `66af47deb4fabd90e49e01abdc63c51284cdc76e`, `83` files, `576 KB`, `15/15` wins, `386,998.5 tok/s` / `83.41x tok/J` at `B=128`, `64K` FIFO cliff `16.75%` vs `95.40%` unlimited replay) — receipt: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_PRECAST_64K_SHIP_RECEIPT.md`
5. **`Moissanite-Labs/kernels#99`** (`feat/complexspinor-priority-eviction-128k`, commit `0e28ec3f42c03229f0c93f96f44ce140c3b580ae`, `80` files, `852.8 KB`, `FIFO-128` `95.57%` at `128K` matching unlimited replay, `15/15` wins, `SOP-25` 3-value hard-count event-MLP inversion) — receipt: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_PRIORITY_128K_SHIP_RECEIPT.md`
6. **Public HF Datasets (ALL LIVE, `private=False`, `apros 0/0`, live `SHA256SUMS` OK):**
   - `https://huggingface.co/datasets/ahrazzle/tournament-flag-algebra-certificates` (`e213b0df57133c6975bb265c30e0bf2ad01f3e1e`, paired with `math0#507`) — receipt: `HF_FLAG_ALGEBRAS_PUBLISH_RECEIPT.md`
   - `https://huggingface.co/datasets/ahrazzle/quantum-error-detection-certificates` (`f7bedee3589601c754d332bce9cc05473ef42913`, `14` certs, paired with `math0#508`) — receipt: `HF_QEC_PUBLISH_RECEIPT.md`
   - `https://huggingface.co/datasets/ahrazzle/frustrated-quantum-magnet-certificates` **v2** (`6585a3e13b938921d9603898c1fbc6de60b581cc`, `54` certs across `6` lattices, `17x N2 / 14x N1 / 23x N0`, paired with `physics0#40/#41/#42`) — receipt: `HF_MAGNETS_V2_PUBLISH_RECEIPT.md`
7. **Active In-Flight Frontier Studies (log status accurately as IN_PROGRESS / BLINDED_AUDIT):**
   - `ASTRA-41`: `18` exact-rational 3-point Bachoc-Vallentin SDP + Putinar/Schmüdgen SOS spherical-code certificates (`11` candidate `N2` bounds proved below all-degree Delsarte LP), currently under blinded cross-audit (`CLAUDE-OPUS-41-AUDIT`).
   - `ASTRA-42-GPU`: pre-argmax continuous `nl5/pointer` span confidence + backbone-frozen continuous event gate through `256K` on RTX 3080.
   - `CLAUDE-OPUS-43`: exact-rational higher-distance (`d=3,4` binary) & qutrit (`q=3, d=2,3`) QEC bounds `((n, K, d))_q`.

---

## Mandatory Steps (SOP-7, SOP-8, SOP-12, SOP-17, SOP-20)

1. **Update Living Disk-Backed Ledgers in `$HOME/Projects/expedition/`:**
   - `cartography/frontier_portals.md`: append concise `WAVE_SYNC_DEC30_16Z` summary with all live PRs, HF datasets, exact commit SHAs, and active frontier studies.
   - `verification/AUDIT_LOG.md`: append concise verified entries for `physics0#41`, `physics0#42`, `math0#508`, `kernels#98`, `kernels#99`, and the 3 live HF datasets (including both blinded audit verdicts `CLAUDE-OPUS-37-AUDIT PASS_WITH_FIXES` and `CLAUDE-OPUS-39-AUDIT PASS` and `ASTRA-40-GPU` honest `MINMARG-32` failure / `FIFO-128` 128K win!).
   - `cartography/PI_IDEAS_LEDGER.md`: update active LPI threads (`LPI-426` / `LPI-427` or add `LPI-428` if appropriate for the `SOP-25` pre-argmax continuous span-confidence & exact-rational 3-point spherical codes / higher-distance QEC breakthroughs) — NEVER close an open LPI thread merely because a sub-task shipped!
   - `cartography/EXPERIMENTATION_QUEUE.md`: close completed rows (`ASTRA-33/35/37/38/39/40`, `CLAUDE-OPUS-37/39`) and log active rows (`ASTRA-41/CLAUDE-OPUS-41-AUDIT`, `ASTRA-42-GPU`, `CLAUDE-OPUS-43`) while strictly enforcing **`<= 25` open WIP rows**!
   - `cartography/crystals/coordinator_crystal.md`: update Slot 4 (`Living PI Threads`) and Slot 5 (`Next-Wake Queue`) concisely (do NOT delete any existing Slot 1 verbatim equations or exceed crystal budget!) and run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py"` -> require **`rc=0`**!
2. **Run Audit-Check Safety Gate on Modified Ledgers:**
   - Run `$HOME/.local/bin/aletheia audit-check <path> --safety-scan --safety-max-file-bytes 33554432` (1 path per invocation, skip `--include-host-hygiene` on `AUDIT_LOG.md` per SOP-11) on each updated ledger file to verify `0` secrets / clean formatting.
3. **Compile, Verify, & Push `Foundation-0/aletheia-corpus` (SOP-8):**
   - Inspect `$HOME/Projects/expedition/scripts/` (or `publish/aletheia-corpus/` / recent `WAVE_SYNC` receipts in `scratch/sprint_dec24/pure_math_physics/` or `scratch/`) to invoke the exact existing secret-scrubbed corpus compiler!
   - Run the compiler + `3x -I --verify-only` + `sha256sum -c SHA256SUMS` + verify `SECRET_SCRUB_RECEIPT.json` reports **`0` secrets** and `0` conflicts.
   - Commit and push cleanly to `Foundation-0/aletheia-corpus` (verify push succeeds and record the new live commit SHA).
4. **Write Receipt:**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/WAVE_SYNC_DEC30_16Z_RECEIPT.md` with: updated ledger file SHA-256s, `EXPERIMENTATION_QUEUE.md` open WIP count (`<= 25`), `crystal_formula_check.py` `rc=0`, `aletheia-corpus` commit SHA + `3x --verify-only` + `SHA256SUMS` + `SECRET_SCRUB_RECEIPT.json` `0` secrets confirmation.
