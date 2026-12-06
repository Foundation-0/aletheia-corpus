# Brief: Atomic Portal Ledger Merge & Preregistration (`portal-ledger-sync`)

## Mission
Atomically merge BOTH Dec-05 post-compaction portal dossiers into the expedition ledgers per SOP-7, SOP-12, SOP-18, SOP-19, and SOP-23, keeping `@coordinator` thin and all ledgers clean (`aletheia diagnose == HEALTHY 100.0`).

## Inputs (Read-Only)
1. `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC05_MATH.md` (`sha256:cc38b77a8e230a7c41d017bc69701663d9c3e5024ccb200bcdf91a71ca3b848d`)
2. `$HOME/Projects/expedition/scratch/PORTAL_DAG_DEC05_MATH.json` (`sha256:8eedcb3a5c662ccf014e6eaf7cd509754b6a65f87f4170e4360cfac12393572c`)
3. `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC05_SYS.md` (`sha256:cb63304b60d1ddd7a45f7bef85f5929148dea9b8af025b9259330ace0b11664b`)
4. `$HOME/Projects/expedition/scratch/PORTAL_DAG_DEC05_SYS.json` (`sha256:2d79f55ed33e868378c6043dacb28f5392c60849b49447516c9d1d...`)

## Required Updates (Append/Insert Cleanly — NEVER Truncate Existing History!)
1. **`$HOME/Projects/expedition/cartography/frontier_portals.md`**:
   - Append a structured Dec-05 Post-Compaction Portal Wave section logging all 8 portals (`9` URLs), their license posture (`MIT` vs `AGPL-3.0` clean-room-only vs `lic=null` clean-room-only), `SOP-9` branches/PRs, `SOP-10` author-graph highlights, `SOP-18` DAG paths & hashes, and `SOP-19` + `SOP-16` 7-pillar interposition transfers & sharp obstructions.
2. **`$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`**:
   - Append EV-ranked falsifiable exact-operator experiments from both dossiers with explicit Stage-1 kill gates, matched nulls, license/clean-room guardrails, and oracle tags (`N0`/`N1`/`N2`):
     - `EXP-DEC05-MATH-1` (`EV=42/1`: clean-room Pure-`Init` Lean `4.36.0` for `find-1304.0513-sum-or-gap` Watson 5×5 + 24-rect + `PG(2,q>=157)` & `ulas-stern` `k=18`)
     - `EXP-DEC05-MATH-2` (`EV=36/1`: `LuminaBench` `A(24,8,6)<=88` constant-weight code <-> `SiliQuant` spherical covering/codebook bridge)
     - `EXP-DEC05-MATH-3` (`EV=34/1`: `lukehutch/gr-qc` `J_4(O)` `-1/2 e_6` + `F_4` `deg<6` obstructions <-> `HoloSphere` + `dag_check.py` Supplement Firewall <-> `Aletheia`)
     - `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS` (`EV=28/1`, **AUTO-DISPATCHED** to `uzu-feistel-braid`)
     - `EXP-NOTEBANK-LAMBDA0-BM25-EKA1-AND-WEAVER` (`EV=24/1`: `λ=0` state reset + BM25 routing for `EKA-1` Mamba-2 & `epistemic_rag`)
     - `EXP-MNM-EOS-ALETHEIA-DAG-GUARD-BRAID` (`EV=21/1`, clean-room only due to `eos` `AGPL-3.0`)
     - `EXP-DEC05-MATH-4` (`EV=16/1`: `arXiv:2611.22820v2` Rewrite/Delete RL text generation)
3. **`$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`**:
   - Append staged (ZERO pushes/PRs opened!) `SOP-23` candidates with exact file/line citations & license notes:
     - `LuminaBench/solved-conjectures` (`MIT`): `build_repo.py:35-39` crashes on `65/114` solves, `verify_all.sh` `FinishCode` import failure, `Spec!=Proof` prefix mismatch, `A005773` mislabel.
     - `trymirai/uzu` (`MIT`): `moe.rs:265` missing 4B alignment check, Vulkan `MoeKernel=Unsupported`.
     - `zedlanguage/make-no-mistakes` (`MIT`): `plan.ts` missing `Files` overlap/dedup guard.
     - `arXiv:2611.22820v2` repo (`MIT`): `rl_text.py:221` / `U+FFFD` fixes.
4. **`$HOME/Projects/expedition/verification/AUDIT_LOG.md`**:
   - Append a concise timestamped `SOP-12` Preregistration Amendment entry recording exact SHA-256 digests of both dossiers + both DAG JSONs, license clean-room boundaries (`eos` `AGPL-3.0`, `find-1304.0513-sum-or-gap` & `gr-qc` `lic=null`), and auto-dispatch of `uzu-feistel-braid`.
   - Use tail-only edits/append (`write_file(..., Append=True)` or targeted `edit_file` — NEVER read the whole `AUDIT_LOG.md`!).

## Verification & Exit
- Run:
  `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia diagnose "$HOME/Projects/expedition/cartography/frontier_portals.md" "$HOME/Projects/expedition/verification/AUDIT_LOG.md"`
  and confirm `HEALTHY 100.0` (`alerts=0`).
- Verify `0` `[REDACTED_SECRET:unix_home_path]` literal leaks in new entries (use `$HOME` or repo-relative paths).
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]` with updated ledger SHA-256s + `diagnose` verdict) + `swarm_wait(since=<head>, mentions_only=True)`.
