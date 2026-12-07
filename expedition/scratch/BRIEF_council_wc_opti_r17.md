# Brief: `council-wc-opti-r17` — Blinded 2-Arch H4 Pre-Spend R17 Audit (`wt_wc_opti_r17 @ 76869941`)

## Role & Profile
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first and follow ALL `SOP-11`, `H4`, Clean-Prompt, Snapshot, and `SOP-17` rules strictly.

## Absolute Constraints
- **`$0.00` live spend.** NEVER launch Modal apps, NEVER push git branches, NEVER touch `$HOME/Projects/wc-opti` (it is LIVE-FROZEN at `959a1f12` while `coentry2-wave2` runs!), and NEVER read/print `chabi/*` secrets.
- **H4 (0 Claude):** Do NOT invoke Claude. Route via `scripts/ext_worker_run.py` to 2 independent non-Claude architectures:
  1. `devin` (`fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium` — see `DEVIN_MISTRAL_WIRING_RECEIPT.md` for exact verified RO flags, `data/devin_ro_config.json`)
  2. `vibe` (`mistral-large-4-0`, fresh doubled Mistral account; fallback `hermes` w/ `deepseek-v4.1-flash-1017` if either fails).
- **Clean-Prompt Discipline:** ZERO model/vendor/tier/CLI names in external auditor prompts; log CLI/model identities ONLY in the final report and `AUDIT_LOG.md`.
- **Single Snapshot Hygiene:** Stage clean RO snapshot of `$HOME/Projects/expedition/scratch/wt_wc_opti_r17` (`959a1f12..76869941` diff + full changed files + receipt) under `$HOME/.cache/aletheia-snaps/wc_opti_r17_audit/` (`PYTHONDONTWRITEBYTECODE=1`, 0 secrets), delete + `rmdir` after verdict (`SNAP_GONE=1`).

## Audit Target
- **Worktree & Commit:** `$HOME/Projects/expedition/scratch/wt_wc_opti_r17`, branch `fix/r17-reuse-leakage @ 76869941192cf3e398488e7bc3d5bec64cbb82c7` (parent `959a1f12`).
- **Closure Receipt:** `$HOME/Projects/expedition/scratch/HALO_WAVE2_R17_FIX_RECEIPT.md` (`sha256:ad528d0e6595a092d20d48ce1261103cb6e7c7b4d736ed0d887c07abaf8f8213`).

## Independent Verification & Adversarial Checklist
1. Independently confirm `git -C $HOME/Projects/expedition/scratch/wt_wc_opti_r17 rev-parse HEAD` == `76869941192cf3e398488e7bc3d5bec64cbb82c7`, `dirty=0`, `PYCACHE=0`, and `$HOME/Projects/wc-opti` is STILL untouched at `959a1f12`.
2. Re-run `3x -I -B`, `-I -O -B`, `-I -B -W error` HALO test suite (`60/60`) inside the worktree (or snapshot) + `audit-check --safety-scan --strict-ancestors`.
3. Have BOTH independent external auditors adversarially audit `959a1f12..76869941`:
   - **Zero Eval-Leakage Soundness:** Verify `_verify_no_eval_leakage_in_jsonl` STILL strictly blocks ANY `eval_ids` match, exact/normalized prompt overlap, spoofed base row, self-vouching base file, poisoned base file, or external `s117..s120` row!
   - **Real Run-2 Reuse Compatibility:** Verify that persisted Run-2 `wc_rescored.jsonl` / `t2t3.jsonl` containing legitimate base train row `train_s117_T2_00` (`(task_id, ex_h, nm_h, comp_h)`+seed match) will genuinely pass on Modal container filesystem (`wc-opti-cache:/orthtriad_runs/flagship1-wave2_meta_20261205T221155Z_3814498c/data/`) without another surprise path/symlink/hash mismatch!
   - **Linked-Worktree Sibling Resolver & Zero R15/R16 Regressions:** Verify zero path-traversal/symlink holes and zero regressions to R15 (`to=user` kill gate, `dr_grpo`) and R16 (`generate_eval_examples: false`, `save_steps`, live WC defaults).

## Deliverables
1. Write blinded R17 report to `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_W2_R17_DEC05.md` with exact verdict (`CLEAR_FOR_LIVE_SPEND (0 P0 | 0 P1 | <N> P2)` or `HOLD_LIVE_SPEND`).
2. Append concise verdict + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
3. Clean snapshot (`SNAP_GONE=1`) and verify `PYCACHE=0`.
4. Final turn (`SOP-17`): send `post_message` (`<=8L`, `<=1,500 B`) starting with `@coordinator [done]` with verdict, P0/P1/P2 counts, auditor families/RCs, report path + SHA-256, and call `swarm_wait`.
