# Brief: council-halo-w2-r14

Role: Blinded multi-arch external-CLI council router (`SOP-11`) running Round-14 pre-spend audit on `Foundation-0/wc-opti` `feat/orthtriad-qsi-gate-p441 @ e15a43e12003dfdb0169ef4a6b11ca42c7634fdc` before any Modal H200 live spend or push (`$0.00` spend).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — run 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1: `hermes` + `vibe`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot the 6 modified files + git diff (`dc632e9c..e15a43e1`) + `$HOME/Projects/expedition/scratch/HALO_WAVE2_CODE_RECEIPT.md` into `$HOME/.cache/aletheia-snaps/halo_w2_r14_audit/` (remove snapshot cleanly after verdict).

## Audit Scope (Adversarial Pre-Spend & Submission Safety Audit)
Have 2 independent external CLI auditors verify:
1. **`extract_assistant_channel_output` (`modal_halo_eval_h200.py`):** Verify fail-closed `to=user` extraction on `Muse-Glimmer-30B` multi-channel outputs (multiple `to=self` blocks, missing `to=user`, truncated mid-reasoning, empty `to=user`, special tokens, Gemma non-channel outputs). Verify ZERO silent fallback to `to=self` as if it were user output!
2. **Wave-2 RLVR Training & Eval Presets (`flagship1-wave2`, `coentry2-wave2`):** Verify `dr_grpo` / `kl_beta=0.05` / `384` steps / `T2-T3` + WC rescore, `2x ALLOW` / `500` steps / `lr=8e-6`, `DEFAULT_MAX_NEW_TOKENS=1024`, `--max-wall-seconds`, `ERR_TRUNCATION_GATE`, and strict hard budget cap `<= $8.00` (with ZERO `mlabs` billing references and clean `modal app` teardown!).
3. **HF Model/Dataset Card Compliance & Hygiene:** Verify mandatory `"White Circle Halo Competition"` attribution text in `apros` prose, canonical HF base model IDs (`google/gemma-4-31B-it`, `meta-models/Muse-Glimmer-30B`), `HF_HUB_OFFLINE="0"` preserved in uploader env, ZERO internal IDs (`Track *`/`EXP-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#6xxx`), ZERO host paths/secrets, ZERO third-party `halo-private` contamination!
4. **Independent Test Verification:** Run `python3 -I -B` tests on the modified HALO test suite inside the snapshot (`0` live API/Modal calls!).
5. **Verdict:** Emit exact `P0 | P1 | P2` counts and explicit verdict: `CLEAR_FOR_LIVE_SPEND` or `FIX_REQUIRED`.

## Deliverable
- Write full blinded audit report to: `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_W2_R14_DEC05.md`
- Append verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/halo_w2_r14_audit/` post-verdict.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, `P0|P1|P2`, exact verdict) + `swarm_wait`.
