# Brief: council-hf-lean4-ds

Role: Blinded multi-arch external-CLI council router (`SOP-11` / `SOP-13`) auditing our staged Hugging Face dataset `$HOME/hf-releases/verified-reasoning-lean4-v1/` before any public upload (`$0` HF uploads).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — use our Tier-P1 non-Claude external CLIs (e.g., `hermes` + `vibe`, or 2 distinct non-Claude architectures via `scripts/ext_worker_run.py`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot `$HOME/hf-releases/verified-reasoning-lean4-v1/` + `$HOME/Projects/expedition/scratch/verify_hf_dataset_stage.py` into a single `$HOME/.cache/aletheia-snaps/hf_lean4_ds_audit/` snapshot (remove snapshot cleanly after verdict).

## Audit Scope (Adversarial SOP-13 + Legal/ToS + Integrity Check)
Have 2 independent external CLI auditors verify:
1. **License / Upstream ToS Accuracy (`CRITICAL`):** Check `README.md` YAML `license: other`, `LICENSE`, and `NOTICE_UPSTREAM_LICENSE.txt` against upstream Meta Model API output redistribution/non-compete terms. Determine whether public Hugging Face release (`private=False`) under `license: other` + clear research-only/non-compete notice is clean & defensible OR if any wording/restriction needs tightening (or `private=True` only).
2. **Public Hygiene & `apros` Quality (`SOP-13` / `SOP-24`):** Scan EVERY file (`README.md`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `verification_receipt.json`, `SHA256SUMS`, AND sample/grep all 3 `.jsonl` splits!) for ANY leaked internal IDs (`Track *`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `Wave-2`, `R7`, `R8`, `#6xxx`, `[REDACTED_SECRET:unix_home_path]`, worker names, secrets/API keys). Verify `README.md` prose matches genuine research tone with zero generic AI hype.
3. **Exact Quantitative & Cryptographic Integrity:** Independently run `sha256sum -c SHA256SUMS`, `python3 -I -B verify_hf_dataset_stage.py`, verify `3191 + 899 + 619 == 4709` distinct `prompt_sha256`, `2251` Lean `4.36.0` theorems (`756` `[]` zero-axiom, `0` forbidden axioms), and verify strict JSON / schema consistency across all rows.
4. **Verdict:** Emit exact `P0 | P1 | P2` counts and explicit verdict: `CLEAR_FOR_PUBLIC_HF`, `FIX_REQUIRED`, or `HOLD_PRIVATE_TOS`.

## Deliverable
- Write full audit report to: `$HOME/Projects/expedition/verification/reports/AUDIT_HF_LEAN4_DS_R1_DEC05.md`
- Append a concise 1-entry verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/hf_lean4_ds_audit/` post-verdict.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, `P0|P1|P2`, exact verdict, top issues if any) + `swarm_wait`.
