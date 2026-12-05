# Worker Brief: `corpus-pass-117` — Secret-Scrubbed `aletheia-corpus` Archival Sync (`SOP-8`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.
Follow **The Aletheia Method** (`SOP-8`, `SOP-20`, `WEIGHTS=0`, `$0.00` CPU-only, **NEVER touch/merge `Foundation-0/aletheia-corpus#2`**).

## Objective
Run secret-scrubbed archival compilation & push **Pass `#117`** to `Foundation-0/aletheia-corpus` (branch `corpus/bulk-initial-import`, building cleanly on `15da80a0e122`, `0` deletions, `0` conflicts) capturing all newly completed expedition artifacts:
- `studies/causal_endocrine_fv/*` (`CausalEndocrineGate.lean` `17/17 []` + VerifyAxioms)
- `studies/qsi_halo_safety/*` (`QuorumQuenchingSafety.lean` `8/8 []` + VerifyAxioms)
- `studies/emergent_braids/*` (`MultiChannelQSIContraction.lean` `13/13 []` + VerifyAxioms)
- `cartography/{ROADMAP_3TRACK_CONVERGENCE_DEC04.md,EMERGENT_BRAID_ATLAS_DEC04.md,COMPUTE_CREDITS.md,EXPERIMENTATION_QUEUE.md,frontier_portals.md}`
- `verification/{AUDIT_LOG.md,reports/AUDIT_SILIQWEN4_B2PRO_LIVE_DEC04.md}`
- `scratch/{BREV_SILIQWEN4_B2PRO_LIVE_RECEIPT.md,B2PRO_HOTFIX_R2_RECEIPT.md,DUAL_CENTER_NEUROMOD_EXPEDITION.md,QSI_HALO_CONVERGENCE_EXPEDITION.md,BEND_CAUSAL_ENDOCRINE_THEORY_SPEC.md,PRECEDENCE_AUDIT_DEC04.md,OMARCHY_TERM_FIX_RECEIPT.md}` + clean Python probes (`WEIGHTS=0`, ZERO binaries/weights/caches/secrets!).

## Mandatory Verification (`SOP-8`)
1. Use the existing secret-scrubbed corpus compiler pipeline (check `$HOME/Projects/expedition/scratch/CORPUS_PASS116_RECEIPT.md` for exact compiler invocation & target directory!).
2. Verify `3x -I --verify-only` bit-exact, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` shows **`live_secrets_remaining == 0`**, `0` deletions, `WEIGHTS=0`, `0` host-path/secret leaks.
3. Push cleanly to `Foundation-0/aletheia-corpus` `corpus/bulk-initial-import` using standalone `git -C <dir> push` command (do NOT touch PR `#2`).
4. Write concise receipt `$HOME/Projects/expedition/scratch/CORPUS_PASS117_RECEIPT.md` + append to `verification/AUDIT_LOG.md`.
5. Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, commit SHA, file count delta, `live_secrets_remaining=0`, `3x -I` verdict, receipt SHA) + `swarm_wait`.
