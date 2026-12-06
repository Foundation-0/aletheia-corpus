# Brief: council-hbri-paper-r2

Role: Blinded multi-arch external-CLI council router (`SOP-11`) running Round-2 verification on `$HOME/Projects/expedition/publish/hbri-platos-key/` (`commit a03a612b37db40934d54690edc8e4a06d2d02a39`, target `Foundation-0/hbri-platos-key`) before public GitHub release (`$0` push).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — run 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1: `hermes` + `vibe`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot `$HOME/Projects/expedition/publish/hbri-platos-key/` (at `a03a612b`) + diff (`8d4fd93d..a03a612b`) + `$HOME/Projects/expedition/scratch/HBRI_PAPER_R2_CLOSURE_RECEIPT.md` into `$HOME/.cache/aletheia-snaps/hbri_paper_r2_audit/` (remove snapshot cleanly after verdict).

## Audit Scope
Verify ALL `3/3 P1` + `15/15 P2` closures from `AUDIT_HBRI_PAPER_R1_DEC05.md` (`ecc3140b`) plus fresh adversarial regression check:
1. `P1-1`: `README.md`, `PAPER.md`, `paper/main.tex` accurately report scoped Top-1 (`90.6-100.0%` Gemma4/Inkling vs `28.1-32.3%` Qwen-recipient pairs) with zero omission or overclaim.
2. `P1-2`: `paper/references.bib` + `PAPER.md` BibTeX author formatting & exact paper titles (`arXiv:2607.10034`, `2503.15299`, Minsky/Vinod/Izenman, `26/26` cites).
3. `P1-3`: `verify_hbri_exact_q.py` fail-closed `ERR_MKNN_LAYER_SELECTION` + `GATE_3 shallow==1` + negative control #25 + test #10 (no latent PCA-3 fallback!).
4. All `15/15 P2` polishes, `SHA256SUMS` `17/17 OK`, `3x -I` exact-Q + tests, Lean `353/353 []` + `leanchecker --fresh`, `apros` prose, `0` leaks/internal IDs/host paths/secrets, `DOT_LAKE=0`/`PYCACHE=0`/`WEIGHTS=0`/`ELF=0`.
5. Emit exact `P0 | P1 | P2` counts and explicit verdict: `CLEAR_FOR_PUBLIC_RELEASE` or `FIX_REQUIRED`.

## Deliverable
- Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_HBRI_PAPER_R2_DEC05.md`
- Append verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/hbri_paper_r2_audit/` post-verdict.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, `P0|P1|P2`, exact verdict) + `swarm_wait`.
