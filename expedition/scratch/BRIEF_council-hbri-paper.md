# Brief: council-hbri-paper

Role: Blinded multi-arch external-CLI council router (`SOP-11`) running adversarial pre-publication verification on `$HOME/Projects/expedition/publish/hbri-platos-key/` (`commit 8d4fd93d`, target `Foundation-0/hbri-platos-key`) before public release (`$0` push).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — run 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1: `hermes` + `vibe`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot `$HOME/Projects/expedition/publish/hbri-platos-key/` into `$HOME/.cache/aletheia-snaps/hbri_paper_audit/` (remove snapshot cleanly after verdict).

## Audit Scope (Adversarial Pre-Publication Peer Review + Formal/Empirical Integrity)
Have 2 independent external CLI auditors verify:
1. **Claim-to-Proof & Claim-to-Code Fidelity:** Check EVERY quantitative number, theorem reference, and architectural claim in `README.md`, `PAPER.md`, and `paper/main.tex` against `lean/HBRIIntertwiner.lean` (`353/353 []`) and `python/verify_hbri_exact_q.py` (exact-Q verifier + `24` negative controls). Flag any overclaim, mismatched theorem name, unbacked number, vocabulary smuggling, or hidden tautology!
2. **Accurate Prior-Art Citations & Honesty:** Check `paper/references.bib` and text citations of Plato's Key, Ladybug Memory, `2610.12871` (ROSETTA), `2611` (`ByTheirOwnMaking`), and `2612.05815` (`RSInfer`). Verify honest reporting of Tier 0 / Tier 1 / Tier 2 novelty and honest reporting of empirical transfer-criteria failures!
3. **Public Hygiene & `apros` Quality (`SOP-24`):** Scan ALL 18 files for ZERO internal IDs (`Track *`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `P492`, `R1..R13`, `#6xxx`, `[REDACTED_SECRET:unix_home_path]`, worker names), ZERO secrets, ZERO bare `assert`s, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `DOT_LAKE=0`. Verify prose reads authentically in clean technical voice without AI fluff/hype.
4. **Independent Re-Verification:** Re-run `sha256sum -c SHA256SUMS`, `python3 -I -B verify_hbri_exact_q.py --check`, `python3 -I -B test_hbri_exact_q.py`, and Lean axiom/integrity checks (keeping `lake build -j2` max if needed, and cleaning `.lake` inside snapshot only).
5. **Verdict:** Emit exact `P0 | P1 | P2` counts and explicit verdict: `CLEAR_FOR_PUBLIC_RELEASE` or `FIX_REQUIRED`.

## Deliverable
- Write full blinded audit report to: `$HOME/Projects/expedition/verification/reports/AUDIT_HBRI_PAPER_R1_DEC05.md`
- Append verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/hbri_paper_audit/` post-verdict.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, `P0|P1|P2`, exact verdict, top issues if any) + `swarm_wait`.
