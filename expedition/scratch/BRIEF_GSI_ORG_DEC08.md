# GSI 64-File Lean Audit + Org Unlinked Branches Brief (2026-12-08)

Load profile: `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
Also load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` if opening any PRs on `Foundation-0` (`SOP-11b` + `SOP-24`).

## Tasks
1. **GSI 5-Repo Lean `v4.35.0` Audit (`U-2`, `<=2` Lean poolboy slots via `host_resource_guard.py` if running `lake build`):**
   - Inspect the 5 new Apache-2.0 `generalised.si` GitHub repos listed in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PORTAL_SCOUT_DEC08_REPORT.md` (`64` Lean `v4.35.0` files + `23` Python checkers).
   - Check axiom cleanliness (`0` `sorryAx` / custom axioms), `decide +kernel` vs `native_decide`, non-vacuity, and whether `GSI-R-0020` Second-Multiplier or `GSI-R-0023` `CW(120r, 100)` (`r>=2`, `Q=(1/10)W`) connects directly to `Moissanite-Labs/siliquant` / `Foundation-0/math0` (`SOP-5`/`SOP-22`).
   - Write findings to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/expedition-generalised-si-weighing-rotations/DEC08_GSI_LEAN_AUDIT.md`.
2. **Org Unlinked Branches & New Repo Triage (`SOP-9` / `SOP-14`):**
   - Inspect `Foundation-0/0ld-ways` (Issue `#1`, PR `#2`) and unlinked `claude/matter-gravity-spacetime-gvvypj` on `Foundation-0/gravity` (`+12/-0`) and `Foundation-0/continuum` (`+2/-0`), plus `Foundation-0/ground0#28` (`CodeQL startup_failure`).
   - Summarize exact contents & recommended action (do NOT merge/push without checking if `gravity`/`continuum` branches are clean/ready; if clean and `SOP-11b` appropriate, report exact readiness).
3. Final turn: `post_message` (`<=8L` / `<=1500 B` `[done]` with report paths, SHA-256s, and verdicts) + `swarm_wait`.
