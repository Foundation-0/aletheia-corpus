# Brief: `wave14-pr-publisher` — Publish 4 `Moissanite-Labs` Org PRs + `acoustics-elastodynamics-certs` + 5 Breakthrough Tracker `#1` Issues

## Mission
Clear all remaining completed `Moissanite-Labs` org repo PRs (4 PRs), publish `aska-physical/acoustics-elastodynamics-certs` (bringing live brand-new public org repos to `49`), and ensure Breakthrough Tracker `#1` issues exist on our 5 newly live self-published repos under `SOP-11b` / `SOP-14` / `SOP-15` / `SOP-24`.

## Mandatory Gates
1. Load `$HOME/.gemini/config/skills/apros/SKILL.md` (`SOP-24`) before writing any PR title/body, repo description, or Breakthrough Tracker `#1` issue body.
2. For EVERY repo/PR before pushing:
   - Confirm clean git status, zero `__pycache__`, zero `/home/` host paths, zero secrets, `WEIGHTS=0`, zero internal IDs (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), zero model/vendor names in README/PR/issue prose.
   - Verify `sha256sum -c SHA256SUMS` (if present) and `$HOME/.local/bin/aletheia audit-check <repo_dir>` (`PASS`).
   - NEVER push directly to `main` on existing org PR repos — ALWAYS push the feature branch and open a PR against `main` (`gh pr create --base main --head <branch>`), verify `gh pr view --json url,mergeable,state`.
   - Keep commands bounded, single-threaded (`OMP_NUM_THREADS=1`), and context `<250K`.

## Part A — 4 `Moissanite-Labs` Org Repo PRs (Feature Branches Only → `gh pr create --base main`)
1. `Moissanite-Labs/sililoop` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4j-sililoop` (branch `astra63/exact-riccati-ultrametric-cert`)
2. `Moissanite-Labs/silitrain` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4l-silitrain` (branch `astra63/exact-orthogonal-es-cert`)
3. `Moissanite-Labs/silisense` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4p-silisense` (branch `feat/exact-edp-rail-cert`)
4. `Moissanite-Labs/holosphere` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4z-holosphere` (branch `feat/exact-su2-hopf-polytope-cert`)

## Part B — 1 Brand-New Public Repo + 5 Breakthrough Tracker `#1` Checks
5. `aska-physical/acoustics-elastodynamics-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w6g-acoustics-elastodynamics-certs` (create public if needed, push `main`, open `#1`).
6. `aska-physical/fluid-vortex-certs` (`9622dccfe5c1`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6B_FLUID_VORTEX_CERTS_DEC11.md`) — check if `#1` exists; if not, open Breakthrough Tracker `#1` in crisp `apros` prose.
7. `Moissanite-Labs/rope-context-certs` (`e0c75f084df7`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6E_ROPE_CONTEXT_CERTS_DEC11.md`) — check/open `#1`.
8. `Foundation-0/combinatorial-design-certs` (`7e23e77ba163`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6F_COMBINATORIAL_DESIGN_CERTS_DEC11.md`) — check/open `#1`.
9. `Foundation-0/spectral-pde-certs` (`94c1a6c8880d`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6D_SPECTRAL_PDE_CERTS_DEC11.md`) — check/open `#1`.
10. `Foundation-0/algebraic-number-rings-certs` (`9e88629c9526`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6H_ALGEBRAIC_NUMBER_RINGS_CERTS_DEC11.md`) — check/open `#1`.

## Output & Completion Protocol
1. Write a compact receipt (`<=30` lines: all 4 PR URLs + SHAs + mergeable states, `acoustics-elastodynamics-certs` URL + SHA + `#1`, all 5 `#1` issue URLs, `audit-check` status) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE14_PR_PUBLISHER_DEC11.md`
2. In your final turn, call BOTH `post_message` (`<=8` lines, `<=1,500 B`, `@coordinator [done]` + URLs + SHAs + receipt path & SHA-256) AND `swarm_wait(since=<head>)`. Never end with `tool_calls=[]`.
