Seal `LPI-359` (`[REDACTED_SECRET:private_org_ref]` Law-5 convergence) AND stage a clean DCO-signed PR branch in an isolated worktree of `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]` (`explorations/` only — DO NOT touch the Layer 1–4 core!).

## Existing Verified Artifacts (Pick Up From Here!)
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/definition_convergence/`:
- `DefinitionPhiQuotient.lean` (75K — Pure-`Init` Lean 4.36.0, ALREADY built with `-DwarningAsError=true` AND passed `leanchecker --fresh` in 48.2s with exit 0!)
- `DEFINITION_PHI_QUOTIENT_LEAN_AUDIT.txt` (4.4K)
- `verify_definition_convergence.py` (38K) + `DEFINITION_CONVERGENCE_CERT.json` (8.1K)
- `WEAVER_LPI359_DEFINITION_CONVERGENCE.md` (9.1K)

## Exact Tasks
1. **Seal scratch deliverables** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/definition_convergence/`:
   - Verify `verify_definition_convergence.py` runs with exit 0, empty stderr, 0 floats, 0 `assert`, and byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error`.
   - Write `DEFINITION_CONVERGENCE_SYNTHESIS.md` (first read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`! Start with a jargon-free first-principles human guide, then full formal depth covering `T1` ramified $\varpi = 2\varphi-1 = \sqrt5$ uniformizer & `[2I,2I]=2I` perfection wall vs solvable `2T`, `T2` algebraic quotient arrow-of-time & cycle obstruction, `T3` `CoreBridge` `p=5` $\mathbb{Z}_5^2$ presentation-gap analysis keeping the repo's assigned `-2` example honestly separated from computed linear/Rees quantities, all 3 cleared lexical traps `ROOT_ISOLATION` / Layer-3 $\pi$ / $\varphi$-as-uniformizer, Obstructions `O1`/`O2`/`O3`, and 100% Lean theorem accounting!).
   - Write compact `LPI359_RECEIPT.md` (<=30 lines) with SHA-256 of every scratch artifact, Lean theorem count, axiom union, `leanchecker --fresh` exit 0 (48.2s), 3-mode Python stdout SHA-256, and concise `T1`/`T2`/`T3` + `O1`/`O2`/`O3` summary.
2. **Stage clean PR worktree** from `origin/main` of `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]`:
   ```bash
   git -C [REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref] worktree add -b feat/phi-quotient-convergence-exploration /tmp/definition_phi_quotient_wt origin/main
   ```
   Fit cleanly into the existing `explorations/` layout (ZERO edits to `lean/Definition/`, `DEFINITION.md`, or `ROOT_ISOLATION.md`!):
   - `explorations/lean/Explorations/PhiQuotientConvergence.lean`: clean public version of `DefinitionPhiQuotient.lean` with ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`, `Track S*`) or `/home/` paths!
   - Import `Explorations.PhiQuotientConvergence` in `explorations/lean/Explorations.lean` and add `#print axioms` checks for all its theorems in `explorations/lean/ExplorationsCheck.lean` (matching existing style!).
   - `explorations/scripts/verify_phi_quotient_convergence.py`: clean public version of `verify_definition_convergence.py` (ZERO internal IDs, ZERO `/home/` paths, 0 floats, 0 `assert`, 3-mode byte-identical).
   - `explorations/docs/PHI_QUOTIENT_CONVERGENCE.md`: clean public version of `DEFINITION_CONVERGENCE_SYNTHESIS.md` (ZERO internal IDs, ZERO `/home/` paths, ZERO model/CLI/vendor names, 100% Lean declaration accounting!).
   - Add a crisp entry for this exploration in `explorations/README.md`.
3. **Run ALL verification gates inside `/tmp/definition_phi_quotient_wt`:**
   - Build `explorations/lean` cleanly (`lake build` with `-DwarningAsError=true`; note `../../lean` must build first if needed — pure `Init` Lean 4.36.0 takes seconds!).
   - Run `lake env "$HOME/.local/bin/leanchecker" --fresh Explorations.PhiQuotientConvergence` (takes ~50s, give up to 180s!).
   - Run 3-mode Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `explorations/scripts/verify_phi_quotient_convergence.py`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py` verifying 100% of extracted Lean declarations in `PhiQuotientConvergence.lean` are accounted for in `explorations/docs/PHI_QUOTIENT_CONVERGENCE.md` (`SILENTLY_DROPPED=0`).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/definition_convergence/DEFINITION_LPI359_PR_BODY.md` (`apros`-compliant, plain-language opening + formal summary + checks, ending with `> Automated posting by agentic team with human oversight.`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes /tmp/definition_phi_quotient_wt/explorations/docs/PHI_QUOTIENT_CONVERGENCE.md [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/definition_convergence/DEFINITION_LPI359_PR_BODY.md` — MUST exit 0 with `0 failure(s), 0 warning(s)`!
   - Grep all new/modified files + PR body for ZERO occurrences of `/home/`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `KG-`, `AUDIT-`, `Track S`, `claude`, `gpt-`, `astra`, `gemini`, `codex`, `opus`, `sonnet`.
4. Create ONE clean DCO-signed commit (`git -C /tmp/definition_phi_quotient_wt commit -s -m "feat(explorations): add phi-quotient convergence Lean proofs and verifier"`). Do NOT commit `.lake/` or `__pycache__/`. **DO NOT run `git push` or `gh pr create`!**
5. Write compact <=25-line staging receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/definition_convergence/DEFINITION_STAGE_RECEIPT.md` with worktree path, branch, commit SHA, Lean theorem count, `leanchecker --fresh` exit code/time, 3-mode Python hash, `lossless_coverage_gate`, `verify_apros_gate`, and PR body SHA-256.
