Stage a clean, DCO-signed PR branch in an isolated git worktree of `[REDACTED_SECRET:unix_home_path]/Projects/continuum` for the Golden Ratio (phi) Keystone package, matching the exact conventions of `packages/pi-packing-covering-dichotomy/`.

## Source Artifacts (Read-Only)
All verified source artifacts are in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone/`:
- `PhiKeystone.lean` (Pure-`Init` Lean 4.36.0, 54 theorems + 1 ring instance)
- `PHI_KEYSTONE_LEAN_AUDIT.txt`
- `verify_phi_keystone.py` (0 floats, 0 asserts, 3-mode byte-identical)
- `test_phi_keystone_faults.py` (15 fault-injection tests, 3-mode byte-identical)
- `PHI_KEYSTONE_CERTIFICATE.json`
- `PHI_KEYSTONE_EXPLORATION.md` (full exploration & F1–F8 analysis)
- `LPI356_PHI_RECEIPT.md` (summary of exact checks and hashes)

## Exact Tasks
1. Create an isolated worktree from `origin/main` of `[REDACTED_SECRET:unix_home_path]/Projects/continuum`:
   ```bash
   git -C [REDACTED_SECRET:unix_home_path]/Projects/continuum worktree add -b feat/phi-keystone-pure-init-lean /tmp/continuum_phi_keystone_wt origin/main
   ```
   (If `/tmp/continuum_phi_keystone_wt` or the branch already exists, clean it first without force-pushing anything.)
2. Create `/tmp/continuum_phi_keystone_wt/packages/phi-keystone/` mirroring `packages/pi-packing-covering-dichotomy/`:
   - `lean-toolchain`: `leanprover/lean4:v4.36.0`
   - `lakefile.toml`: `name = "PhiKeystone"`, `version = "0.1.0"`, `defaultTargets = ["PhiKeystone"]`, `[[lean_lib]] name = "PhiKeystone"`, `globs = ["PhiKeystone", "PhiKeystone.*"]`
   - `LICENSE`: copy from `packages/pi-packing-covering-dichotomy/LICENSE`
   - `PhiKeystone.lean`: copy from source, stripping ALL internal IDs (e.g. remove `LPI-356.` from line 2 header comment, ensure zero `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `KG-`, `AUDIT-`, `Track S`, `#45`, or `/home/` paths!). Check that module/imports compile cleanly as `PhiKeystone`.
   - `VerifyAxioms.lean`: create a clean axiom-audit file mirroring `packages/pi-packing-covering-dichotomy/VerifyAxioms.lean` (or verify `#print axioms` on all 54 theorems + 1 ring instance).
   - `verify_phi_keystone.py` and `test_phi_keystone_faults.py`: copy from source, strip any internal IDs (`LPI-356`, etc.) or absolute `/home/` paths so they work relative to the package directory, preserve 0 floats and 0 `assert` statements.
   - `PHI_KEYSTONE_CERTIFICATE.json`: regenerate via `python3 -I -B verify_phi_keystone.py` if any header/metadata changed, and verify byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error` (empty stderr, rc=0), plus 3-mode verification of `test_phi_keystone_faults.py` (all 15 injected faults caught).
   - `EXPLORATION.md`: clean public version of `PHI_KEYSTONE_EXPLORATION.md` with ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `Track S*`, `AUDIT-*`), ZERO `/home/<user>` paths, ZERO model/CLI/vendor names, and preserving EVERY mathematical claim, theorem, and falsifier `F1–F8` losslessly.
   - `README.md`: First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md` if needed). Write a crisp, jargon-free first-principles human introduction followed by full formal details, reproduction commands, exact theorem inventory (accounting for 100% of extracted Lean declarations!), and scope limits (`N0`/`N1` honest framing, no exaggeration).
3. Run ALL verification gates:
   - Clean Lean build: `lake build` with `-DwarningAsError=true` (check `lean` exit 0, 0 warnings, 0 `sorry`/`admit`/`axiom`/`implemented_by`/`opaque`).
   - Run `lake env "$HOME/.local/bin/leanchecker" --fresh PhiKeystone` (give it up to 180s; record exact result honestly).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py check` (or harvest+check) confirming every Lean declaration in `PhiKeystone.lean` is accounted for in `README.md` / `EXPLORATION.md` (`SILENTLY_DROPPED=0`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes /tmp/continuum_phi_keystone_wt/packages/phi-keystone/README.md /tmp/continuum_phi_keystone_wt/packages/phi-keystone/EXPLORATION.md [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone/CONTINUUM_PHI_PR_BODY.md` — MUST exit 0 with 0 failures and 0 warnings!
   - Grep the entire `packages/phi-keystone/` tree AND `CONTINUUM_PHI_PR_BODY.md` to confirm ZERO occurrences of `/home/`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `KG-`, `AUDIT-`, `Track S`, `claude`, `gpt-`, `astra`, `gemini`, `codex`, `opus`, `sonnet`.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone/CONTINUUM_PHI_PR_BODY.md`:
   - Crisp `apros`-compliant PR description (plain-language opening + Lean theorems + rational certificates + verification summary, ending with `> Automated posting by agentic team with human oversight.`). Must pass `verify_apros_gate.py --dupes` with 0 failures and 0 warnings.
5. Stage and create ONE clean DCO-signed commit (`git -C /tmp/continuum_phi_keystone_wt commit -s -m "..."`). Do NOT commit `.lake/` or `__pycache__/`! Verify `git status` is clean.
6. **DO NOT run `git push` or `gh pr create`** (the coordinator runs those standalone!).
7. Write a compact <=25-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phi_keystone/CONTINUUM_PHI_STAGE_RECEIPT.md` listing: worktree path, branch name, commit SHA, `lake build` result, `leanchecker --fresh` result, 3-mode Python hashes, `lossless_coverage_gate` result, `verify_apros_gate` result, and `CONTINUUM_PHI_PR_BODY.md` SHA-256.
