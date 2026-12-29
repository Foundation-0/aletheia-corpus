# Finalize & Seal `QldpcHolonomy` Deliverable (Zero Proof Changes Unless Needed)

The pure-Lean strike finished all 15 `QldpcHolonomy` library modules, `AxiomAudit.lean`, `README.md`, `search/*.py`, and `OPUS56_QLDPC_HOLONOMY_REPORT.md` right before the wall-clock timeout fired during final build/seal. Your job is purely mechanical verification, hygiene checking, and sealing of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/deliverable/` and filling `@@RECEIPTS@@` in `OPUS56_QLDPC_HOLONOMY_REPORT.md`.

## Non-Negotiable Rules
- Wrap EVERY `lake` / `lean` / `leanchecker` command in:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- <cmd>`
- Do NOT weaken, edit, or add `sorry` to any Lean theorem. If anything unexpectedly fails to build, stop and report the exact compiler error in the receipt instead of modifying proofs.
- External writing gate: read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md`. Fix ONLY prose/hygiene issues in `deliverable/README.md` if needed so it passes `0 failure(s), 0 warning(s)` (and fill any `@@RECEIPTS@@` placeholder in `README.md` if present).
- ZERO git pushes, ZERO PRs, ZERO GPU usage.

## Steps
1. Run the Lean verification suite inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/deliverable/` (via `--pool lean`):
   - `lake build --wfail` (confirm RC=0)
   - `lake env lean AxiomAudit.lean` (confirm RC=0, capture exact axiom list — confirm ONLY `[propext]`, `[propext, Quot.sound]`, or `[]` and ZERO `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `sorryAx`)
   - `lake env "$HOME/.local/bin/leanchecker" --fresh QldpcHolonomy </dev/null` (confirm RC=0)
   - Also check `rg -n "\b(sorry|admit|axiom)\b" QldpcHolonomy QldpcHolonomy.lean AxiomAudit.lean` -> confirm 0 `sorry`/`admit`/`axiom` declarations.
   - Count total `.lean` files, lines, theorems/lemmas/defs inside `QldpcHolonomy/` + `QldpcHolonomy.lean` + `AxiomAudit.lean`.
2. Inspect `deliverable/search/*.py`:
   - Check if any `search/*.py` has bare `assert`s or fails under `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -m py_compile` / `python3 -I -O -B` / `python3 -I -B -W error`.
   - Run `search/circuit.py` (or whichever fast oracle scripts exist, bounded to `<= 30s` each) under `-I -B`, `-I -O -B`, `-I -B -W error` with `PYTHONDONTWRITEBYTECODE=1` and record exact exit codes & summary output. Ensure `0` `__pycache__` or `.pyc` files remain anywhere in `deliverable/`.
3. Check `deliverable/README.md`:
   - Inspect whether `deliverable/README.md` contains any `@@RECEIPTS@@` or broken placeholders; if so, replace them cleanly with the exact measured verification receipts from Steps 1–2.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> fix any prose flag cleanly (preserving every mathematical claim & Raz's voice) until `0 failure(s), 0 warning(s)`.
   - Run a comprehensive leak scan across ALL tracked source files in `deliverable/` (excluding `.lake/`) for `/home/`, `shahid`, `aletheia`, `expedition`, `.gemini`, `.agents`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `AUDIT-`, `Track S`, `KG-`, `Co-Authored-By`, model/CLI/vendor names (`claude`, `opus`, `astra`, `codex`, `gemini`, `glm-`, `hermes`, `commandcode`, `devin`, `muse`). Fix any leak cleanly without touching mathematical content, and re-verify `0 hits`.
4. Seal `deliverable/SHA256SUMS`:
   - Generate `deliverable/SHA256SUMS` covering EVERY file inside `deliverable/` EXCEPT `.lake/**` and `SHA256SUMS` itself, sorted deterministically (`LC_ALL=C sort`).
   - Run `(cd deliverable && sha256sum -c SHA256SUMS)` -> confirm 100% OK, 0 strays (other than `.lake/`).
5. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/OPUS56_QLDPC_HOLONOMY_REPORT.md`:
   - Replace `@@RECEIPTS@@` at the bottom with the exact verified receipts (`lake build --wfail RC=0`, `AxiomAudit.lean RC=0` exact axiom set, `leanchecker --fresh QldpcHolonomy RC=0`, Lean file/line/theorem counts, Python oracle R4 results, `apros --dupes --strict 0/0`, leak scan `0`, `SHA256SUMS` count & SHA-256).
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/SEAL_QLDPC_HOLONOMY_RECEIPT.md` (`<= 25 lines`) summarizing every gate result, file/line/theorem counts, `SHA256SUMS` digest, and confirming readiness for blinded 7-gate cross-family audit.
