# Mission: Compile Pure-Init Lean 4.37.1 Coding-Theory Kernel (Door 51) & Ship to Foundation-0/math0

## CRITICAL K-06 PRE-FLIGHT CHECK
Before running `lake build` or `leanchecker`, verify `host_resource_guard.py --status` shows `heavy=0/1` (ZERO GPU jobs running!) AND run `lake build` + `leanchecker --fresh` ONLY via:
`python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 1200 -- ...`

## Source Payload
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door51_lean4_coding_kernel/`:
- `CodingDualKernel.lean` (`import Init` only — finite fields `GF(2..5)`, Krawtchouk recurrence & Newton identities, MacWilliams duality, Delsarte LP, residual-code bound, ternary quadratic-form weight-mod-3 price bound)
- `NewOptimalCodesCert.lean` (`import Init` + `CodingDualKernel` — 10 exact optimal-dimension linear-code theorems: `k2(124,5)=110`, `k2(125,6)=110`, `k3(57,35)=6`, `k3(99,62)=7`, `k3(108,68)=7`, `k3(111,70)=7`, `k4(59,5)=51`, `k4(81,58)=5`, `k4(119,5)=110`, `k5(59,44)=5`)
- `verify_door51_lean_certs.py` -> rename to `verify_coding_kernel_certs.py`
- `DOOR51_LEAN4_CODING_KERNEL_REPORT.md` -> rename to `REPORT.md`
- `lakefile.toml`, `lean-toolchain`, `R4.txt`, `SHA256SUMS`

## Target Repository & Staging Rules
- **Repo:** `Foundation-0/math0`
- **Branch:** `feat/lean4-pure-init-coding-dual-kernel` (off fresh `origin/main`)
- **Destination directory:** `studies/lean4-coding-dual-kernel/` (do NOT touch existing Lean library files or earlier studies!)
- **Stage ONLY in `$HOME/.cache/pr_stage/math0-door51-coding-kernel/`** (NEVER `/tmp`). Delete after live PR verification!

## Mandatory Cleanliness, Lean Build & Verification
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.** Apply `apros` strictly to PR title, PR body, `README.md`, and `REPORT.md`: zero em dashes (`—`), zero `@`-mentions, zero internal IDs (`Door 51`, `door51`, `D51`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), zero `/home/<user>` paths, zero model/vendor/CLI names, zero duplicate URLs under `--dupes`.
2. **Namespace & scrub:** Rename `D51` namespace cleanly (e.g. `CodingDualKernel` / `OptimalCodeCerts`) and scrub `Door 51` / `door51` / `D51` across all Lean, Python, and Markdown files! Verify `git grep -iE 'door.?51|\bD51\b|LPI-|SOP-|CS-[0-9]|Track S|KG-|[REDACTED_SECRET:unix_home_path]|codex|astra|claude|opus|gemini|mistral|vibe'` returns ZERO matches!
3. **Compile & Kernel-Verify under `--pool lean` (`leanprover/lean4:v4.37.1`, `import Init` only):**
   - `lake build` -> MUST exit `0` with ZERO warnings (apply minimal Lean `v4.37.1` syntax repairs if needed and log every repair verbatim in receipt!).
   - `lake env "$HOME/.local/bin/leanchecker" --fresh CodingDualKernel` AND `lake env "$HOME/.local/bin/leanchecker" --fresh NewOptimalCodesCert` -> BOTH MUST exit `0`!
   - Confirm zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `partial`, zero custom axioms!
   - Delete `.lake/` BEFORE `git add` (never commit `.lake/` artifacts!).
4. **R4 3-Mode Python Verification (`verify_coding_kernel_certs.py`):**
   - Run `-I -B`, `-I -O -B`, `-I -B -W error` (`CUDA_VISIBLE_DEVICES=""`) -> ALL 3 MUST exit `0` with byte-identical stdout! Update `R4.txt` if needed.
5. **SHA256SUMS + `apros` Gate + Live PR:**
   - Regenerate `SHA256SUMS` over all committed files (excluding `.lake/` and `SHA256SUMS`) and confirm `sha256sum -c SHA256SUMS` `100% OK`.
   - Run `verify_apros_gate.py --dupes --strict` (`0` failures, `0` warnings) on PR title, PR body, `README.md`, `REPORT.md`, AND re-verify live re-fetched PR title & body via `gh pr view` after `gh pr create`!
   - Delete `$HOME/.cache/pr_stage/math0-door51-coding-kernel/` after verification.
   - Write receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door51_lean4_coding_kernel/MATH0_DOOR51_CODING_KERNEL_PR_RECEIPT.md`.
