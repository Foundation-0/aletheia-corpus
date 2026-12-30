# Brief: Final-Mile Lean Certification & PR Ship for Binary Deletion Covering (`Foundation-0/math0`)

## Context — The Math & Python Verification Are Already Done!
In `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/qwen4_deletion_covering_bd/`:
- Exact values `M(2..7) = 2, 2, 6, 10, 16, 24` AND the real `M(8) <= 44` witness (`01101000011110111000100001010101011110100110`) giving `35 <= M(8) <= 44` are ALREADY computed!
- `verify_deletion_covering.py`, `MATH_NOTES.md`, `README_draft.md`, and `search/exact_mn_fc.c` ALREADY exist!
- The previous run timed out ONLY because it spent too long trying slow Lean `decide` probes on huge lists (`lean/Probe1..13.lean`).

## Fast, Clean Plan (Do NOT Waste Time on Slow Lean Probes!)
1. **Build a Clean, Fast Pure-`Init` Lean 4.37.1 Package (`lean/DeletionCovering.lean`):**
   - Pure `import Init` ONLY, Lean 4.37.1 (`leanprover/lean4:v4.37.1`), ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`partial`.
   - Keep it FAST (`lake build` < 30s, `leanchecker --fresh` < 30s, RAM < 1 GiB!):
     * Represent cyclic binary words and length-`m` targets compactly using `Nat` / `UInt64` bitmasks (or direct bit-index checks) — checking that a 44-bit cyclic word covers all 128 length-7 targets via 1 deletion is only `44 * 8 = 352` bit operations, which takes **< 0.5 seconds** in Lean `decide` using `Nat` bitmasks!
     * Kernel-prove in Lean 4.37.1:
       1. Exact coverage upper-bound witnesses for ALL seven sizes: `M(2) <= 2`, `M(3) <= 2`, `M(4) <= 6`, `M(5) <= 10`, `M(6) <= 16`, `M(7) <= 24`, AND `M(8) <= 44`!
       2. Exact exhaustive minimality lower bounds in Lean for small `n` that finish in `< 10s` (definitely `n = 2, 3, 4` — e.g. checking all `2^5 = 32` binary words of period `p <= 5` for `n = 4` takes < 0.2s in Lean!; check `n = 5` only if it compiles in < 10s, otherwise state honestly that `n = 5, 6` minimality is checked exhaustively in zero-float Python and `n = 7` / `M(8) >= 35` in C forward-checking `exact_mn_fc.c`!).
       3. General counting theorem in Lean (no `decide` needed!): for any cyclic word of period `p` covering all `2^(n-1)` binary strings of length `n-1` by 1 deletion from length-`n` windows, `p * n >= 2^(n-1)` (and clean `runs(x)` upper bound / basic combinatorial lemmas!).
   - Clean up temporary `lean/Probe*.lean` files before staging so the Lean package is spotless (`lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, `DeletionCovering.lean`, `Axioms.lean`).
   - **CRITICAL HOST GUARD & LEAN 4.37.1 BUG:**
     * **NEVER run `leanchecker --help` or `leanchecker --version`!** (15+ GiB RAM-leak bug!)
     * **ALWAYS wrap `lake build` and `timeout 300 $HOME/.local/bin/leanchecker --fresh DeletionCovering` in `flock "$HOME/.cache/aletheia-pools/lean.lock"`** after verifying `MemAvailable >= 12 GiB` and GPU `< 200 MiB`.
     * Verify `#print axioms` on ALL theorems (standard axioms only!).
2. **Audit `verify_deletion_covering.py` (3x R4 Parity):**
   - Confirm ZERO floats, ZERO bare `assert`s, stdlib only.
   - Run 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): all RC=0, empty stderr, byte-identical stdout + SHA-256.
   - Verify `search/exact_mn_fc.c` compiles cleanly (`gcc -O3 -Wall -Wextra`) and reproduces `M(2..6)` fast sanity check (note runtime for `M(7)` and `M(8) >= 35` honestly in README).
3. **Stage, `apros`-Gate & Push PR to `Foundation-0/math0` (`studies/binary-deletion-covering-periods/`):**
   - **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!**
   - Stage strictly under `$HOME/.cache/pr_stage/math0_deletion_covering/` (NEVER `/tmp`), branch `feat/binary-deletion-covering-periods` -> `main`.
   - Include: `README.md` (refined from `README_draft.md`, passing `apros --dupes --strict 0/0`, honest Law-4 scope including the `L0` factor-of-2 distinction: naive `p*n >= 2^(n-1)` gives `n*M(n)/2^n >= 1/2`, while `B_D >= 1` uses typical-string `runs(x) <= (n/2)(1+o(1))`, and honestly noting `1 <= B_D <= 4` remains open and citing `arXiv:2612.22538` / `formal-conjectures#12811`!), `MATH_NOTES.md`, `verify_deletion_covering.py`, `search/exact_mn_fc.c`, `lean/` (without `.lake/`), and `SHA256SUMS` (`sha256sum -c SHA256SUMS` all OK).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` (`0` failures, `0` warnings) on:
     1. Staged `README.md` (and `MATH_NOTES.md`),
     2. Staged PR body file,
     3. Re-fetched live PR body (`gh pr view <num> -R Foundation-0/math0 --json body --jq .body`).
   - ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`QWEN4-*`, `VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `Track *`, `EXP-Q*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names!
   - End PR body with exact line: `Posted via an automated research workflow on behalf of ahrazzle.`
4. **Fresh-Clone Verification & Cleanup:**
   - Clone pushed commit to `$HOME/.cache/pr_stage/math0_deletion_covering_verify/`.
   - Run `sha256sum -c SHA256SUMS`, 3x R4 parity, and (under `flock lean.lock`) `lake build` + `#print axioms` + `timeout 300 $HOME/.local/bin/leanchecker --fresh DeletionCovering` (all RC=0).
   - Delete BOTH `$HOME/.cache/pr_stage/math0_deletion_covering` and `$HOME/.cache/pr_stage/math0_deletion_covering_verify` and confirm absent!

## Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/qwen4_deletion_covering_bd/MATH0_DELETION_COVERING_PR_RECEIPT.md` (<= 45 lines) with PR URL, branch, commit SHA, theorem count, `leanchecker --fresh` RC=0 + timing, 3x R4 SHA-256, `SHA256SUMS` count, `apros 0/0`, and staging cleanup confirmation.
