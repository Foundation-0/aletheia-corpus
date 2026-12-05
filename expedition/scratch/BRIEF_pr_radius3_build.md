# Build & Verify Upstream `SOP-23` PR for `79jke/radius-three-parity` (MIT) — PRE-AUDIT STAGE

You are an Aletheia engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
PI has EXPLICITLY APPROVED opening an upstream `SOP-23` PR on **`79jke/radius-three-parity`** (`MIT` license).
**HARD RULE (SOP-23 + SOP-11 + SOP-24):** Do NOT run `gh pr create` yet! First build, prove, verify locally (`leanchecker --fresh`), polish PR prose & code comments with **`apros`**, push to our fork branch (`ahrazzle/radius-three-parity`), and stage a blinded snapshot for independent external-CLI audit! Once blinded audit returns `PASS`, we open the PR immediately.

## Ground Truth Portal Context
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PORTAL_DEC05_PRX_PARITY_REPORT.md` (bounded slice on `P454` / `79jke/radius-three-parity`) FIRST to get exact theorem names, Lean version, `Alternating` `ofReduceBool` catch, and the 4th rule `R3 = J^{21}` (`L <= 17`, `e_3 = 0`, `T_max(17)=25`, `T_max(101)=178`).
- Check `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/apros/SKILL.md` AND `references/source-examples.md` for all PR title/body/README/comment writing (`SOP-24`).

## Clean-Room Workspace Isolation
- Work ONLY in `/tmp/work_radius3_parity/` (never copy any upstream files into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!).
- Fork `79jke/radius-three-parity` via `gh repo fork 79jke/radius-three-parity --clone=false` (if not already forked) and clone `https://github.com/ahrazzle/radius-three-parity.git` (or upstream + fork remote) into `/tmp/work_radius3_parity/`.
- Verify `CONTRIBUTING.md`, `LICENSE` (`MIT`), Lean toolchain (`lean-toolchain`), `lakefile.*`, branches, and open PRs (`SOP-9`) so our PR matches the author's exact style, toolchain, and Lean version!

## Technical Scope (Keep Surgical, Clean, Exact & Respectful!)
1. **Eliminate `ofReduceBool` (`native_decide`) on the `Alternating` theorems** (or all cleanly eliminable `native_decide` theorems that compile cleanly and fast under the repo's exact Lean toolchain without bloating build time!):
   - Replace `native_decide` with kernel-checked `decide` / clean structural proof so `#print axioms` shows ZERO `Lean.ofReduceBool` / `Lean.trustCompiler` / `sorryAx` (only standard axioms like `propext`, or even `[]` if pure!).
   - Verify with `lake build` AND `leanchecker --fresh` (`RC=0`) on the repo's exact `lean-toolchain` (check if the repo uses Lean `4.x` via elan; do NOT bump the author's `lean-toolchain` unnecessarily!).
2. **Formalize &/or Verify the 4th Rule `R3 = J^{21}` (`e_3 = 0`, passes `L <= 17`):**
   - Double-check ALL claims in `79jke/radius-three-parity` carefully against `R3 = J^{21}`!
   - Specifically: does the author claim ONLY 3 rules pass `L <= 17` or `e_3 = 0` rules fail `L <= 17`? Check exact theorem statements and README/paper text! Never overclaim or misstate the author's claim!
   - If `R3 = J^{21}` is a genuine exact counterexample/4th survivor at `L <= 17` (and check where it first fails, or if it succeeds for all odd `L` up to `L=101` or beyond, using a zero-shared-code exact Python/C oracle + Lean proof if small/fast!), add a clean, self-contained, well-commented theorem/witness (matching the repo's module conventions) proving its exact behavior cleanly without breaking any existing definitions or theorems!
   - If `R3 = J^{21}` fails at some larger `L` (e.g., check odd `L <= 101` exhaustively or via exact transfer/BDD/SAT or whatever exact oracle is fast), state the EXACT verified scope honestly (`Law 4`)!
3. **Verification Gates:**
   - Full `lake build` clean (`0` warnings, `0` errors, `0` `sorry`).
   - `#print axioms` verification script + `leanchecker --fresh` (`RC=0`) on every modified/added theorem.
   - Zero-shared-code exact oracle (`python3 -I -B` using pure `int`) independently verifying `R3 = J^{21}` for every tested ring size `L` (and confirming `e_3 = 0`, `T_max(17)` etc.).
   - `aletheia audit-check` hygiene check: ZERO internal IDs (`P454`, `SOP-23`, `AUDIT-*`, `Track *`, `expedition`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO secrets, ZERO build artifacts committed.
4. **Push Fork Branch & Stage Blinded Audit Bundle:**
   - Push clean feature branch (e.g., `fix/kernel-decide-and-r3-witness`) to `ahrazzle/radius-three-parity` ONLY (do NOT run `gh pr create` yet!).
   - Write an **`apros`-written** PR title + body draft to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_DRAFT_RADIUS3_PARITY.md` (clear, concise, respectful to the author, exact math, zero AI fluff, zero internal IDs).
   - Write a clean verification receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/RADIUS3_PR_BUILD_RECEIPT.md` with fork branch URL, exact commit SHA, `git diff --stat`, `#print axioms` output, `leanchecker` RC, and exact oracle stats.
   - Leave `/tmp/work_radius3_parity` clean OR pack a read-only blinded audit snapshot at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/radius3_pr_r1_audit/` containing the exact `git diff`, modified/added files, `PR_DRAFT_RADIUS3_PARITY.md`, and oracle script so our blinded auditor can audit immediately!
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
