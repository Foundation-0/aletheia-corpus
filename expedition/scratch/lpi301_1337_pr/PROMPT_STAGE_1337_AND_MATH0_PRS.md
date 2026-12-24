# LPI-301A: Verify & Ship Upstream Contribution to `1337isnot1337/solved-conjectures` + Companion `Foundation-0/math0` PR

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi301_1337_pr/`

## PI Authorization & Scope
The PI explicitly authorized pushing all verified contributions back to `1337isnot1337`'s repos and explicitly asked us to mention in the PR that `Foundation-0/math0` (and our adjacent public `Foundation-0` repos) has complementary formal & exact-computation work so her agents can take a look and run a convergence check for any new doors that open up.

## Strict Guardrails (ZERO Exceptions)
1. **License & Duplicate Check FIRST:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/repo/LICENSE` and fetch latest `origin/main` + open PRs on `1337isnot1337/solved-conjectures` (via `gh pr list --repo 1337isnot1337/solved-conjectures --state open --limit 50`).
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (and `1337isnot1337`'s other public repos like `matrix-mult-bounds`) to verify if any other `1337isnot1337` contribution is ready & licensed (do NOT open PRs on repos without a license unless explicitly cleared; note them in the receipt!).
   - If an open PR on `1337isnot1337/solved-conjectures` already proves `FreimanSparse` / removes the `Erdos361OddTarget` hypothesis, STOP and report instead of duplicating.
2. **Zero Leaks & Zero Internal IDs (MANDATORY on ALL public files, commits, PR titles & bodies):**
   - ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `Track S*`, `EXP-*`, `KG-*`, `AUDIT-*`, `#45xx`).
   - ZERO host paths (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`).
   - ZERO secrets or private repo names/content (NEVER mention any private repo, Wave 18/19, or private notes!).
   - ZERO mention of model names, CLI names, or internal swarm machinery.
3. **Strict Lean 4 Verification (`lake build` + `leanchecker --fresh`):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/lean_freiman/Conjectures/FreimanSparse.lean` and `Erdos361OddTarget.lean` + upstream `1337isnot1337/solved-conjectures` current `main` layout (`lakefile.lean`/`lakefile.toml`, Lean toolchain, directory structure for Erdos #361 and `PlagneExactOrder.lean`).
   - Wire `FreimanSparse.lean` cleanly into `1337isnot1337/solved-conjectures`'s exact project structure so `Erdos361OddTarget.lean` (or the relevant Erdos #361 odd-target theorem) is genuinely unconditional (no extra hypothesis / no `sorry` / no `axiom` / no `native_decide`).
   - Run `lake build` on the modified targets + `$HOME/.local/bin/leanchecker --fresh` (confirm `RC=0`) + `#print axioms` check (ONLY `propext`, `Classical.choice`, `Quot.sound`).
4. **Companion `Foundation-0/math0` PR (Ship FIRST so cross-links are live!):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0` (or clone/fetch `Foundation-0/math0` cleanly in a worktree inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi301_1337_pr/wt_math0` — NEVER mutate dirty files in `repos/math0` without checking `git status`, remove temp worktrees before finishing!).
   - Locate our merged Erdos `#361` (`PR #187`) and Erdos `#616` (`PR #188`) files in `Foundation-0/math0`.
   - On a clean branch (e.g. `feat/erdos-361-freiman-reconciliation`):
     - Update the Erdos `#361` Q3 documentation/status accurately (noting the $k=2$ coverage for large even $n$ in `1337isnot1337/solved-conjectures`, the unconditional odd-target theorem via `FreimanSparse`, and what remains open: explicit threshold and even $n$ between 114 and that threshold).
     - Add the Erdos `#616` reconciliation note (comparing our $5t \le r+4$ bound with $\tau \le \lceil(r+2)/(5+10^{-8})\rceil$: crossover at $r = 1{,}500{,}000{,}001$, open gap $[3/16, 1/(5+10^{-8})]$).
     - Include a clean R4-verified Python script confirming the exact crossover arithmetic and verified finite graph/lattice identities (`C_5`, `C_7` cubic factor, `FCC*BCC = 4I`, `H_4 P = 2 P F`) — pass 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts).
   - Push the branch to `Foundation-0/math0` and open a clean PR with `apros` prose. Record the live PR URL!
5. **Upstream PR to `1337isnot1337/solved-conjectures` (`ahrazzle` fork -> `1337isnot1337/solved-conjectures`):**
   - Fork `1337isnot1337/solved-conjectures` to `ahrazzle/solved-conjectures` (if not already forked, `gh repo fork 1337isnot1337/solved-conjectures --clone=false` or sync existing fork), push the clean Lean-verified branch (`feat/erdos-361-unconditional-freiman-sparse`), and open the PR against `1337isnot1337/solved-conjectures`.
   - **Mandatory `apros` / plain-language style for BOTH PR bodies:**
     - Short, direct sentences; plain language; explain technical terms simply; no filler/posture/closing fluff; compact evidence table (what changed, exact theorem names, `lake build` + `leanchecker --fresh` RC=0, `#print axioms` output, what remains open).
     - In the `1337isnot1337/solved-conjectures` PR body, include a concise, friendly, grounded section pointing to `Foundation-0/math0` (linking our live companion PR and mentioning complementary work on Erdős `#361`, `#616` where our $5t \le r+4$ bound beats $1/(5+10^{-8})$ up to $r = 1.5\times 10^9$, odd-girth $C_5$/$C_7$ spectral witnesses, and finite lattice/Hadamard identities), inviting her agents to inspect `Foundation-0/math0` (and adjacent public `Foundation-0` repos) and run a convergence check for any new doors that open up — just as we do with hers.
     - Close each PR body with the exact blockquote line (once, last line):
       `> Automated posting by agentic team with human oversight.`
6. **Clean up ALL temporary worktrees/clones** (`wt_math0`, `wt_1337`) once both PRs are live and verified, and write **`RECEIPT_LPI301A_PRS.md`** (strictly <= 25 lines) with:
   - Exact live URLs & commit SHAs of both PRs (`Foundation-0/math0` and `1337isnot1337/solved-conjectures`),
   - Exact `lake build` + `leanchecker --fresh` + `#print axioms` proof receipts,
   - Zero-leak audit result (`0` internal IDs, `0` host paths, `0` secrets, `0` private refs),
   - Status of any other `1337isnot1337` repos checked (e.g., `matrix-mult-bounds` license status).
