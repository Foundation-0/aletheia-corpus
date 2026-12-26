# Task: Finish & Ship Upstream PR — `google-deepmind/formal-conjectures` `OEIS/54767.lean` (`a_5 = 781`)

You are finishing an already-in-progress formalization and upstream PR on `google-deepmind/formal-conjectures` for the ONLY unclaimed Bell-period value in `FormalConjectures/OEIS/54767.lean`: **`a_5 : a 5 = 781`**.

## Existing State (DO NOT redo already-completed work!)
- Cached fork clone already exists at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767/repo` (Lean v4.34.1 + Mathlib cache already downloaded; fork remote `origin` = `ahrazzle/formal-conjectures`).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767/repo/ScratchA5.lean` (71 lines) ALREADY exists and its three 5×5 matrix order checks (`M^781 = 1`, `M^71 ≠ 1`, `M^11 ≠ 1` over `ZMod 5`) ALREADY passed `decide +kernel` in ~45 seconds!
- Background: `a_4 = 12` is already merged (`#10278`), `a_1..a_3` are claimed in open PR `#9238`. Touch ONLY `a_5` — ZERO overlap with `#9238`.

## Mandatory Rules & Constraints
1. **Batch shell commands** to keep turn count low and finish well within budget.
2. **NEVER run `leanchecker --help` or `leanchecker --version`** (it hangs waiting on stdin!). Invoke leanchecker ONLY as `timeout 180s lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh <ModuleName>` if needed, AND always verify `#print axioms` in Lean (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorryAx`!).
3. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`** before writing any PR title/body or repo markdown; write crisp, restrained, mathematically direct prose in Raz's voice (British spelling where natural, zero marketing fluff, zero internal IDs like `Track S*`/`EXP-*`/`SOP-*`/`LPI-*`/`P70*`, zero `[REDACTED_SECRET:unix_home_path]` host paths).
4. **Follow repo `CONTRIBUTING.md`, `PROOFS.md`, and `AGENTS.md` strictly** (including AI-assistance disclosure if required by `CONTRIBUTING.md`).

## Execution Plan (Follow in Order)

### Step 1: Fast Inspection (1 batched command)
Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767/repo`:
- Read `ScratchA5.lean`, `FormalConjectures/OEIS/54767.lean`, `PROOFS.md`, `CONTRIBUTING.md`, and check the exact `formal_proof` linter rule in `FormalConjectures/Util/Linters/` (especially whether `@[formal_proof using lean4 at "https://github.com/ahrazzle/formal-conjectures/blob/proof/oeis-54767-a5/..."]` is accepted by the linter on `@[category test, AMS 11]` `a_5` or whether a Palomar URL is strictly required).
- Check `git remote -v` and `git status`.

### Step 2: Finish Sorry-Free Proof of `a_5 : a 5 = 781`
- Keep the working 45s `decide +kernel` 5×5 matrix order checks in `ScratchA5.lean`!
- Complete the clean, sorry-free proof of Touchard's congruence mod 5 (`B(n+5) ≡ B(n+1) + B(n) (mod 5)` for all `n : ℕ`) via the standard umbral / `ZMod 5` linear recurrence or Stirling/falling-factorial identity in Mathlib v4.34.1, lift to the 5×5 companion matrix `M` over `ZMod 5` showing `(bell (n + k) : ZMod 5) = ((M ^ k) * v n) 0`, deduce `bell (n + 781) ≡ bell n (mod 5)`, deduce `781` divides every period `d > 0` (since `M^d * v 0 = v 0` and `{v 0, v 1, v 2, v 3, v 4}` span `(Fin 5 → ZMod 5)` — note the 5×5 Hankel/Krylov matrix of initial Bell values mod 5 `[1, 1, 2, 0, 0; 1, 2, 0, 0, 2; 2, 0, 0, 2, 3; 0, 0, 2, 3, 2; 0, 2, 3, 2, 0]` has nonzero determinant mod 5, which is a 1-line `decide`!), and connect verbatim to `OEIS54767.a 5 = 781` (`a_5`).
- Place the complete sorry-free proof cleanly in `FormalConjectures/OEIS/54767.lean` on branch **`proof/oeis-54767-a5`** (branched cleanly from `origin/main` with `ScratchA5.lean` removed before commit!).
- Verify:
  1. `lake build FormalConjectures.OEIS.54767` exits 0 with ZERO `sorry` in `a_5` (leave `a_1`, `a_2`, `a_3`, and `conjecture` untouched as on `origin/main`!).
  2. Run a temporary `#print axioms OEIS54767.a_5` check via `lake env lean --stdin` confirming ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and NO `sorryAx`.
  3. Confirm zero `/home/` paths, zero internal IDs, zero secrets in `git diff origin/main`.
- Push branch `proof/oeis-54767-a5` to `origin` (`ahrazzle/formal-conjectures`) and record its exact commit SHA and blob URL (`https://github.com/ahrazzle/formal-conjectures/blob/<COMMIT_SHA>/FormalConjectures/OEIS/54767.lean` or branch URL — prefer immutable commit SHA or branch URL per `PROOFS.md` conventions; check existing `@[formal_proof ...]` examples in `FormalConjectures/`!).

### Step 3: Upstream PR Branch & Linter Check (`feat/oeis-54767-a5`)
- Check how other merged PRs in `FormalConjectures/` format `@[formal_proof using lean4 at "..."]` (using `rg -n "formal_proof" FormalConjectures/ | head -n 20`) and check whether `FormalProofLinter` accepts GitHub URLs or strictly requires Palomar URLs.
- Create clean branch `feat/oeis-54767-a5` off `origin/main`:
  - Option 1 (External proof link per `PROOFS.md` & `bocowgill`'s guidance on `#9238`): Add ONLY the `@[formal_proof using lean4 at "<URL>"]` attribute to `a_5` in `FormalConjectures/OEIS/54767.lean` (keeping `a_5`'s body `by sorry` per `PROOFS.md`), and run `lake build FormalConjectures.OEIS.54767` + any repo linter command (`lake exe ...` if defined in `lakefile.toml` / `.github/workflows/`).
  - Option 2 (If the linter explicitly accepts inline proofs under threshold AND our entire `a_5` proof is genuinely compact, OR if `FormalProofLinter` rejects GitHub URLs):
    * Check exact CI/linter behavior empirically!
    * If Option 1 passes ALL repo linters & `lake build` cleanly with ZERO warnings: push `feat/oeis-54767-a5` to `origin` and open a PR against `google-deepmind/formal-conjectures` `main` using `gh pr create` with clean `apros` prose + required AI disclosure + link to the verified sorry-free proof commit on `ahrazzle/formal-conjectures`.
    * If `FormalProofLinter` STRICTLY blocks GitHub URLs (demanding a Palomar URL only) and inline proof violates `PROOFS.md`: DO NOT open a failing upstream PR! Keep `proof/oeis-54767-a5` pushed and verified on `ahrazzle/formal-conjectures`, and clearly report the exact linter output in the receipt so the PI can approve a Palomar entry if desired.

### Step 4: Cleanup & Receipt
- Verify `git ls-remote origin refs/heads/proof/oeis-54767-a5` succeeds (and `feat/oeis-54767-a5` if pushed).
- Remove `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767` ONLY AFTER verifying remote push (and PR creation if linter passed) succeeded, freeing disk space cleanly.
- Write a concise receipt (`<=35 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/UPSTREAM_PR_FC54767_RECEIPT.md` containing:
  - Status (`PR_OPENED` or `BLOCKED_ON_PALOMAR_LINTER`),
  - Upstream PR URL (if opened) + `ahrazzle/formal-conjectures` proof branch & commit SHA URL,
  - Exact theorem verified (`OEIS54767.a_5 : a 5 = 781`), `lake build` RC, `#print axioms` output, linter check output,
  - Leak-check (`0` hits) & cleanup confirmation.
