# Task: Ship Already-Compiled `OEIS54767.a_5` Proof & Upstream PR on `google-deepmind/formal-conjectures`

The sorry-free Lean 4 proof of `a_5 : a 5 = 781` ALREADY EXISTS and compiles cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767/repo/ScratchA5Full.lean` (226 lines, zero `sorry`). Your job is simply to verify, integrate, push the proof branch, test the exact `@[formal_proof ...]` linter against upstream conventions, open the upstream PR (if linters pass), clean up, and write the receipt.

## Mandatory Rules
1. **Batch shell commands** aggressively (target <=10 tool calls total!).
2. **NEVER run `leanchecker --help` or `leanchecker --version`** (hangs waiting on stdin).
3. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`** before writing the PR title/body or commit messages (Raz's restrained, direct voice; zero internal IDs like `Track S*`/`EXP-*`/`SOP-*`/`LPI-*`; zero `[REDACTED_SECRET:unix_home_path]` host paths).
4. **Check `CONTRIBUTING.md`, `PROOFS.md`, and recent link-proof commits `514d968` & `8155f8a`** (`git show 514d968 8155f8a`) for exact upstream style, linter rules, and AI-assistance disclosure requirements.

## Steps (Execute Efficiently)

### Step 1: Inspect Upstream Conventions + Verify `ScratchA5Full.lean` (1–2 batched commands)
Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767/repo`:
- Run `git show 514d968 8155f8a`, inspect `PROOFS.md`, `CONTRIBUTING.md`, `.github/workflows/` linter commands, and `FormalConjectures/Util/Linters/` for `formal_proof` URL rules.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (just enough to match voice/rules).
- Check `ScratchA5Full.lean` compiles with `lake env lean ScratchA5Full.lean` and confirm `a_5` has zero `sorryAx` via `#print axioms`.

### Step 2: Push Verified Sorry-Free Proof Branch (`proof/oeis-54767-a5`)
- From `origin/main`, create branch `proof/oeis-54767-a5` (keep `ScratchA5Full.lean` copied safely to `/tmp/ScratchA5Full.lean` before switching branches, then delete `ScratchA5.lean` and `ScratchA5Full.lean` from the repo working tree!).
- Integrate ONLY the sorry-free proof of `a_5 : a 5 = 781` into `FormalConjectures/OEIS/54767.lean` (make sure the theorem signature `theorem a_5 : a 5 = 781` and all attributes match `origin/main` verbatim, and leave `a_1`, `a_2`, `a_3`, `a_4`, `conjecture` 100% untouched!). Place private helper lemmas cleanly (e.g. inside `namespace OEIS54767` or a `private` helper section right above `a_5`, respecting module docstring / linter rules).
- Run `lake build FormalConjectures.OEIS.54767` (RC=0), verify `#print axioms OEIS54767.a_5` via `lake env lean --stdin` (only standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`, ZERO `sorryAx`), and verify `git diff origin/main` has zero `/home/` paths, zero internal IDs, and zero secrets.
- Commit cleanly on `proof/oeis-54767-a5` and push to `origin` (`git push -u origin proof/oeis-54767-a5`), recording the exact commit SHA `<PROOF_SHA>`.

### Step 3: Upstream PR Branch (`feat/oeis-54767-a5`) + Exact Linter Gate
- Inspect what `514d968` and `8155f8a` do (do they use `@[formal_proof using lean4 at "https://github.com/..."]` or Palomar URLs, and do they change `@[category ...]`?). Remember `a_5` is `@[category test, AMS 11]`!
- Create clean branch `feat/oeis-54767-a5` off `origin/main`.
- Edit ONLY `a_5` in `FormalConjectures/OEIS/54767.lean` to add `@[formal_proof using lean4 at "https://github.com/ahrazzle/formal-conjectures/blob/<PROOF_SHA>/FormalConjectures/OEIS/54767.lean"]` (keeping `by sorry` per `PROOFS.md`, ZERO overlap with open PR `#9238`'s `a_1..a_3`!).
- Run `lake build FormalConjectures.OEIS.54767` AND every relevant linter check used by `.github/workflows/` (e.g. `lake exe` linter / copyright / style checks on `FormalConjectures/OEIS/54767.lean`).
- **Decision gate:**
  - If `lake build` and ALL repo linters PASS with ZERO errors/warnings (and `AGENTS.md`/`PROOFS.md` allow GitHub URLs on `@[category test]` external proofs as in `514d968`/`8155f8a`):
    * Commit cleanly on `feat/oeis-54767-a5`, push to `origin`, verify `git diff origin/main` has 0 leaks, and open the upstream PR against `google-deepmind/formal-conjectures` `main` using `gh pr create --repo google-deepmind/formal-conjectures --head ahrazzle:feat/oeis-54767-a5 --base main ...` with clean `apros` prose, exact verification receipt, link to the immutable `<PROOF_SHA>` commit on `ahrazzle/formal-conjectures`, and required AI-assistance disclosure from `CONTRIBUTING.md`.
  - If a repo linter or hard CI check REJECTS GitHub URLs (demanding a Palomar URL only):
    * DO NOT open a failing upstream PR! Keep `proof/oeis-54767-a5` pushed and verified on `ahrazzle/formal-conjectures`, and capture the exact linter output in the receipt.

### Step 4: Cleanup & Receipt
- Verify `git ls-remote origin refs/heads/proof/oeis-54767-a5` succeeds (and `feat/oeis-54767-a5` if pushed), remove `/tmp/ScratchA5Full.lean`, then remove `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767` cleanly to free disk space.
- Write a crisp `<=35L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/UPSTREAM_PR_FC54767_RECEIPT.md` with:
  - Status (`PR_OPENED` or `BLOCKED_ON_PALOMAR_LINTER`),
  - Upstream PR URL (if opened) + `ahrazzle/formal-conjectures` `proof/oeis-54767-a5` commit URL,
  - Exact theorem verified (`OEIS54767.a_5 : a 5 = 781`), `lake build` RC, `#print axioms` list, linter check result,
  - Leak-check (`0` hits) & cleanup confirmation.
