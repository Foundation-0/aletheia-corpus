# Task: Push Already-Verified `proof/oeis-54767-a5` & Open Upstream PR `feat/oeis-54767-a5`

Commit `245b73d7683c87fba16ecc23ca29d9ec069e91c7` on branch `proof/oeis-54767-a5` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767/repo` ALREADY has the compiled `.olean` (`FormalConjectures/OEIS/54767.olean`) proving `OEIS54767.a_5 : a 5 = 781` sorry-free!

## Mandatory Rules
- **NEVER run `leanchecker --help` or `leanchecker --version`**.
- **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`** briefly before writing the PR body (Raz's restrained, direct voice; zero internal IDs like `Track S*`/`EXP-*`/`SOP-*`/`LPI-*`; zero `[REDACTED_SECRET:unix_home_path]` paths).
- Batch commands so this completes in <=6 tool calls!

## Exact 5 Steps

1. **Verify axioms & zero leaks on `proof/oeis-54767-a5` (1 command):**
   In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767/repo`:
   - Run `printf 'import FormalConjectures.OEIS.54767\n#print axioms OEIS54767.a_5\n' | lake env lean --stdin` and verify ONLY `[propext, Classical.choice, Quot.sound]` (NO `sorryAx`, NO `Lean.ofReduceBool`).
   - Run leak check on `git diff origin/main` confirming ZERO `/home/`, ZERO `Track S`, ZERO `EXP-`, ZERO `SOP-`, ZERO `LPI-`, ZERO secrets.
   - Check `git show 514d968` and `git show 8155f8a` and `CONTRIBUTING.md` so our `@[formal_proof ...]` syntax & AI disclosure match upstream verbatim.
   - Also check `git show --no-patch 245b73d` and push `proof/oeis-54767-a5`: `git push -u origin proof/oeis-54767-a5`. Record `<PROOF_SHA>` (`245b73d7683c87fba16ecc23ca29d9ec069e91c7`).

2. **Create `feat/oeis-54767-a5` off `origin/main`:**
   - `git checkout -B feat/oeis-54767-a5 origin/main`
   - Edit ONLY `a_5` in `FormalConjectures/OEIS/54767.lean` to add the exact `@[formal_proof using lean4 at "https://github.com/ahrazzle/formal-conjectures/blob/245b73d7683c87fba16ecc23ca29d9ec069e91c7/FormalConjectures/OEIS/54767.lean"]` attribute (matching the exact attribute placement used in `514d968`/`8155f8a`!), keeping `a_5`'s body `by sorry` per `PROOFS.md` and leaving `a_1`, `a_2`, `a_3`, `a_4`, `conjecture` 100% untouched (zero overlap with open PR `#9238`).
   - Verify `lake build FormalConjectures.OEIS.54767` exits 0 with ZERO warnings/errors!

3. **Push & Open Upstream PR:**
   - Verify `git diff origin/main` touches ONLY `a_5` in `FormalConjectures/OEIS/54767.lean` and has 0 leaks.
   - Commit cleanly (`feat(OEIS/54767): link formal proof of a_5 = 781`) and `git push -u origin feat/oeis-54767-a5`.
   - Open upstream PR on `google-deepmind/formal-conjectures`:
     `gh pr create --repo google-deepmind/formal-conjectures --head ahrazzle:feat/oeis-54767-a5 --base main --title "feat(OEIS/54767): link formal proof of a_5 = 781" --body "..."`
     Apply `apros` voice (concise, mathematically direct, zero fluff, zero internal IDs/host paths):
     * State what it links: a sorry-free Lean 4 proof of `OEIS54767.a_5 : a 5 = 781` at the immutable commit `https://github.com/ahrazzle/formal-conjectures/blob/245b73d7683c87fba16ecc23ca29d9ec069e91c7/FormalConjectures/OEIS/54767.lean`.
     * Briefly outline the proof: Touchard's congruence modulo 5 via the umbral functional on `(ZMod 5)[X]`, companion matrix `T` of order `781 = 11 · 71` over `ZMod 5` verified in the kernel (`decide +kernel`, no `native_decide`), and non-vanishing determinant of the 5×5 Krylov matrix of initial Bell values mod 5 giving exact minimality.
     * Report local verification (`lake build FormalConjectures.OEIS.54767` RC=0, `#print axioms OEIS54767.a_5` = `[propext, Classical.choice, Quot.sound]`).
     * Note explicitly that `a_1`, `a_2`, `a_3` are left untouched to avoid overlapping open PR `#9238`, and follow `PROOFS.md` by linking externally rather than inlining ~225 lines.
     * Include clean AI-assistance disclosure matching `CONTRIBUTING.md`.

4. **Verify Remote + Clean Up Local Clone:**
   - Confirm `git ls-remote origin refs/heads/proof/oeis-54767-a5 refs/heads/feat/oeis-54767-a5` shows both branches live on GitHub and `gh pr view <PR_URL> --json url,state` shows `OPEN`.
   - Remove `/tmp/FixedA5.lean`, `/tmp/TestA5.lean`, and `rm -rf [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767`.

5. **Write Receipt (`<=30L`):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/UPSTREAM_PR_FC54767_RECEIPT.md` with:
   - Status (`PR_OPENED`),
   - Upstream PR URL,
   - Proof branch & immutable commit blob URL (`245b73d7683c87fba16ecc23ca29d9ec069e91c7`),
   - Exact theorem (`OEIS54767.a_5 : a 5 = 781`), `lake build` RC=0, `#print axioms` output, linter status,
   - Leak-check (`0` hits) & cleanup confirmation.
