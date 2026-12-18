# Task: Final 1-Line Fix & Ship Upstream PR — `google-deepmind/formal-conjectures` `OEIS/54767.lean` (`a_5 = 781`)

Everything is already built and solved except ONE 5-line helper lemma (`krylov_col`) in `/tmp/FixedA5.lean`!

## Exact State Already Verified
1. `/tmp/FixedA5.lean` already has the complete, sorry-free, `native_decide`-free proof of `a_5 : a 5 = 781` with `#print axioms` = `[propext, Classical.choice, Quot.sound]` ONLY!
2. Its ONLY compile error was line 141 (`krylov_col : krylov x j = S j.val x`): `Nat.bell` is `@[irreducible]`, so `decide +kernel` cannot reduce `Nat.bell`.
   - **Exact fix:** Prove `Nat.bell 0 = 1`, `Nat.bell 1 = 1`, `Nat.bell 2 = 2`, `Nat.bell 3 = 5`, `Nat.bell 4 = 15` (via `Nat.bell_zero`, `Nat.bell_succ`, `Finset.sum_range_succ`, `Nat.choose`, `norm_num`), and then get `(Nat.bell 5..8 : ZMod 5)` directly from `touchard_mod5 0..3` (or directly `Nat.bell 5..8` = `52, 203, 877, 4140`), and close `krylov_col` with `fin_cases x <;> fin_cases j <;> simp [krylov, S, ...] <;> decide` (or `rfl`)!
3. Linter rule already confirmed: `checkFormalProofLink` only requires Palomar for `category research solved`; `a_5` is `@[category test, AMS 11]`, so `@[formal_proof using lean4 at "https://github.com/ahrazzle/formal-conjectures/blob/<PROOF_SHA>/FormalConjectures/OEIS/54767.lean"]` passes cleanly!

## Mandatory Rules
- **Batch commands** (target <=8 tool calls total).
- **NEVER run `leanchecker --help` or `leanchecker --version`** (hangs on stdin).
- **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`** briefly before writing the PR body (Raz's restrained, direct prose; zero internal IDs like `Track S*`/`EXP-*`/`SOP-*`/`LPI-*`; zero `[REDACTED_SECRET:unix_home_path]` paths).
- Check `CONTRIBUTING.md` for AI-assistance disclosure and follow it verbatim.

## Steps (Do in Order, No Detours)

1. **Fix `krylov_col` in `/tmp/FixedA5.lean` & verify RC=0 + axioms**
   - In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767/repo`, patch `krylov_col` in `/tmp/FixedA5.lean` and run `lake env lean /tmp/FixedA5.lean` — confirm RC=0, ZERO warnings, ZERO `sorry`, and `#print axioms` = `[propext, Classical.choice, Quot.sound]` only!

2. **Create & Push Verified Proof Branch `proof/oeis-54767-a5` on `origin` (`ahrazzle/formal-conjectures`)**
   - Remove untracked `ScratchA5.lean` and `ScratchA5Full.lean` from the repo.
   - `git checkout -B proof/oeis-54767-a5 origin/main`
   - Integrate the sorry-free proof of `a_5` from `/tmp/FixedA5.lean` into `FormalConjectures/OEIS/54767.lean` (exact theorem signature `theorem a_5 : a 5 = 781` and `@[category test, AMS 11]` preserved; leave `a_1`, `a_2`, `a_3`, `a_4`, `conjecture` 100% untouched; zero unused imports or linter warnings!).
   - Verify:
     * `lake build FormalConjectures.OEIS.54767` exits 0 with ZERO errors/warnings in `54767.lean`.
     * `printf 'import FormalConjectures.OEIS.54767\n#print axioms OEIS54767.a_5\n' | lake env lean --stdin` shows ONLY `[propext, Classical.choice, Quot.sound]` (NO `sorryAx`, NO `Lean.ofReduceBool`).
     * Check `git diff origin/main` has 0 `/home/` paths, 0 internal IDs, 0 secrets.
   - Commit cleanly (`feat(OEIS/54767): prove a_5 = 781 via Touchard congruence mod 5`) and `git push -u origin proof/oeis-54767-a5`. Record exact commit SHA `<PROOF_SHA>`.

3. **Create & Push Upstream PR Branch `feat/oeis-54767-a5` & Open PR on `google-deepmind/formal-conjectures`**
   - `git checkout -B feat/oeis-54767-a5 origin/main`
   - Check `git show 514d968 --stat` and `git show 514d968` for exact `@[formal_proof using lean4 at "..."]` attribute placement & style.
   - Edit ONLY `a_5` in `FormalConjectures/OEIS/54767.lean` to add:
     `@[formal_proof using lean4 at "https://github.com/ahrazzle/formal-conjectures/blob/<PROOF_SHA>/FormalConjectures/OEIS/54767.lean"]`
     keeping `a_5`'s body `by sorry` per `PROOFS.md` and ZERO overlap with open PR `#9238` (`a_1..a_3`).
   - Run `lake build FormalConjectures.OEIS.54767` AND confirm ZERO warnings/errors from `FormalConjectures` linters (check `lake env lean FormalConjectures/OEIS/54767.lean`).
   - Check `git diff origin/main` (should be ONLY the 1-line `@[formal_proof ...]` attribute on `a_5`!).
   - Commit (`feat(OEIS/54767): link formal proof of a_5 = 781`), `git push -u origin feat/oeis-54767-a5`, and open the upstream PR via:
     `gh pr create --repo google-deepmind/formal-conjectures --head ahrazzle:feat/oeis-54767-a5 --base main --title "feat(OEIS/54767): link formal proof of a_5 = 781" --body "..."`
     (in crisp `apros` prose: explain the proof — Touchard's congruence mod 5 via umbral functional `L`, 5×5 companion matrix order `781 = 11 * 71`, full-rank Krylov matrix of initial Bell values mod 5, `lake build` + `#print axioms` verification, immutable proof link, explicit note that `a_1..a_3` are intentionally left untouched to avoid overlapping `#9238`, and AI-assistance disclosure per `CONTRIBUTING.md`).

4. **Cleanup & Receipt**
   - Verify `git ls-remote origin refs/heads/proof/oeis-54767-a5 refs/heads/feat/oeis-54767-a5` shows both branches live on GitHub.
   - Remove `/tmp/FixedA5.lean`, `/tmp/TestA5.lean`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767` ONLY AFTER the PR URL is returned and verified!
   - Write crisp `<=35L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/UPSTREAM_PR_FC54767_RECEIPT.md` with:
     * Status (`PR_OPENED`),
     * Upstream PR URL + immutable proof commit URL (`https://github.com/ahrazzle/formal-conjectures/blob/<PROOF_SHA>/FormalConjectures/OEIS/54767.lean`),
     * Verification (`lake build` RC=0, `#print axioms OEIS54767.a_5`, linter status),
     * Leak-check (`0` hits) & cleanup confirmation.
