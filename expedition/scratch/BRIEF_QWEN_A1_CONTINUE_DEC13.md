# Continuation of `QWEN-A1` (`qwen4-max`) — Finish, Verify & Ship `/tmp/work_qwena1_continuum`

Your previous `qwen4-max` session built ~90% of `studies/crnt-three-equilibrium-descartes-certs/` inside `/tmp/work_qwena1_continuum` (branch `feat/crnt-three-equilibrium-descartes-certs`) before hitting the 48-turn session limit right after writing `lean/CrntThreeEquilibriumCert.lean`!

## Finish Cleanly in `<= 25` Turns (Zero Rewriting From Scratch!)
1. **Inspect Existing Progress:** Check `git -C /tmp/work_qwena1_continuum status` and the files already in `/tmp/work_qwena1_continuum/studies/crnt-three-equilibrium-descartes-certs/` (`python/`, `src/`, `tests/`, `fixtures/`, `lean/CrntThreeEquilibriumCert.lean`, `Makefile`).
2. **Verify Pure-`Init` Lean 4 (`< 250 MiB` RSS):**
   - Ensure `lean/CrntThreeEquilibriumCert.lean` uses ONLY narrow `Init` imports (`Init.Data.Int.Basic`, `0` Mathlib, `0` `sorry`, `#print axioms` = `[]`), compiles cleanly, and passes `/usr/bin/time -v $HOME/.local/bin/leanchecker --fresh CrntThreeEquilibriumCert` with `RC=0` and `< 250 MiB` peak RSS (NEVER call `leanchecker --help`!).
3. **Verify C11 + 3-Mode Python R4 Parity + CodeQL Safety:**
   - Ensure C11 code in `src/` compiles cleanly under `-std=c11 -pedantic -Wall -Wextra -Werror` (`-O3` and `-O1 -fsanitize=address,undefined`) with explicit upfront `(int64_t)`/`(__int128)` casts before any integer multiplication (zero CodeQL widening-multiplication hazards!), achieves `>= 20M` checks/s, rejects `>= 60` adversarial mutants (`0` false accepts), and matches Python bit-exact across `-I -B`, `-I -O -B`, and `-I -B -W error` (`0` bare `assert`s!).
4. **Write `apros` README & Open PR on `Foundation-0/continuum`:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly and write `studies/crnt-three-equilibrium-descartes-certs/README.md` + PR description in Raz's voice (British spelling, concise, grounded, honest scope, citing `arXiv:2611.three-equilibrium-bound-375-reaction-networks` cleanly as scholarly prior art, zero internal IDs like `QWEN-A1`/`SOP-*`/`K-13`, zero `[REDACTED_SECRET:unix_home_path]` paths, zero AI/model names, zero secrets).
   - Verify `git status` shows ONLY files under `studies/crnt-three-equilibrium-descartes-certs/` (zero untracked build binaries `*.o`/`*.out`/`lean/.lake`!).
   - Commit cleanly, push branch `feat/crnt-three-equilibrium-descartes-certs` to `origin`, open a clean PR on `Foundation-0/continuum` (do NOT merge; run `gh pr checks` once after ~15s).
   - Clean up `/tmp/work_qwena1_continuum` after pushing.
5. **Write Receipt:** Save a compact `<= 30`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_QWEN_A1_CRNT_THREE_EQ_DEC13.md` with PR URL, HEAD SHA, Lean theorem count + axioms + peak RSS, C11 throughput + ASan/UBSan status, exact bistability/cusp/`binary64` witnesses, mutant kill count, and verification JSON SHA-256.
