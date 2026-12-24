# Upstream PR #1 (Option A — Unclaimed `a_5 = 781`): `google-deepmind/formal-conjectures` `OEIS/54767.lean`

ALREADY DISCOVERED (see `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FC54767_STOP_REPORT.md`):
- Open PR #9238 already covers `a_1, a_2, a_3` (with maintainer `bocowgill` requesting inline proofs stay short and long proofs use `@[formal_proof ...]`); `a_4` is already merged (`#10278`).
- **`a_5` (`a 5 = 781`) is 100% UNCLAIMED!**
- Maintainer policy (`PROOFS.md` + `FormalProofLinter`): long proofs MUST be hosted externally (own branch/repo) and recorded on `FormalConjectures/OEIS/54767.lean` via `@[formal_proof ...]` while keeping `by sorry` inline!
- Fork `ahrazzle/formal-conjectures` and clone `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767` ALREADY exist (with Lean `v4.34.1` installed!).
- **CRITICAL WARNING**: NEVER run `leanchecker --help`!

Execute Option A cleanly:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` FIRST (mandatory for PR body).
2. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767`:
   - Read `FormalConjectures/OEIS/54767.lean`, `FormalConjectures/ErdosProblems/1052.lean`, `FormalConjectures/OEIS/183128.lean`, `PROOFS.md`, and `AGENTS.md` to see the EXACT accepted `@[formal_proof ...]` attribute syntax and whether GitHub commit-pinned URLs pass `FormalProofLinter` + CI!
   - Finish `lake exe cache get` (if Mathlib oleans aren't already cached) so `lake build FormalConjectures.OEIS.54767` compiles locally in seconds!
3. Build and locally verify the complete, sorry-free Lean 4 proof of **`a_5`** (`a 5 = 781`) matching the EXACT statement and definitions of `FormalConjectures/OEIS/54767.lean` on a dedicated proof branch `proof/oeis-54767-a5` of `ahrazzle/formal-conjectures`:
   - Proof structure: Touchard's congruence mod 5 (`B(n+5) ≡ B(n+1) + B(n) (mod 5)` via `(X)_5 = X^5 - X` in `ZMod 5` or falling factorial / Stirling mod 5) -> 5-tuple modular shift recurrence -> verify exact period 781 and non-period at maximal proper divisors 11 and 71 (`781 = 11 * 71`) via `decide +kernel` (zero `native_decide`, zero `sorry`, zero custom axioms!).
   - Verify locally: `lake build FormalConjectures.OEIS.54767` RC=0 AND `#print axioms` on `a_5` shows ONLY standard axioms `[propext, Classical.choice, Quot.sound]`!
   - Commit & push branch `proof/oeis-54767-a5` to `ahrazzle/formal-conjectures` and record the exact commit SHA URL (`https://github.com/ahrazzle/formal-conjectures/blob/<SHA>/FormalConjectures/OEIS/54767.lean`).
4. Now create the clean PR branch `feat/oeis-54767-a5-formal-proof` off `origin/main` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767`:
   - Edit ONLY `a_5` in `FormalConjectures/OEIS/54767.lean` (do NOT touch `a_1, a_2, a_3` so there is ZERO conflict with open PR #9238!), adding the exact accepted `@[formal_proof using lean4 at "https://github.com/ahrazzle/formal-conjectures/blob/<SHA>/FormalConjectures/OEIS/54767.lean"]` (matching the exact attribute syntax used in `1052.lean` / `183128.lean`!) while keeping `by sorry` inline!
   - Run `lake build FormalConjectures.OEIS.54767` AND any local linter script (`FormalProofLinter` / `scripts/` lint check) to verify 0 errors/warnings!
   - Note: If `AGENTS.md` / `FormalProofLinter` strictly rejects GitHub URLs and demands a Palomar URL ONLY, DO NOT open a broken PR — stop cleanly, push `proof/oeis-54767-a5`, verify `lake build` PASS, and report the exact linter message in the receipt so PI can decide on Palomar! If GitHub URL passes the linter cleanly, push `feat/oeis-54767-a5-formal-proof` and open the upstream PR on `google-deepmind/formal-conjectures` (`gh pr create --repo google-deepmind/formal-conjectures --head ahrazzle:feat/oeis-54767-a5-formal-proof --base main`) with crisp `apros` prose + honest AI-assistance disclosure!
5. Leak scan (`0` internal IDs, `0` `/home/` paths), clean up `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/upstream_pr_fc54767` AFTER confirming push/PR, and write compact <=25L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/UPSTREAM_PR_FC54767_RECEIPT.md`.
