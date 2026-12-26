# FC54767 Stop-Point Report

Source: final stop-point message in `scratch/upstream_pr_fc54767_m5flash.log` (~line 2648) + current `repo/FormalConjectures/OEIS/54767.lean`.

## 1. Three conflicts / findings

1. **Duplicate check fails for instructed scope (a_1..a_5 inline proofs).**
   Current `54767.lean` on main has `sorry` for `a_1` (a 1 = 1), `a_2` (a 2 = 3), `a_3` (a 3 = 13), `a_5` (a 5 = 781); `a_4` (a 4 = 12) is already proved inline (merged via PR #10278).
   - **PR #9238 (OPEN**, Drew Garman) already proves `a_1`, `a_2`, `a_3` inline (+68 lines, umbral-functional Touchard mod 2/3 + gcd minimality). Maintainer bocowgill left **CHANGES_REQUESTED**: keep short `a_1` proof, leave `a_2`/`a_3` as `sorry` — ~60 inline lines violates CONTRIBUTING.md's 25–50 line limit.
   - **PR #8093 (MERGED)** added the `bell_period` / `conjecture` research statements.
   - Net: of `a_1..a_5`, only **`a_5 = 781` is unclaimed**. Inline proofs of `a_1..a_3` would duplicate open PR #9238.

2. **Repo policy blocks the instructed shape regardless.**
   PROOFS.md: "A long proof may remain `by sorry`… Do not add a large proof only to remove that placeholder. For a long proof, prefer an external proof and record it with the `formal_proof` attribute." The `FormalProofLinter` enforces that a theorem with a `formal_proof` annotation must be exactly `by sorry` inline — "proofs should live in their own repository or branch." Precedent: `ErdosProblems/1052.lean`, `OEIS/183128.lean` (category test theorems carried as `sorry` + `formal_proof` link).
   A real proof of `a_5` needs Touchard's congruence mod 5 (~40+ lines umbral machinery) plus a period/minimality certificate — far over the inline limit; it would be changes-requested on arrival exactly like #9238.
   (Note: repo AGENTS.md also asks `formal_proof` links for solved problems to point to a Palomar entry.)

3. **Ergo's Lean file is not usable as-is.**
   FINDINGS.md admits it never compiled (`unknown module prefix 'Mathlib'`) and it imports a `Touchard.lean` that doesn't exist upstream. Proofs must be re-derived against the upstream file's exact definitions and verified locally. (Toolchain v4.34.1 installed; `lake exe cache get` was downloading the Mathlib cache when the session stopped.)

## 2. Clean options to proceed

- **A (recommended):** a_5-only PR. Host a complete, sorry-free, locally verified (`lake build` + `#print axioms`) proof of **`a_5`** on a branch of `ahrazzle/formal-conjectures` (proof plan: umbral functional → Touchard mod 5 via falling-factorial identity `(X)_5 = X^5 − X` in char 5 → 5×5 transition matrix over `ZMod 5` → `decide +kernel` order certificate for 781 = 11·71). Then PR to `google-deepmind/formal-conjectures` adding `@[formal_proof using ...]` to `a_5`, keeping `by sorry` inline, with AI-assistance disclosure — matching the `ErdosProblems/1052` precedent (and Palomar-link norm per AGENTS.md).
- **B:** also cover `a_2`/`a_3` the same external-proof way (overlaps open #9238, but aligns with the maintainer's requested direction in #9238).
- **C:** close/skip this upstream PR entirely — deliver only the verified hosted proof + report, and clean up `scratch/upstream_pr_fc54767` (remove the fork clone at `scratch/upstream_pr_fc54767/repo`, keeping the log and this report).
