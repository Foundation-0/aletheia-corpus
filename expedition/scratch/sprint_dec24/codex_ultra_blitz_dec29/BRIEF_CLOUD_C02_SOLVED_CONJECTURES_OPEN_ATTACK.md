# CLOUD_C02: Frontier Open-Problem Attack on `1337isnot1337/solved-conjectures` (New Solves & Tighter Proofs)

You are running as a Codex Cloud Ultra frontier mathematical solver (`gpt-6.3-astra`, ultra effort).

## Mission
Clone `https://github.com/1337isnot1337/solved-conjectures` (including ALL non-`main` branches: `research`, `review/characters-vanishing-along-ideals`, `review/erdos-36-reflected-opposites`, `review/lean-top50-geometry-normality-jsets`, `review/tutte-growth-sequences-1222`, `review/10-ci-lean-balance` and open PRs) AND `https://github.com/Foundation-0/math0` / `quotient-lp-bounds`.
Your goal is **NOT** merely to summarize: **CRACK 1 to 3 genuinely OPEN, PARTIALLY SOLVED, OR IN-REVIEW PROBLEMS** directly surfaced in `1337isnot1337/solved-conjectures` (or close a live `sorry`/gap/suboptimal constant in one of its active review branches or catalogue targets) using exact zero-float methods, quotient-LP / Delsarte / Lovász / algebraic / combinatorial / exact SAT-or-MIP / number-theoretic certificates, and deliver a **100% verified solve + pure-`Init` Lean 4 formalization** ready for upstream PR to `1337isnot1337/solved-conjectures` and `Foundation-0/math0`!

## Target Selection & Anti-Redundancy Protocol
1. First audit live `main`, `HISTORY.md`, `CONTENTS.md`, open PRs, and review branches of `1337isnot1337/solved-conjectures` (plus live literature / `erdosproblems.com` / arXiv) to ensure the exact claim you attack is NOT already completely solved.
2. High-value priority targets inside `1337isnot1337/solved-conjectures`:
   - `review/erdos-36-reflected-opposites`: sharpen bounds on minimum overlap / Erdős #36 via exact rational LP / semidefinite duals / reflected-opposite symmetries!
   - `review/tutte-growth-sequences-1222`: close open cases or sharpen growth-rate exponents / certify finite obstructions in exact arithmetic + Lean!
   - `review/characters-vanishing-along-ideals`: extend or close open character-vanishing / group-ring ideal theorems!
   - `review/lean-top50-geometry-normality-jsets` & open PR `#3792`: eliminate any `sorry`, strengthen constants, or complete an unformalized sister conjecture!
   - Any open Erdős / Ramsey / extremal graph / number-theory / combinatorial-geometry conjecture listed as open/partial in `CONTENTS.md`, `research`, or `docs/`!
3. **Exact Zero-Float Verification Requirement:**
   - Every numerical bound, dual certificate, graph/set witness, or finite-case exhaustion MUST be checked in exact Python integer/rational (`int`/`fractions.Fraction`) arithmetic with ZERO floating-point trust in the certification step.
   - Zero bare `assert`s (use explicit `if not cond: raise ValueError(...)`).
   - Run an adversarial mutation suite rejecting >=100% of corrupted certificates (weight/dual/index/sign/edge flips).
4. **Pure-`Init` Lean 4 Formalization:**
   - Write a completely self-contained pure-`Init` Lean 4 file (`import Init`, zero `Mathlib` dependencies required unless specifically targeting a Mathlib PR — prefer pure `Init` so it compiles instantly with zero axioms!), with `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`. If Lean is installed in the sandbox, verify compilation; otherwise double-check every tactic/term cleanly in pure `Init`.
5. **Recursive Why-Peel:** Include a concise 4-layer Why-peel of the obstruction that blocked earlier attempts and the exact structural key that cracked it.

## Mandatory Self-Contained Output Contract (`CLOUD_C02_REPORT.md`)
Print ALL of the following verbatim in your final message:
1. **Verified Live Status Check** (exact commit SHA of `1337isnot1337/solved-conjectures`, exact branch/PR/literature citations proving `N1`/`N2` novelty).
2. **Exact Theorem Statements & Complete Human-Readable Proofs**.
3. **Exact Witnesses / Dual Certificates** (rational numbers, matrices, or constructive recipes).
4. **Complete Verbatim Python Exact-$\mathbb{Q}$ Verifier + Mutation Test Suite + Observed Execution Output**.
5. **Complete Verbatim Pure-`Init` Lean 4 Proof File**.
6. **Ready-to-Open PR Spec** (for both `1337isnot1337/solved-conjectures` and `Foundation-0/math0`, zero internal IDs, zero em dashes).
