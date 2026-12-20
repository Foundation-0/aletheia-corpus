# RECEIPT — Erdős #811 external submissions (math0#277 @ fc7d7b24) — HELD, nothing posted (2026-12-19)
## Live URLs
- google-deepmind/formal-conjectures PR: NONE (held, see blockers)
- plasma-ai/erdos issue: NONE (held, see blockers)
## Blocker 1 — prior claim to the same theorem (novelty framing in math0#277 is wrong)
- Kenta Kitamura (KitaKen1) published a Lean proof of the full Axenovich–Clemen conjecture (all q >= 4) on 2026-09-15:
  github.com/KitaKen1/erdos-811-lean @ 08db498 (Lean/Mathlib 4.27.0, axioms reportedly standard, AI-assisted),
  posted to erdosproblems.com forum thread 811 (#post-9045) and formal-conjectures issue #956 (still OPEN).
- plasma-ai/erdos already records it: wiki/problems/ramsey_theory/E0811/claims/2026_09_15_kitamura.md (status claimed, unreviewed).
- math0#277 body / FINDINGS say "This work closes every remaining case", "first written proof covering q = 6, 7",
  "first balanced 10-colouring of K21". Those claims do not hold up while Kitamura's proof exists, so they can't go out as written.
- What we can still claim honestly: a second, independent Lean proof (different construction: two-layer sum colouring + kernel MRV certificates),
  and the chance to check Kitamura's claim against ours.
## Blocker 2 — formal-conjectures policy rules out the planned PR
- CONTRIBUTING.md: "Longer proofs (i.e. more than 25-50 lines) are not to be included in this repository."
  Our proof is ~5,000 lines. Research proofs must be linked via `formal_proof using lean4 at "<Palomar URL>"`, and the entry must be accepted first.
- No Palomar entry exists for cliques_conjecture. The only 811 entry is PALOMAR-2026-12-19-000293 (K4 only), from open PR #10891 (GurdjieffTrader).
- Palomar registration publishes permanently and needs explicit PI instruction after reviewing the review. This was not covered by the clearance.
- FC toolchain is Lean/Mathlib v4.34.1, while math0#277 is on 4.36.0. Not ported or built (moot under the policy).
## Collision audit
- FC: 811.lean last touched 88b9259 (#8423). No merged proof of cliques_conjecture. Open #10891 (K4 Palomar link only). Issue #956 (Kitamura).
- plasma-ai: 0 issues/PRs matching 811. E0811 has 4 claim pages incl. Kitamura 2026.
## Lean / hygiene / apros
- No build run, no commits, no external text drafted. apros SKILL.md + source-examples.md read in full.
## Cleanup
- No staging dirs were created (ext_fc_erdos811/, ext_erdos811_src/ absent). No forks/branches pushed.
