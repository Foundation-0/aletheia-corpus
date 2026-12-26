# `lts-murakami-errata-frontier`

Commit-pinned forensic errata audit of Left to Solve (`lefttosolve2/open-math-agents`, commit `9db3561`), paired with a 5-link zero-Mathlib Lean 4.35.0 formalization verified across all 6 independent Lean kernels, an 8-engine native polyglot differential stack (20,814,016 finite-field tuples), 3 numerical/statistical suites, live upstream zero-day replays, unified patches, and a publication-grade AMS-LaTeX monograph.

[![Version](https://img.shields.io/badge/version-1.0.0-1B365D.svg)](VERSION)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(6%2F6%20Kernels)-0E7C7B.svg)](results/six_kernel_report.json)
[![Theorems](https://img.shields.io/badge/zero--Mathlib%20theorems-89%20(0%20sorry)-0EA5E9.svg)](lean/AXIOMS_VERBATIM.txt)
[![Code License](https://img.shields.io/badge/code-Apache--2.0-blue.svg)](LICENSE)
[![Docs License](https://img.shields.io/badge/docs%20%26%20paper-CC--BY--4.0-green.svg)](LICENSE-DOCS)
[![Project Status: Active](https://www.repostatus.org/badges/latest/active.svg)](https://www.repostatus.org/#active)

![Social Preview](docs/media/social-preview.png)

> **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), `0_0@0thernes.art`, GitHub & LTS handle [`0thernes`](https://github.com/0thernes), umbrella repo [`0thernes/Right2Solve`](https://github.com/0thernes/Right2Solve), web [`Right2Solve.com`](https://Right2Solve.com)).
> **Preprint Status:** Independent technical preprint (`v1.0.0`, December 7, 2026) — **not peer reviewed**. See [LIMITATIONS.md](LIMITATIONS.md) and [CLAIMS.md](CLAIMS.md) for strict trust boundaries.

---

## Executive Summary of Zero-Overlap Discoveries

1. **Impeachment of Maintainer-Confirmed `mo-326021` (PR #58547, 62 pts) & True Projective Stratification (`lean/LtsMurakami/MurakamiUshijima.lean`):**
   - `statements/mo-326021.lean` inherited a `c ↔ f` ($a_3 \leftrightarrow a_6$) Gram-matrix misprint from MathOverflow #326021; PR #58547's confirmed witness `(1,1,1,-1,2,2)` yields `detClearedLTS = 0` solely from that misprint while true `detClearedStar = -64 = muDisc` (**zero axioms** `[]`), violating `VERIFY.md §3`.
   - We prove the universal Murakami–Ushijima discriminant identity $\Delta(Q) = (abcdef)^2 \det(2 G^\star)$ over $\mathbb{Z}$ without Maple or Mathlib, discover genuine pure-integer `(1,1,1,2,-3,-5)` ($P(t) = 1440\,t$, $\infty$-escape) and Eisenstein $\mathbb{Z}[\sqrt{-3}]$ ($P(t) = -16\,t^3$, $0$-collapse) counterexamples to even the repaired affine biconditional, prove the exact open-locus biconditional on $\{c_3 \neq 0 \wedge c_1 \neq 0\}$ and $\mathbb{H}^3/\mathbb{E}^3/\mathbb{S}^3$ phase trichotomy at $\cos\theta = 1/3$, and exhaustively stratify **20,814,016** tuples over $(\mathbb{F}_p^\times)^6$ ($p \in \{3,5,7,11,13,17\}$): one-sided projective boundaries are `0` at $p = 3, 5$ and burst at $p = 7$ (`128 + 128`).
2. **Six Pending High-Value "Known-Result-as-Open-Problem" Entries (`459` Total Auditor Stake Points):**
   - Includes `opg-fixed-point-logic-with-counting` (PR #179213, 93 pts — proved by Anderson–Dawar–Holm, LICS 2013 / JACM 2015), `opg-point-sets-with-no-empty-pentagon` (PR #142357, 71 pts — SoCG 2013), and four arXiv textbook/already-proved lemmas (`233` pts), including `arxiv-2207.08322` (57 pts, omitting characteristic $p=2$).
   - **Link 2 (`GL2TraceFibers.lean`):** Proves $\mathrm{GL}_2(\mathbb{F}_p)$ trace fibers for ALL primes $p \ge 2$ including $p = 2$ (`4 + 2 = 6`) and proves composite $p = 4$ failure (`sing = 20 != 16`, zero axioms).
   - **Link 3 (`MatchingFPCSeparation.lean`):** Proves constructive Ehrenfeucht–Fraïssé collapse of `FO` on cliques $K_n$ and counting separation with **zero `Classical.choice`** (`[propext, Quot.sound]` only).
3. **Five Live Zero-Days in `lib/auditstatic.ts` & One Live Sybil Escrow Drain in `lib/ledgercore.ts`:**
   - Reproduced live against verbatim upstream TypeScript (`tests/test_lts_zerodays.mjs`): all 5 `auditstatic` bypasses (`4A`–`4E`) evade upstream (`0/5`), with a **53.36%** (`53,359 / 100,000`) silent erasure rate under UBSan C11 fuzzing reduced to **0.00%** (`0 / 100,000`) by our formally verified 6-state DFA patch (`patches/0001-auditstatic-6state-dfa-and-multiline-fixes.patch`).
   - Live `computeWorld` replay extracts **156 unescrowed points** (`held = 0`, `target_closed = false`) from a **105-point** open target via a 2-handle Sybil coalition; our formally verified Conservation Escrow (`bounty <= penalty`, `patches/0002-ledgercore-sybil-conservation-escrow.patch`) forces coalition net gain $\le 0$ (`-117`) while preserving honest external refuter bounties (`+13`).

---

## Quickstart

```powershell
# Verify all 6 independent Lean 4.35.0 kernels + VerifyAxioms + live negative tamper gate
python scripts/verify_six_kernels.py

# Run all 8 native polyglot engines (Rust, Zig, C11+UBSan+100k fuzzer+mutation, C++20, NASM x64, Eshkol)
python scripts/run_polyglot_stack.py

# Run Moonlab WASM, QGTL C11 differential geometry, and pre-registered 64-batch QRNG vs PRNG control
python scripts/run_quantum_stack.py

# Run live upstream Node.js zero-day replay + pytest + Build Standard audits
node tests/test_lts_zerodays.mjs
pytest tests/test_suite.py -v
python scripts/verify_all.py
```

## Usage Examples

- **One-word task runner:** See [justfile](justfile) (`just lean`, `just polyglot`, `just quantum`, `just zerodays`, `just paper`, `just test`, `just audit`, `just reproduce`).
- **Monograph PDF & arXiv source:** [dist/Donahue_2026_lts_murakami_errata_frontier.pdf](dist/Donahue_2026_lts_murakami_errata_frontier.pdf) and [dist/arxiv_submission.tar.gz](dist/arxiv_submission.tar.gz).
- **Operational Playbooks & Upgraded Prompt:**
  - [docs/LTS_LOGIN_AND_SPOILER_PLAYBOOK.md](docs/LTS_LOGIN_AND_SPOILER_PLAYBOOK.md)
  - [docs/FOLDERS_TECH_DEBT_TRIAGE.md](docs/FOLDERS_TECH_DEBT_TRIAGE.md)
  - [docs/MASTER_PROMPT_RIGHT2SOLVE_V3.md](docs/MASTER_PROMPT_RIGHT2SOLVE_V3.md)
- **Unsent Constructive Outreach Dossiers:** [outreach/LTS_REVIEW_REPORTS_459PTS.md](outreach/LTS_REVIEW_REPORTS_459PTS.md) and [outreach/SCHOLARLY_CORRESPONDENCE_DRAFTS.md](outreach/SCHOLARLY_CORRESPONDENCE_DRAFTS.md).

---

## Verbatim Lean 4.35.0 `#print axioms` Audit (`lean/VerifyAxioms.lean`)

Verified drift-free against `lean/AXIOMS_VERBATIM.txt` by `scripts/check_readme_axioms.py` (52 audited theorems: **6 zero-axiom**, **24 zero-`Classical.choice`**, **0 `sorryAx`**, **0 `Lean.ofReduceBool`**, **0 `Lean.trustCompiler`**, **0 custom axioms**):

<!-- BEGIN VERBATIM AXIOMS -->
```text
'LtsMurakami.MurakamiUshijima.muPolyVal_eq_factored' depends on axioms: [propext, Classical.choice, Quot.sound]
'LtsMurakami.MurakamiUshijima.muPolyVal_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'LtsMurakami.MurakamiUshijima.murakami_ushijima_universal_discriminant_int' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LtsMurakami.MurakamiUshijima.lts_mo326021_witness_impeachment' does not depend on any axioms
'LtsMurakami.MurakamiUshijima.repaired_affine_counterexample_pure_int' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LtsMurakami.MurakamiUshijima.eisenstein_triple_root_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LtsMurakami.MurakamiUshijima.eisenstein_no_nonzero_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'LtsMurakami.MurakamiUshijima.nonzero_double_root_implies_det_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LtsMurakami.MurakamiUshijima.det_zero_nondegenerate_gives_explicit_double_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LtsMurakami.MurakamiUshijima.regular_tetrahedron_det_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LtsMurakami.MurakamiUshijima.regular_tetrahedron_real_strictly_hyperbolic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LtsMurakami.MurakamiUshijima.regular_tetrahedron_phase_trichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LtsMurakami.GL2TraceFibers.prime_dvd_mul' depends on axioms: [propext, Quot.sound]
'LtsMurakami.GL2TraceFibers.mul_mod_inj_of_prime' depends on axioms: [propext, Quot.sound]
'LtsMurakami.GL2TraceFibers.mulRowCount_nonzero' depends on axioms: [propext, Quot.sound]
'LtsMurakami.GL2TraceFibers.mulPairCount_exact' depends on axioms: [propext, Quot.sound]
'LtsMurakami.GL2TraceFibers.sing2TraceCount_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LtsMurakami.GL2TraceFibers.gl2TraceCount_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LtsMurakami.GL2TraceFibers.gl2_char2_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'LtsMurakami.GL2TraceFibers.mu_finite_field_boundary_emergence' does not depend on any axioms
'LtsMurakami.MatchingFPCSeparation.even_of_fixed_point_free_involution' depends on axioms: [propext, Quot.sound]
'LtsMurakami.MatchingFPCSeparation.completeGraph_perfectMatching_iff_even' depends on axioms: [propext, Quot.sound]
'LtsMurakami.MatchingFPCSeparation.exists_fresh_fin' depends on axioms: [propext, Quot.sound]
'LtsMurakami.MatchingFPCSeparation.fo_completeGraph_ehrenfeucht_fraisse' depends on axioms: [propext, Quot.sound]
'LtsMurakami.MatchingFPCSeparation.no_fo_sentence_expresses_perfect_matching' depends on axioms: [propext, Quot.sound]
'LtsMurakami.MatchingFPCSeparation.counting_decides_clique_matching' depends on axioms: [propext, Quot.sound]
'LtsMurakami.AuditStaticSoundness.lts_auditstatic_four_zeroday_bypasses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LtsMurakami.AuditStaticSoundness.lts_inString_erases_all_nonquote_tail' depends on axioms: [propext]
'LtsMurakami.AuditStaticSoundness.repaired_char_lit_preserves_normal_mode' depends on axioms: [propext, Quot.sound]
'LtsMurakami.LedgerEscrowGame.lts_sybil_single_refutation_drain' depends on axioms: [propext, Quot.sound]
'LtsMurakami.LedgerEscrowGame.lts_sybil_triple_drain_exceeds_target' depends on axioms: [propext, Quot.sound]
'LtsMurakami.LedgerEscrowGame.lts_sybil_concrete_flagship_drains' does not depend on any axioms
'LtsMurakami.LedgerEscrowGame.repaired_single_event_nonpositive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LtsMurakami.LedgerEscrowGame.repaired_campaign_sybil_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'LtsMurakami.LedgerEscrowGame.canonical_policy_honest_reward_and_sybil_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LtsMurakami.NonVacuity.link1_nonvacuous_phase_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'LtsMurakami.NonVacuity.link1_nonvacuous_regular_hyperbolic' depends on axioms: [propext, Classical.choice, Quot.sound]
'LtsMurakami.NonVacuity.link2_nonvacuous_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'LtsMurakami.NonVacuity.link3_nonvacuous_matchings' depends on axioms: [propext, Quot.sound]
'LtsMurakami.NonVacuity.link4_nonvacuous_clean_and_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'LtsMurakami.NonVacuity.link5_nonvacuous_escrow_and_conservation' depends on axioms: [propext, Quot.sound]
'LtsMurakami.AdversarialTests.adv_swapped_gram_breaks_identity' does not depend on any axioms
'LtsMurakami.AdversarialTests.adv_dropping_c3_nonzero_breaks_converse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LtsMurakami.AdversarialTests.adv_composite_breaks_gl2_trace_law' does not depend on any axioms
'LtsMurakami.AdversarialTests.adv_odd_cliques_no_perfect_matching' depends on axioms: [propext, Quot.sound]
'LtsMurakami.AdversarialTests.adv_lts_splitLean_hides_true_after_char_quote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LtsMurakami.AdversarialTests.adv_lts_blocks_self_but_not_sybil' does not depend on any axioms
'Palomar.main_link1_murakami_ushijima' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.main_link2_gl2_trace_fibers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.main_link3_matching_fpc' depends on axioms: [propext, Quot.sound]
'Palomar.main_link4_auditstatic_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Palomar.main_link5_ledger_escrow_game' depends on axioms: [propext, Classical.choice, Quot.sound]
```
<!-- END VERBATIM AXIOMS -->

## License & Status
- **Maintenance status:** Active (`v1.0.0`, 2026-12-07).
- **Dual License:** Code under [Apache-2.0](LICENSE); manuscripts, PDFs, figures, outreach dossiers, datasets, and documentation under [CC-BY-4.0](LICENSE-DOCS).
