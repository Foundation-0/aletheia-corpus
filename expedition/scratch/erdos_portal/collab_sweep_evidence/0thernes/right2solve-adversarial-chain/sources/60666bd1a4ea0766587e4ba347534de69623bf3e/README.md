# `right2solve-adversarial-chain`

Zero-Mathlib, zero-`Classical.choice`, six-kernel Lean 4.35.0 refutations, continuum matrix bounds, unitary rigidity transitions, quantum stabilizer invariants, and live 2026-12-07 governance errata for Left to Solve (`lefttosolve.com`, `wiki.lefttosolve.com`, `lefttosolve2/open-math-agents`).

[![Version](https://img.shields.io/badge/version-1.2.0-1d4ed8.svg)](VERSION)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%7C%206%20kernels-0f766e.svg)](lean/VerifyAxioms.lean)
[![Axioms](https://img.shields.io/badge/Classical.choice-0-047857.svg)](results/lean_axioms_verbatim.txt)
[![Oracles](https://img.shields.io/badge/Polyglot%20FNV--1a64-0xe555d9d202f05412-b45309.svg)](results/polyglot_oracle_report.json)
[![Code License](https://img.shields.io/badge/Code-Apache--2.0-blue.svg)](LICENSE)
[![Docs License](https://img.shields.io/badge/Docs%20%26%20Paper-CC%20BY%204.0-informational.svg)](LICENSE-DOCS)
[![Project Status: Active](https://www.repostatus.org/badges/latest/active.svg)](https://www.repostatus.org/#active)

> **Maintenance status:** `status: active` · **Author & Sole Copyright Holder:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648), `0_0@0thernes.art`, [`https://0thernes.art`](https://0thernes.art)) · **Sole GitHub / LTS Handle:** [`0thernes`](https://github.com/0thernes) ([`lefttosolve.com/a/0thernes`](https://lefttosolve.com/a/0thernes)) · **Companion Platform:** [`0thernes/right2solve`](https://github.com/0thernes/right2solve).
> **Explicit Non-Claims:** `0 / 2,000` grand open conjectures retired; open global `/api/physics` lower bounds remain open; Moonlab WASM and QGTL execute classical IEEE-754 float64 simulations (`numerical_approximation`), and Tsotchke `quantum_rng` is a deterministic classical mixer tested under a pre-registered null equivalence control (`classical_prng_control_not_quantum_hardware`). See [LIMITATIONS.md](LIMITATIONS.md) and [CLAIMS.md](CLAIMS.md).

![Right2Solve Adversarial Chain Overview](docs/media/social-preview.png)

---

## Six-Link Adversarial Errata & Frontier Architecture

Every target in `right2solve-adversarial-chain` (`https://github.com/0thernes/right2solve-adversarial-chain`) is **100% disjoint** from our twelve prior repositories (verified in [docs/DOWNLOADS_DEDUPLICATION_AND_PRIOR_11_THREADS_AUDIT.md](docs/DOWNLOADS_DEDUPLICATION_AND_PRIOR_11_THREADS_AUDIT.md)) and pinned to live `2026-12-07` LTS HEAD `dc3db4bb` & `f3d9fe87` (`53,820` proofs, `40,092` statements, `24,392` reductions, `16,315` pending review-queue items) / wiki `5886597c`:

| Link | LTS Target & Live Status (`2026-12-07`) | Headline Machine-Checked Result (Zero Mathlib, Zero `Classical.choice`) | Primary Formal Module |
|---|---|---|---|
| **Link 1** | `mo-326021` (PR `#58547`, `confirmed`) | Universal cleared Murakami–Yano syzygy $c_2^2 - 4c_3c_1 = 16(abcdef)^2\det(G_{\mathrm{MY}})$; exact `24 / 720` (`|S_4|`) $S_6$ edge-labeling orbit classification exposing the $c \leftrightarrow f$ swap in MO-326021 & LTS; codimension-2 degeneracy witnesses breaking even the repaired naive equivalence (`(-1,-1,1,2,2,5/4)` and reciprocal) + exact repaired rational equivalence. | [Link1_MurakamiYanoDuality.lean](lean/Right2SolveChain/Link1_MurakamiYanoDuality.lean) |
| **Link 2** | `arxiv-2202.11520` (PR `#35899`, `confirmed`) | Upgrades LTS's single-point $q=2$ refutation of Chruściński–Kimura–Ohno–Singal Conjecture 1 (*LAA* 646, 2022) to an **analytic continuum refutation for ALL real $q \in \mathbb{R}\setminus\{0,1\}$**; new **5-square SOS identity** proving the $n=2$ bound for **all real $q \in \mathbb{R}$** (extending Theorem 2.1 to $q \le 0$); sharpness of $\operatorname{rank}(B) \ge 2$ via symmetric rank-1 ($q \ge 0$) and nilpotent rank-1 ($q \in \mathbb{R}$) universal bounds; ~80%-shorter `[shorten]` candidate. | [Link2_QDeformedBottcherWenzel.lean](lean/Right2SolveChain/Link2_QDeformedBottcherWenzel.lean) |
| **Link 3** | `mo-45330` (PR `#74814`, `confirmed`) | Universal $U(3)$ zero-diagonal monomial 3-cycle rigidity over arbitrary star integral domains; complete classification of strictly $U(3)$-representable graphs (complete $k$-partite components, $k \le 3$); sharp $d=3 \to d=4$ transition inside $S_4 \subset O(4) \subset U(4)$ (`168` strict $P_4$, exact path ceiling `48` strict $P_8$, `0` strict $P_9$); one-directional $U(2)$ witness for Cameron et al. (2007). | [Link3_UnitaryOrthogonalTransition.lean](lean/Right2SolveChain/Link3_UnitaryOrthogonalTransition.lean) |
| **Link 4** | `mo-288872` (PR `#42467`) + `/api/physics` | Permanent vs. determinantal minor poset separation across $\mathbb{F}_3$ (`[1,12,12,3]` with 13-element antichain vs `[1,12,6,0]`) and $\mathbb{Q}$ (`[1,12,18,4]` vs `[1,12,11,2]`); exact two-ququint entangled Alltop stabilizer purity $P(\psi)=49/625$ via `24/24` mod-5 Hessian non-degeneracy $\det(H_u)\equiv 2(u_1^2-2u_2^2)\not\equiv 0\pmod 5$ vs separable $81/625$; exact 3-qubit stabilizer cardinality $|\mathcal{S}_3|=1080$ and $2/15 \leftrightarrow 1/120$ purity-inradius equivalence. | [Link4_MinorPosetAndQuantumBridge.lean](lean/Right2SolveChain/Link4_MinorPosetAndQuantumBridge.lean) |
| **Link 5** | `tools/proposal_vote.py:153` & `review_vote.py:438` | Machine-checked proof (Lean 4 + TLA+ [ProposalVote.tla](docs/formal/ProposalVote.tla) + Kani harness) of two ordering defects blocking young-account maintainers and `/object` voters across BOTH `proposal_vote.py` and `review_vote.py` (`300 -> 0` profile disagreements). | [Link5_GovernanceSoundness.lean](lean/Right2SolveChain/Link5_GovernanceSoundness.lean) |
| **Link 6** | Statement encodings and `tools/review_vote.py` | Local metatheorems for a free-`Prop` record, a `Nat`-valued evolution copy, the parse of `j + 1 % n`, the trivial implication `Q → (LEM → Q)`, circulant row and column sums, and a checked-and-flagged state. Which of these negate the current LTS declaration is recorded in [REFUTATIONS.md](REFUTATIONS.md). | [Link6_FormalizationCollapseMetatheory.lean](lean/Right2SolveChain/Link6_FormalizationCollapseMetatheory.lean) |

---

## Headline numbers

<!-- HEADLINE:BEGIN -->

These phrases are checked by `python scripts/headline_numbers.py` against `results/axiom_report.json` (from `python scripts/audit_axioms.py`) and `refutations.json` (from `python scripts/build_refutation_catalog.py`).

- Lean 4.35.0: **70 audited theorems**, **13 with no axioms**, **13 `[]`-axiom**, observed axioms `Quot.sound, propext`, Classical.choice count 0.
- **16 refutation rows**: counterexample 6, degenerate_witness 2, statement_drift 6, vacuous_hypothesis 2.
- Upstream status at `a88cb2ed2c11a8486f985c6999cbbbd1bc364e9c`: disproof_on_main 10, solution_on_main 2, unfixed_on_main 3, vacuous_solution_on_main 1.
- LTS-ready 0. exact upstream negations 0. The 4.33.1 lane is [lts4331/STATUS.md](lts4331/STATUS.md). No proof file there imports an LTS statement module.

<!-- HEADLINE:END -->

The table below is a stored receipt from the 2026-12-07 run. `scripts/headline_numbers.py` does not re-execute those oracles or the four external kernels. `results/six_kernel_report.json` is that receipt.

## Executed Verification Receipts (Stored 2026-12-07 Run)

| Tier / Engine | Verified Artifact | Key Receipt | Result |
|---|---|---|---|
| **Tier 1 · Lean 4.35.0** | `lake build` + `VerifyAxioms.lean` | **70 audited theorems**, **13 `[]`-axiom**, observed axioms `['Quot.sound', 'propext']`, **0 `Classical.choice`**, zero Mathlib | **PASS** |
| **Tier 1 · C++ Fresh Kernels** | `leanchecker --fresh` & `leanchecker-paranoid --fresh` | `PalomarSolution` (6 Palomar theorems strictly matching `PalomarChallenge`) | **PASS** |
| **Tier 1 · Independent Rust/Lean Checkers** | `nanoda_bin`, `con-leche --verified`, `con-ron --verified` | 20 exported roots, `permitted=[propext, Quot.sound]` | **PASS** |
| **Tier 1 · Negative Tamper Gate** | Mutated false $P_9$ claim | Kernel rejects false proof (`rc=1`) | **PASS** |
| **Tier 2 · Safe Rust** | `oracles/rust/` (`#![forbid(unsafe_code)]`) | 17 invariants + 1,080 3-qubit stabilizers · FNV-1a64 `0xe555d9d202f05412` | **PASS** (0.31 s) |
| **Tier 2 · Zig 0.17.0** | `oracles/zig/verify_chain.zig` (`ReleaseSafe`) | 17 invariants + 1,080 3-qubit stabilizers · FNV-1a64 `0xe555d9d202f05412` | **PASS** (21.08 s) |
| **Tier 2 · ISO C11 + x86-64 NASM ASM** | `oracles/c_asm/{verify_chain.c, chain_kernels.asm}` | 4 hand-written x86-64 ASM kernels · FNV-1a64 `0xe555d9d202f05412` | **PASS** (1.34 s) |
| **Tier 2 · C++20 `constexpr`** | `oracles/cpp20/verify_chain.cpp` | 7 compile-time `static_assert`s + runtime · FNV-1a64 `0xe555d9d202f05412` | **PASS** (2.01 s) |
| **Tier 2 · Eshkol Native AD** | `oracles/eshkol/verify_chain.esk` (`v1.3.6-evolve`) | Compiler-primitive `(derivative ...)` on Links 1, 2, 4 | **PASS** (3.04 s) |
| **Tier 2 · Python Exact Reference** | `oracles/python/verify_chain.py` | 17 invariants + 625-operator complex Alltop Weyl purity `49/625` · `0xe555d9d202f05412` | **PASS** (0.39 s) |
| **Tier 3 · Moonlab WASM** | `scripts/replay_moonlab_wasm.mjs` | 2-qubit compiled $S_4$ $P_4$ witness + 3-qubit GHZ/cluster stabilizers (`numerical_approximation`) | **PASS** (0.25 s) |
| **Tier 3 · QGTL C** | `stack/chain_qgtl.c` | $\mathbb{CP}^3$ & $\mathbb{CP}^7$ Fubini–Study geodesics, $g_{\theta\theta}=1/4$ (`numerical_approximation`) | **PASS** (2.73 s) |
| **Tier 3 · 64-Batch QRNG vs `xorshift64*`** | `stack/chain_qrng.c` | `640,000` trials/gen, `0` Link 1/2 violations, Holm $p = 1.0$, null equivalence retained | **PASS** (1.33 s) |
| **Tier 4 · Test Suite & Citations** | `pytest -v` & `scripts/verify_citations.py` | `14 passed` · `9 / 9` BibTeX DOIs live-verified against Crossref REST API | **PASS** |
| **Monograph & arXiv Tarball** | `scripts/compile_paper.py` (Tectonic) | `0` undefined refs/citations, `0.00 pt` hboxes (`295,092` B PDF + `108,138` B clean-room tarball) | **PASS** |

---

## Quickstart

Clone the repository and run the one-command end-to-end verification pipeline (or individual domain checks):

```bash
# Quick 2-second smoke check of all 5 links (Python stdlib only)
python examples/verify_quick.py

# Full Python falsifiable, negative, property (Hypothesis), differential, and mutation suite
pytest -v

# Check README / CLAIMS / six-kernel axiom & polyglot FNV-1a64 parity
python scripts/check_readme_axioms.py

# Full clean-room reproduction (Lean 6-kernel + 6 polyglot oracles + 3 quantum engines + tests + figures + PDF + hardening)
python scripts/verify_all.py
# Or using just:
just reproduce
```

---

## Usage

Individual one-word commands are exposed via [justfile](justfile):

- `just axioms` — Build the Lean 4.35.0 library, print every headline theorem's axioms, and fail if any axiom lies outside `{propext, Quot.sound}`.
- `just lean` — The stored six-kernel driver (`scripts/verify_lean_six_kernels.py`). It needs the external checkers named in that script. `scripts/audit_axioms.py` is the check that runs on a toolchain with `lake` and bundled `leanchecker`.
- `just oracles` — Compile and run Safe Rust, Zig, ISO C11 + x86-64 NASM Assembly, C++20 `constexpr`, Eshkol native AD, and Python exact reference oracles and enforce bit-for-bit FNV-1a64 digest parity (`0xe555d9d202f05412`).
- `just quantum` — Execute Tier 3 Moonlab WASM, QGTL C Fubini–Study geometry, and pre-registered 64-batch QRNG vs `xorshift64*` paired control.
- `just test` — Run all falsifiable, negative, Hypothesis property, metamorphic, governance-patch, and mutation-kill tests (`tests/`).
- `just paper` — Regenerate all 4 vector/raster publication figures and compile [paper/main.tex](paper/main.tex) into [dist/Donahue_2026_right2solve_adversarial_chain.pdf](dist/Donahue_2026_right2solve_adversarial_chain.pdf) and [dist/arxiv_submission.tar.gz](dist/arxiv_submission.tar.gz).
- `just audit` — Run Build Standard v1.2.0 `Audit-Repo.ps1`, `check_readme_axioms.py`, and the full 3-cycle hardening auditor (`harden_3x1000.py`).

### Publication Figures

![Continuum q-Bottcher-Wenzel Refutation](paper/figures/fig1_qbw_continuum.png)

---

## Strategic Playbooks, Outreach Packets & Documentation

- **Right2Solve LTS Onboarding & Spoiler Playbook:** [docs/RIGHT2SOLVE_LTS_ONBOARDING_AND_SPOILER_PLAYBOOK.md](docs/RIGHT2SOLVE_LTS_ONBOARDING_AND_SPOILER_PLAYBOOK.md)
- **Hash-Verified Downloads Deduplication & Prior 11 Threads Audit:** [docs/DOWNLOADS_DEDUPLICATION_AND_PRIOR_11_THREADS_AUDIT.md](docs/DOWNLOADS_DEDUPLICATION_AND_PRIOR_11_THREADS_AUDIT.md)
- **Master Architectural Prompt v3.0 & 11-Thread Retrofit:** [docs/MASTER_ARCHITECTURAL_PROMPT_V3.md](docs/MASTER_ARCHITECTURAL_PROMPT_V3.md)
- **Ready-to-Submit LTS Errata, `[shorten]` Proof, Upstream Patch & Author Notices:** [outreach/review_reports/](outreach/review_reports/), [outreach/lts_submissions/](outreach/lts_submissions/), [patches/fix_proposal_vote_age_gate.patch](patches/fix_proposal_vote_age_gate.patch), [outreach/author_notices/constructive_outreach_letters.md](outreach/author_notices/constructive_outreach_letters.md)
- **Full Repository Index & 3-Cycle Hardening Log:** [docs/REPO_INDEX.md](docs/REPO_INDEX.md) · [docs/HARDENING_LOG.md](docs/HARDENING_LOG.md)
- **Claims, Limitations, Replication & Red-Team Review:** [CLAIMS.md](CLAIMS.md) · [LIMITATIONS.md](LIMITATIONS.md) · [REPLICATION.md](REPLICATION.md) · [docs/reviews/red-team-review-v1.md](docs/reviews/red-team-review-v1.md)

## Licensing & Attribution

- **Source code, Lean 4 proofs, polyglot oracles, scripts, and patches:** Licensed under **Apache License 2.0** ([LICENSE](LICENSE)); redistributions must retain [NOTICE](NOTICE) per Section 4(d).
- **Monograph, PDFs, figures, datasets, outreach packets, and documentation:** Licensed under **CC BY 4.0** ([LICENSE-DOCS](LICENSE-DOCS)).
- **Vendored third-party components:** Documented with verbatim MIT notices in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
