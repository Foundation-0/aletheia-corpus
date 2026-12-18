# Pauli Contextuality Lab

Machine-checked Lean 4.35.0 proofs, exact integer/rational verifiers, research preprints, and reproducible interactive labs unifying three Pauli contextuality research tracks: spectral bounds and Jonah's Conjecture E, exact disjoint Mermin configuration degrees, and finite-horizon sequential contextuality certificates.

[![CI](https://github.com/0thernes/pauli-contextuality-lab/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/pauli-contextuality-lab/actions/workflows/ci.yml)
[![Lean 4.35.0 Verification](https://github.com/0thernes/pauli-contextuality-lab/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/0thernes/pauli-contextuality-lab/actions/workflows/lean-verify.yml)
[![Pages & Blueprint](https://github.com/0thernes/pauli-contextuality-lab/actions/workflows/pages.yml/badge.svg)](https://0thernes.github.io/pauli-contextuality-lab/)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/license-Apache--2.0%20%2F%20CC--BY--4.0-green)](LICENSE)
[![Version 3.9.0](https://img.shields.io/badge/version-3.9.0-informational)](CHANGELOG.md)

![Pauli Contextuality Lab overview](docs/media/social-preview.svg)

**Status:** Active research preprints (`v3.9.0`, 15 December 2026) — **NOT externally peer reviewed**; AI-assisted under human direction ([LIMITATIONS.md](LIMITATIONS.md)).  
**Author:** Alexander S. Donahue, independent researcher ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art`).  
**Live Portal & Blueprint:** [Pauli Contextuality Lab](https://0thernes.github.io/pauli-contextuality-lab/) · [Lean 4 Dependency Blueprint](https://0thernes.github.io/pauli-contextuality-lab/blueprint/) · [Papers](papers/README.md) · [Claims Ledger](CLAIMS.md) · [Statement Fidelity](docs/statement-fidelity.md) · [Errata & Withdrawal](ERRATA.md) · [Mega-Atlas Audit](docs/mega-atlas-cross-reference.md) · [Replication Protocol](REPLICATION.md) · [Submission Packet (Draft)](docs/submission-packet.md)  
**Archival & Timestamp Provenance:** Software Heritage [`swh:1:snp:cf9ae7bd108e9556e79d4c0c81c8de92632b91c1`](https://archive.softwareheritage.org/swh:1:snp:cf9ae7bd108e9556e79d4c0c81c8de92632b91c1) · DigiCert RFC 3161 TSA (`data/MANIFEST.sha256.tsr`) · Bitcoin OpenTimestamps (`data/MANIFEST.sha256.ots`)

> **Consolidation note:** This repository consolidates four earlier standalone Pauli repositories (`0thernes/hoggar-bound-lab`, `0thernes/hoggar-bound`, `0thernes/contextuality-tensor-lab`, and `0thernes/contextuality-evidence-lab`, all archived read-only with redirects) into one Lean 4.35.0 + Mathlib `v4.35.0` workspace with a single deduplicated `third_party/` stack and open `Apache-2.0` / `CC-BY-4.0` licensing. The zero-Mathlib ray-pool Kochen–Specker repository remains separate at [`0thernes/kochen-specker-extremal-lab`](https://github.com/0thernes/kochen-specker-extremal-lab) to preserve its minimal Mathlib-free trust base.

---

## Five-Second Formal Proof Check (`#print axioms`)

The theorems in the 58 modules imported by `lean/VerifyAll.lean` (the libraries `HoggarBound`, `ContextualityTensor`, `Evidence` and `lean/Solution.lean`) compile with **no `sorry`, no `admit`, no `native_decide` and no custom axioms**; the only `sorry` tokens are the 37 intended specification stubs in `lean/Challenge.lean`. These theorems are kernel-checked by Lean (`lake build`, `#print axioms`). The **37 comparator targets** listed in `lean/comparator.json` (including Track 1 Theorems 23–30: exact universal `308` closure of Theorem 26(a) in `OctadExact308.lean`, complete 960-ovoid `Q⁺(7,2)` `2+2` split / `AG(2,3)` / complex `Cl_9` classification of Theorem 27 in `OvoidSplits960.lean`, Theorem 28's `S_10` Decad / punctured elliptic `E'` / `1,260`-lifting bridge in `NonadElliptic252.lean`, Theorem 29's exact `GF(2)` negative-parity-circuit closures of all four open four-qubit quasi-quadrics `55, 107, 123, 127` in `QuasiQuadricExact.lean`, and Theorem 30's universal `28 × 28` Kramers–Hermitian block reduction + Kronecker–Cholesky soundness & sharp orbits `41` and `24` in `Q7MinusKernelCerts.lean`, plus Track 2 actual-context degrees, heterogeneous endpoint reduction, mixed square/pentagram degrees, general-seed universal limit, arbitrary-$k$ $2k$- and $3k$-qubit Pauli realizations, $k$-independent readout-noise thresholds, and kernel-proved perturbed-bound refutations), with their dependency closure, are accepted by **6 independent kernels** (`lean-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `lean-default`) via `lake comparator --paranoid` in CI; other theorems are checked by the standard Lean kernel. The nine standalone Track 1 finite-certificate modules (`Saturated`, `SaturatedFive`, `SaturatedPhaseFive`, `SaturatedPhaseSeven`, `C3Certificate`, `C3Spectra`, `C3Theorem`, `FlatData`, `PhaseData`) AND the full `42/42`-orbit `Q⁻(7,2)` Kramers-28 kernel verification (`Q7MinusVerify{A,B,C,D}.lean`, `VerifyQ7Minus42.lean`) are compiled and axiom-audited live in dedicated parallel CI jobs (`lean-verify-standalone`, `lean-verify-phase7`, `lean-verify-q7minus42`). Exact verbatim output from `cd lean && lake env lean VerifyAll.lean` ([full log: 319 explicit `#print axioms` plus an exhaustive check of 3,361 kernel theorem constants — 1,907 non-Challenge authored theorem/lemma declarations across 85 `.lean` files](results/lean-axioms-all.log), checked in CI by `scripts/check_readme_axioms.py`):

```text
'HoggarBound.hoggar_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.hoggar_bound_quaternionic' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.mermin_peres' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.degree_three_qubit' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.degree_three_qubit_elliptic' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.saturation_tfae' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.exists_near_extremal_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.NormPhaseFamily.infinite_nonclosed_saturated_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.C3ExactOptima.corollary16_exact_binary_optima' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.ConjectureE.jonah_conjecture_e_all_nine_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.AuditUpgrades.jonah_conjecture_e_all_nine_cases_spectra' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.ExactDegreesN4N5.w72_ge_1455' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.ExactDegreesN4N5.q9plus_ge_6444' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.TrialityResiduals.SolidSpread.spread_residual_ge_210' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.TrialityResiduals.q62_residual_ge_252' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.TrialityResiduals.ovoid_residual_exact_252' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.PGRigidity.pg_rigidity_n8' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.DesarguesQuasiQuadric.fiberFlip_hyperplane_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.DesarguesQuasiQuadric.sb_aug_bounds_121_127' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.OctadOvoidQuadrics.octad_troilies_bounds_303_308' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.OctadExact308.single_point_deletion_ge_308' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.OctadExact308.octad_troilies_exact_308' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.OctadOvoidQuadrics.nine_ovoid_quadrics_bounds_1123_1358' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.OvoidSplits960.pole_rigidity_and_all72_ag23' depends on axioms: [propext]
'HoggarBound.OvoidSplits960.all_960_ovoids_splits_taxonomy' depends on axioms: [propext]
'HoggarBound.OvoidSplits960.triple_grid_eight_pencil_and_spreads' depends on axioms: [propext]
'HoggarBound.OvoidSplits960.ovoid_hamiltonian_sq_eq_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.OvoidSplits960.ovoid_splits_960_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.NonadElliptic252.elliptic12_ge_53' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.NonadElliptic252.super_pigeonhole_le_89' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.NonadElliptic252.metod_eM_range_27_99' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.NonadElliptic252.metod_elliptic_attains_252' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.NonadElliptic252.metod_css_sign_1365_vs_1358' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.NonadElliptic252.theorem_28_nonad_elliptic_252_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.QuasiQuadricExact.k95_exact_degree_55' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.QuasiQuadricExact.k103_exact_degree_107' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.QuasiQuadricExact.sb4flip_exact_degree_123' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.QuasiQuadricExact.sb_aug_exact_degree_127' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.QuasiQuadricExact.theorem_29_quasi_quadric_exact_closures' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.Q7MinusKernelCerts.lambda_kramers_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.Q7MinusKernelCerts.q7minus_orbit_cert_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'HoggarBound.Q7MinusKernelCerts.theorem_30_kramers28_soundness_and_sharp_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ContextualityTensor.square_minimum_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'ContextualityTensor.pentagram_minimum_closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'ContextualityTensor.global_actual_square_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ContextualityTensor.global_actual_pentagram_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ContextualityTensor.heterogeneous_endpoint_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'ContextualityTensor.mixed_square_pentagram_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ContextualityTensor.general_seed_epsilon_tends_to_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ContextualityTensor.arbitrary_k_square_pauli_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'ContextualityTensor.square_noise_threshold_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Evidence.sharp_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Evidence.BetTree.finite_hitting_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Evidence.concrete_classical_false_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Three Unified Research Tracks

| Track | Path & Lean Library | Headline Results | Preprint & Interactive Lab |
|---|---|---|---|
| **1 · Spectral Bounds & Conjecture E** | [`tracks/spectral-bounds/`](tracks/spectral-bounds/README.md) · `lean/HoggarBound/` | Formalizes Jonah's universal and Kramers spectral floors (prior work, `doi:10.5281/zenodo.23538829`; here for arbitrary supports), two-sided asymptotic half-violation limits ($1/2 - \varepsilon < d/L \le 1/2$ across $W$, $Q^-$, $Q^+$), and five-way saturation equivalences; known small degrees ($d(Q^+(3,2))=1$, $d(W(5,2))=63$, $d(Q^-(5,2))=9$) plus standalone CI-audited finite flat degrees ($75, 480, 729344$) and infinite pure-CCZ family $\lvert\Psi_{3m}\rangle$ ($m \ge 1$, contextual for $m \ge 2$, degree $2{,}016$ at $m=2$); lower bounds $d(W(7,2)) \ge 1455$ and $d(Q^+(9,2)) \ge 6444$ (Jonah, `doi:10.5281/zenodo.23510634`, earlier claimed exact values $1575$ and $6975$); for **Jonah's Conjecture E**, formal geometric vertex-case membership (`IsCaseC1`–`IsCaseC15`, `ConjectureECases.lean`) + strict-law failure for one representative per case for all $N \ge 4$ (whole-case transfer via Jonah's Theorem B4 outside Lean; C1 and C6 were already proved by Jonah); four-qubit C3 cospectrality (`VerifyStandalone.lean`) and exact binary optima **368 and 344**; and **Theorems 23–30** (`TrialityResiduals`, `PGRigidity`, `DesarguesQuasiQuadric`, `OctadOvoidQuadrics`, `OctadExact308`, `OvoidSplits960`, `NonadElliptic252`, `QuasiQuadricExact`, `Q7MinusKernelCerts`, `VerifyQ7Minus42`): exact $Q^+(7,2)$ triality-residual degrees **0, 210, 252, 252**, all-$N$ $PG(N-1,2)$ rigidity forcing $\ge 166{,}115{,}415$ on $W(15,2)$ vs verified witness $161{,}360{,}335$, universal all-$N$ `[DHOP]` fiber-flip two-character law, Desargues $(10_3)$, ovoid context parabola, **exact $\mathbb{F}_2$ parity-circuit closures of all four quasi-quadric residuals** ($d(K_{95}) = 55$, $d(K_{103}) = 107$, $d(S_B^{(4)}) = 123$ breaking floor `59` by `+64`, $d(S_B^+) = 127$; Theorem 29), **exact universal contextuality degree $308$** on the octad of 8 quadratic $W(5,2)$ troilies $= Q^+(7,2)\setminus\{p\}$, **complete 960-ovoid $Q^+(7,2)$ `2+2` split / $\mathrm{AG}(2,3)$ / complex $\mathrm{Cl}_9$ classification** (Zero-Two Gap `[760, 192, 0, 8]`, `3:27:9:1` taxonomy, 13 $B_4$-orbits, 8 triple-grid ovoids with 4-line `YYYY`-pencil & two complementary 4-ovoid spreads, universal $H_O^2 = 9 I_{16}$), **Theorem 28** on the $4{,}725$-line nonad $\mathcal{L}_{9Q}(O)$ certifying **exact $d(E') = 252$** and lifting the certified nonad bracket to **$1{,}260 \le d(\mathcal{L}_{9Q}(O)) \le 1{,}358$** alongside the universal `css_sign` `1,365` barrier, and **Theorem 30** proving universal $28\times 28$ Kramers–Hermitian block symmetry and kernel-verifying all **`42/42` $\mathrm{Sp}(6,2)$ $W(5,2)$ ($n\le 92$) orbit completions ($\ge 315$)** of $Q^-(7,2)$ inside Lean 4 (leaving only `w52_census_verify.c` external); plus Metod Saniga's interactive Conwell-heptad, 15-fold `PPIG`, Octad, 9-quadric, and synchronized `4ov-ag23` layouts. | [Unified PDF](papers/spectral-bounds/unified-contextuality.pdf) · [Joint Q⁺(7,2) Draft](papers/joint-q7plus-saniga-draft/joint-q7plus-draft.pdf) · [C3 Lab](https://0thernes.github.io/pauli-contextuality-lab/c3-lab/) · [Explorer](https://0thernes.github.io/pauli-contextuality-lab/independent-review/) |
| **2 · Disjoint Mermin Configurations** | [`tracks/disjoint-mermin/`](tracks/disjoint-mermin/README.md) · `lean/ContextualityTensor/` | Complete Lean 4.35.0 formalization of Eqs. 1–16 (`GeneralTheory.lean`, `ActualModel.lean`, `SeedSupport.lean`): exact degrees $d_k = (7^k - 5^k)/2$ ($k$ squares), $(6^k - 4^k)/2$ ($k$ pentagrams), mixed $(7^s 6^t - 5^s 4^t)/2$ ($s$ squares + $t$ pentagrams), heterogeneous endpoint reduction (Theorem 2), universal general-seed limit $\varepsilon_k(G) \to 1$ for every finite contextual signed seed (Theorem 5), literal $2k$- and $3k$-qubit Pauli realizations for all $k$, and $k$-independent readout-noise thresholds ($6.32\%$, $5.99\%$) with noisy score decay to $0$ — all accepted across 6 independent Lean kernels (Targets 9–10, 13–16, 19–24). Answers the stacking-limit question in **Section 6 of Muller & Saniga (`arXiv:2609.19862v1`, unreviewed preprint)**. | [Paper PDF](papers/disjoint-mermin/contextuality-tensor.pdf) · [4-Qubit Lab](https://0thernes.github.io/pauli-contextuality-lab/disjoint-mermin/) |
| **3 · Sequential Contextuality Evidence** | [`tracks/sequential-evidence/`](tracks/sequential-evidence/README.md) · `lean/Evidence/` | Formalizes two elementary bounds ([`PRIOR_ART.md`](papers/sequential-evidence/PRIOR_ART.md)): the Peres–Mermin setting-bias floor $\min_c p(c)$ and a finite betting-tree hitting bound $\le z/T$ (a finite form of Ville's inequality). Miscalibration example: **97.24%** naive vs **0.89%** bias-aware false rejection at nominal 1% (exact-rational Python computation; Lean proves a false-positive probability above 4.3% for a 36-round tree). | [Paper PDF](papers/sequential-evidence/whitepaper.pdf) · [Evidence Lab](https://0thernes.github.io/pauli-contextuality-lab/sequential-evidence/) |

---

## Quickstart

From a clean clone (Python 3.11–3.13, Node 22+, optional Lean 4 `elan` & GCC/Clang):

```bash
git clone https://github.com/0thernes/pauli-contextuality-lab.git
cd pauli-contextuality-lab
python -m pip install -r requirements.txt

# 1. Exact verification across all 3 tracks + dataset & third_party SHA-256 checksums
python scripts/verify_all.py

# 2. Automated Python (exact, Hypothesis property, mutation/fuzz, integrity) & Node suites
python -m pytest -v tests/
node --test tests/test_web_models.mjs

# 3. Audits, timestamp check, Blueprint declaration check & unified Pages build
python scripts/arithmetic_audit.py
python scripts/check_citations.py
python scripts/check_readme_axioms.py
python scripts/stamp_timestamps.py --verify
python scripts/build_blueprint.py
python scripts/build_site.py
```

Expected headline output: `ALL TRACK VERIFICATIONS PASSED.`, `66 passed` in pytest (including 13 subtests: 6 C3 certificate + 7 isolated AST source-code mutants), `3 pass` in Node, and `PASS: Blueprint validated 38 nodes (318 Lean decls with exact GitHub #L links)`.

### Full Lean 4.35.0 Verification & 6-Kernel Comparator

```bash
cd lean
lake exe cache get
lake build HoggarBound ContextualityTensor Evidence Solution VerifyAll
lake env lean VerifyAll.lean
lake comparator --config comparator.json --paranoid
```

---

## Usage Examples

- **One-word task runner (`justfile` / `scripts/dev.sh`):**
  ```bash
  just test          # Run all Python + Node tests
  just verify-lean   # Build all 3 Lean libraries + VerifyAll + 6-kernel comparator
  just sanitizers    # Compile & run C11 engines under ASan/UBSan (Linux/macOS)
  just blueprint     # Check every \lean{...} declaration and rebuild dependency graph
  just reproduce     # Clean-clone full exact reproduction
  just audit         # Score repo against Build Standard for LLMs v1.2.0 (90 items)
  ```
- **Failure / negative-control example:** Running Track 2 verification under Python `-O` deliberately fails rather than silently skipping `assert` checks (`python -O -c "import sys; sys.path.insert(0, 'tracks/disjoint-mermin/src'); import certificates"` exits non-zero with `RuntimeError`). Similarly, mutating any single entry in `data/c3_exact_optima_certs.json` or `tracks/sequential-evidence/results/stack_trials.json` is rejected by `tests/test_mutation_and_fuzz.py` and `tests/test_sequential_evidence.py`.

---

## Architecture & Key Documents

| Path | Purpose |
|---|---|
| `lean/` | Unified Lean 4.35.0 + Mathlib `v4.35.0` package (`HoggarBound`, `ContextualityTensor`, `Evidence`, `Challenge`, `Solution`, `VerifyAll`) |
| `tracks/` | Self-contained code, C11 engines, exact Python verifiers, interactive web labs, and JSON receipts for Tracks 1–3 |
| `papers/` | Preprint PDFs, LaTeX sources, BibTeX, and external-reviewer correspondence guide ([papers/README.md](papers/README.md)) |
| `data/` & `third_party/` | SHA-256-pinned witness/flat datasets (`data/MANIFEST.sha256`, sealed by `data/MANIFEST.sha256.{tsr,ots}`) and single deduplicated Tsotchke stack (`third_party/SHA256SUMS.json`) |
| `docs/` | [Architecture](docs/architecture.md), [ADRs](docs/adr/), [Statement Fidelity](docs/statement-fidelity.md), [Threat Model](docs/threat-model.md), [FAQ](docs/faq.md), [Glossary](docs/glossary.md), [10-Pass Audit](docs/reviews/2026-11-24-consolidation-and-ten-pass-audit.md) |

---

## Limitations & Licensing

- **Epistemic boundary:** See [CLAIMS.md](CLAIMS.md) and [LIMITATIONS.md](LIMITATIONS.md). Nothing here is externally peer reviewed or measured on physical quantum hardware; human line-by-line statement fidelity sign-off remains open. Both external sources of the questions answered here (Muller & Saniga; Jonah) are unreviewed preprints.
- **Statement audit (2026-11-26):** Claim wording in this README, `CLAIMS.md`, `LIMITATIONS.md` and `docs/` was corrected to match an independent statement audit ([audit log](https://github.com/0thernes/0thernes-research-archive/blob/main/docs/reviews/2026-11-26-statement-audit.md)); open items are listed in [ERRATA.md](ERRATA.md).
- **Dual open license:** All source code (`lean/`, `tracks/`, `scripts/`, `tests/`, `.github/`) is licensed under **[Apache-2.0](LICENSE)**. All manuscripts, figures, blueprints, and documentation (`papers/`, `docs/`, `blueprint/`, `README.md`) are licensed under **[CC-BY-4.0](LICENSE-DOCS)**. Vendored components under `third_party/` retain their original MIT licenses ([NOTICE](NOTICE)).
