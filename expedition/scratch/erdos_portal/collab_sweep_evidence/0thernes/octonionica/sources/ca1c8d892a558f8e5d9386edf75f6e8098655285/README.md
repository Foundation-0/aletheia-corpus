# OCTONIONICA

**A zero-Mathlib Lean 4.35.0 formalization, over the integers, of classical identities for octonions, 14D $\mathfrak{g}_2$ and $S^6$, the 27D Albert Jordan algebra, $2E_8$, Golay $[24,12,8]$, the 24D Conway Leech lattice $\sqrt{8}\,\Lambda_{24}$ (with a constructive 196,560 minimal-shell bijection), Ramanujan $\tau$, unitary Fibonacci anyons, and Markov triples + Hurwitz's $\sqrt{5}$ barrier, with Rust/Node/Python cross-checks, an AMS-LaTeX preprint, and a WebGL2 + AudioWorklet visualization. No new theorems are claimed.**

[![CI](https://github.com/0thernes/octonionica/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/octonionica/actions/workflows/ci.yml)
[![Pages](https://github.com/0thernes/octonionica/actions/workflows/pages.yml/badge.svg)](https://0thernes.github.io/octonionica/)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20(zero--Mathlib)-2563eb)](./lean/lean-toolchain)
[![Rust Safe](https://img.shields.io/badge/Rust-forbid(unsafe__code)-ea580c)](./native/src/lib.rs)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/License-Apache--2.0%20%2F%20CC--BY--4.0-059669)](./LICENSE)
[![Project Status: Active](https://www.repostatus.org/badges/latest/active.svg)](https://www.repostatus.org/#active)
[![Build Standard v1.2.0](https://img.shields.io/badge/Build%20Standard-v1.2.0-7c3aed)](./repo.yaml)

![OCTONIONICA Social Preview](./docs/media/social-preview.svg)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA — ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))
- **Version:** `v1.3.0` (see [`CHANGELOG.md`](./CHANGELOG.md), [`ERRATA.md`](./ERRATA.md), [`docs/DEVIATIONS.md`](./docs/DEVIATIONS.md), and [`docs/literature-search.md`](./docs/literature-search.md))
- **Live 3D Observatory:** [https://0thernes.github.io/octonionica/](https://0thernes.github.io/octonionica/)
- **Interactive Lean 4 Proof Blueprint:** [https://0thernes.github.io/octonionica/blueprint/](https://0thernes.github.io/octonionica/blueprint/)
- **Preprint PDF:** [`dist/Donahue_2026_Octonionica.pdf`](./dist/Donahue_2026_Octonionica.pdf) (zero warnings; arXiv tarball [`dist/arxiv_submission.tar.gz`](./dist/arxiv_submission.tar.gz) bundles `main.bbl`; all 35 bibliography entries audited live against Crossref for year, title/container consistency, and `updated-by`/`is-retracted-by` retraction status plus live HTTP URL checks — 30/30 live DOIs + 2/2 live URLs + 5 historical/URL entries, 0 failures)
- **Navigation:** [`INDEX.md`](./INDEX.md) · [`SUMMARY.md`](./SUMMARY.md) · [`CLAIMS.md`](./CLAIMS.md) · [`LIMITATIONS.md`](./LIMITATIONS.md) · [`ERRATA.md`](./ERRATA.md) · [`REPLICATION.md`](./REPLICATION.md) · [`docs/submission-packet.md`](./docs/submission-packet.md)

---

## What This Repository Is

- **All mathematical statements are classical.** The contribution is a dependency-free Lean 4.35.0 formalization with multi-language cross-checks, not new mathematics. Original sources include the Degen–Graves eight-square identity, Moufang's laws (1935), the Cayley–Dickson construction (Schafer 1954), Jordan–von Neumann–Wigner (1934), Albert (1934), and Freudenthal (1985) for $J_3(\mathbb{O})$, Harvey–Lawson (1982) for calibrated $G_2$ geometry, Eckmann–Frölicher and Ehresmann–Libermann (1951), Gray (1970), and Bryant (1987) for $\mathfrak{g}_2$ and $S^6$, Golay (1949) for the $[24,12,8]$ code, Conway (1969) for the Leech lattice $\Lambda_{24}$, Serre (1973, Ch. VII) and Deligne (1974) for modular forms, Freedman–Larsen–Wang (2002) for Fibonacci braid density, and Hurwitz (1891) & Frobenius (1913) for Markov triples and Diophantine barriers.
- **Prior formalizations:** Octonions and the 7D cross product are formalized in the Isabelle/HOL AFP entry *Octonions* (Koutsoukou-Argyraki, 2018); a Lean 4 formalization of $E_8$ sphere-packing optimality exists in the *Sphere-Packing-Lean* project (full audit in [`docs/literature-search.md`](./docs/literature-search.md)).
- **Verification scope (`v1.3.0`):** All **147 explicitly audited non-private declarations** and an exhaustive metaprogrammatic `Lean.collectAxioms` sweep across all **973 `Octonionica.*` declarations** are kernel-checked by Lean 4.35.0 (`lake build --wfail`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`) using only `propext`, `Classical.choice`, and `Quot.sound`. In Ubuntu CI, **six independent sandboxed kernels** check both the 8 Palomar comparator targets (`lake comparator --config comparator.json --paranoid`, covering `T1`–`T7` + master closure with `definition_names: []` freezing every `Spec.lean` definition identically) and every default-target declaration (`lake check --paranoid`), complemented by **4 perturbed-definition refutations** and a **4-attack live negative kernel tamper-rejection suite** (`scripts/test_negative_kernel.py`: false claim, `sorryAx`, `native_decide`, and custom axiom).
- **Integer models:** Statements are over $\mathbb{Z}$ (cleared denominators). The real octonions, smooth manifolds $S^6$ and $\mathbb{OP}^2$, differential calibration $d\varphi=0$, the modular $j$-function, the Monster group, and the general Lagrange spectrum beyond $\sqrt{5}$ are not formalized.
- **Audited across four hardening rounds:** See [`ERRATA.md`](./ERRATA.md), [`docs/reviews/2026-11-26-hardening-cycles.md`](./docs/reviews/2026-11-26-hardening-cycles.md), and the [independent statement audit log](https://github.com/0thernes/0thernes-research-archive/blob/main/docs/reviews/2026-11-26-statement-audit.md).

---

## Six Topics (147 Explicit + 973 Exhaustive Audited Lean 4.35.0 Declarations)

| Pillar | Topic (related open problem, not addressed) | What Lean proves (`lean/OctonionicaProofs/`) | Cross-checks outside Lean (`native/`, `scripts/`) |
|---|---|---|---|
| **I** | Octonions $\mathbb{O}(\mathbb{Z})$ & Sedenions $\mathbb{S}(\mathbb{Z})$ (`QM-020`) | Degen–Graves 8-square composition law, all three Moufang identities for all $x,y,z$ (zero-expansion Teichmüller proof), non-associativity $[e_1,e_2,e_3]=-2e_6$, explicit sedenion zero divisor $(e_1+e_{10})(e_3+e_{14})=0$ and its nonzero integer rescalings, **exact unimodular rank-4 $\mathbb{Z}$-basis bijection $\ker(L_{e_1+e_{10}})\cong\mathbb{Z}^4$ (`sedenion_annihilator_iff_unique_basis4`, in `T1`)**, refutation of the 16-square law, plus perturbed-Fano refutation | Exact BigInt/i128/Python cross-check + 2,400 property trials + 512 Rust fuzz trials |
| **II** | 14D $\mathfrak{g}_2(\mathbb{Z}) = \operatorname{Der}(\mathbb{O}(\mathbb{Z}))$, Harvey–Lawson Calibration & Pointwise $S^6$ (`XGEOM-031`, `GR-057`) | 7D Lagrange norm, totally skew 3-form $\varphi$, **Harvey–Lawson algebraic $G_2$ calibration identity $4\det G(u,v,w)=4\varphi(u,v,w)^2+\|\operatorname{Im}[u,v,w]_\mathbb{O}\|^2$ & comass-1 associative criterion (`phi3_harvey_lawson_calibration_identity`, `phi3_comass_one_calibration`)**, Malcev–Jacobi defect $2J=-3\operatorname{Im}([u,v,w]_\mathbb{O})$, full unimodular rank-14 $\mathbb{Z}$-basis $\mathfrak{g}_2(\mathbb{Z})=\operatorname{Der}(\mathbb{O}(\mathbb{Z}))$ with Lie bracket closure, **universal Jacobi identity, explicit rank-2 commuting Cartan pair (0 axioms), strict negative-definite trace Killing form $\operatorname{Tr}(L^2)\le 0$**, and universal $\varphi$-invariance, pointwise nearly Kähler identity, and integer Nijenhuis norm identity $\|\widetilde{N}_J(p;X,Y)\|^2>0$ on nonzero complex-orthogonal pairs (all in `T2`). Smooth $S^6$ & differential $d\varphi=0$ are not formalized. | Exact integer + 3D WebGL2 tangent-frame probe & click-free 48 kHz AudioWorklet sonification |
| **III** | 27D Albert Jordan Algebra $J_3(\mathbb{O}(\mathbb{Z}))$ (`QM-020`) | Commutativity, universal 27-dimensional Albert Jordan identity `((X ∘₂ X) ∘₂ Y) ∘₂ X = (X ∘₂ X) ∘₂ (Y ∘₂ X)` for all `X, Y : Albert` (`albert_universal_jordan_identity`), Freudenthal quadratic adjoint $X\circ_2 X^\#=2\det(X)I_3$, 27-component cubic Cayley–Hamilton identity, and rank-one elements $P(u,v)$ with $P^\#=0$, $\det P=0$, $P\circ_2 P=2\operatorname{Tr}(P)P$, and universal Peirce primitivity `2(P ∘₂ (P ∘₂ X)) - (P ∘₂ P) ∘₂ X = 2 Tr(P ∘₂ X) P` (`albert_op2_peirce_primitivity`, all in `T3`). Smooth manifold $\mathbb{OP}^2$ is not formalized. | Safe Rust + Node + Python 27-coordinate exact verification |
| **IV** | $2E_8$ $\mathbb{Z}$-Basis, Golay $[24,12,8]$, 24D Leech $\sqrt{8}\,\Lambda_{24}$ (Constructive 196,560 Bijection) & Ramanujan $\tau$ (`ALG-058`, `NT-028`) | $2E_8$ closure, `normSq % 8 = 0`, simple-root $\mathbb{Z}$-basis spanning/uniqueness (`two_e8_basis_spans_uniquely`, Gram $=4G_{E_8}$, $\det=1$), sound/complete/`Nodup` 240-vector minimal shell, Golay $[24,12,8]$ 4,096-codeword weight enumerator (and parity-check membership in the Leech lattice definition; the separate parity/encoding equivalence theorem is proved in `E8GolayMoonshine.lean`, outside `T4`), Conway's actual 24D Leech lattice $\sqrt{8}\,\Lambda_{24}$ (`IsInLeech24`: closure, evenness mod 16, rootlessness $\ge 32$, 3-shape classification, **true constructive two-sided bijection `Fin 196560 ≃ LeechMinVec` (`leech24_minimal_shell_card_196560`, zero `native_decide`)** + perturbed Leech refutation in `T7`; Monster & $j$-function unformalized), and Ramanujan $\tau(1..20)$ Euler-product equality, mod 691, $\tau(n)\neq 0$, **all coprime Hecke multiplicativity relations & prime-power recurrences up to 20, and exact integer Deligne bounds $\tau(p)^2\le 4p^{11}$ for all 8 primes $p\le 19$ (`ramanujan_tau_hecke_and_deligne_20`, all in `T4`)**. | Exact 8×30 $E_8$ Coxeter–Petrie projection; Rust exact $\tau(n)\bmod 691$ and $\tau(n)\neq 0$ for $1\le n\le 120$ + exact `i128` Deligne primes $p\le 113$ (sanity checks far below published Lehmer records) |
| **V** | Unitary Fibonacci Anyons (`ALG-065`, `CM-011`) | Exact $\mathbb{Z}[\phi]\hookrightarrow\mathbb{Z}[\zeta_{10}]$ embedding, $\tilde{F}^2=I_2$, direct $3\times 3$ matrix Mac Lane Pentagon built from $\tilde{F}$ (0 axioms), both hexagon equations, Artin $B_3$ braid relation, **exact algebraic $U(2)$ Hermitian unitarity $M^* H M = H$ ($H=\operatorname{diag}(1,\phi^{-1})$) for $\tilde{F},R,\sigma_1,\sigma_2,W$ (0 axioms) and every power $W^k$ (`fib_braid_generators_unitary`, `fib_wordW_pow_unitary`)**, and $(\sigma_1\sigma_2^{-1})^k \neq I_2$ for every $k \ge 1$ (all in `T5`) | Exact cyclotomic $O(k)$ matrix powers & Bloch/SU(2) density visualization |
| **VI** | Markov Cubic Tree, Binary Forms & Hurwitz $\sqrt{5}$ Barrier (`NT-083`) | Vieta strict positive descent, **full inductive reachability from $(1,1,1)$ (`markov_reaches_root_111`), universal pairwise coprimality (`markov_pairwise_coprime`), complete singular-triple classification (`markov_singular_triples`)**, Frobenius $3\nmid m$ and full positive `mod 4` classification, infinite Fibonacci & Pell branches, shared-maximum divisor relation, **Markoff binary quadratic form discriminant $9z^2-4$ (`markov_binary_form_discriminant`), and exact Hurwitz $\sqrt{5}$ golden-ratio norm barrier $|(2p-q)^2 - 5q^2| \ge 4$ (`hurwitz_golden_norm_barrier`, all in `T6`)** (general Lagrange spectrum beyond $\sqrt{5}$ unformalized) | Rust BFS: 231 triples with maximum $\le 10^{15}$, all maxima distinct (bounded sanity check far below published ranges) |

---

## Quickstart

All core verification stacks require **zero external runtime dependencies** (Node.js 22+, Python 3.11+, stable Rust, and Lean 4.35.0):

```bash
# 1. Safe native Rust oracle (#![forbid(unsafe_code)]), Clippy (-D warnings), full audit & 512 fuzz cases
cd native && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo run --release -- audit && cargo run --release -- fuzz 512 && cd ..

# 2. Node.js full verification suite with mandatory Rust differential parity (12 core + 2,400 properties + 12/12 mutants + golden + 8 STRIDE/symlink-jail/EIO HTTP tests)
REQUIRE_RUST_ORACLE=1 npm run verify:all
node scripts/stats_eval.mjs --check

# 3. Exact Python falsifier, SHA-256 checksums, verbatim README axiom guard, Draft 2020-12 schema/link integrity, live Crossref+URL citation check, and strict OpenSSL X.509 .tsr + 3-calendar .ots timestamps
python3 scripts/verify_exact.py --check-checksums
python3 scripts/check_readme_axioms.py
python3 scripts/check_repo_integrity.py
python3 scripts/check_citations.py
python3 scripts/stamp_timestamps.py --verify

# 4. Zero-Mathlib Lean 4.35.0 build, 147 explicit + 973-decl exhaustive axiom audit, live 4-attack negative kernel tamper suite, and 6-kernel comparator + full-project check
cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh PalomarSolution && lake comparator --config comparator.json --paranoid && lake check --paranoid && cd ..
python3 scripts/test_negative_kernel.py

# 5. Launch the local hardened 3D WebGL2 + 48 kHz AudioWorklet Observatory
npm start
# Open http://127.0.0.1:4173/
```

Or run the full clean-room reproduction sequence via `just`:

```bash
just reproduce
```

---

## Usage Examples

Three standalone, dependency-free scripts under [`examples/`](./examples/README.md) exercise all six exceptional pillars end-to-end:

```bash
# Run all three runnable examples at once
npm run examples

# Or invoke each individually:
node examples/01_octonions_s6_and_albert.mjs
node examples/02_e8_golay_and_ramanujan.mjs
node examples/03_fibonacci_anyons_and_markov.mjs
```

```js
import { octMul, octAssociator, octBasis, albertMul2, albertAdjoint, albertDet } from "./src/engine/octonionica-core.js";

// Strict non-associativity on cyclic Fano plane: [e1, e2, e3] = -2 e6
const defect = octAssociator(octBasis(1), octBasis(2), octBasis(3));
console.log("Associator [e1,e2,e3]:", defect); // [0n, 0n, 0n, 0n, 0n, 0n, -2n, 0n]
```

---

## Verbatim Lean 4.35.0 Kernel Axiom Audit

Audited automatically by [`lean/VerifyAxioms.lean`](./lean/VerifyAxioms.lean) (`results/lean_axioms.txt`) and guarded verbatim by [`scripts/check_readme_axioms.py`](./scripts/check_readme_axioms.py). Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms across all **147 explicit declarations** and the **973-declaration exhaustive metaprogrammatic `Lean.collectAxioms` sweep** (all 8 Palomar comparator contracts below):

```text
'Octonionica.Palomar.t1_octonions_moufang_and_sedenions' depends on axioms: [propext, Classical.choice, Quot.sound]
'Octonionica.Palomar.t2_g2_cross_product_and_s6_nijenhuis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Octonionica.Palomar.t3_albert_jordan_and_freudenthal_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Octonionica.Palomar.t4_e8_golay_leech_and_ramanujan_tau' depends on axioms: [propext, Classical.choice, Quot.sound]
'Octonionica.Palomar.t5_fibonacci_anyons_coherence_and_infinite_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Octonionica.Palomar.t6_markov_tree_and_uniqueness_obstructions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Octonionica.Palomar.t7_non_vacuity_sanity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Octonionica.Palomar.prove_all_octonionica_theorems' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Pre-Registered Statistical Illustrations & Performance Budgets

- **20-Seed Box–Muller Haar Paired Study (`scripts/stats_eval.mjs` -> `results/stats_eval.json`, schema `octonionica-stats-v3`, cryptographically bound via `preregistration_sha256` to [`docs/preregistration.md`](./docs/preregistration.md) and CI-checked via `--check`; protocol changes in [`docs/DEVIATIONS.md`](./docs/DEVIATIONS.md)):**
  - All 4 directional illustrations (`H1`–`H4`, including two-arm stochastic `H4`: 100-step vs. 400-step Fibonacci covering radius over a 64-point $S^2$ grid) yield exact $2^{20} = 1{,}048{,}576$ paired sign-flip permutation $p_{\text{raw}} = 9.537\times 10^{-7}$, Holm–Bonferroni $p_{\text{Holm}} = 3.815\times 10^{-6} < 0.01$, 5,000-resample bootstrap 95% CIs, Cliff's $\delta = 1.0000$, and Hedges' $g \in [3.59, 56.89]$. Notably, `H2` ($10.723 \pm 0.261$, 95% CI $[10.612, 10.836]$) strictly brackets the exact analytical Haar expectation $\mathbb{E}[\|N_J\|^2] = \frac{32}{3} = 10.6667$. Deterministic paired power at $n=20$ ($\alpha/4=0.0025$): $0.639$ ($d=0.8$), $0.884$ ($d=1.0$), $0.981$ ($d=1.2$).
  - **True-Null Calibration Control (`H0_null`):** Two independent Haar $S^{15}$ sedenion batches (`batch_a = 0.1410 ± 0.0077` vs. `batch_b = 0.1440 ± 0.0080`) yield two-sided exact $p = 0.1830 > 0.01$ (**NOT rejected**), verifying honest calibration under a true null.
- **Hardware-Tagged Anti-Hoisted Kernel Benchmarks (`scripts/bench.mjs` -> `results/benchmarks.json`, [`docs/benchmarks.md`](./docs/benchmarks.md)):** 5/5 computational kernels evaluated on varied per-iteration inputs pass inside their latency budgets. Both `npm run stats` and `npm run bench` are read-only by default (pass `--write` to update `results/*.json`).

---

## Limitations

Full epistemic boundaries are documented in [`LIMITATIONS.md`](./LIMITATIONS.md), [`CLAIMS.md`](./CLAIMS.md), [`ERRATA.md`](./ERRATA.md), [`docs/statement-fidelity.md`](./docs/statement-fidelity.md), and [`docs/MEGA_ATLAS_CROSSCHECK.md`](./docs/MEGA_ATLAS_CROSSCHECK.md):

1. **Zero overarching open conjectures claimed solved (`0 / 1,900` in `0thernes/unsolved-problems-mega-atlas`):**
   - Pillar II proves the Harvey–Lawson algebraic $G_2$ calibration identity (comass 1), the full compact rank-14 Lie algebra $\mathfrak{g}_2(\mathbb{Z}) = \operatorname{Der}(\mathbb{O}(\mathbb{Z}))$ (Jacobi, rank-2 Cartan pair, negative-definite trace form, universal $\varphi$-invariance), and an integer polynomial identity for a cleared-denominator Nijenhuis expression over $\mathbb{Z}^7$. Smooth manifold $S^6$ and exterior differentiation $d\varphi = 0$ are not formalized. Non-integrability of the octonionic almost-complex structure is classical (Eckmann–Frölicher; Ehresmann–Libermann, 1951). Whether $S^6$ admits *any* integrable complex structure (`XGEOM-031`) remains **OPEN** and is not addressed.
   - Pillar III proves the universal 27D Albert Jordan identity and universal Peirce primitivity of rank-1 elements $P(u,v)$ over $\mathbb{O}(\mathbb{Z})$. The smooth manifold $\mathbb{OP}^2$ and physical particle-physics derivations (`QM-020`) are outside the formal scope.
   - Pillar IV proves the $2E_8$ $\mathbb{Z}$-basis spanning/uniqueness & 240-vector minimal shell, the 4,096-codeword Golay weight enumerator, Conway's actual 24D Leech lattice $\sqrt{8}\,\Lambda_{24}$ (closure, evenness, rootlessness, 3-shape classification, and a **true constructive two-sided bijection `Fin 196560 ≃ LeechMinVec`**), Conway's `196,884` arithmetic check, and $\tau(1..20)$ Euler-product equality / mod 691 / complete Hecke relations / exact integer Deligne prime bounds in Lean ($1 \le n \le 120$ & `i128` Deligne $p \le 113$ in Rust). The Monster group and modular $j$-function are not formalized, and bounded $\tau$ checks are sanity checks far below published records; Lehmer's conjecture for all $n \ge 1$ (`NT-028`) remains **OPEN**.
   - Pillar VI proves Vieta descent, full reachability from $(1,1,1)$, pairwise coprimality, singular triples, $3\nmid m$, the positive `mod 4` classification, infinite Fibonacci/Pell branches, a shared-maximum divisor relation, Markoff binary quadratic form discriminant $9z^2-4$, and the exact Hurwitz $\sqrt{5}$ golden-ratio norm barrier, and checks uniqueness for the 231 triples with maximum $\le 10^{15}$ in Rust (far below published ranges). The general Lagrange spectrum beyond $\sqrt{5}$ is unformalized and the Markov uniqueness conjecture (`NT-083`) remains **OPEN**.
2. **Preprint status & AI disclosure:** This repository and manuscript are an independent research preprint (not externally peer reviewed; no external DOI or arXiv ID is claimed prior to confirmation), produced with transparent AI assistance under human architectural direction and verified by independent formal proof kernels and exact computational oracles.

---

## Maintenance Status

- **Status:** `active` — actively maintained by Alexander Stephen Donahue (`@0thernes`).
- **Cryptographic Provenance:** All tracked release artifacts normalized to canonical LF, hashed in [`CHECKSUMS.sha256`](./CHECKSUMS.sha256), dual-timestamped via strict OpenSSL X.509-verified DigiCert RFC 3161 TSA (`CHECKSUMS.sha256.tsr`) and 3-calendar Bitcoin OpenTimestamps (`CHECKSUMS.sha256.ots`), and attested via GitHub SLSA Build Provenance on CI and Releases.
- **License:** Code under [Apache-2.0](./LICENSE); manuscript and documentation under [CC-BY-4.0](./LICENSE-DOCS) (see [`REUSE.toml`](./REUSE.toml) and [`NOTICE`](./NOTICE)).
