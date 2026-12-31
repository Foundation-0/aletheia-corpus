<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Weyl–Heisenberg Magic Obstruction Frontier (`0TH-2026-022`)

Machine-checked zero-Mathlib Lean 4.35.0 six-kernel formalization (**12 self-contained Palomar Comparator targets** `T2a`–`T2f`, `T3a`–`T3d`, `T5b`–`T5c`, plus 12 supporting arithmetic/algebraic library theorems in `WeylMagic.Solution`, 6 non-vacuity witnesses, and 8 adversarial boundary refutations — **39 audited declarations total**) and eight-engine executed polyglot verifier (+ source-level Eshkol AD companion specification) proving the 2-Adic Odd-Qubit Magic Obstruction, $n=4$ Quaternary Bent-Hyperplane Rupture, Super-MUB Torsion Anomalies and $\alpha$-Dependence, Two-Stabilizer $n=5$ SOS Rupture, Universal $k$-Uniform/AME Magic Ceilings, and Divided-Power Characteristic-3 Alltop Constructions across product Weyl–Heisenberg groups.

[![CI](https://github.com/0thernes/weyl-magic-obstruction-frontier/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/weyl-magic-obstruction-frontier/actions/workflows/ci.yml)
[![Pages](https://github.com/0thernes/weyl-magic-obstruction-frontier/actions/workflows/pages.yml/badge.svg)](https://github.com/0thernes/weyl-magic-obstruction-frontier/actions/workflows/pages.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20Zero--Mathlib-3b82f6.svg)](lean/lean-toolchain)
[![Code License: Apache-2.0](https://img.shields.io/badge/Code%20License-Apache--2.0-22c55e.svg)](LICENSE)
[![Docs License: CC-BY-4.0](https://img.shields.io/badge/Docs%20License-CC--BY--4.0-f59e0b.svg)](LICENSE-DOCS)
[![Project Status: Active](https://www.repostatus.org/badges/latest/active.svg)](https://www.repostatus.org/#active)
[![Archive ID: 0TH-2026-022](https://img.shields.io/badge/Archive-0TH--2026--022-6366f1.svg)](https://github.com/0thernes/0thernes-research-archive)

**Status:** Active (`v1.1.2`, released 2026-11-27) · **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)) · **Preprint notice:** This work is an independent machine-checked research preprint and has not undergone formal journal peer review.

![Weyl–Heisenberg Magic Obstruction Frontier Overview](docs/media/social-preview.png)

- **White Paper PDF (AMS-LaTeX, 0 warnings):** [dist/Donahue_2026_weyl_magic_obstruction_frontier.pdf](dist/Donahue_2026_weyl_magic_obstruction_frontier.pdf)
- **Clean-Room arXiv Source Tarball:** [dist/arxiv_submission.tar.gz](dist/arxiv_submission.tar.gz)
- **Statement-Fidelity Audit (Line-by-Line Lean ↔ Math Map):** [docs/statement-fidelity.md](docs/statement-fidelity.md)
- **Interactive WebGL2 Observatory (Zero-CDN):** [https://0thernes.github.io/weyl-magic-obstruction-frontier/](https://0thernes.github.io/weyl-magic-obstruction-frontier/)
- **Interactive Proof Blueprint DAG:** [https://0thernes.github.io/weyl-magic-obstruction-frontier/blueprint.html](https://0thernes.github.io/weyl-magic-obstruction-frontier/blueprint.html)

---

## Five-Pillar Results Summary (Palomar Comparator Scope vs. Supporting Library Lemmas)

> **Palomar Comparator Scope (`lean/comparator.json` — 12 Self-Contained Targets):**
> Palomar Comparator verifies strictly the **12 self-contained bent-function and exact Weyl–Heisenberg certificate targets** that require no external physical-state derivation inside Comparator: **`WeylMagic.Palomar.prove_t2a`–`prove_t2f`** (Pillar 2 bent-function & symplectic obstruction chain, closed directly from arbitrary `IsBent 2 f` via `prove_t2f`) and **`WeylMagic.Palomar.prove_t3a`–`prove_t3d`, `prove_t5b`, `prove_t5c`** (Pillars 3 & 5 exact cyclotomic WH-MUB and Super-MUB certificates). Supporting arithmetic/algebraic lemmas whose physical-state derivations reside in the accompanying paper (`T1a`–`T1d`, `T3e`, `T4a`–`T4d`, `T5a`, `T5d`, and `prove_all_weyl_magic_theorems`) remain proved in `WeylMagic.Solution` **outside** Comparator scope and are audited alongside the 12 Comparator targets in `VerifyAxioms.lean` (39 declarations total).

| Pillar | Core Mathematical Result | Lean 4.35.0 Targets | Scope / Epistemic Tag |
|---|---|---|---|
| **1. 2-Adic Odd-Qubit Obstruction** | For all odd $n \ge 3$, $v_2(2^n(2^n-2)^2) = n+2$ is odd (`T1a`), `IsScaledPauliMUBSpectrum n s` forces $2^n(2^n-2)^2 = K^2$ (`T1b`), and therefore $\neg \mathrm{IsScaledPauliMUBSpectrum}\; n\; s$ for all odd $n \ge 3$ and every integer function $s$ (`T1c`). Sharp at $n=1$ ($2^1-2=0$) and $n=2$ (`(1,1,1,i)`, $\Phi_4 = 7/4$, `T1d`; nontrivial $K=4$ witness in `nonvacuity_pillar1_n2_mub_spectrum`). Concluding nonexistence of physical odd-qubit WH-MUB states relies on the separate paper derivation showing every physical WH-MUB state yields a function satisfying `IsScaledPauliMUBSpectrum`. | `Solution.prove_t1a`–`prove_t1d` | Supporting library (`[LEAN-6K]` + paper bridge; **outside Comparator**) |
| **2. Quaternary Bent-Hyperplane Rupture ($n=4$)** | Conditional symplectic coisotropy ($H^\perp \subseteq H$ assuming a coefficient function nonzero off $H$ whose product with the subgroup character sum vanishes at every nonzero label, `T2a`), supporting classical mod-4 descent sum-of-two-squares fact ($R^2+I^2=4^m \implies (R,I)$ on the axes, locking equimodular phases to $\mathbb{Z}_4$ in paper Sec. 3.2, `T2b`), independent proof of Rothaus's (1976) degree bound ($\deg_{\mathrm{ANF}} \le m$ for all $m \ge 2$, `T2c`), exhaustive $\mathbb{F}_2^4$ quadratic bent classification (28 forms / 896 bent functions, `T2d`), quadratic $n=4$ $\mathbb{Z}_4$ bent-hyperplane rupture (`T2e`), and unconditional arbitrary-bent closure directly from `IsBent 2 f` (`T2f`). | `Palomar.prove_t2a`–`prove_t2f` | **Palomar Comparator** (`[LEAN-6K]`) |
| **3. Super-MUB Torsion Anomalies & $\alpha$-Dependence** | Exact $\mathbb{Z}[\zeta_8]$ WH-MUB fiducials in $W(4)\otimes W(2)$ (`T3a`, `norm2=8`) and $W(4)\otimes W(4)$ (`T3b`, `norm2=320`) alongside exact $\mathbb{Z}[i]$ Super-MUB witnesses `v42` (`T3c`) and `v44` (`T3d`, 0 axioms) beating WH-MUB at $\alpha=2,3$ yet crossing above WH-MUB at $\alpha=4$; order-16 constant chain (`T3e`) outside Comparator. Direct $\alpha=4$ L-BFGS re-optimization yields discrete numerical candidates below the WH-MUB benchmark at $\alpha=4$ (`1.012971 < 1.013672` in $W(4)\otimes W(2)$ and `1.003658 < 1.003662` in $W(4)\otimes W(4)$), showing `v42` and `v44` are not optimal at $\alpha=4$ (without claiming continuity of global maximizers across an interval in $\alpha$, which remains open). | `Palomar.prove_t3a`–`prove_t3d` (+ `Solution.prove_t3e`) | **Palomar Comparator** (`T3a`–`T3d`, `[LEAN-6K]`) + `[NUMERICAL-APPROX]` |
| **4. Two-Stabilizer Tower, $n=5$ SOS Rupture & AME Ceilings** | Exact algebraic Parseval and $n=1,2,3$ identities (`4/3, 7/4, 16/9`) for the stipulated integer polynomials `twoStabParsevalNum` / `twoStabPhi4Num` (`T4a`), exact $n=4$ polynomial identity, convexity on $[0, 2/5]$, and cubic root/value brackets for `n4StationaryCubic` / `n4Phi4Scaled2` (`T4b`), universal $n=5$ SOS lower bound $\ge 3$ on `twoStabPhi4Num 16` paired with the separate $\mathbb{Z}[i]^{32}$ vector calculation `n5RuptureVec` ($\Phi_4 = 693568064/260144641 \approx 2.666086 < 3$, `T4c`), and discrete Cauchy–Schwarz plus arithmetic bounds for $(9,3)$, $(918,31)$, $(3402,63)$ (`T4d`). Linking those polynomials to Pauli moments of physical two-stabilizer states $|\Psi_n(\theta)\rangle$ and counting vanishing low-weight Pauli strata of $k$-uniform/AME states are separate paper derivations. | `Solution.prove_t4a`–`prove_t4d` | Supporting library (`[LEAN-6K]` + paper bridge; **outside Comparator**) |
| **5. Divided-Power Char-3 Alltop, Char-5 & QGT** | Supporting conditional $\mathbb{Z}[\zeta_9]$ autocorrelation flatness criterion (`T5b`: assuming reindexing, zero-shift sum $D$, and vanishing at every nonzero shift; instantiated in Lean at $D=3$ in `NonVacuity.lean` and derived for general char-3 divided-power shift families in paper Sec. 6) and exact radix-3 FFT $\mathbb{Z}[\zeta_9]$ WH-MUB certificates for $W(3)^{\otimes 1,2,3}$ (verified directly by FFT without invoking `T5b`) alongside explicit $\mathbb{Z}[\zeta_5]$ cyclotomic WH-MUB spectrum certificates (`T5c`) for **Alltop's (1980)** prime-field cubic $x^3 \bmod 5$ over $\mathbb{F}_5$ (`DOI:10.1109/TIT.1980.1056185`) and **Klappenecker & Rötteler's (2004)** prime-power extension $\operatorname{Tr}_{\mathbb{F}_{25}/\mathbb{F}_5}((x_0+x_1 a)^3)=2x_0^3+2x_0x_1^2 \bmod 5$ over $\mathbb{F}_{25}=\mathbb{F}_5[a]/(a^2-2)$ (`arXiv:quant-ph/0309120`, `DOI:10.1007/978-3-540-24633-6_10`) — identifying the explicit Lean cyclotomic spectrum certificates as this formalization's contribution (Damski et al. `arXiv:2603.15550` established $\mathrm{GR}(9,n)$ char-3 MUB existence; $W(3)^{\otimes 4}$, $D=81$ verified in Rust/C11). Single-coordinate $\mathbb{F}_3$ carry congruence / polynomial expansions (`T5a`) and the cleared-denominator algebraic identity underlying $g_{\theta\theta}$ (`T5d`) remain supporting library lemmas outside Comparator. | `Palomar.prove_t5b`, `prove_t5c` (+ `Solution.prove_t5a`, `prove_t5d`) | **Palomar Comparator** (`T5b`–`T5c`, `[LEAN-6K]`) + `[EXACT-COMP]` |

---

## Exact Lean 4.35.0 Axiom Audit (5-Second Proof)

Every theorem in `lean/PalomarSolution.lean` compiles against zero external dependencies (`Lean 4.35.0` core `Init` only), with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms (`lean/PalomarChallenge.lean` is the isolated Palomar statement stub). Output of `cd lean && lake env lean VerifyAxioms.lean` (verbatim from [results/lean_axioms.txt](results/lean_axioms.txt), enforced line-by-line against drift in CI by [scripts/check_readme_axioms.py](scripts/check_readme_axioms.py)):

```text
'WeylMagic.Palomar.prove_t2a' depends on axioms: [propext, Quot.sound]
'WeylMagic.Palomar.prove_t2b' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Palomar.prove_t2c' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Palomar.prove_t2d' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Palomar.prove_t2e' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Palomar.prove_t2f' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Palomar.prove_t3a' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Palomar.prove_t3b' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Palomar.prove_t3c' does not depend on any axioms
'WeylMagic.Palomar.prove_t3d' does not depend on any axioms
'WeylMagic.Palomar.prove_t5b' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Palomar.prove_t5c' depends on axioms: [propext]
'WeylMagic.Solution.prove_t1a' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Solution.prove_t1b' depends on axioms: [propext]
'WeylMagic.Solution.prove_t1c' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Solution.prove_t1d' depends on axioms: [propext, Quot.sound]
'WeylMagic.Solution.prove_t3e' does not depend on any axioms
'WeylMagic.Solution.prove_t4a' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Solution.prove_t4b' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Solution.prove_t4c' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Solution.prove_t4d' depends on axioms: [propext, Quot.sound]
'WeylMagic.Solution.prove_t5a' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Solution.prove_t5d' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.Solution.prove_all_weyl_magic_theorems' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.n4_z4_bent_hyperplane_rupture_arbitrary_bent' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.nonvacuity_pillar1_odd_obstruction' depends on axioms: [propext, Quot.sound]
'WeylMagic.nonvacuity_pillar1_n2_mub_spectrum' depends on axioms: [propext, Quot.sound]
'WeylMagic.nonvacuity_pillar2_symplectic_and_bent' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.nonvacuity_pillar3_dual_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.nonvacuity_pillar4_tower_and_ame' depends on axioms: [propext]
'WeylMagic.nonvacuity_pillar5_gauss_and_qgt' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.refute_two_adic_obstruction_at_n1_and_n2' does not depend on any axioms
'WeylMagic.refute_rothaus_at_m1' depends on axioms: [propext, Quot.sound]
'WeylMagic.refute_fermat_axis_locking_for_odd_pow2' does not depend on any axioms
'WeylMagic.refute_w42_super_mub_at_alpha4' depends on axioms: [propext]
'WeylMagic.refute_w44_super_mub_at_alpha4' depends on axioms: [propext]
'WeylMagic.refute_two_stab_optimal_at_n5' depends on axioms: [propext, Classical.choice, Quot.sound]
'WeylMagic.refute_n4_tower_reaches_mub' does not depend on any axioms
'WeylMagic.refute_reducible_char3_poly' depends on axioms: [propext]
```

All 12 Palomar Comparator targets are replayed in CI via `lake check --paranoid` and `lake comparator --config comparator.json --paranoid` inside a `bubblewrap` sandbox across **six independent kernels**: Lean default kernel, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`.

---

## Quickstart

Clone the repository and verify the core formalization and Python oracle in under two minutes:

```bash
git clone https://github.com/0thernes/weyl-magic-obstruction-frontier.git
cd weyl-magic-obstruction-frontier

# 1. Verify the zero-Mathlib Lean 4.35.0 formalization & 39 audited axioms
cd lean
lake build
lake build PalomarChallenge
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh PalomarSolution
lake env leanchecker-paranoid --fresh PalomarSolution
# On Linux with bubblewrap installed, replay all 6 independent kernels:
lake check --paranoid
lake comparator --config comparator.json --paranoid
cd ..

# 2. Run the Python exact oracle, quickstart demo, pytest/Hypothesis & true source mutation suite
pip install -r requirements.lock.txt
python examples/quickstart_demo.py
pytest -v tests/test_all.py
python scripts/mutation_check.py
python scripts/check_readme_axioms.py
```

Or run the full one-command reproducible pipeline via [`justfile`](justfile):

```bash
just reproduce
```

---

## Usage Examples

### Python Exact Arithmetic Oracle

```python
from fractions import Fraction
from weyl_magic.oracle import (
    V42_SUPER_MUB,
    audit_all_f2_4_bent,
    char3_alltop_spectrum,
    n5_rupture_exact,
    wh_gauss_moments,
)

bent = audit_all_f2_4_bent()
assert bent["total_bent"] == 896 and bent["deg_gt2_bent"] == 0

norm2, phi4, phi6, phi8 = wh_gauss_moments((4, 2), V42_SUPER_MUB)
assert norm2 == 1001
assert phi4 < Fraction(15, 8)    # Beats WH-MUB at alpha = 2
assert phi6 < Fraction(71, 64)   # Beats WH-MUB at alpha = 3
assert phi8 > Fraction(519, 512) # Crosses above WH-MUB at alpha = 4

n5_norm, n5_num4, n5_phi4 = n5_rupture_exact()
assert n5_norm == 254 and n5_num4 == 11097089024 and n5_phi4 < 3

assert char3_alltop_spectrum(3) == (1, 26, 702, 0) # Exact flat Z[zeta_9] spectrum for D=27
```

See [examples/quickstart_demo.py](examples/quickstart_demo.py) for a complete runnable script covering all five pillars.

### Polyglot Independent Engines

| Engine | Path | Role | Scope / Honest Epistemic Label |
|---|---|---|---|
| **Lean 4.35.0 (6 kernels)** | [`lean/`](lean/) | Machine-checked formal proofs (12 Palomar Comparator targets, 12 supporting `WeylMagic.Solution` theorems, arbitrary-bent bridge, 6 non-vacuity, 8 refutations; 39 audited decls) | `[LEAN-6K]` Zero-Mathlib deductive proof |
| **Rust (`#![forbid(unsafe_code)]`)** | [`rust/`](rust/) | Exact `i128` / $\mathbb{Z}[\zeta_8]$ / $\mathbb{Z}[\zeta_9]$ verifier (`n=1..4` char-3) | `[EXACT-COMP]` Independent exact arithmetic |
| **Zig (comptime)** | [`zig/`](zig/) | Zero-dep comptime FWHT + exact `i128` verifier (`0.14.1+` / `0.17.0` compatible) | `[EXACT-COMP]` Independent exact arithmetic |
| **ISO C11 + x86-64 NASM** | [`c/`](c/), [`asm/`](asm/) | `-Werror -Wconversion` C11 + dual Win64/ELF64 NASM FWHT-16/32, ASan/UBSan, 100k fuzz, CBMC harness | `[EXACT-COMP]` Independent exact arithmetic |
| **Python + `reference/oracle.py`** | [`src/`](src/), [`reference/`](reference/) | Exact `Fraction` / 50-digit `Decimal` oracle + textbook $O(D^3)$ reference oracle + 16 pytest tests (incl. 3 Hypothesis suites) + 9/9 true source mutation kills | `[EXACT-COMP]` Differential, property & mutation tests |
| **C++20 L-BFGS** | [`cpp/magic_search.cpp`](cpp/magic_search.cpp) | Multi-start Riemannian search (`64` deterministic QRNG starts/group) across all order-8 and order-16 abelian groups ($\alpha=2,3,4$) | `[NUMERICAL-APPROX]` Classical heuristic search |
| **QGTL C Bridge** | [`c/src/qgtl_bridge.c`](c/src/qgtl_bridge.c) | Richardson-extrapolated Fubini–Study QGT cross-check (`max_rel_err = 1.224e-8`) | `[NUMERICAL-APPROX]` **Classical** differential-geometry cross-check |
| **Moonlab WASM + QRNG Twin** | [`node/moonlab_crosscheck.cjs`](node/moonlab_crosscheck.cjs) | Classical CPU state-vector cross-check (`max_err = 1.33e-14`) + bit-exact `splitmix64`+`hadamard_mix` (`tsotchke/quantum_rng`) twin | `[NUMERICAL-APPROX]` **Classical** CPU simulation & deterministic PRNG |
| **Eshkol AD (companion spec)** | [`eshkol/magic_qgt_ad.esk`](eshkol/magic_qgt_ad.esk) | Source-level Eshkol AD companion specification mirroring `T4b` and `T5d` (**not compiled/executed in CI**; no Eshkol binary on runner) | Companion spec (derivatives verified in Lean/QGTL/Python) |

> **Honest Classical Cross-Check Disclosure:** `third_party/qgtl`, `third_party/moonlab`, and `c/src/qrng_stream.c` are deterministic **classical** CPU arithmetic, state-vector simulation, and deterministic integer-mixer cross-checks (`eshkol/magic_qgt_ad.esk` is a source-level specification not executed in CI). No quantum hardware or physical quantum entropy source was used in this repository.

---

## Documentation & Governance

- [docs/statement-fidelity.md](docs/statement-fidelity.md) — Line-by-line mapping of all 39 audited Lean declarations (12 Palomar Comparator targets vs. 12 supporting library theorems) & explicit paper bridges
- [CLAIMS.md](CLAIMS.md) — Complete falsifiable claim ledger (`T1a`–`T5d`, numerical findings, open questions, and "what would prove us wrong")
- [LIMITATIONS.md](LIMITATIONS.md) — Epistemic boundaries, scope restrictions, and real-vs-metaphor separations
- [REPLICATION.md](REPLICATION.md) — Step-by-step clean-room replication protocol and replication log (`B44: partial` until third-party human replication)
- [HARDENING_LOG.md](HARDENING_LOG.md) & [docs/reviews/2026-11-27-hostile-red-team-v1.1.0-audit.md](docs/reviews/2026-11-27-hostile-red-team-v1.1.0-audit.md) — Hostile three-cycle red-team hardening log across all 10 finding classes
- [docs/architecture.md](docs/architecture.md) & [docs/adr/](docs/adr/) — Architecture overview and ADRs
- [docs/benchmarks.md](docs/benchmarks.md), [docs/threat-model.md](docs/threat-model.md), [docs/operations.md](docs/operations.md), [docs/run-log.md](docs/run-log.md)
- [docs/faq.md](docs/faq.md) & [docs/glossary.md](docs/glossary.md)
- [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md), [CHANGELOG.md](CHANGELOG.md), [ERRATA.md](ERRATA.md), [ROADMAP.md](ROADMAP.md), [UPGRADING.md](UPGRADING.md)

## Provenance & Citation

Cryptographic digests of all Lean sources, frozen JSON datasets, axiom logs, PDF, and arXiv tarball are pinned in [MANIFEST.sha256](MANIFEST.sha256) and [data/MANIFEST.sha256](data/MANIFEST.sha256), independently timestamped via RFC 3161 DigiCert (`MANIFEST.sha256.tsr`) and Bitcoin OpenTimestamps (`MANIFEST.sha256.ots`), archived on Software Heritage (`swh:1:snp:955c878bdc1ebd454f0846dc7fac1938c244e3dc`), and attested via GitHub SLSA Build Provenance on push.

See [CITATION.cff](CITATION.cff) for machine-readable citation metadata.

## Licensing

Dual-licensed under REUSE 3.3 ([REUSE.toml](REUSE.toml)):
- **Code** (Lean, Rust, Zig, C11, C++20, NASM, Python, Node, Eshkol, build scripts): [Apache-2.0](LICENSE) (with verbatim MIT upstream blocks in `third_party/` and `c/src/qrng_stream.c`)
- **Paper, Documentation, Data, Figures, and Site**: [CC-BY-4.0](LICENSE-DOCS)
