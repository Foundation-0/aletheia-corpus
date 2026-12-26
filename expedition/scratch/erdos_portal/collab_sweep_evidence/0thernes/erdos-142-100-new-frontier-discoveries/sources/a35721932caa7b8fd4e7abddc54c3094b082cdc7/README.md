# Erdős Problem #142 — 100 New Machine-Checked Frontier Discoveries & Sharper A01–A05 Bounds

> **Status:** Preprint (not peer reviewed) · **Erdős Problem #142 remains OPEN** for all $k \ge 3$ · Version `1.0.0` (December 15, 2026)  
> **Author:** Alexander Stephen Donahue · Independent Researcher, Spokane, Washington, USA · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art`

---

## Executive Summary

This repository presents a **zero-Mathlib, 100% choice-free Lean 4.35.0** formalization of **100 brand-new, zero-overlap frontier theorems (`N001`–`N100`)** spanning ten mathematical pillars for Erdős Problem #142 ($r_k(N)$ across $k=3$, $k=4$, and $k\ge 5$), accompanied by **20 constructive non-vacuity witnesses (`nv01`–`nv20`)** and **15 formal adversarial sharpness/counterexample proofs (`at01`–`at15`)** — **135 audited Lean declarations in total**.

We publish **two zero-warning AMS-LaTeX manuscripts** (with clean-room verified arXiv tarballs):
1. **Focused Companion Paper — Winning Fronts `A01`–`A05` & Sharper Bounds (`k=3, k=4, k≥5`):**  
   `dist/Donahue_2026_Erdos142_A01_A05_Winning_Fronts_Bounds.pdf` (8 pages) · `dist/arxiv_a01_a05_submission.tar.gz`
2. **Complete 100-Discovery Compendium Monograph (`N001`–`N100`):**  
   `dist/Donahue_2026_Erdos142_100_New_Frontier_Discoveries.pdf` (9 pages) · `dist/arxiv_100_discoveries_submission.tar.gz`

**Honest Status:** Erdős Problem #142 remains **OPEN** as of December 2026 (current upper frontier: Raghavan March 2026 `arXiv:2603.27045` $N\exp(-c(\log N)^{1/6})$ for $k=3$, Green–Tao 2017 $N(\log N)^{-c}$ for $k=4$, Leng–Sah–Sawhney 2024 $N\exp(-(\log\log N)^{c_k})$ for $k\ge 5$). No theorem here claims an asymptotic resolution of Problem #142.

---

## Ten Mathematical Pillars (`N001`–`N100`)

| Pillar | Range | Lean Module | Highlights |
|---|---|---|---|
| **Pillar 1** | `N001`–`N010` | `Part01_SiftingIterationBounds.lean` | Raghavan March 2026 $q=5$ sifting wall ($T^6 < 6\sum t^5$), exact Faulhaber-5, balanced $3$-AP identity $N^3 T_3(A) = N^2|A|^3 + S_3(f_A)$ |
| **Pillar 2** | `N011`–`N020` | `Part02_HigherOrderGowersK4K5.lean` | Cubic phase $\mathbb{F}_2^{3n}$ separation ($\|f_n\|_{U^3}^8=(11/32)^n$ vs $\|f_n\|_{U^4}^{16}=1$), exact constant-$1$ $5$-AP GVN ($S_5^{16} \le N^{27}M^{64}U^4$) |
| **Pillar 3** | `N021`–`N030` | `Part03_AbelReciprocalThresholds.lean` | Exact Green–Tao $k=4$ divergence barrier, sharp cutoffs $(m+1)^2 < 2^m$ ($m\ge 6$) & $T^9 < 2^T$ ($T\ge 52$) |
| **Pillar 4** | `N031`–`N040` | `Part04_SharperLowerBoundsK3.lean` | $8\times$ centered zero-sum hyperplane Behrend compression, tight gluing $r_3((3^m+1)/2) \ge 2^m$, exact $L^4$ shell identity |
| **Pillar 5** | `N041`–`N050` | `Part05_SharperLowerBoundsK4K5.lean` | Universal all-$k$ tight tensor product & step-trap gluing $r_k(((2k-3)^m+1)/2)\ge (k-1)^m$, sharp $k=4$ width-4 & $k\ge 5$ width-$2m^2$ hyperplane annuli, Rankin $24\sum v_i^4$ |
| **Pillar 6** | `N051`–`N060` | `Part06_SharperUpperBoundsK3K4K5.lean` | Kernel-certified finite ceilings beating LP1 & Lasserre-2: $r_3(19)\le 8$ ($8/19$), $r_4(14)\le 9$ & $r_4(16)\le 10$ ($5/8$), $r_5(22)\le 16$ ($8/11$); Hoffman & Varnavides |
| **Pillar 7** | `N061`–`N070` | `Part07_AdditiveEnergySumsetsPFR.lean` | Choice-free Ruzsa triangle inequality, $E_+=E_-$, off-zero diff floor, $E_3$, cross-energy CS, Rényi-2 projection, degree-4 uncertainty |
| **Pillar 8** | `N071`–`N080` | `Part08_FiniteFieldsPolynomialsTensors.lean` | Fermat $3$-AP/$4$-AP indicators, exact Ellenberg–Gijswijt trinomial symmetry & breakthrough ($3M_3(4)=45<81$), fraction-free Gaussian rank, $p$-adic ultrametric, Bruhat–Tits, symplectic $W(2n-1,q)$ ovoid |
| **Pillar 9** | `N081`–`N090` | `Part09_PolynomialCornersSarkozy.lean` | Sárközy $C_5$ $2/5$ ceiling + QR-mod-5 exact sharpness at $N=25$ (broken at $26$), Ajtai–Szemerédi corners & $(k-1)$-simplex lift, $\mathrm{Aff}(\mathbb{Z}/N\mathbb{Z})$ invariance, maximality of base-$p$ omitted-digit sets |
| **Pillar 10** | `N091`–`N100` | `Part10_StructuralBarriersTransferenceMaster.lean` | Constructive probabilistic alteration, $2(k-1)E_k \le N^2$, $2^{|A|}$ containers, $\tau_k+r_k=N$, fractional $\tau^*=p/k$, Lasserre-2 gap, $W(3,2)\le 19$, CRT cyclic product, $\nu \le \tau$, `N100` master synthesis |

---

## Independent Multi-Kernel Verification (5/5 ABI-Compatible Kernels + 4/4 Tamper Gate)

Every single declaration across `Solution` (100), `NonVacuity` (20), and `AdversarialTests` (15) compiles under `lake build --wfail` with **zero Mathlib**, **zero warnings**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`**, and **zero `Classical.choice`** (`axioms ⊆ [propext, Quot.sound]`).

| Independent Kernel / Gate | `Solution` (100) | `NonVacuity` (20) | `AdversarialTests` (15) | Notes |
|---|---|---|---|---|
| `lean` (`lake build --wfail`) | **PASS** (0.33s) | **PASS** | **PASS** | Official C++ kernel, 0 errors, 0 warnings |
| `leanchecker-paranoid --fresh` | **PASS** (135.99s) | **PASS** (181.93s) | **PASS** (158.45s) | Strict fresh full-environment re-checker |
| `con-leche` (on `leanexport`) | **PASS** (10.25s) | **PASS** (6.52s) | **PASS** (6.40s) | Independent external kernel (31.2 MB + 15.8 MB + 6.0 MB exports) |
| `con-ron` (on `leanexport`) | **PASS** (5.63s) | **PASS** (2.89s) | **PASS** (3.59s) | Independent external kernel |
| `nanoda_bin` (Rust, 0-choice) | **PASS** (26.15s) | **PASS** (8.21s) | **PASS** (4.05s) | Hard-error mode: `permitted_axioms = ["propext", "Quot.sound"]` ONLY |
| `lean4lean --fresh` (local binary) | ABI mismatch | ABI mismatch | ABI mismatch | Local binary embeds nightly-2026-09-06 vs release v4.35.0 (R7 documented) |
| **Live Negative Tamper Gate** | **4/4 REJECTED** | — | — | Rejects `sorry`, custom `axiom`, `native_decide`, statement drift |
| **Exact Python Oracle & `pytest`** | **100/100 + 13/13 PASS** | — | — | Exact integer/rational arithmetic (`scripts/verify_all_100.py`, `tests/`) |

### Verbatim Axiom Audit Summary (`data/verify_axioms_output.txt`)

- **Total audited declarations:** `135` (`Solution.N001`–`Solution.N100`, `NonVacuity.nv01`–`nv20`, `AdversarialTests.at01`–`at15`)
- **`Classical.choice` occurrences:** `0 / 135`
- **`sorryAx` occurrences:** `0 / 135`
- **`Lean.ofReduceBool` / `native_decide` occurrences:** `0 / 135`
- **Axiom-free adversarial theorems (`does not depend on any axioms`):** `9` (`at01, at02, at04, at05, at07, at08, at09, at11, at15`)
- **All remaining 126 declarations:** strictly `⊆ [propext, Quot.sound]` (see full verbatim 135-line capture in `data/verify_axioms_output.txt`).

---

## Quick Verification

```bash
# 1. Build zero-Mathlib Lean 4.35.0 formalization with --wfail (0 warnings, 0 sorry)
cd lean && lake build --wfail && lake env lean VerifyAxioms.lean

# 2. Run independent exact-arithmetic 100-discovery oracle, 4/4 tamper gate, and pytest suite
cd ..
python scripts/verify_all_100.py
python scripts/test_tamper.py
python -m pytest tests/test_100_discoveries.py -v
```

See `REPLICATION.md` for full reproduction instructions, `CLAIMS.md` for claim-by-claim falsifiability, `STATEMENT_FIDELITY.md` for formal-to-informal audit, and `LIMITATIONS.md` for the complete Build Standard v1.2.0 R7 10-class diagnosis.

## Licenses

- Code, Lean 4 formalizations, and Python scripts: **Apache License 2.0** (`LICENSE`).
- Manuscripts, figures, and documentation: **Creative Commons Attribution 4.0 International (CC-BY-4.0)** (`LICENSE-DOCS`).

---

## Archival & Palomar Registry Provenance (`v1.1.0`)

- **Zenodo Archival DOI (`v1.1.0`):** [`10.5281/zenodo.25266879`](https://doi.org/10.5281/zenodo.25266879)

- **Software Heritage Snapshot SWHID (`v1.0.0`):** `swh:1:snp:056fea5be44150d31afdced7310c9ec0932816ab` ([browse archive](https://archive.softwareheritage.org/swh:1:snp:056fea5be44150d31afdced7310c9ec0932816ab/))
- **Palomar Registry Readiness:** All `.lean` files use Lean 4.35 `module` headers; standalone zero-import `lean/PalomarChallenge.lean` paired with choice-free `lean/PalomarSolution.lean` passes `lake comparator --config lean/comparator.json` strictly within `["propext", "Quot.sound"]`, and `formalization.yaml` validates against Palomar `v0.4` schema.
