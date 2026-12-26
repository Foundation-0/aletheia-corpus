Repeated-Root Vandermonde–Cyclotomic Towers, First Tier-6 Lower Bounds (33 <= k <= 64), and Euclidean Spectral-Width Barriers for Erdős Problem #142

[![Verify Vandermonde-Cyclotomic & ATG Barriers](https://github.com/0thernes/erdos-142-vandermonde-cyclotomic-and-atg-barriers/actions/workflows/verify.yml/badge.svg)](https://github.com/0thernes/erdos-142-vandermonde-cyclotomic-and-atg-barriers/actions/workflows/verify.yml)
![repostatus](https://img.shields.io/badge/status-active-brightgreen)
![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20zero--Mathlib-blue)
![License](https://img.shields.io/badge/license-Apache--2.0%20%2F%20CC--BY--4.0-lightgrey)

**status:** Active preprint (`v1.0.2`, 2026-12-16) — **Not externally peer reviewed.** Erdős Problem #142 remains **OPEN worldwide**.  
**Author:** Alexander Stephen Donahue (`0thernes`) · Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Email:** `0_0@0thernes.art`  
**Repository:** `https://github.com/0thernes/erdos-142-vandermonde-cyclotomic-and-atg-barriers`

---

## Executive Summary

This self-contained, zero-Mathlib Lean 4.35.0 formalization and AMS-LaTeX preprint establishes **six interconnected results** across the constructive lower-bound frontier and the arithmetic tensor geometry (ATG) spectral-barrier frontier of Erdős Problem #142 ($r_k(N)$, the largest subset of $\{1,\dots,N\}$ with no nontrivial $k$-term arithmetic progression):

1. **Repeated-Root Cyclotomic Lifting & Constructive Vandermonde–Hadamard Tower:** Extends periodic polynomial lifts from simple cyclotomic factors to arbitrary repeated roots $M(z) = \prod_{q \ge 2}\Phi_q(z)^{b_q}$ with companion-matrix integrality $M_* \mid M(1)^{D+1}$, proves that pure $(z+1)^{\lfloor D/3\rfloor}(z-1)^{D+1}$ beats O'Bryant's $2^{-D}$ exponentially at $(\sqrt{3})^{-D}$ ($9.435\times$ at $D=16, b=6$; $98.007\times$ at $D=32, b=11$), and introduces the Vandermonde–Hadamard tower $F_m(z) = \prod_{q=1}^{m-1}(1-z^q)^{m-q}$ ($|F_m(e^{i\theta})| \le m^{m/2}$, $L(F_3..F_9) = 3, 12, 54, 188, 1108, 3986, 21908$) yielding an elementary, fully explicit constructive proof of $C_k = O(k^{2/5}(\log k)^2)$ (strictly beating O'Bryant's $O(k^{1/2}\log k)$; note `ZachL111`'s unformalized, non-explicit polylogarithmic claim, if correct, is asymptotically stronger).
2. **One-Polynomial Non-Unimodular Peeling & Higher-Power Slicing:** Replaces finite-orbit enumeration and unimodular resultant assumptions with single coprime multipliers $H(z)$ ($\gcd_{\mathbb{Q}[z]}(H,\Phi_q)=1$), certifying:
   - $\rho_8 \ge 1/34$ for $k \ge 46$ ($7.529\times$ O'Bryant; $3$ single polynomials),
   - $\rho_8 \ge 1/26$ for $k \ge 49$ ($9.846\times$ O'Bryant; $3$ single polynomials + $25$ duals sliced by $(z-1)^9(z+1)^2\Phi_3^2$), and
   - **Exact period-3 ceiling $\rho_{16} \ge 1/6561$ for $k \ge 50$** ($9.989\times$ O'Bryant; $3$ single polynomials + **$1$ universal shift-invariant dual $H_{16}(z)$** of degree $26$, support width $47 \le 48$, sliced by $(z-1)^{17}(z+1)^3$ with $L=9{,}622 < 2\cdot 6561$).
3. **First Complete Sharpened Tier-6 Table ($33 \le k \le 64$, $n=6$):** Combined with exact $\Delta^{33}$ ray-distinctness verification across $189{,}847$ rays ($k \in \{37,38,39,40\}$), yields sharpened Rankin–O'Bryant lower-bound constants $C_k$ strictly beating O'Bryant's $33.941125$ at **all 32 lengths**:
   - $C_{33..36} < 21.090997$ ($-37.86\%$)
   - $C_{37..38} < 20.191938$ ($-40.51\%$)
   - $C_{39..42} < 20.010802$ ($-41.04\%$)
   - $C_{43..44} < 19.975909$ ($-41.15\%$)
   - $C_{45} < 19.429800$ ($-42.75\%$)
   - $C_{46..48} < 18.730040$ ($-44.82\%$)
   - $C_{49} < 18.286901$ ($-46.12\%$)
   - $C_{50..52} < 17.591584$ ($-48.17\%$)
   - $C_{53..56} < 17.249620$ ($-49.18\%$)
   - $C_{57..63} < 16.932148$ ($-50.11\%$)
   - **$C_{64} < 16.139458$ ($-52.45\%$)**
4. **ATG Rankin-Code Gaussian Spectral Width & Exact $k \ge 4$ Euclidean No-Go Wall:** Evaluates the Gaussian spectral width $H(T_{C_{k,D,M}}; x) = \bigl(\sum_{m=1}^{\min(D+1,k-D-1)}\Delta_{(m)}(x)\bigr)\lg M$, proves Reed–Solomon duality $D \leftrightarrow k-2-D$, the Universal Pairwise-Distance / Order-Statistic Identity $\sum_{i<j}\|x_i-x_j\|_2 = \sum_{m=1}^{\lfloor k/2\rfloor}(k+1-2m)\Delta_{(m)}(x)$, exact planar convex quadrilateral ($e+f$) and pentagon ($\tfrac{1}{2}D_{\mathrm{pent}}$) laws, and the sharp $k \ge 4$ Euclidean no-go wall $\max(M_1,M_2,M_3) \ge \Delta_{(1)}+\tfrac{1}{3}\Delta_{(2)}$ showing $H(T_{C_{k,1,M}}) > H(D_{[k]}(M))$.
5. **Universal Quadratic $k$-AP Telescope, Two-Phase Circuit Detour, & Noisy Cap-Set Rigidity:** Generalizes the `[AT]` §17 quadratic identity to arbitrary $k \ge 3$ (vanishing iff $a$ is a $k$-AP), proves exact two-phase detour coordinates $h(1/3)=1/2$, $h(2/3)=1/8$ (reset slope $9/16$), and establishes noisy cap-set correlation-to-slice-rank rigidity $27\,\mathrm{sr}(X)^2 \ge \gamma^6 |A|$.
6. **`[SAC]` Scale-Window Enclosure, Two-Leaf $T/3$ Conservation, & Constructive Weak Nullstellensatz:** Proves $I(2,8)=\ln 4 - 3/4 \in (63629/100000, 63630/100000)$, two-leaf $T/3$ conservation, and a universal constructive Weak Nullstellensatz Bézout certificate for any finite 3-AP-free set (verified across all 77 monomials in $\mathbb{Q}[x,y,t]$ on the Stanley set $A=\{0,1,3,4\}$).

---

## Verification Ledger

| Verification Layer | Tool / Checker | Scope & Result | Runtime Environment |
| :--- | :--- | :--- | :--- |
| Primary Zero-Float Verifier | `verify.py --controls` (Python 3 stdlib `Fraction`) | All 6 pillars, 189,847 $\Delta^{33}$ rays, 32 Tier-6 bounds, 408 Rankin cuts, **6/6 negative controls rejected** | Local + Ubuntu CI |
| Blind Independent Verifier | `verify_independent.py --controls` (zero shared code) | Independent algorithms (Möbius cyclotomics, repeated-squaring $\lg$, 33-fold diff, Mercator $\ln 4$, 77-monomial Nullstellensatz), **6/6 controls rejected** | Local + Ubuntu CI |
| Lean 4 Kernel Build | `lean` (`lake build`, Lean 4.35.0, zero Mathlib) | 19 build jobs, `autoImplicit = false`, 0 warnings, 0 `sorry` | Local + Ubuntu CI |
| Strict Axiom Audit | `lake env lean -DwarningAsError=true VerifyAxioms.lean` | 39 declarations audited; strictly within `[propext, Classical.choice, Quot.sound]` (7+ targets zero-axiom `[]`) | Local + Ubuntu CI |
| Independent Checkers (Local) | `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron`, Rust `nanoda_bin` (2,382 decls) + live `sorry` tamper | All **PASS** (recorded in `lean/MULTI_KERNEL_AUDIT.json`; `lean4lean` skipped due to Lean 4.35 `module` header support) | Local audit |
| Pytest Suite & Checksums | `pytest -q tests/` & `sha256sum -c CHECKSUMS.sha256` | All negative/adversarial/witness checks pass; 28/28 SHA-256 digests match | Local + Ubuntu CI |
| AMS-LaTeX Preprint | `tectonic -X compile main.tex` (clean-room tarball) | **PASS** (10 pages, `941,508` bytes, **0 warnings, 0 bad boxes**) | Clean-room rebuild |

---

## Repository Map

- [`dist/Donahue_2026_Vandermonde_Cyclotomic_ATG_Barriers.pdf`](dist/Donahue_2026_Vandermonde_Cyclotomic_ATG_Barriers.pdf) — Frozen 10-page AMS-LaTeX white paper (300-DPI figures, visually inspected page-by-page).
- [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz) — Clean-room arXiv source bundle (`main.tex` + 3 PNG figures; verified by clean-room Tectonic rebuild).
- [`paper/main.tex`](paper/main.tex) & [`paper/make_figures.py`](paper/make_figures.py) — LaTeX source and reproducible figure script.
- [`witness_vandermonde_atg.json`](witness_vandermonde_atg.json) — Exact rational/integer witness artifact (`42,695` bytes).
- [`verify.py`](verify.py) & [`verify_independent.py`](verify_independent.py) — Dual zero-shared-code, zero-float pure-stdlib Python `Fraction` verifiers (`12/12` negative controls).
- [`tests/test_suite.py`](tests/test_suite.py) — Pytest & Hypothesis witness/control verification suite.
- [`lean/`](lean/) — Zero-Mathlib Lean 4.35.0 formalization (`Challenge.lean`, `Solution.lean`, `PalomarChallenge.lean`, `PalomarSolution.lean`, `VerifyAxioms.lean`, `NonVacuity.lean`, `AdversarialTests.lean`, `comparator.json`, `MULTI_KERNEL_AUDIT.json`, and 5 `VandermondeATG/*.lean` modules).
- [`CLAIMS.md`](CLAIMS.md), [`LIMITATIONS.md`](LIMITATIONS.md), [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md), [`REPLICATION.md`](REPLICATION.md), [`VERIFICATION_RECEIPT.txt`](VERIFICATION_RECEIPT.txt), [`CHECKSUMS.sha256`](CHECKSUMS.sha256), [`docs/`](docs/).

---

## Quickstart

```bash
# 1. Dual independent zero-float Python verifiers (12/12 controls)
python3 verify.py --controls
python3 verify_independent.py --controls

# 2. Zero-Mathlib Lean 4.35.0 build & strict axiom audit
cd lean
lake build
lake env lean -DwarningAsError=true VerifyAxioms.lean
cd ..

# 3. Verify cryptographic hashes & pytest suite
sha256sum -c CHECKSUMS.sha256
python3 -m pytest -v tests/
```

---

## Usage Examples

- **Run witness validation directly:** `python3 verify.py --controls` and `python3 verify_independent.py --controls`.
- **Inspect individual Lean targets & axiom footprints:** `cd lean && lake env lean -DwarningAsError=true VerifyAxioms.lean`.
- **Execute one-word task runner targets (`justfile`):** `just reproduce`, `just test`, `just lean`, `just verify`, `just lint`.
- **Rebuild PDF cleanly from tarball:** `mkdir -p /tmp/arxiv && tar -xzf dist/arxiv_submission.tar.gz -C /tmp/arxiv && cd /tmp/arxiv && tectonic -X compile main.tex`.

---

## AI-Assistance Disclosure & License

This work was conceived, directed, curated, and independently verified by **Alexander Stephen Donahue** with AI assistance (large language models used for exploratory algebraic search, LP/certificate synthesis, Lean 4 proof engineering, and LaTeX typesetting). Every mathematical statement, Lean 4 proof, and numerical witness has been machine-checked across six ABI-compatible Lean 4.35.0 checkers locally and dual independent zero-float Python verifiers.

- Code and Lean 4 formalization: **Apache License 2.0** (`LICENSE`).
- Preprint prose, PDF, and figures: **CC-BY-4.0** (`LICENSE-DOCS`).
