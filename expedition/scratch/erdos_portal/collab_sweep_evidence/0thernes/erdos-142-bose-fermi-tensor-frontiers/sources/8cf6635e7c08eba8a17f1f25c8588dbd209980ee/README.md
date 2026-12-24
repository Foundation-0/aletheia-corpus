# Bose–Fermi–Gentile Spectral Windows, Composite-Torsion Second-Order Widths, and Scored-Exterior Rigidity for Progression-Free Sets (Erdős Problem #142)

> **Correction · 17 December 2026.** The full progression tensor can have extra solutions with equal endpoints. The universal slice-rank claim in Pillar 3 of the original edition is false. [Correction and proof](errata/doubling/Correction.pdf) · [Lean counterexamples](errata/doubling/Torsion.lean) · [Reproduction and scope](errata/doubling/README.md). The v1.0.0 manuscript, source and distribution files remain available as historical artifacts.

**Author:** Alexander Stephen Donahue ([ORCID: 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))  
**Affiliation:** Independent Researcher, Spokane, Washington, USA  
**Contact:** `0_0@0thernes.art` · [https://github.com/0thernes](https://github.com/0thernes)  
**Zenodo Preprint DOI (`v1.0.0`):** [`10.5281/zenodo.25295448`](https://doi.org/10.5281/zenodo.25295448) ([Record](https://zenodo.org/records/25295448) · Concept DOI [`10.5281/zenodo.25295447`](https://doi.org/10.5281/zenodo.25295447))  
**Software Heritage SWHID:** [`swh:1:snp:f37446d449eebc7e7e230db39c0647317db27f62`](https://archive.softwareheritage.org/api/1/snapshot/f37446d449eebc7e7e230db39c0647317db27f62/)  
**Status:** Unrefereed research preprint (not peer reviewed). Erdős Problem #142 remains open.

## Five research directions and their proof status

1. **Pillar 1 — $p$-Sieved Bose–Fermi–Gentile Spectral Window Duality (`BoseFermiGentile.lean`):**
   - Exact algebraic identities $(1-x)P_p(x) = 1 - x^p$, Fermi factorization $P_{2k}(x) = (1+x)P_k(x^2)$, exact rational Fermi–Bose sieve $\frac{1}{e-1} - \frac{2}{e^2-1} = \frac{1}{e+1}$, and universal Gentile occupancy law $(1-x)^2 M_p(x) = x(1-x^p) - p x^p(1-x)$.
   - Unifies OpenAI `[AT]` Thm B.1 (Fermi–Dirac, $p=2$), OpenAI `[SAC]` §7.6 (Bose–Einstein, $p \to \infty$), and Ellenberg–Gijswijt cap sets over $\mathbb{F}_p^n$ via Frobenius-period Bose windows $\Phi_1^{(p)}(z) = \int_z^{pz} \frac{du}{e^u - 1}$.
   - Exact Padé-$[2/2]$ Taylor positivity theorem $c(n) = (n-3)(n-4) \ge 2$ ($\forall n \ge 5$) proving $w_* > 2$, strict monotone decay $\Gamma_p/p \downarrow \alpha_{\mathrm{BCC}} \approx 0.8414343723$, and zero-float rational cubic ceilings for 11 primes $p \le 31$.
2. **Pillar 2 — Unified Composite-Torsion Cut Ranks for Stage-1 ($D=1$) & Stage-2 ($D=2$) Progression Codes (`CompositeTorsionWidth.lean`):**
   - Unified no-case-split cut-rank law $r_{T_{C_{k,1}(m)}}(S) = m^2 / (\gcd(m, g_1(S))\gcd(m, g_1(S^c)))$ and exact Stage-2 quadratic progression SNF projection law $|\pi_S C_{k,2}(m)| = m^3 / (\gcd(m, d_2(S))\gcd(m, g_2(S)/d_2(S)))$, plus universal modular kernel criterion $m \mid \delta \cdot \mathrm{gap} \iff (m/\gcd(m,\mathrm{gap})) \mid \delta$.
   - Regular $k$-gon second-order multiplier ladder $(\Delta_1(k)+\Delta_2(k))/\Delta_1(k) = 2\cos(\pi/k)$ ($1, \sqrt{2}, \varphi, \sqrt{3}, \dots \to 2$), exact $k=3$ midpoint detour-gain defect, and exact $k=4$ unit-square parity-permutation drop $2(\sqrt{2}-1)\log_2\gcd(m,2)$.
3. **Pillar 3 — Equation tensors and scored exterior powers**
   - The deletion estimate for the full tensor requires injective doubling on the chosen set. The sparse branch agrees with the scalar comparison at $M=0$.
   - For arbitrary abelian groups, let $T$ count ordered distinct pairs with equal doubles. The [corrected argument](errata/doubling/Correction.tex) gives $N^2/(N+T+M)\leq\operatorname{sr}(X_A)$, strictly for $M>0$. The graph proof is in the paper. Lean checks three counterexamples and the original scalar lemmas.
   - Vandermonde–Behrend extremal tension on scored exterior powers (`[AT]` Thm B.1) and explicit Problem 12.4 rank-1 exponential $3$-tensor identity.
4. **Pillar 4 — Fontaine First-Order Jets & Sharp Primorial Step-Divisibility for $r$-Full $k$-APs (`PrimorialJetObstructions.lean`):**
   - Constructive dual-number jet ring $\mathbb{Z}[\xi]/(\xi^2)$, exact Fontaine power-lift derivative $\tilde{p}^m\tilde{u} = p^m u + \xi(mp^{m-1}u + p^m\partial u)$, and exact $p$-adic valuation order-separation.
   - **Universal Primorial Step-Divisibility Theorem:** Every $k$-AP of $r$-full integers ($r \ge 2$, $k \ge 2p$) satisfies $p \mid d$, hence $\prod_{p \le \lfloor k/2 \rfloor} p \mid d$ ($2 \mid d$ for $k \ge 4$, $6 \mid d$ for $k \ge 6$, $30 \mid d$ for $k \ge 10$, $210 \mid d$ for $k \ge 14$).
   - **Exact Sharpness Witness:** $(1, 6084, 12167) = (1^2, 78^2, 23^3)$ is a primitive ($\gcd(1, 6083)=1$) odd-step powerful $3$-AP ($d = 6083$), formally refuting $2 \mid d$ at $k = 3$; plus exact integer bracket $513167/10^7 < 1 - 3/\sqrt{10} < 513168/10^7$ bridging OpenAI `[EMW]` Theorem 1.1.
5. **Pillar 5 — Universal Palindromic Even-Degree Barrier (`PalindromicDegreeBarrier.lean`):**
   - Proves $\Delta^{2m+1} f(0) = 0$ for every palindromic sequence of length $2m+2$, yielding unconditionally $r_{D+2, D}(H) = 1$ for every even $D \ge 2$ and every $H \ge 1$ — establishing that the terminal Rankin exponent $\gamma = 1$ at $(k, D) \in \{(4,2),(6,4),(10,8),(18,16),\dots\}$ cannot be improved by any set construction.

## Verification Summary

| Layer | Command / Tool | Outcome |
|---|---|---|
| Lean 4.35.0 Build | `cd lean && lake build` | **PASS** (20/20 jobs, 0 warnings, zero Mathlib) |
| Strict Axiom Audit | `lake env lean -DwarningAsError=true VerifyAxioms.lean` | **PASS** (38 decls, standard axioms only) |
| Lean Checker Modes (3) | `lean`, `leanchecker --fresh` (42.7s), `leanchecker-paranoid --fresh` (53.2s) | **3/3 PASS** |
| Independent Export Kernels (3) | `con-leche` (6.5s), `con-ron` (3.1s), Rust `nanoda_bin` (5.5s, 3,249 decls) | **3/3 PASS** |
| Live Tamper Test | `sorry` injection under `-DwarningAsError=true` | **REJECTED** (`rc=1`, 0.74s) |
| Primary Zero-Float Verifier | `python verify.py --controls` | **PASS** (0.07s; 1,804 $D=1$ & 694 $D=2$ cuts; 6/6 rejected) |
| Blind Zero-`math` Verifier | `python verify_independent.py --controls` | **PASS** (0.03s; 452 $D=1$ & 278 $D=2$ kernel cuts; 6/6 rejected) |

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`, `paper/figures/` — 10-page AMS-LaTeX preprint (0 warnings, 0 overfull hboxes) & 300-DPI figures.
- `dist/Donahue_2026_bose_fermi_tensor_frontiers.pdf`, `dist/arxiv_submission.tar.gz` — Frozen PDF and clean-room arXiv source tarball.
- `lean/` — Standalone zero-Mathlib Lean 4.35.0 library (`RatMath`, `BoseFermiGentile`, `CompositeTorsionWidth`, `CorrelationExteriorRigidity`, `PrimorialJetObstructions`, `PalindromicDegreeBarrier`, `Challenge`, `Solution`, `PalomarChallenge`, `PalomarSolution`, `NonVacuity`, `AdversarialTests`, `VerifyAxioms`, `comparator.json`, `run_multi_kernel_audit.py`, `MULTI_KERNEL_AUDIT.json`).
- `witness_bose_fermi_atg.json`, `verify.py`, `verify_independent.py` — Exact witness JSON and dual pure-stdlib zero-float verifiers.
- `CLAIMS.md`, `LIMITATIONS.md`, `STATEMENT_FIDELITY.md`, `REPLICATION.md`, `VERIFICATION_RECEIPT.txt`, `CHECKSUMS.sha256`, `formalization.yaml`, `CITATION.cff`, `repo.yaml`.

## License

Code and Lean 4 formalization: Apache-2.0 (`LICENSE`). Manuscript and documentation: CC-BY-4.0 (`LICENSE-DOCS`).
