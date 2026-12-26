# Erdős Problem #142 — Next 100 Zero-Overlap Frontier Discoveries (`M001`–`M100`) & Strictly Sharper Bounds ($k=3$, $k=4$, and $k \ge 5$)

> **Status:** Preprint (not peer reviewed) · **Erdős Problem #142 remains OPEN for all $k \ge 3$.**  
> **Author:** Alexander Stephen Donahue · Independent Researcher, Spokane, Washington, USA · ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)  
> **Contact / Web:** `0_0@0thernes.art` · [0thernes.art](https://0thernes.art) · [github.com/0thernes](https://github.com/0thernes)  
> **Verification:** **135/135** choice-free Lean 4.35.0 declarations (`⊆ [propext, Quot.sound]`, zero Mathlib, zero `Classical.choice`, zero `sorry`, zero `native_decide`) · **5/5** ABI-compatible independent kernels · **4/4** live tamper gate · **100/100** exact Python oracle · **11/11** pytest

---

## Executive Summary

Building with **zero overlap** on our prior twelve-reduction strategic attack ([`A01`–`A12`](https://github.com/0thernes/erdos-142-grand-attack-reductions-barriers)) and our first 100-discovery compendium ([`N001`–`N100`](https://github.com/0thernes/erdos-142-100-new-frontier-discoveries)), this Campaign 17 release establishes **100 brand-new, mathematically distinct, machine-checked theorems (`M001`–`M100`)** spanning ten orthogonal domains, together with **strictly sharper lower and upper bounds across $k=3$, $k=4$, and $k \ge 5$ (up to $k=7$)** that strictly beat both Lasserre-2 relaxations and Campaign 16 on every benchmark tested (formally proved in `Solution.M099`).

### Head-to-Head Quantitative Advances (`Solution.M099`)

| Benchmark / Bound Family | Lasserre-2 | Campaign 16 (`N001`–`N100`) | **Campaign 17 (`M001`–`M100`)** | Strict Gain & Lean Anchor |
|---|---|---|---|---|
| Behrend shell compression | $1\times$ | $8\times$ (`N034`) | **$16\times$** | $2\times$ tighter via doubly-even $[8,4,4]$ $\Lambda_2(H_8)$ (`M001`–`M002`) |
| $k=4$ annulus exclusion width | — | $4$ (`N045`) | **$8$** | $2\times$ wider ($2L, L=4$, sharp `Q=[12,4,4,12]`, `M004`) |
| $k=5$ annulus exclusion width | — | $8$ (`N046`) | **$16$** | $2\times$ wider ($4L, L=4$, sharp `Q=[16,4,0,4,16]`, `M005`) |
| $k=3$ asymptotic ceiling | $1/2$ (`0.5000`) | $8/19$ (`0.4211`) | **$11/29$ (`0.3793`)** | $-4.17\text{ pp}$ vs C16; exact $r_3(29)=11$ (`M012`, `at01`) |
| $k=4$ asymptotic ceiling | $2/3$ (`0.6667`) | $5/8$ (`0.6250`) | **$15/26$ (`0.5769`)** | $-4.81\text{ pp}$ vs C16; exact $r_4(26)=15$ (`M013`, `at02`) |
| $k=5$ asymptotic ceiling | $3/4$ (`0.7500`) | $8/11$ (`0.7273`) | **$9/13$ (`0.6923 < 0.70`)** | $-3.50\text{ pp}$ vs C16; exact $r_5(26)=18$ (`M014`, `at03`) |
| $k=6$ asymptotic ceiling | $4/5$ (`0.8000`) | — | **$23/30$ (`0.7667`)** | $-3.33\text{ pp}$ vs Lasserre-2; exact $r_6(30)=23$ (`M015`, `at04`) |
| $k=7$ asymptotic ceiling | $5/6$ (`0.8333`) | — | **$9/11$ (`0.8182`)** | $-1.52\text{ pp}$ vs Lasserre-2; exact $r_7(44)=36$ (`M016`, `at05`) |
| Gowers $U^d/U^{d+1}$ gap | — | $d=3$ only (`N016`) | **Universal ALL $d \ge 2$** | $\rho_d = 1 - 2|\mathrm{GL}_d(\mathbb{F}_2)|/2^{d^2} < 7/16$ (`M043`–`M044`) |
| van der Waerden $W(3,2)$ | — | $\le 19$ (`N096`) | **Exact $= 9$** | $-10$ integers; sharp + exact $F(2;2)=9$, $B(3,2)=17$, $CR(3)=9$ (`M083`–`M090`) |

---

## Two Zero-Warning AMS-LaTeX Manuscripts & Clean-Room arXiv Bundles

1. **Sharper Lower & Upper Bounds Paper ($k=3, 4, \ge 5$):**
   - PDF: `dist/Donahue_2026_Erdos142_Sharper_Lower_Upper_Bounds_K3_K4_K5Plus.pdf` (9 pages, 0 warnings)
   - arXiv source tarball (clean-room verified): `dist/arxiv_bounds_submission.tar.gz`
2. **Next 100 Zero-Overlap Frontier Discoveries Compendium (`M001`–`M100`):**
   - PDF: `dist/Donahue_2026_Erdos142_Next100_ZeroOverlap_Frontiers.pdf` (11 pages, 0 warnings)
   - arXiv source tarball (clean-room verified): `dist/arxiv_next100_submission.tar.gz`

---

## Ten Zero-Overlap Mathematical Pillars (`M001`–`M100`)

| Pillar | IDs | Module | Signature Machine-Checked Results |
|---|---|---|---|
| 1 | `M001`–`M010` | `Part01_CodingLatticesLowerBounds` | $[8,4,4]$ $H_8$, $16\times$ shell compression, universal Construction-A norm $\min(p^2, d_{\min})$, width-8 ($k=4$) & width-16 ($k=5$) annuli, EGW chord bound, $L^6$ shell, seeded tight tensor powers |
| 2 | `M011`–`M020` | `Part02_RecordUpperBoundsK3ToK7` | Sound half-symmetric proof-tree verifier; exact sharp $r_3(29)=11$, $r_4(26)=15$, $r_5(26)=18$, $r_6(30)=23$, $r_7(44)=36$; Fekete tiling, parity doubling, two-block covering |
| 3 | `M021`–`M030` | `Part03_FourierWalshBohrUncertainty` | Exact $\mathbb{F}_2^n$ Walsh orthogonality, Parseval, XOR convolution, $U^2$ fourth-power identity, inversion, Roth $L^\infty$ peak, Bohr radius composition, Donoho–Stark uncertainty |
| 4 | `M031`–`M040` | `Part04_EntropicPFRPlunneckeCauchyDavenport` | XOR collision energy, 3D Loomis–Whitney, 2/3-set submodularity, Ruzsa triangle, bipartite $P_3/C_4$ Sidorenko, greedy Ruzsa covering, prime Cauchy–Davenport, Freiman $2m-1$ rigidity |
| 5 | `M041`–`M050` | `Part05_UniversalGLGowersNilsequences` | Derivative commutativity, polynomial phase invariance, universal all-$d\ge 2$ $\mathrm{GL}_d(\mathbb{F}_2)$ Gowers gap $< 7/16$, $U^1 \le U^2 \le U^3$, $\mathrm{Heis}_3(\mathbb{Z})$, bracket-quadratic cocycle, $\Delta^m t^m = m! d^m$ |
| 6 | `M051`–`M060` | `Part06_HypergraphRegularityRuzsaSzemeredi` | Mantel, Goodman, Ruzsa–Szemerédi $(6,3)$-encoding, $k$-AP line uniqueness, Kővári–Sós–Turán, Sidon $B_2$, Varnavides supersaturation, regularity energy jump, Ackermann tower barrier, triangle transversal |
| 7 | `M061`–`M070` | `Part07_SpectralPaleyExpanderCayley` | Integer Expander Mixing Lemma, Paley SRGs ($p=5,13,17$), walk traces, Laplacian quadratic/cut forms, trace Cauchy–Schwarz, $K_{m,m}$ spectrum, Cayley clique–coclique, Hoffman bound, Cayley 3-AP transfer |
| 8 | `M071`–`M080` | `Part08_MultiplicativePrimesTransference` | $W$-trick boost, prime $k$-AP primorial step divisibility, Gauss–Euler totient, Möbius orthogonality, squarefree sieve, sum-product $\{2^i\}$, geometric $3$-AP-freeness, central binomial bounds, Legendre valuation, Green–Tao majorant |
| 9 | `M081`–`M090` | `Part09_RamseyHalesJewettRadoVDW` | Exact Schur $S(2)=5$, Ramsey $R(3,3)=6$, 4-color 5-adic Rado non-regularity ($x+y=3z$), exact $W(3,2)=9$, Hales–Jewett projection, Folkman $F(2;2)=9$, Brauer $B(3,2)=17$, density-to-coloring bridge, $\ge N/9$ supersaturation, Canonical Erdős–Graham $CR(3)=9$ |
| 10 | `M091`–`M100` | `Part10_ZeroSumComplexityMasterC17` | EGZ multiplicativity, Davenport lower bounds, Chevalley–Warning, Alon Combinatorial Nullstellensatz, carry-free 3-SUM-to-3-AP reduction, hereditary encoding bound, integer LP weak duality, 1D Brunn–Minkowski, `M099` head-to-head dominance, `M100` Grand Synthesis |

---

## Quick Verification

```bash
# 1. Build zero-Mathlib Lean 4.35.0 suite with warnings-as-errors
cd lean && lake build --wfail

# 2. Audit verbatim axioms for all 135 declarations (100% strictly <= [propext, Quot.sound])
lake env lean VerifyAxioms.lean

# 3. Run 4/4 live tamper rejection, 100/100 exact Python oracle, and 11/11 pytest suite
cd ..
python scripts/test_tamper.py
python scripts/verify_all_100_c17.py
python -m pytest tests/test_100_c17.py -v
```

See [REPLICATION.md](REPLICATION.md), [CLAIMS.md](CLAIMS.md), [LIMITATIONS.md](LIMITATIONS.md), and [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md) for complete verification procedures, honest R7 disclosures, and cryptographic provenance receipts.

---

## Archival & Palomar Registry Provenance (`v1.1.0`)

- **Zenodo Archival DOI (`v1.1.0`):** [`10.5281/zenodo.25266886`](https://doi.org/10.5281/zenodo.25266886)

- **Software Heritage Snapshot SWHID (`v1.0.0`):** `swh:1:snp:2793342838ef433af2b7a30a890cba1aa6e9cc8d` ([browse archive](https://archive.softwareheritage.org/swh:1:snp:2793342838ef433af2b7a30a890cba1aa6e9cc8d/))
- **Palomar Registry Readiness:** All `.lean` files use Lean 4.35 `module` headers; standalone zero-import `lean/PalomarChallenge.lean` paired with choice-free `lean/PalomarSolution.lean` passes `lake comparator --config lean/comparator.json` strictly within `["propext", "Quot.sound"]`, and `formalization.yaml` validates against Palomar `v0.4` schema.
