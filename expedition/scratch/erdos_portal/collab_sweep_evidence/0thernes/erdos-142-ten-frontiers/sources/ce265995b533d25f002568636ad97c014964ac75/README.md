# Erdős #142 — Four 2026 Additive Combinatorics Frontier Formalizations (Zero-Mathlib Lean 4.36.0)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20(zero%20Mathlib)-brightgreen.svg)](lean-toolchain)

A self-contained, **zero-Mathlib Lean 4.36.0** formalization of **six theorems from four 2026 preprints** on progression-free sets exposed on an isolated, zero-import `PalomarChallenge.lean` / `PalomarSolution.lean` contract, accompanied by six verified companion modules in `TenFrontiers/`.

**Related Atlas study · 17 December 2026.** The [five-term digit proofs](https://github.com/0thernes/erdos-142-atlas/blob/9351da89595b13fb3c25e382adaa3904d17d7ccf/lab/five_fronts/digits/README.md) use the Lean 4.35.0 standard library. The [concentration proof](https://github.com/0thernes/erdos-142-atlas/blob/9351da89595b13fb3c25e382adaa3904d17d7ccf/lab/five_fronts/concentration/README.md) uses Mathlib to obtain the logarithmic power $-1/3$. These results have their own replay instructions and do not change the six Lean 4.36.0 theorems in this repository.

**Related Atlas study · 17 December 2026.** The [triple-counting study](https://github.com/0thernes/erdos-142-atlas/blob/dc65a1aaaaeb8105b923a29b7489934caec99643/lab/entropy_sharp/README.md) uses Lean 4.35.0 and Mathlib in a separate project. It proves the paired case in Lean and gives a paper argument for the sharp deletion factor. The four formalizations in this repository keep their own toolchain and assumptions.

> **Scope & Honesty Boundary:** This repository formalizes the six stated 2026 additive combinatorics theorems (plus companion modules outside `comparator.json`). It does **not** claim a solution to the open asymptotic conjecture of Erdős Problem #142. As required by the Palomar Comparator interface, `PalomarChallenge.lean` states the six theorem signatures using **six deliberate `by sorry` proof placeholders** (with zero `sorry` in definitions). All **six compared Solution proofs in `PalomarSolution.lean`** discharge those statements with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom axioms**, auditing strictly within Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (with both Sabatini Solution proofs strictly constructive in `[propext, Quot.sound]`, zero `Classical.choice`).

**Related finite-field study · 17 December 2026.** The [Atlas study](https://github.com/0thernes/erdos-142-atlas/releases/tag/h5-encoding-v1.0.0) uses Lean 4.35.0 to classify five affine placements and verify the abstract Boolean encoding for the line-blocker search in AG(3,5). The upper bound of 70 remains computer-assisted. This separate [proof and replay](https://github.com/0thernes/erdos-142-atlas/tree/cf8e012ae79726da1059b0405e4cdc38207c6504/lab/h5_five) leaves the six preprint statements and their toolchain unchanged.

**Five-term follow-up · 17 December 2026.** The [two-band theorem](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bb069e343546966b4c772b2c654bf7449b5f78f8/lab/prefix_barrier) limits the passing alphabet to $3q/5+20$ digits, with sharp limiting density $3/5$. The [five-term construction](https://github.com/0thernes/erdos-142-frontier-dossier/tree/bb069e343546966b4c772b2c654bf7449b5f78f8/lab/five_uniform) gives the exact binary coefficient $6(\log_2(5/3))^{1/3}$ with polynomial factor $(\log_2 N)^{-2/3}$ for $N\ge 2^{4096}$. These external studies use Lean 4.35.0. Only the real-valued step needs Mathlib. The six statements compared in this repository are unchanged. [Papers and checked sources](https://github.com/0thernes/erdos-142-frontier-dossier/releases/tag/five-terms-v1.1.0).

## Adjacent result on the cap-set constant (4a)

The [32-step construction](capacity32/README.md) gives a computer-assisted candidate **Λ > 2.22965686417**, conditional on Lu’s alphabet and filling results. [Two Lean proofs and two exact checkers](capacity32/) cover the walk exclusion and finite spectral certificates. The [paper](capacity32/paper.pdf) identifies the remaining assumptions. **Superseded (15 December 2026):** Subsequent pure-kernel Lean 4.36.0 upgrades in [`0thernes/erdos-142-atlas/lab/capset_world_record/`](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/capset_world_record) (extending the intermediate `capacity27_record` `2.2297157343`) push this conditional capacity bound to the global world record **C₄ > 2.2297163214** (1D pure-kernel Lean 4.36.0, `leanchecker --fresh` PASS on all 5 modules, strictly `[propext, Classical.choice, Quot.sound]`, `+5.758e-6` over Alex Gu's `2.229710563`, Wu v4 Lean `2.22969266`, and Qian `2.22967114`) and **C₄ > 2.2297163382** (2D exact inclusion-exclusion + Lean Perron check). These separate experiments leave the six Palomar comparator declarations unchanged.

## The 6 Compared Palomar Challenge Declarations (`PalomarChallenge.lean` / `comparator.json`)

| # | Theorem (`TenFrontiers.Palomar.*`) | Primary 2026 Source & Exact Scope | Axioms |
|---:|---|---|---|
| **1** | `sabatini_lemma_2_1_subgroup_density` | Luca Sabatini ([arXiv:2611.14464v1](https://arxiv.org/abs/2611.14464), Lemma 2.1): finite-group `k`-progression subgroup/subset density monotonicity `|A| · |H| ≤ r_H · |G|` | `[propext, Quot.sound]` |
| **2** | `sabatini_class2_baer_abelian_transfer` | Luca Sabatini ([arXiv:2611.14464v1](https://arxiv.org/abs/2611.14464), Lemmas 3.2–3.3): generalized even-order Baer trick constructing an abelian group on the subgroup `H² Z(H)` (explicitly proved closed under `1`, `·`, `⁻¹` in `H`) whose `k`-progression-free subsets coincide with those of `H` for every `k` | `[propext, Quot.sound]` |
| **3** | `csajbok_nagy_thm_1_2_all_m` | Bence Csajbók & Zoltán Lóránt Nagy ([arXiv:2606.30186v1](https://arxiv.org/abs/2606.30186), Theorem 1.2): for every integer `m ≥ 1`, there exists a complete (inclusion-maximal) 3-AP-free subset `A ⊆ ℤ/mℤ` with `|A|² < 4m` | `[propext, Classical.choice, Quot.sound]` |
| **4** | `karingula_lovett_thm_3_k4_maximal_slice_rank` | Sankeerth Rao Karingula & Shachar Lovett ([arXiv:2609.27044v1](https://arxiv.org/abs/2609.27044), Theorem 3, `k = 4`): over every field `F` and finite abelian group `G`, every faithful 4-AP tensor `S : G⁴ → F` has exact slice rank `sr(S) = |G|` (both `≤ |G|` and `≥ |G|`) | `[propext, Classical.choice, Quot.sound]` |
| **5** | `elsholtz_roth_thm_3_5_block_induction` | Christian Elsholtz & Arnd Roth ([arXiv:2611.40206v1](https://arxiv.org/abs/2611.40206), Theorem 3.5): discrete resolution-`4Q` arbitrary-dimension block induction `B ↦ B⁺(F, β)` for `Q ≥ 1`, `β ≤ Q` | `[propext, Classical.choice, Quot.sound]` |
| **6** | `elsholtz_roth_T3_beats_EHPS_and_555tery` | Christian Elsholtz & Arnd Roth ([arXiv:2611.40206v1](https://arxiv.org/abs/2611.40206), Lemma 4.2 & Prop. 4.5): discrete 3D block `T₃(1/8, 2/5)` on `(ℤ/40ℤ)³` — non-midpoint reducibility, exact `inT3Bool ↔ T3Block` bridge, exact grid count `10,522 / 64,000`, and strict per-dimension integer density comparisons beating `(7/24)³` and `(73/250)³` | `[propext, Classical.choice, Quot.sound]` |

## Companion Verified Modules (`TenFrontiers/`, Outside `comparator.json`)

The repository also includes six companion verified modules audited in `VerifyAxioms.lean` and `NonVacuity.lean` (excluded from `comparator.json` to keep the Palomar Challenge strictly focused on the four 2026 research theorems above):
- `TenFrontiers/ExactR3Extension.lean` — independent Lean 4 kernel verification of exact Roth numbers `r_3(50) = 16`, `r_3(51) = 17`, and plateau `r_3(41..50) = 16` via a Reflection Half-Split SWAR engine (kernel-checked; the headline theorems use `Classical.choice` per `AXIOMS.txt`; only `r_3(50)` and `r_3(51)` are proved here) (matching established small-Roth-number computations in OEIS A003002 and Gasarch–Glenn–Kruskal 2008).
- `TenFrontiers/FourierFreeDensityIncrement.lean` — exact integer `L²` variance identity and pigeonhole increment (motivated by Mark Lewko `arXiv:2605.19310v1`) plus a fixed-density `3/5` Varnavides counting bound.
- `TenFrontiers/RankinSphereAndSliceObstruction.lean` (Part II) — Behrend/Rankin integer `ℓ_{2m}`-sphere `(2m + 1)`-AP-freeness in `ℤ^d`.
- `TenFrontiers/CountingContainers.lean` — submultiplicativity and exact block-12 upper bound `I_3(N) ≤ 705^(N/12) · 2^(N%12)` (`I_3(12) = 705 < 7^4`).
- `TenFrontiers/CapSetLiftingAndTransfer.lean` — cap-set product lifting in `𝔽₃^n` and exact integer verification of ZeHua Lu's (`arXiv:2611.30110v1`, App. A.4) Round-9 `2×2` transfer matrices `P₀, P₁, P₂` and 1000th-power inequality.
- `TenFrontiers/BiasedMakerBreakerKAP.lean` — Beck (1982) biased `(1:q)` potential theorem (generalizing Erdős–Selfridge 1973) instantiated on `k`-APs under exact disjoint board-partition rules.

## Reproduce Locally (Lean 4.36.0, Zero Dependencies)

```bash
# 1. Build all modules, PalomarSolution, NonVacuity, and PalomarChallenge
lake build
lake build PalomarChallenge

# 2. Verify PalomarChallenge.lean compiles with ZERO candidate-local imports
LEAN_PATH="" lean PalomarChallenge.lean

# 3. Audit axioms across all declarations (must match AXIOMS.txt byte-for-byte)
lake env lean VerifyAxioms.lean > ci_axioms.txt
diff -u --strip-trailing-cr AXIOMS.txt ci_axioms.txt

# 4. Run independent external kernel verification & Palomar comparator
lake env leanchecker --fresh PalomarSolution
lake env leanchecker --fresh TenFrontiers
lake env leanchecker --fresh NonVacuity
lake check --paranoid
lake comparator --config comparator.json --paranoid

# 5. Verify all 10 negative falsification tests fail elaboration
for f in Falsify/*.lean; do
  ! lake env lean "$f"
done
```

## Author & License

- **Author:** Alexander Stephen Donahue ([ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648), GitHub `@0thernes`)
- **License:** [Apache-2.0](LICENSE)
- **Companion Atlas:** [`0thernes/erdos-142-atlas`](https://github.com/0thernes/erdos-142-atlas)
- **High-Strangeness 22-Pillar & Signed-Asymmetric Standalone Series (Dec 15, 2026, Zero-Mathlib Lean 4.35.0):** 22 standalone public `v1.0.0` High-Strangeness releases (`https://github.com/0thernes/erdos142-*`, 366 audited theorems, 70,457 Rust `nanoda_bin` decls, 22/22 Green CI, 22/22 permanent Software Heritage SWHIDs, 22/22 DigiCert RFC 3161 `.tsr` timestamps, registered in `0thernes-research-archive@98970f476984`) PLUS the new Behrend 4c world record **$C_{4c} < 2.505332346$** ($C_{\mathrm{nat}} < 2.085825997 < 2.085826$, $\lambda = 145{,}129{,}603/250{,}000{,}000$, 6/6 Lean 4.35.0 kernels zero `Classical.choice` + dual zero-float Python `Fraction` verifiers, 12/12 controls) in [`0thernes/erdos-142-behrend-4c-signed-asymmetric`](https://github.com/0thernes/erdos-142-behrend-4c-signed-asymmetric) (`v1.0.0`, `0TH-DISC-053`). These companion standalone repos leave the six Palomar comparator declarations in this repository completely unchanged.
- **Wave 3 Cyclotomic $L^1$ Spectral Cascade Standalone Release (Dec 16, 2026, `0TH-2026-057`, Zero-Mathlib Lean 4.35.0):** [`0thernes/erdos-142-cyclotomic-spectral-cascade`](https://github.com/0thernes/erdos-142-cyclotomic-spectral-cascade) (`v1.0.0`, Zenodo DOI [`10.5281/zenodo.25276688`](https://doi.org/10.5281/zenodo.25276688), Concept DOI `10.5281/zenodo.25276687`, SWHID `swh:1:snp:42f0ff876c6645c061a14cb857a3bedb36a12d73`, Green CI `49749307823`, 3 Lean checker modes + 3 export checkers `con-leche`/`con-ron`/Rust `nanoda_bin` + dual zero-float Python verifiers 12/12 controls): proves the Universal Central-Binomial Period-2 Theorem ($L(D,\{2\})=\binom{D+1}{D/2}$ for all even $D\ge 2$), Cyclotomic Unimodular Splitting & 718 exact integer dual peeling certificates ($\rho_4=1/5$, $\rho_8=1/81$, $\rho_8=1/42$), six sharpened Tier-4 world records reaching **$C_{16} < 5.469280$** ($-51.66\%$ vs O'Bryant), and the first complete sharpened Tier-5 table ($k=17\dots 32$) breaking $10.0$ at **$C_{32} < 9.837145$** ($-50.81\%$ vs O'Bryant). Leaves the six Palomar comparator declarations in this repository completely unchanged.
- **Campaign 20 Bose–Fermi–Gentile & ATG Frontiers Standalone Release (Dec 16, 2026, `0TH-2026-058`, Zero-Mathlib Lean 4.35.0):** [`0thernes/erdos-142-bose-fermi-tensor-frontiers`](https://github.com/0thernes/erdos-142-bose-fermi-tensor-frontiers) (`v1.0.0`, Zenodo DOI `10.5281/zenodo.25295448`, SWHID `swh:1:snp:f37446d449eebc7e7e230db39c0647317db27f62`, Green CI `49763382827`, 3 Lean checker modes + 3 export checkers `con-leche`/`con-ron`/Rust `nanoda_bin` [3,249 decls] + dual zero-float Python verifiers 12/12 controls): proves $p$-sieved Bose–Fermi–Gentile spectral window duality & Padé-$[2/2]$ decay $\Gamma_p/p \downarrow \alpha_{\mathrm{BCC}}$, unified $D=1$ & $D=2$ composite-torsion SNF cut ranks, constructive Hypergraph-Turán slice-rank dominance $8(N+M)^2 > 27NM$ over `[AT]` Thm 8.3, dual-number Fontaine jet order-separation & Universal Primorial Step-Divisibility $P(\lfloor k/2 \rfloor) \mid d$ for $r$-full $k$-APs with sharp primitive odd-step witness $(1, 6084, 12167)$, and Universal Palindromic Even-Degree Barrier $r_{D+2, D}(H) = 1$ for all even $D \ge 2$. Leaves the six Palomar comparator declarations in this repository completely unchanged.
- **Campaign 23 / `0TH-2026-062` (Dec 16, 2026, Zero-Mathlib Lean 4.35.0):** [`0thernes/erdos-142-vandermonde-cyclotomic-and-atg-barriers`](https://github.com/0thernes/erdos-142-vandermonde-cyclotomic-and-atg-barriers) (`v1.0.1`, CI 49820059216 green, SWHID `swh:1:snp:b7143b4038668d12f8ec7805dcb781f1ce712ee4`): repeated-root cyclotomic lifting, one-polynomial peeling (rho_8>=1/34, 1/26; rho_16>=1/6561) and a Tier-6 explicit lower-bound table for 33<=k<=64 (C_33<21.090997 ... C_64<16.139458, -52.45% vs O'Bryant). Erdos #142 remains open; preprint not peer reviewed; asymptotic rate not claimed to beat ZachL111's unformalized polylog claim. Palomar declarations here are unchanged.
