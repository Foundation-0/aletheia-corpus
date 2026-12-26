# Universal Primorial-Collapse Laws, Complete $D=3$ Sporadic-Exception Classification, and Exact Bounded-Difference Densities $\beta_k(D)$

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **Contact:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`
- **License:** Apache-2.0 (`Copyright (c) 2026 Alexander Stephen Donahue`)
- **Toolchain:** Lean `4.35.0` (zero Mathlib, zero external dependencies, Palomar-ready `module` layout), Rust `1.94.1`, Clang `21.1.8` (`-std=c++20`), `Cadical300` + `drat-trim` + `cake_lpr`
- **Archival Provenance:**
  - Zenodo software + unrefereed preprint archive: Concept DOI [`10.5281/zenodo.25246137`](https://doi.org/10.5281/zenodo.25246137) (v1.0.1 Version DOI [`10.5281/zenodo.25246138`](https://doi.org/10.5281/zenodo.25246138), archiving the GitHub release bundle containing Lean source code, native transfer-matrix verifiers, LRAT proofs, and unrefereed PDF/LaTeX preprint).
  - Software Heritage snapshot: `swh:1:snp:d0a36c801a3f98f2f0a7119f6546ebda44c46b9c`
  - OpenAIRE Research Graph: `od______2659::922feda36f4883ea90d3152383e6c9ff`
- **Epistemic Status:** Unrefereed preprint and certified artifact suite (no peer-reviewed journal DOI). **Erdős Problem #142 remains open.**

## Compared Palomar Theorems (`PalomarChallenge.lean` / `PalomarSolution.lean`)

1. **Universal All-$D$, All-$k$ Primorial-Collapse Master Upper Bound (`PalomarChallenge.target_universal_primorial_collapse_upper`):** Sentinel-padded residue-chain telescoping in pure `Nat`, proving $Q \cdot \mathrm{countRange}\,S\,N \le (Q-1)N + 2DQ$ (hence $\beta_k(D') \le (Q-1)/Q$) whenever a divisor set $P \subseteq [2, D]$ covers gap excesses in $(Q, k]$ with $\sum_{d \in P} \frac{d\,s_d}{(d-1)(Q - d(k-Q))} \le 1$. Companion theorems in `BoundedDiffUniversal` instantiate four infinite families ($k = 6r+3, 6r+4, 30r+25, 30r+26$) and concrete plateaus at $D = 5, 7, 11$.
2. **Complete All-$r \ge 1$ Classification for $k = 6r+3, D = 3$ (`PalomarChallenge.target_beta_6r3_D3_all_r`):** Proves exact density $\beta_{6r+3}(D') = 6r / (6r + 1)$ for all $r \ge 1$ and all $D' \ge 3$ with $\gcd(6r+1, D'!) = 1$ (combining the infinite-family theorem for $r \ge 2$ with an 81-state balanced-BST kernel potential certificate for $r = 1$, $k = 9$).
3. **Complete All-$r \ge 1$ Classification for $k = 6r+4, D = 3$ (`PalomarChallenge.target_beta_6r4_D3_complete_classification`):** Pairs our infinite-family law ($r \ge 3$) with a 241-state balanced-BST kernel potential certificate (`certBST_k16_D3`, zero `native_decide`) for $r = 2$ ($k = 16$) and a period-23 avoidance witness for $r = 1$ ($k = 10$), proving that $k = 10$ ($\beta_{10}(3) \ge 20/23 > 6/7$) is the **unique** sporadic exception across the entire infinite congruence class $k = 6r + 4$ ($r \ge 1$).
4. **Exact High-Parameter Plateau $\beta_{121}(D') = 112/113$ (`PalomarChallenge.target_beta_121_D11_112_exact`):** Proves both matching upper and lower bounds establishing $\beta_{121}(D') = 112/113$ across all `102` parameter cells $11 \le D' \le 112$ (a regime with window width `1,320` bits beyond direct state-space enumeration).

## Companion Results Outside the Palomar Comparator Selection

- **Multilevel Base-$p$ Digit Lower Bound (`BoundedDiffUniversal.prime_cantor_multilevel_lower`):** Standard base-$p$ digit construction verifying $\beta_p(D) \ge ((p-1)/p)^m$ for every prime $p \ge 2$, $m \ge 1$, and $D < p^m$.
- **Exact Computational Determination $\beta_{10}(7) = 29/35$ with Forced Double-Period 70:**
  - *Lower bound (Lean companion `BoundedDiffUniversal.beta_10_D7_period70_lower`):* Period-70 word (58 ones = `29/35`, sharp at `d = 8`).
  - *Matching upper bound (dual independent native verifiers — Rust `1.94.1` and C++20 `clang++ 21.1.8`, bit-for-bit identical outside Lean):* `PROVED k=10 D=7 p=29 q=35 width=63 states=442112 pops=500685 edges=459223 peak=121`.
  - *Period-35 impossibility (`cake_lpr` HOL4-verified LRAT `s VERIFIED UNSAT` outside Lean):*
    - `lrat_certs/k10_D7_period35_ge29.cnf` SHA-256: `3d0f8a06a472e597e16d9224e08acf2a3a3e80078e55761c7656607e5a2a3dd1`
    - `lrat_certs/k10_D7_period35_ge29.drat` SHA-256: `78d55b9a88fde786434d668c7cfb66507447ff170483fb790e0522bf70e6eb15`
    - `lrat_certs/k10_D7_period35_ge29.lrat` SHA-256: `7d3334fe52c33bb5d5efd5d4029333ee89bc0902af9fe5520fb7144bf62ab844`

## Exact `#print axioms` Audit (`VerifyAxioms.lean`) vs. Comparator Allowlist

- **Comparator allowlist (`comparator.json` `permitted_axioms`):** `["propext", "Classical.choice", "Quot.sound"]`.
- **Exact `#print axioms` output of the four compared `PalomarSolution` declarations** (verified live via `lake env lean VerifyAxioms.lean` — zero `sorryAx`, zero `native_decide`/`ofReduceBool`, zero custom axioms):
  - `PalomarChallenge.target_universal_primorial_collapse_upper` — `[propext, Classical.choice, Quot.sound]`
  - `PalomarChallenge.target_beta_6r3_D3_all_r` — `[propext, Classical.choice, Quot.sound]`
  - `PalomarChallenge.target_beta_6r4_D3_complete_classification` — `[propext, Classical.choice, Quot.sound]`
  - `PalomarChallenge.target_beta_121_D11_112_exact` — `[propext, Classical.choice, Quot.sound]`
- **Companion `BoundedDiffUniversal.*` declarations (`18` additional audited declarations):** All 22 total declarations in `VerifyAxioms.lean` depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`beta_10_D3_beats_6_7` and `beta_10_D7_period70_lower` use `[propext, Quot.sound]`; the remaining 20 declarations use `[propext, Classical.choice, Quot.sound]`).

## Verification Receipts (Local Tool Modes & Separate Palomar Run)

**Local checker suite (6 runs across 4 distinct typechecker implementations):**
- *Lean 4.35.0 C++ kernel (3 runs sharing Lean's kernel implementation):*
  - `lean 4.35.0` (`lake build`): PASS (`0` errors, `0` warnings across proof modules)
  - `leanchecker --fresh BoundedDiffUniversal` & `PalomarSolution`: PASS
  - `leanchecker-paranoid --fresh PalomarSolution`: PASS
- *Independent external typecheckers (3 distinct implementations):*
  - `con-leche --verified`: PASS
  - `con-ron --verified`: PASS
  - `nanoda_bin`: PASS (`0` typechecker errors)
- *Oracles & negative controls:* `scripts/verify_oracle.py` PASS (hygiene + 11 primorial families + 10 base-$p$ pairs + periodic words + dual Rust/C++ bit-for-bit match + `cake_lpr` SHA-256) and `scripts/tamper_test.py` PASS (3/3 false theorems rejected by kernel).

**Palomar sandboxed verification (separate Linux `bwrap` run via `PalomarRegistry/PalomarSubmission`):**
- Replays `lake comparator` against zero-import `PalomarChallenge.lean` and records independent acceptance by Lean's kernel, `con-ron --verified`, and `nanoda_bin`.

## Independent Verification Commands

```powershell
lake build BoundedDiffUniversal PalomarSolution VerifyAxioms
lake env lean VerifyAxioms.lean
python -B scripts\verify_oracle.py
python -B scripts\tamper_test.py
python -B scripts\verify_six_kernels.py
```
