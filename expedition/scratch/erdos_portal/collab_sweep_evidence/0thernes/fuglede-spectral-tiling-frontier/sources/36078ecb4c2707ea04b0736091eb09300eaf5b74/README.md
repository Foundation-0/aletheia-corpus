# The Spectral–Tiling Obstruction Frontier

[![Status: Active Preprint](https://img.shields.io/badge/status-active%20preprint%20(not%20peer%20reviewed)-1B365D.svg)](paper/main.tex)
[![Lean 4.35.0](https://img.shields.io/badge/Lean%204.35.0-20%2C392%20theorems%20%7C%200%20sorry-008080.svg)](lean/Challenge.lean)
[![Independent Kernels](https://img.shields.io/badge/Lean%20kernels-6%2F6%20verified-1B7837.svg)](scripts/verify_lean_six_kernels.py)
[![License: Apache-2.0 / CC-BY-4.0](https://img.shields.io/badge/license-Apache--2.0%20%7C%20CC--BY--4.0-7570B3.svg)](LICENSE)

Sharp finite-group obstruction thresholds governing Fuglede's spectral–tiling conjecture, functional Coven–Meyerowitz rigidity ($M^* = 144$), Butson Hadamard embeddings ($\mathrm{BH}(6,3)$, $\mathrm{BH}(6,4)$, $\mathrm{BH}(7,6)$), minimal non-Hajós factorizations ($|G| = 32$, $|G| = 72$), constructive integer Farkas weak-tiling duality, and pre-registered quantum Fourier geometry — certified by **20,392 zero-Mathlib Lean 4.35.0 theorems** across **6 independent kernels** and an **8-language differential verification stack**.

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA; ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648))  
**Status:** Preprint (`v1.0.0`, 2026-12-03) — **Not peer reviewed**. Transparent AI-assistance disclosure in [`paper/main.tex`](paper/main.tex) (Section 8) and [`LIMITATIONS.md`](LIMITATIONS.md).

---

## Headline Linked Obstruction Staircase

![Exhaustive 26-Group Atlas and Sharp Minimal Obstruction Thresholds](docs/media/fig1_abelian_tiling_atlas.png)

| # | Obstruction Frontier | Sharp Verified Threshold | Core Mathematical Result | Primary Verification Stratum |
|---|---|---|---|---|
| 1 | **Small-Group Fuglede & Hajós Atlas** | $2 \le |G| \le 18$ (26 groups) | `461,318` normalized subsets $\to$ `7,008` tiles $=$ `7,008` spectral sets (`0` gaps, `0` both-non-periodic factorizations) | Zig 0.17.0 `u128` + C11/ASM + **`20,264` Lean 4 atomic theorems** |
| 2 | **Normalized Weak-Tiling Farkas Duality** | $\mathbb{Z}_6$, $A = \{0,1,3\}$ | Universal constructive integer Farkas theorem + explicit dual $y = (2,2,-1,2,-1,-1)$ ($\sum_{x \notin A} y(x) = -3 < 0$) refuting all rational $w$ with $w(0)=1$ | C++23 exact $\mathbb{Q}$ simplex + **Lean 4 kernel proof** (`farkas_refutes_weak_tile`) |
| 3 | **Minimal Non-Hajós Factorizations** | $|G| = 32$ (abelian); $|G| = 72$ (cyclic) | Zero failures for $|G| \le 30$; explicit non-periodic factorizations in $\mathbb{Z}_8{\times}\mathbb{Z}_4$, $\mathbb{Z}_4^2{\times}\mathbb{Z}_2$, $\mathbb{Z}_4^2{\times}\mathbb{Z}_2^2$, $\mathbb{Z}_{72}$, $\mathbb{Z}_{12}{\times}\mathbb{Z}_6$, $\mathbb{Z}_6^2{\times}\mathbb{Z}_2$ | Zig ($N \le 18$) + CaDiCaL SAT UNSAT ($20..30$) + **Lean 4 witnesses** |
| 4 | **Fuglede $S \Rightarrow T$ via $\mathrm{BH}(6,3)$** | $\mathbb{Z}_3^4$ ($|G|=81$, $|A|=6$) | $\mathbb{Z}_3^3$ ($k=6$) SAT UNSAT; explicit spectral non-tile ($6 \nmid 81$) + exact half-integral Lev–Matolcsi weak-tiling complement $w \in \{0, \frac{1}{2}, 1\}^{81}$ | CaDiCaL SAT + C++23 exact $\mathbb{Q}$ + C11/ASM + **Lean 4 kernel proof** |
| 5 | **Functional Coven–Meyerowitz $(T_1)\wedge\neg(T_2)$** | $M^* = 144 = 2^4 \cdot 3^2$ | Galois-invariant pd strict-$(T_1)$ infeasible for $1 \le M \le 143$; explicit rational $(f,g)$ ($10f, 24g \in \mathbb{Z}_{\ge 0}$) violates $(T_2)$ on **both** factors ($\widehat{f}(36)=\frac{12}{5}$, $\widehat{f}(72)=\frac{6}{5}$, $\widehat{g}(6)=6$) | Exact Ramanujan MILP + C++23 $\mathbb{Q}$ + **Lean 4 depth-8 BST proof** |
| 6 | **Fuglede $S \Rightarrow T$ via $\mathrm{BH}(6,4)$** | $\mathbb{Z}_4^4 \times \mathbb{Z}_2$ ($|G|=512$) | Exhaustive canonical $\mathrm{BH}(6,4)$ row scan rules out $\mathbb{Z}_4^3, \mathbb{Z}_4^4$; explicit embedding in $\mathbb{Z}_4^4 \times \mathbb{Z}_2$ | Exhaustive solver + C11/ASM + **Lean 4 kernel proof** |
| 7 | **Prime-Size Petrescu $\mathrm{BH}(7,6)$** | $\mathbb{Z}_6^6$ ($|G|=46{,}656$) | Explicit $7 \times 7$ unitary over $\mathbb{Z}[\zeta_6]$ + inductive proof $\forall r \in \mathbb{N},\ 7 \nmid 6^r$ | Rust `#![forbid(unsafe_code)]` + **Lean 4 kernel proof** |
| 8 | **Pre-Registered Numerical & Quantum Studies** | $F_4, F_5, F_6$; 5–6 qubits | Eshkol AD separates flat $F_4, F_6$ from rigid $F_5$; Moonlab+QGTL confirms `H1a, H1b, H1c` ($+0.67$ to $+1.04$ bit $S(\rho)$ jump); Exp. 2 `NULL_CONFIRMED` ($p_{\mathrm{Holm}}=1.0$) | `numerical_approximation` & `empirical_benchmark` (strictly separated) |

![Sharp Minimal Functional Coven-Meyerowitz Counterexample at M*=144](docs/media/fig2_functional_t2_m144.png)

---

## Quickstart

Clone the repository and verify all mathematical witnesses, Lean 4 hygiene, and pre-registered datasets in under 2 seconds:

```bash
python examples/quickstart_demo.py
pytest -v tests/test_fuglede_frontier_suite.py
python scripts/check_readme_axioms.py
```

Rebuild all 26 zero-Mathlib Lean 4.35.0 files (`20,392` theorems) from scratch:

```bash
cd lean
lake build
lake env lean VerifyAxioms.lean
```

Run the full 6-kernel independent Lean verification harness (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`):

```bash
python -u scripts/verify_lean_six_kernels.py
```

---

## Usage Examples

- **Verify the $M^* = 144$ functional tiling and $\mathbb{Z}_6$ Farkas dual via exact arbitrary-precision C++23 rational arithmetic:**
  ```bash
  g++ -std=c++23 -O3 -static -Wall -Wextra -Werror engines/cpp_lp_farkas/farkas_lp.cpp -o engines/cpp_lp_farkas/farkas_lp.exe
  ./engines/cpp_lp_farkas/farkas_lp.exe --verify-m144
  ```
- **Run the C11 + hand-written x86-64 GNU Assembly differential oracle (`180,003` randomized checks + witness verification):**
  ```bash
  gcc -std=c11 -O3 -Wall -Wextra -Werror engines/c_oracle/spectral_oracle.c engines/asm_x64/cyclotomic_x64.s -o engines/c_oracle/spectral_oracle.exe
  ./engines/c_oracle/spectral_oracle.exe --selftest
  ./engines/c_oracle/spectral_oracle.exe --verify data/frontier_witnesses.txt
  ```
- **Run Eshkol v1.3.6-evolve forward-mode automatic differentiation:**
  ```bash
  eshkol-run.exe -r engines/eshkol/butson_defect_autodiff.esk
  ```
- **Recompile the 14-page zero-warning AMS-LaTeX preprint:**
  ```bash
  python scripts/generate_figures.py
  cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs
  ```
- **Run the Build Standard v1.2.0 repository audit:**
  ```powershell
  pwsh -NoProfile -File scripts/Audit-Repo.ps1 -Path . -Json dist/repo_audit.json -Markdown dist/repo_audit.md
  ```

---

## Formal Verification & Axiom Footprint

- **Files / Lines / Theorems:** `26` Lean 4.35.0 files (`max 1,762 lines/file < 10,000`), `22,257` lines, **`20,392` individually kernel-verified theorems**, zero Mathlib dependency.
- **Forbidden Tokens:** `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `unsafe`/`partial`/`extern`, `0` custom `axiom` declarations.
- **Verbatim Axiom Audit ([`dist/AXIOMS.txt`](dist/AXIOMS.txt)):** `40` audited headline & Palomar contract theorems:
  - `7` depend on **zero axioms** `[]` (including `m144_f_strict_T1`, `m144_g_strict_T1`, `m144_both_violate_T2`),
  - `7` depend strictly on `[propext, Quot.sound]` (including `solution_functional_t2_m144`, `z3_4_bh63_is_weak_tile`, `seven_not_dvd_six_pow`),
  - `26` depend on standard Lean axioms `[propext, Classical.choice, Quot.sound]` (via Lean 4.35 `Init` decidability helpers such as `Int.decLe` and `List.Nodup`),
  - `0` custom or unpermitted axioms.
- **Independent Kernels:** `lean.exe`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin` (+ negative tamper test confirming immediate rejection of `0 = 1`). *(Prebuilt `lean4lean.exe` in `v4.35.0` fails on toolchain `Std.olean` and is honestly excluded.)*

![BH(6,3) Phase Matrix and Eshkol Forward-AD Rigidity](docs/media/fig3_butson_eshkol_defect.png)
![Moonlab Bipartite Entanglement and QGTL Quantum Geometry](docs/media/fig4_moonlab_qgtl_quantum.png)

---

## Key Documentation & Artifacts

- **Manuscript (14-page zero-warning PDF):** [`dist/Donahue_2026_fuglede_spectral_tiling_frontier.pdf`](dist/Donahue_2026_fuglede_spectral_tiling_frontier.pdf) · LaTeX source: [`paper/main.tex`](paper/main.tex) · Clean-room arXiv tarball: [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)
- **Claims, Boundaries & Replication:** [`CLAIMS.md`](CLAIMS.md) · [`LIMITATIONS.md`](LIMITATIONS.md) · [`FALSIFIABILITY.md`](FALSIFIABILITY.md) · [`REPLICATION.md`](REPLICATION.md) · [`PREREGISTRATION.md`](PREREGISTRATION.md) · [`DEVIATIONS.md`](DEVIATIONS.md)
- **Palomar Formal Contract:** [`lean/Challenge.lean`](lean/Challenge.lean) · [`lean/Solution.lean`](lean/Solution.lean) · [`lean/STATEMENT_FIDELITY.md`](lean/STATEMENT_FIDELITY.md) · [`formalization.yaml`](formalization.yaml)
- **Hardening & Reviews:** [`docs/reviews/HARDENING_CYCLE_1.md`](docs/reviews/HARDENING_CYCLE_1.md) · [`HARDENING_CYCLE_2.md`](docs/reviews/HARDENING_CYCLE_2.md) · [`HARDENING_CYCLE_3.md`](docs/reviews/HARDENING_CYCLE_3.md) · [`TEN_PASS_REVIEW.md`](docs/reviews/TEN_PASS_REVIEW.md)
- **Repository Index & Manifests:** [`INDEX.md`](INDEX.md) · [`data/MANIFEST.sha256`](data/MANIFEST.sha256) · [`MANIFEST.sha256`](MANIFEST.sha256)

## Maintenance Status
- `status: active` — maintained by Alexander Stephen Donahue (`0_0@0thernes.art`). See [`ROADMAP.md`](ROADMAP.md) for planned `v1.1.0` Lean 4 DRAT/LP negative-bound replay.
