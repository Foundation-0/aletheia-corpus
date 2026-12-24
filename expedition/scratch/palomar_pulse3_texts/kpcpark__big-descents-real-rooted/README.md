# Real-Rootedness and Strict Consecutive Interlacing for Pattern-Avoiding Big-Descent Polynomials (`{132}`, `{231, 321}`, and All `|Π| ∈ {1, 2}`)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue)](lean-toolchain)
[![Mathlib4 v4.36.0](https://img.shields.io/badge/Mathlib4-v4.36.0-informational)](lake-manifest.json)
[![Kernel: 0 sorry | standard axioms](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20standard%20axioms-brightgreen)](scripts/check_axioms.lean)
[![Palomar Challenge: 171 lines (Mathlib-only)](https://img.shields.io/badge/Palomar%20Challenge-171%20lines%20(Mathlib--only)-blueviolet)](Challenge.lean)
[![Human Audit: BigDescentStatement.lean (294 lines)](https://img.shields.io/badge/Human%20Audit-BigDescentStatement.lean%20(294%20lines)-informational)](BigDescents/BigDescentStatement.lean)
[![Verify CI](https://github.com/kpcpark/big-descents-real-rooted/actions/workflows/verify.yml/badge.svg)](https://github.com/kpcpark/big-descents-real-rooted/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24854627.svg)](https://doi.org/10.5281/zenodo.24854627)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Formally verified from first principles in **Lean 4.36.0 + Mathlib4** (`21,773` lines total: `21,745` lines across `15` strictly acyclic `module` files plus `28`-line thin barrel in independent namespace `BigDescents`, `663` source / `677` kernel theorems, `3,183` declarations, `0` `sorry` placeholders, `0` custom axioms, `0` `native_decide`, `0` proof linter warnings, fail-closed `Lean.collectAxioms` allowlist `[propext, Classical.choice, Quot.sound]` over `89` principal theorems + required sequential `lake env leanchecker` `.olean` replay). On this `palomar` branch, the **3 selected direct `Equiv.Perm (Fin n)` headline theorems** (`mainTheorem1A_proved`, `mainTheorem1B_proved`, `mainTheorem2_master`) developed in the accompanying work are isolated in the concise Mathlib-only **[`Challenge.lean`](Challenge.lean) (`171` lines, `9,389` bytes, `3` explicit Mathlib imports)** paired with [`Solution.lean`](Solution.lean), [`comparator.json`](comparator.json), and [`formalization.yaml`](formalization.yaml) for Palomar Registry verification (`main` / `v1.0.0` remains preserved immutable), alongside the full proof-free specification **[`BigDescents/BigDescentStatement.lean`](BigDescents/BigDescentStatement.lean) (`294` lines; mapped 1:1 to `[ERZ26]` in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md))**, a supplementary **pure Python 3.10+ standard-library** verification suite (`9/9` selected exact-arithmetic checks + static source audit, `8/8` `pytest` passing, `max_abs_error = 0`), and a self-contained full-proof manuscript (`paper/Main.tex`).

> **Real-Rootedness and Strict Consecutive Interlacing for Pattern-Avoiding Big-Descent Polynomials: Resolution of Elizalde–Rivera–Zhuang Conjecture 4.4**
> Yoon-Jong Lee (2026)
> Building on Sergi Elizalde, Johnny Rivera Jr., and Yan Zhuang (`[ERZ26]`), *Counting Pattern-Avoiding Permutations by Big Descents*, *Annals of Combinatorics* (2026), DOI [`10.1007/s00026-026-00805-1`](https://doi.org/10.1007/s00026-026-00805-1), [`arXiv:2408.15111v2`](https://arxiv.org/abs/2408.15111), and Per Alexandersson's *Real-rooted polynomials: open problems* (`2026-12-04`) and *Interlacing polynomials* (Wagner `[Wag92]` convention).

- **Repository:** [`kpcpark/big-descents-real-rooted`](https://github.com/kpcpark/big-descents-real-rooted)
- **Zenodo Archive (Concept DOI — all versions):** [`10.5281/zenodo.24854627`](https://doi.org/10.5281/zenodo.24854627)
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.24854628`](https://doi.org/10.5281/zenodo.24854628)

---

## What a Human Must Check

To audit this formalization without reading `21,451` lines of proof scripts, inspect the concise Palomar entry **[`Challenge.lean`](Challenge.lean)** (`171` lines, `3` explicit Mathlib-only imports, `3` selected direct `Equiv.Perm (Fin n)` compared theorems in [`comparator.json`](comparator.json)) or the full proof-free specification **[`BigDescents/BigDescentStatement.lean`](BigDescents/BigDescentStatement.lean)** (`294` lines) alongside the line-by-line audit map in **[`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)**:

1. **Zero proof code & Mathlib-only imports:** `Challenge.lean` imports only `3` standard Mathlib modules (`Polynomial.Splits`, `Basic.Real.Basic`, `GroupTheory.Perm.Fin`, lines `3–5`); `BigDescents/BigDescentStatement.lean` imports only `5` standard Mathlib modules (`Polynomial.Splits`, `Trigonometric.Basic`, `Data.Fin.Rev`, `Nat.Choose.Basic`, `GroupTheory.Perm.Fin`, lines `3–7`; zero local proof imports, zero `theorem`/`lemma`/`example`/`by`/`sorry`/`axiom`/`native_decide`).
2. **Exact primary-source fidelity:** Lines `72–177` of `BigDescentStatement.lean` define `bdes`, `ContainsPat`, `AvoidsPat`, `AvoidsSet`, `avoidingPerms`, `bigDescentPoly`, `revComp`, all six patterns `pat123`..`pat321`, `deg132`, `B123Formula`, `B213_231Formula`, `IsRealRooted` (Mathlib 4.36 parameterless `P.Splits`), `HasSimpleNegativeRoots`, and Wagner–Alexandersson `StrictInterlaces`; lines `184–290` declare all `6` headline `Prop`s bundled as `BigDescentsMasterStatement`.
3. **Fail-closed kernel & `.olean` lock:** `scripts/check_axioms.lean` enforces compile-time definitional equality between `BigDescents.bigDescentsMaster_proved` and `BigDescents/BigDescentStatement.lean`, and exits non-zero if any of `89` audited principal theorems uses an axiom outside `{propext, Classical.choice, Quot.sound}`; CI compiles all `15` modules strictly serially in topological order (`timeout-minutes: 90`) and replays all `15` compiled `.olean` modules sequentially via `lake env leanchecker -v`.
4. **Transparent prior-art & external-bridge separation:** Every novel breakthrough (`{132}`/`{213}` and `{231, 321}`/`{312, 321}`), `{213, 231}`/`{132, 312}`, all four trivial 2-pattern classes, and the excluded `B_7(t; 123, 132)` witness are proved directly on `Equiv.Perm (Fin n)` with zero external bridge; prior art (`[ERZ26]` Thm 4.5 for `{231}`/`{312}`, Alexandersson Oct 2026 Lean proof for `{321}`) and published combinatorial bridges (`[ERZ26]` Thms 2.13, 3.3, 3.8) are explicitly separated and attributed.

---

## 1. Main Theorems Formalized & Explicit Attribution

For $`\pi \in \mathfrak{S}_n`$, let $`\operatorname{bdes}(\pi) := \lvert\{k \in [n-1] : \pi_k > \pi_{k+1} + 1\}\rvert`$ and $`B_n(t; \Pi) := \sum_{\pi \in \mathfrak{S}_n(\Pi)} t^{\operatorname{bdes}(\pi)}`$.

1. **Main Theorems 1A & 1B — Resolution of the Sole Open Single-Pattern Class `{132}` & `{213}` (`mainTheorem1A_proved`, `mainTheorem1B_proved`):**
   - Directly on `Equiv.Perm (Fin n)`, for every $`n \ge 0`$, $`B_n(t; 132) = B_n(t; 213)`$ has simple strictly negative real roots (`HasSimpleNegativeRoots`, hence `IsRealRooted`), with exact degree $`d_n = \lfloor (2n - 2)/3 \rfloor`$ and constant term $`B_n(0; 132) = n`$ for all $`n \ge 1`$.
   - Moreover, for every $`n \ge 2`$, $`B_n(t; 132) \prec_{\mathrm{strict}} B_{n+1}(t; 132)`$ and $`B_n(t; 213) \prec_{\mathrm{strict}} B_{n+1}(t; 213)`$ in the Wagner `[Wag92]` / Alexandersson convention.
   - **Method:** Combines `2,223` pure-`Nat` alternating-bracket certificates (`n = 3..59`, max $p = 3{,}707$, max $q = 6{,}356$, single kernel `rfl` `cert_all_3_59`) with equianharmonic ($I = 0$) Ferrari $`\sigma`$-parameterization, $`d_r`$-elimination ($`\lvert(\sigma^2 - c) + i\sigma d_c\rvert^2 \equiv 3\tau^2`$), $`z = 1/s`$ rationalization, 4-rectangle rotated-slit Cauchy–Goursat contour integration, `13` pure-`Int` fixed-scale `FerrariZBox` certificates ($S = 4096$), the $`90^\circ`$ interlacing operator $`D_n`$, derivative-free Vieta + $`\sigma_{\mathrm{hi}}`$ phase trapping, and two-range (`[60, 74]` & `[75, ∞)`) antitone closure ($`e_B^2 + e_D^2 < 1`$).

2. **Main Theorem 2 — Non-Trivial 2-Pattern Class `{231, 321}` & `{312, 321}` (`mainTheorem2_master`):**
   - Directly on `Equiv.Perm (Fin n)` via `[ERZ26]` Thm 3.10 ($`B_{n+3} = 2 B_{n+2} - (1 - t) B_n`$), for every $`n \ge 0`$, $`B_n(t; 231, 321) = B_n(t; 312, 321)`$ has simple strictly negative real roots of exact degree $`\lfloor n/3 \rfloor`$ with every root strictly below $`-\frac{5}{27}`$, and satisfies strict consecutive interlacing for all $`n \ge 3`$.
   - **Method:** Depressed-cubic partial fractions on $`\theta \in (0, \pi/3)`$ with an exact Bernstein positivity identity in $`r_0 = (4\cos^2\theta - 1)/2`$ (coefficients `[13, 283, 267, 88, 10]`) proving $`e_B^2 + e_D^2 < 1`$ for all $`n \ge 2`$ with zero margin loss as $`\theta \to (\pi/3)^-`$.

3. **Main Theorem 3 — Companion Classes & Excluded Witness (`mainTheorem3_master`):**
   - Direct `Equiv.Perm (Fin n)` proof of `[ERZ26]` Thm 3.1 for `{213, 231}` / `{132, 312}`, exact roots $`-\tan^2(j\pi/n)`$, and strict consecutive interlacing ($`n \ge 1`$).
   - Formula-level Jacobi/Favard proof of simple negative roots ($`n \ge 0`$) and strict consecutive interlacing ($`n \ge 2`$) for `B123Formula n` (`[ERZ26]` Thm 2.13, attributing Bala OEIS `A108838`).
   - Direct `Equiv.Perm (Fin n)` proofs for all four trivial 2-pattern classes (`[ERZ26]` Props 3.12–3.15, including $`B_4(t; 123, 321) = (t + 1)^2`$ and Erdős–Szekeres $`B_n = 0`$ for $`n \ge 5`$).
   - Direct `Equiv.Perm (Fin 7)` proof of $`B_7(t; 123, 132) = t^4 + 16 t^3 + 31 t^2 + 14 t + 2`$ (`[ERZ26]` Thm 3.5) and derivative-free shifted-Vieta proof (`B_7(-1 - x) = x^4 - 12 x^3 - 11 x^2 + 4 x + 4`, $`e_2 = -11 < 0`$) of `¬ IsRealRooted`.

4. **Prior Art, Published Bridges, Zero-Polynomial Convention & Priority Scope:**
   - **Prior art (not re-formalized here):** `[ERZ26]` Theorem 4.5 for single-pattern class `[{231}] = {231, 312}`, and Per Alexandersson (Oct 2026, `PerAlexandersson/RealRooted/theorems/big-descents-321/`) Lean proof for `[{321}] = {321}`.
   - **Published combinatorial bridges (not re-formalized on `Equiv.Perm (Fin n)` here; NOT assumed in any Lean theorem):** `[ERZ26]` Theorem 2.13 (`bigDescentPoly n {pat123} = B123Formula n`), Theorem 3.3 (`{213, 312}`/`{132, 231}` `bdes`-Wilf equivalence to `{213, 231}`), and Theorem 3.8 (excluded `{132, 213}` `bdes`-Wilf equivalence to `{123, 132}`).
   - **Zero-polynomial convention for `{123, 321}` (`n ≥ 5`) & Conjecture 4.4 closure reconciliation:** In `[ERZ26]` §4.2, a real polynomial is called *real-rooted* if all of its roots are real (with no nonzero restriction), and `[ERZ26]` immediately states after Conjecture 4.4 that all Section 3.6 pattern sets—including Proposition 3.15's `{123, 321}`, where $\mathfrak{S}_n(123, 321) = \emptyset$ and hence $B_n(t; 123, 321) = 0$ identically for all $n \ge 5$ by Erdős–Szekeres—are real-rooted for trivial reasons (following the standard convention that the zero polynomial is vacuously real-rooted). In Lean, our definition `IsRealRooted P := P ≠ 0 ∧ P.Splits` deliberately excludes `P = 0`; accordingly, our companion `MainTheorem3Statement` proves `IsRealRooted (bigDescentPoly n {pat123, pat321})` for every `n ≤ 4` (with `B_4 = (t + 1)^2`) and `bigDescentPoly n {pat123, pat321} = 0` for every `n ≥ 5`. Under `[ERZ26]`'s zero-polynomial convention (equivalently, restricting nonzero `IsRealRooted` to all `n` with `S_n(Π) ≠ ∅`), combining `BigDescentsMasterStatement` with the prior art and published bridges above covers every `|Π| ∈ {1, 2}` class of Conjecture 4.4; archival `paper/Main.tex` (preserved verbatim from immutable `v1.0.0`) should be read with this convention made explicit.
   - **Literature & priority qualification:** The three compared theorems (`mainTheorem1A_proved`, `mainTheorem1B_proved`, `mainTheorem2_master`) were developed in the accompanying work to address `[ERZ26]` Conjecture 4.4 and Alexandersson's `2026-12-04` open-problem catalog (separating `[ERZ26]` Thm 4.5, Alexandersson's `{321}` proof, and Tran's related work). Because no exhaustive literature search across the wider combinatorics and real-rootedness literature was conducted for the full package—including strict consecutive interlacing—global priority relative to the broader literature outside these cited anchors is not claimed and remains unknown.

### Explicit Open Boundaries Preserved
- **`[ERZ26]` Conjecture 4.6:** Log-concavity of $`B_n(t; 123, 132)`$ for all $`n \ge 0`$ remains open.
- **`[ERZ26]` Problems 4.2–4.3:** Real-rootedness for $`\lvert\Pi\rvert \ge 3`$ and general $r$-descents ($r \ge 2$) remains open.
- **Purely combinatorial interlacing proof for `{132}`:** Finding a non-analytic interlacing-family proof without contour integration remains open.
- **Direct `Equiv.Perm (Fin n)` bijections for `[ERZ26]` Theorems 2.13, 3.3, and 3.8:** Left as companion formalization tasks.

---

## 2. Repository Layout

| Path | Lines | Src Thms | Kernel Thms | Scope |
| :--- | ---: | ---: | ---: | :--- |
| [`Challenge.lean`](Challenge.lean) | 171 | — | — | **Palomar Challenge** (3 explicit Mathlib imports; 3 selected direct `Equiv.Perm` compared thms) |
| [`Solution.lean`](Solution.lean) | 10 | 0 | 0 | **Palomar Solution** re-exporting `BigDescents` (`comparator.json`, `enable_nanoda`) |
| [`BigDescents/BigDescentStatement.lean`](BigDescents/BigDescentStatement.lean) | 294 | 0 | 0 | **Proof-free** Mathlib-only full specification (6 headline `Prop`s) |
| [`BigDescents/BigDescentCombinatorics.lean`](BigDescents/BigDescentCombinatorics.lean) | 2,013 | 86 | 87 | `revComp` invariance, `{132}` bijection, `dp132Table`, GF |
| [`BigDescents/BigDescentFerrari.lean`](BigDescents/BigDescentFerrari.lean) | 1,736 | 107 | 113 | $I = 0$ Ferrari $`\sigma`$-param, $`d_r`$-free identities, `ZIv`/`FerrariZBox` |
| [`BigDescents/BigDescentPhase.lean`](BigDescents/BigDescentPhase.lean) | 1,295 | 23 | 23 | 4th-quadrant ray invariance, $`\psi \in (-\pi, -\frac{\pi}{2})`$, $`\psi > -\frac{2\pi}{3}`$ |
| [`BigDescents/BigDescentBranches.lean`](BigDescents/BigDescentBranches.lean) | 1,021 | 49 | 49 | Wallis/Beta `Jbeta`, rotated square roots `SD1..SD4`, `Brect` |
| [`BigDescents/BigDescentCauchy.lean`](BigDescents/BigDescentCauchy.lean) | 1,897 | 44 | 44 | $`z = 1/s`$ continuation, 4-rect Cauchy–Goursat, exact 2-cut formula |
| [`BigDescents/BigDescentEnvelopes.lean`](BigDescents/BigDescentEnvelopes.lean) | 2,022 | 58 | 58 | $`d_r`$-free envelopes `fA..fM0`, `fkap_wedge`, analytic tails |
| [`BigDescents/BigDescentBoxes.lean`](BigDescents/BigDescentBoxes.lean) | 1,963 | 49 | 56 | `13` pure-`Int` box certs (`S = 4096`), unified 3-regime bounds |
| [`BigDescents/BigDescentBounds.lean`](BigDescents/BigDescentBounds.lean) | 2,257 | 64 | 64 | Remainder `eB`, phase fences, **Main Thm 1A (`n ≥ 60`)** |
| [`BigDescents/BigDescent231_321.lean`](BigDescents/BigDescent231_321.lean) | 1,800 | 40 | 40 | `{231, 321}` bijection, depressed cubic, Bernstein witness, **Main Thm 2** |
| [`BigDescents/BigDescentInterlacing.lean`](BigDescents/BigDescentInterlacing.lean) | 2,023 | 40 | 40 | $`90^\circ`$ operator `Dop`, Vieta trap, 2-range closure, **Main Thm 1B (`n ≥ 60`)** |
| [`BigDescents/BigDescentFiniteCerts.lean`](BigDescents/BigDescentFiniteCerts.lean) | 809 | 13 | 13 | `2,223` pure-`Nat` brackets (`n = 3..59`) single `rfl` **Main Thms 1A/1B (`n ≤ 59`)** |
| [`BigDescents/BigDescentCompanions.lean`](BigDescents/BigDescentCompanions.lean) | 1,415 | 45 | 45 | `{213, 231}` exact $`-\tan^2(j\pi/n)`$ roots; `{123}` Favard/Jacobi |
| [`BigDescents/BigDescentTrivialB7.lean`](BigDescents/BigDescentTrivialB7.lean) | 1,081 | 38 | 38 | 4 trivial classes (Erdős–Szekeres), $`B_7`$ shifted-Vieta, **Main Thm 3** |
| [`BigDescents/Master.lean`](BigDescents/Master.lean) | 119 | 7 | 7 | Master assembly `bigDescentsMaster_proved : BigDescentsMasterStatement` |
| [`BigDescents.lean`](BigDescents.lean) | 28 | 0 | 0 | Thin barrel re-exporting all 15 acyclic submodules |
| [`scripts/check_axioms.lean`](scripts/check_axioms.lean) | — | — | — | Compile-time `BigDescentStatement.lean` locks + fail-closed `Lean.collectAxioms` (89 thms) |
| [`formalization.yaml`](formalization.yaml) | — | — | — | Mathlib-initiative `v0.4` formalization metadata (Track-2 original proof) |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | — | — | — | `[ERZ26]` ↔ `BigDescentStatement.lean` line map, Trust Base & attribution |
| [`.github/workflows/verify.yml`](.github/workflows/verify.yml) | — | — | — | Archival CI (`main`, unchanged): serial topological `lake build`, `check_axioms`, `leanchecker`, `pytest` |
| [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) | — | — | — | Official Palomar Mechanical Preflight (`palomar` branch; `con-ron` + `NanoDa`) |
| `verify/` | — | — | — | Pure Python 3.10+ stdlib exact verifier (`9/9` math checks, `8/8` `pytest`, `max_abs_error = 0`) |
| `paper/Main.tex` | — | — | — | Archival `v1.0.0` self-contained full-proof manuscript (immutable) |

*(Total standalone Lean 4.36.0 library: `21,773` lines across `15` strictly acyclic `module` files [`21,745` lines] plus `28`-line thin barrel `BigDescents.lean`, `663` source / `677` kernel theorems, `3,183` kernel declarations in independent namespace `BigDescents`; plus Palomar entry files `Challenge.lean` [`171` lines] and `Solution.lean` [`10` lines].)*

---

## 3. Quick Reproduction

### Lean 4.36.0 Kernel, Fail-Closed Axiom Audit & `.olean` Replay
Requires [elan / Lean 4.36.0](https://github.com/leanprover/elan) matching `lean-toolchain` and pinned Mathlib4 (`lake-manifest.json`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). Build all `15` modules **serially** in topological order on 16 GB RAM machines:
```bash
lake exe cache get
for mod in \
  BigDescents.BigDescentStatement BigDescents.BigDescentCombinatorics \
  BigDescents.BigDescentFerrari BigDescents.BigDescentPhase \
  BigDescents.BigDescentBranches BigDescents.BigDescentCauchy \
  BigDescents.BigDescentEnvelopes BigDescents.BigDescentBoxes \
  BigDescents.BigDescentBounds BigDescents.BigDescent231_321 \
  BigDescents.BigDescentInterlacing BigDescents.BigDescentFiniteCerts \
  BigDescents.BigDescentCompanions BigDescents.BigDescentTrivialB7 \
  BigDescents.Master; do
  lake build "$mod"
done
lake build
lake env lean scripts/check_axioms.lean
for mod in \
  BigDescents.BigDescentStatement BigDescents.BigDescentCombinatorics \
  BigDescents.BigDescentFerrari BigDescents.BigDescentPhase \
  BigDescents.BigDescentBranches BigDescents.BigDescentCauchy \
  BigDescents.BigDescentEnvelopes BigDescents.BigDescentBoxes \
  BigDescents.BigDescentBounds BigDescents.BigDescent231_321 \
  BigDescents.BigDescentInterlacing BigDescents.BigDescentFiniteCerts \
  BigDescents.BigDescentCompanions BigDescents.BigDescentTrivialB7 \
  BigDescents.Master; do
  lake env leanchecker -v "$mod"
done
```

### Exact Python Verification Suite (Pure Standard Library)
Requires **Python 3.10+ standard library only** (zero external runtime dependencies; see `verify/requirements.txt`; `pytest` is used solely to run the unit tests). Uses 100% exact integer/`Fraction`/polynomial arithmetic (`max_abs_error = 0`):
```bash
python verify/run_verify.py
pytest verify/test_repro.py -v
```

### Manuscript Compilation
```bash
pdflatex paper/Main.tex
pdflatex paper/Main.tex
```

---

## 4. AI-Assistance and Methodology Disclosure

In the interest of complete scholarly transparency regarding attribution: exploratory proof design (including the equianharmonic $I = 0$ Ferrari $`\sigma`$-parameterization and $`d_r`$-elimination identities, the 4-rectangle rotated-slit Cauchy–Goursat contour reduction, the `13` pure-`Int` `FerrariZBox` compact certificates, the $`90^\circ`$ interlacing operator $`D_n`$ with two-range antitone closure, the `2,223` pure-`Nat` finite alternating brackets, and the exact Bernstein positivity witness for `{231, 321}`), the Lean 4.36.0 + Mathlib4 formalization, the pure-stdlib Python verification suite, and the drafting of the manuscript text (`paper/Main.tex`) were predominantly AI-assisted using Google Antigravity under the direction of the author. The human author selected the open big-descent real-rootedness conjecture from Elizalde, Rivera Jr., and Zhuang (`[ERZ26]`) and Per Alexandersson's open-problem catalog, established mathematical soundness and zero-shortcut kernel constraints (zero `sorry`, zero custom axioms, zero `native_decide`), audited the proof-free specification [`BigDescents/BigDescentStatement.lean`](BigDescents/BigDescentStatement.lean) line-by-line against `[ERZ26]` (`REVIEW_GUIDE.md`), verified explicit attribution of prior art (`[ERZ26]` Thm 4.5 and Alexandersson's `{321}` proof) and published combinatorial bridges (`[ERZ26]` Thms 2.13, 3.3, 3.8), and enforced honest preservation of all four open boundaries throughout. **All formal proofs across all 15 declaration modules are checked solely by the Lean 4.36.0 kernel** (typechecking against `mathlib4 v4.36.0` using only `propext`, `Classical.choice`, and `Quot.sound`, with fail-closed `Lean.collectAxioms` enforcement in `scripts/check_axioms.lean` and sequential `lake env leanchecker -v` `.olean` replays), while the 3 selected declarations in [`comparator.json`](comparator.json) are additionally configured for independent Palomar Comparator verification (`con-ron` and `NanoDa` replays via `.github/workflows/palomar-preflight.yml` and Palomar Registry). As a **supplementary** diagnostic (not a substitute for proof checking), the standalone pure-stdlib Python suite (`verify/repro_engine.py`, `verify/test_repro.py`) independently checks selected algebraic identities, all `2,223` finite alternating-bracket certificates, small-`n` permutation enumerations, and a static source audit (`max_abs_error = 0`). Confirming that the formal definitions match the intended statements of `[ERZ26]` remains for human review via `Challenge.lean`, `BigDescents/BigDescentStatement.lean`, and `REVIEW_GUIDE.md`.

---

## 5. Citation

- **Zenodo Concept DOI (all versions):** `https://doi.org/10.5281/zenodo.24854627`
- **Zenodo Version DOI (`v1.0.0`):** `https://doi.org/10.5281/zenodo.24854628`
- **Repository:** `https://github.com/kpcpark/big-descents-real-rooted`
- **Primary Sources:**
  - Sergi Elizalde, Johnny Rivera Jr., and Yan Zhuang, *Counting Pattern-Avoiding Permutations by Big Descents*, *Annals of Combinatorics* (2026), DOI `10.1007/s00026-026-00805-1`, `arXiv:2408.15111v2`.
  - Per Alexandersson, *Real-rooted polynomials: open problems* (`2026-12-04`) and *Interlacing polynomials* (`symmetricfunctions.com`).

```bibtex
@misc{Lee2026BigDescents,
  author       = {Yoon-Jong Lee},
  title        = {Real-Rootedness and Strict Consecutive Interlacing for Pattern-Avoiding Big-Descent Polynomials: Resolution of Elizalde--Rivera--Zhuang Conjecture 4.4},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.24854628},
  url          = {https://doi.org/10.5281/zenodo.24854627}
}
```
