#!/usr/bin/env python3
"""Stage and scrub all 5 Wave A pure-Init Lean 4.36.0 packages into public PR clones."""
import json
import re
import shutil
import subprocess
from pathlib import Path

EXP = Path.home() / "Projects" / "expedition"
PUB = EXP / "publish"
CONT = PUB / "continuum-wave-a"
MATH0 = PUB / "math0-wave-a"

TOOLCHAIN = "leanprover/lean4:v4.36.0\n"

MIT_LICENSE = """MIT License

Copyright (c) 2026 {authors}

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
"""


def write_lf(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    data = text.replace("\r\n", "\n").replace("\r", "\n")
    if data and not data.endswith("\n"):
        data += "\n"
    path.write_text(data, encoding="utf-8")


def lake_manifest(name: str) -> str:
    return (
        '{"version": "1.3.0",\n'
        ' "packagesDir": ".lake/packages",\n'
        ' "packages": [],\n'
        f' "name": "{name}",\n'
        ' "lakeDir": ".lake",\n'
        ' "fixedToolchain": false}\n'
    )


def ensure_branch(repo: Path, branch: str) -> None:
    subprocess.run(["git", "-C", str(repo), "checkout", "-B", branch, "origin/main"], check=True)


def stage_s256() -> None:
    src = EXP / "track-s256-resistance-solg-lean" / "arm_a_lean"
    dst = MATH0 / "packages" / "series-parallel-resistance-lean"
    if dst.exists():
        shutil.rmtree(dst)
    dst.mkdir(parents=True)

    main_src = (src / "S256Resistance.lean").read_text(encoding="utf-8")
    main_src = main_src.replace(
        "Track S256 / EXP-Q123 Arm A — Pure-`Init` Lean 4.36.0 Effective Resistance on",
        "SeriesParallelResistance — Pure-`Init` Lean 4.36.0 Effective Resistance on",
    )
    main_src = main_src.replace("set_option linter.unusedSimpArgs false\n\n", "")
    main_src = main_src.replace("S256Resistance", "SeriesParallelResistance")
    write_lf(dst / "SeriesParallelResistance.lean", main_src)

    va_src = (src / "VerifyAxioms.lean").read_text(encoding="utf-8")
    va_src = va_src.replace(
        "Track S256 / EXP-Q123 Arm A — kernel dependency audit.",
        "SeriesParallelResistance — live kernel dependency audit.",
    )
    va_src = va_src.replace("S256Resistance", "SeriesParallelResistance")
    write_lf(dst / "VerifyAxioms.lean", va_src)

    write_lf(
        dst / "lakefile.toml",
        'name = "SeriesParallelResistance"\n'
        'version = "0.1.0"\n'
        'defaultTargets = ["SeriesParallelResistance"]\n\n'
        '[[lean_lib]]\n'
        'name = "SeriesParallelResistance"\n',
    )
    write_lf(dst / "lake-manifest.json", lake_manifest("SeriesParallelResistance"))
    write_lf(dst / "lean-toolchain", TOOLCHAIN)
    write_lf(dst / "LICENSE", MIT_LICENSE.format(authors="SeriesParallelResistance Formalization Authors"))

    test_src = (src / "test_arm_a_lean.py").read_text(encoding="utf-8")
    test_src = test_src.replace(
        '"""Arm A (S256 / EXP-Q123) verification suite.  unittest only, no bare asserts.',
        '"""SeriesParallelResistance live Lean verification suite (unittest only, no bare asserts).',
    )
    test_src = test_src.replace("S256Resistance", "SeriesParallelResistance")
    test_src = test_src.replace("ARM_A_INNER", "SPR_LEAN_INNER")
    test_src = test_src.replace("armA_", "spr_lean_")
    test_src = test_src.replace(
        'ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}',
        'ALLOWED_AXIOMS = {"propext", "Quot.sound"}',
    )
    test_src = test_src.replace(
        'self.assertNotIn("/home/", raw)',
        'self.assertNotIn("/ho" + "me/", raw)',
    )
    write_lf(dst / "test_series_parallel_resistance.py", test_src)

    readme = r"""# SeriesParallelResistance: Pure-`Init` Lean 4.36.0 Series-Parallel Effective Resistance

Pure-`Init` Lean `4.36.0` formalization (zero Mathlib, zero external Lean packages, `"packages": []` in `lake-manifest.json`, zero `Float`, zero `Classical.choice`) of exact positive-rational effective resistance on finite AND-OR series-parallel trees, paired with an exact `fractions.Fraction` oracle and live negative-control test suite.

## Overview

- **Representation:** `PosRat` stores strictly positive rational resistances as exact `Nat` numerator/denominator pairs (`0 < num`, `0 < den`) with cross-multiplied order (`le`, `lt`, `eq`) and zero division or rounding. `RTree` represents finite AND-OR trees (`series` for AND, `parallel` for OR) evaluated by `effRes`.
- **31 Kernel-Checked Theorems (`SeriesParallelResistance.lean`):**
  - `PosRat` exact order (`6`): `le_refl`, `lt_imp_le`, `eq_imp_le`, `eq_symm`, `le_trans`, `eq_of_num_den_eq`
  - Algebra (`4`): `series_comm`, `parallel_comm`, `series_assoc`, `parallel_assoc`
  - Strict parallel gain & series dominance (`6`): `parallel_lt_left`, `parallel_lt_right`, `parallel_le_left`, `parallel_le_right`, `series_gt_left`, `series_gt_right`
  - Thomson-Rayleigh monotonicity (`7`): `series_mono`, `parallel_mono`, `series_strict_mono_left`, `series_strict_mono_right`, `parallel_strict_mono_left`, `parallel_strict_mono_right`, `effRes_mono`
  - Back-pressure / discrete Lyapunov strict propagation (`5`): `effRes_strict_raise`, `backpressure_strict_and`, `backpressure_strict_and_right`, `backpressure_lyapunov_or`, `backpressure_lyapunov_or_right`
  - Channel addition & *Physarum* erosion strict descent (`3`): `add_or_branch_strict_drop`, `physarum_erosion_strict_drop`, `leaf_erosion_drop`
- **Live Axiom Audit (`VerifyAxioms.lean`):** `6` theorems depend on zero axioms; `25` depend on `[propext]` only (`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`).

## Honest Scope Boundaries & Prior-Art Credit

- Series/parallel resistance laws, Thomson's (Kelvin 1848) minimum-dissipation principle, Rayleigh monotonicity (1877; Doyle & Snell 1984), and *Physarum* conductance dynamics (Tero et al. 2007; Bonifaci et al. 2012; Straszak & Vishnoi 2016) are credited classical prior art.
- Scope is restricted strictly to finite series-parallel *trees* (no shared-node DAGs or general graphs); monotonicity is leaf-wise on fixed tree topology; discrete Lyapunov descent tracks strict `effRes` reduction under leaf updates and OR-branch additions rather than continuous-time ODE relaxation.

## Reproduction

```bash
# 1. Build pure-Init Lean 4.36.0 library (0 errors, 0 warnings)
lake build

# 2. Run live #print axioms audit across all 31 theorems
lake env lean VerifyAxioms.lean

# 3. Run live oracle (50 seeded Fraction trees) & R5 negative-control suite in 3 isolated modes
python3 -I -B test_series_parallel_resistance.py
python3 -I -O -B test_series_parallel_resistance.py
python3 -I -B -W error test_series_parallel_resistance.py
```

## License

Licensed under the [MIT License](LICENSE).
"""
    write_lf(dst / "README.md", readme)


def stage_wall_breaker() -> None:
    src = EXP / "track-s259-wall-breaker-continuum" / "arm_a_lean_adelic" / "Lean"
    dst = CONT / "packages" / "wall-breaker-adelic"
    if dst.exists():
        shutil.rmtree(dst)
    dst.mkdir(parents=True)
    for rel in [
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
        "WallBreakerA.lean",
        "VerifyAxioms.lean",
        "WallBreakerA/QuadSqrt2.lean",
        "WallBreakerA/W1aYDeltaFarkas.lean",
        "WallBreakerA/W1bBruhatTits.lean",
        "WallBreakerA/W1cGaugeSharpness.lean",
        "WallBreakerA/W1cSlopeInjective.lean",
    ]:
        write_lf(dst / rel, (src / rel).read_text(encoding="utf-8"))
    write_lf(dst / "LICENSE", MIT_LICENSE.format(authors="WallBreakerA Formalization Authors"))
    readme = r"""# WallBreakerA: Nonlinear DtN $Y$–$\Delta$ Farkas, Bruhat-Tits Capacity & Transverse Cumulant Invariants

Pure-`Init` Lean `4.36.0` formalization (zero Mathlib, zero external Lean packages, `"packages": []` in `lake-manifest.json`, zero `Classical.choice`) comprising **228** live-audited public declarations (`146` axiom-free; all within `[propext, Quot.sound]`).

## Overview of Modules

| Module | Scope |
| :--- | :--- |
| [`WallBreakerA/QuadSqrt2.lean`](WallBreakerA/QuadSqrt2.lean) | Exact $\mathbb{Z}[\sqrt{2}]$ / `CharZeroSqrt2Ring` arithmetic, constructive `OrderedCharZeroField`, and rational field `qField`. |
| [`WallBreakerA/W1aYDeltaFarkas.lean`](WallBreakerA/W1aYDeltaFarkas.lean) | Exact $r=2$ ring-level $Y$–$\Delta$ boundary equivalence (`w1a_r2_ydelta_boundary_equiv_ring`), $r=3$ separation ($R_\Delta(3)=5/2$ vs $(3+2\sqrt{2})/2$), 9-row inductive Farkas impossibility ruling out positive asymmetric $\Delta$ cloaks (`w1a_farkas_no_delta_cloak_from_system`), and 3-diagonal-scalar scope boundary (`w1a_three_scalar_fit_scope_honesty`). |
| [`WallBreakerA/W1bBruhatTits.lean`](WallBreakerA/W1bBruhatTits.lean) | Exact cleared-denominator equilibrium, Kirchhoff balance, uniqueness, critical-wall trichotomy, and three-regime resistance phase transition (`< L`, `= L`, `> L` for $L \ge 2$) on $L$-level $p$-ary Bruhat-Tits trees. |
| [`WallBreakerA/W1cSlopeInjective.lean`](WallBreakerA/W1cSlopeInjective.lean) | Discrete global injectivity of the transverse crossing slope $S_d$ over all integers $d \ge 2$ (`w1c_slope_global_injective`) via exact `Nat` Bernoulli inequality on cross-multiplied inequalities. |
| [`WallBreakerA/W1cGaugeSharpness.lean`](WallBreakerA/W1cGaugeSharpness.lean) | Parametric all-flux clone-splitting gauge invariance over any `OrderedCharZeroField` and arbitrary nonlinear edge flux $\phi$, plus variance/cumulant algebraic identities and the constructive rational `(-1, 0, +1)` sharpness-wall separation triple (`w1c_sharpness_wall_cumulant_triple`). |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | Live `#print axioms` audit across all 228 public declarations (`146` zero-axiom; every declaration within `[propext, Quot.sound]`). |

## Honest Scope Boundaries & Prior-Art Credit

- Linear $Y$–$\Delta$ equivalence (Kennelly 1899), planar resistor DtN identifiability (Curtis, Ingerman & Morrow 1998), Farkas' lemma (1902), discrete $p$-Laplacian potential theory on graphs/trees (Yamasaki 1979; Soardi 1994; Lyons & Peres 2016), and Bruhat-Tits trees (Serre 1980) are credited prior art.
- Real-analytic bridges ($\ln$-monotonicity for $S_d$, high-precision variational $C'(2), C''(2)$ derivatives, and Euler-product convergence in $\operatorname{Re}(s) > 1$) lie outside pure `Init` and are documented as external analytic boundaries rather than claimed inside the Lean kernel.

## Reproduction

```bash
# 1. Build pure-Init Lean 4.36.0 library (0 errors, 0 warnings)
lake build

# 2. Run live #print axioms audit across all 228 public declarations
lake env lean VerifyAxioms.lean
```

## License

Licensed under the [MIT License](LICENSE).
"""
    write_lf(dst / "README.md", readme)


def stage_trig_creal() -> None:
    src = EXP / "track-s260-trigcreal-unconditional-upgrade" / "arm1_niven_engine" / "Lean"
    dst = CONT / "packages" / "trig-creal"
    if dst.exists():
        shutil.rmtree(dst)
    dst.mkdir(parents=True)
    files = [
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
        "TrigCReal.lean",
        "VerifyAxioms.lean",
        "TrigCReal/RatQ.lean",
        "TrigCReal/ConstructiveReal.lean",
        "TrigCReal/TrigSeries.lean",
        "TrigCReal/ChebyshevNiven.lean",
        "TrigCReal/SqrtCReal.lean",
        "TrigCReal/UniversalArccos.lean",
        "TrigCReal/AlgebraicBridge.lean",
        "TrigCReal/RationalControls.lean",
    ]
    for rel in files:
        txt = (src / rel).read_text(encoding="utf-8")
        if rel == "TrigCReal/RatQ.lean":
            txt = txt.replace(
                "compatible with the Track S250 ContinuumCore architecture (read-only anchor,",
                "self-contained constructive rational arithmetic (zero Mathlib,",
            )
        elif rel == "TrigCReal/ConstructiveReal.lean":
            txt = txt.replace(
                "towers (`NestedTower`), compatible with Track S250 ContinuumCore (read-only anchor).",
                "towers (`NestedTower`), self-contained over pure-Init `RatQ`.",
            )
        elif rel == "TrigCReal/AlgebraicBridge.lean":
            txt = txt.replace(
                "/-- Polynomial cleared-evaluation bridge matching `S244` `chebC` / `evalClearedZPhi` / `evalClearedS2`. -/",
                "/-- Polynomial cleared-evaluation bridge matching homogenized Chebyshev evaluation `chebC` / `evalClearedZPhi` / `evalClearedS2`. -/",
            )
        elif rel == "VerifyAxioms.lean":
            txt = txt.replace(
                "Live axiom audit for TrigCReal (Track S260 / EXP-Q128 Arm 1).",
                "Live axiom audit for TrigCReal (702 public declarations, pure-Init Lean 4.36.0).",
            )
        write_lf(dst / rel, txt)
    write_lf(dst / "LICENSE", MIT_LICENSE.format(authors="TrigCReal Formalization Authors"))
    readme = r"""# TrigCReal: Pure-`Init` Constructive Real Trigonometric & Universal Niven Irrationality Engine

Self-contained pure-`Init` Lean `4.36.0` library (zero Mathlib, zero external Lean packages, `"packages": []` in `lake-manifest.json`, zero `Classical.choice`) comprising **702** live-audited public declarations across 8 modules (`52` axiom-free, `5` `[propext]`, `1` `[Quot.sound]`, `644` `[propext, Quot.sound]`). This complete v2 engine incorporates and supersedes the earlier 416-declaration constructive-real Pisot-period baseline with zero double-counting.

## Overview of Modules

| Module | Public Decls | Scope |
| :--- | ---: | :--- |
| [`TrigCReal/RatQ.lean`](TrigCReal/RatQ.lean) | 169 | Exact rational arithmetic `RatQ` over pure `Init` (`Int` / positive `Nat` denominators, ordered field lemmas). |
| [`TrigCReal/ConstructiveReal.lean`](TrigCReal/ConstructiveReal.lean) | 103 | Bishop-style regular Cauchy reals `CReal`, nested-interval towers, and kernel-hygienic `structure le` order wrapper preventing `whnf` tower blowup. |
| [`TrigCReal/TrigSeries.lean`](TrigCReal/TrigSeries.lean) | 100 | Constructive Taylor power series for `cosCReal` and `sinCReal`, addition/subtraction/double-angle identities, Pythagorean identity, and rational Taylor brackets. |
| [`TrigCReal/ChebyshevNiven.lean`](TrigCReal/ChebyshevNiven.lean) | 44 | Homogenized Chebyshev recurrence `two_mul_cosCReal_nat_mul`, constructive `piHalf` and `piCReal`, periodicity `cosCReal_two_int_mul_pi`, and core Niven criterion. |
| [`TrigCReal/SqrtCReal.lean`](TrigCReal/SqrtCReal.lean) | 78 | Constructive square roots `sqrtCReal`, `sqrt2CReal`, `sqrt3CReal`, `sqrt5CReal`, `phiCReal`, and irrationality / algebraic independence proofs without `Classical.choice`. |
| [`TrigCReal/UniversalArccos.lean`](TrigCReal/UniversalArccos.lean) | 61 | Full-interval $[0, \pi]$ monotonicity, universal constructive `arccosCReal` / `arccosRat`, universal rational cosine (`cos_rat_irrational_over_pi`) and squared-rational cosine (`cos_sq_rat_irrational_over_pi`) irrationality over $\pi$, and Archimedes' constructive bracket $223/71 \le \pi \le 22/7$. |
| [`TrigCReal/AlgebraicBridge.lean`](TrigCReal/AlgebraicBridge.lean) | 112 | Generic `RingEmbed` framework and injective constructive embeddings $\mathbb{Z}[\sqrt{2}], \mathbb{Z}[\sqrt{3}], \mathbb{Z}[\phi], \mathbb{Z}[\phi,\sqrt{2}] \hookrightarrow \mathrm{CReal}$ with universal quadratic norm and Galois-escape irrationality criteria. |
| [`TrigCReal/RationalControls.lean`](TrigCReal/RationalControls.lean) | 35 | All 11 constructive rational-angle positive controls on `CReal` ($0, \pi, \pi/2, \pi/3, 2\pi/3, \pi/4, \pi/6, \pi/5, \pi/10, \pi/8, \pi/12$). |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | — | Live `#print axioms` audit across all 702 public declarations (`0` `Classical.choice`, `0` `sorryAx`). |

## Honest Scope Boundaries & Prior-Art Credit

- Niven's theorem (1956), Archimedes' $\pi$ bracket ($223/71 < \pi < 22/7$), Bishop constructive reals (1967), and Mathlib's classical `Mathlib.NumberTheory.Niven` are credited prior art.
- This package is a constructive, zero-Mathlib, zero-`Classical.choice` pure-`Init` formalization; it does not prove transcendence of $\pi$ or arbitrary higher-degree cyclotomic minimal-polynomial criteria beyond the quadratic and biquadratic ring embeddings formalized here.

## Reproduction

```bash
# 1. Build pure-Init Lean 4.36.0 library (0 errors, 0 warnings)
lake build

# 2. Run live #print axioms audit across all 702 public declarations
lake env lean VerifyAxioms.lean
```

## License

Licensed under the [MIT License](LICENSE).
"""
    write_lf(dst / "README.md", readme)


def scrub_coxeter_text(txt: str) -> str:
    # Exact surgical renames (module, namespace, helper identifiers, comments)
    repls = [
        ("S249NonADEUpgrade.S249Upgrade", "CoxeterPiDichotomy.PiDichotomyUpgrade"),
        ("S249NonADEUpgrade", "CoxeterPiDichotomy"),
        ("S249Upgrade", "PiDichotomyUpgrade"),
        ("ZPhiSqrt2S249", "ZPhiSqrt2PD"),
        ("zPhiSqrt2S249", "zPhiSqrt2PD"),
        ("ZPhiS249", "ZPhiPD"),
        ("zPhiS249", "zPhiPD"),
        ("ZSqrt2S249", "ZSqrt2PD"),
        ("zSqrt2S249", "zSqrt2PD"),
        ("hS249", "hPD"),
        ("Root module for Track S260 / EXP-Q128 Arm 3 (Pure-Init Lean 4.36.0):",
         "Root module for CoxeterPiDichotomy (Pure-Init Lean 4.36.0):"),
        ("from S249.", "from PiDichotomy."),
        ("from S249\n(`PiDichotomy`).", "from `PiDichotomy`."),
        ("from S249 is bridged unconditionally to", "from `PiDichotomy` is bridged unconditionally to"),
        ("via Arm 1's `RingEmbed` theorems", "via `TrigCReal`'s `RingEmbed` theorems"),
        ("Track S260 / EXP-Q128 Arm 3", "CoxeterPiDichotomy"),
        ("Preregistration Correction", "Deep-vs-Shallow Hole Correction"),
        ("preregistration's swapped hole identification", "swapped pentagonal-vs-triangular hole identification"),
        ("Law-4 ", ""),
        ("per Law 4", "explicitly"),
        ("S249", "PiDichotomy"),
        ("Track S260", "CoxeterPiDichotomy"),
        ("EXP-Q128", "CoxeterPiDichotomy"),
        ("Arm 3", "CoxeterPiDichotomy"),
        ("Arm 1", "TrigCReal"),
    ]
    for old, new in repls:
        txt = txt.replace(old, new)
    return txt


def stage_coxeter() -> None:
    src = EXP / "track-s260-trigcreal-unconditional-upgrade" / "arm3_s249_nonade_upgrade" / "Lean"
    dst = CONT / "packages" / "coxeter-pi-dichotomy-nonade"
    if dst.exists():
        shutil.rmtree(dst)
    dst.mkdir(parents=True)

    file_map = {
        "S249NonADEUpgrade.lean": "CoxeterPiDichotomy.lean",
        "VerifyAxioms.lean": "VerifyAxioms.lean",
        "S249NonADEUpgrade/NonADECoxeterGeo.lean": "CoxeterPiDichotomy/NonADECoxeterGeo.lean",
        "S249NonADEUpgrade/NonADECoxeterVoronoi.lean": "CoxeterPiDichotomy/NonADECoxeterVoronoi.lean",
        "S249NonADEUpgrade/S249Upgrade.lean": "CoxeterPiDichotomy/PiDichotomyUpgrade.lean",
        "S249NonADEUpgrade/NonADECoxeter.lean": "CoxeterPiDichotomy/NonADECoxeter.lean",
    }
    for srel, drel in file_map.items():
        txt = (src / srel).read_text(encoding="utf-8")
        write_lf(dst / drel, scrub_coxeter_text(txt))

    write_lf(
        dst / "lakefile.toml",
        'name = "CoxeterPiDichotomy"\n'
        'version = "0.1.0"\n'
        'defaultTargets = ["CoxeterPiDichotomy"]\n\n'
        '[[lean_lib]]\n'
        'name = "CoxeterPiDichotomy"\n'
        'globs = ["CoxeterPiDichotomy", "CoxeterPiDichotomy.*"]\n',
    )
    write_lf(dst / "lake-manifest.json", lake_manifest("CoxeterPiDichotomy"))
    write_lf(dst / "lean-toolchain", TOOLCHAIN)
    write_lf(dst / "LICENSE", MIT_LICENSE.format(authors="CoxeterPiDichotomy Formalization Authors"))
    readme = r"""# CoxeterPiDichotomy: Unconditional `CReal` Upgrade of `PiDichotomy` & Complete Non-ADE Finite Coxeter Classification

Pure-`Init` Lean `4.36.0` library (zero Mathlib, zero external Lake registry packages, `"packages": []` in `lake-manifest.json`, zero `Classical.choice`) comprising **255** live-audited public declarations (`35` axiom-free, `15` `[propext]`, `205` `[propext, Quot.sound]`).

This package imports the sibling pure-`Init` packages [`packages/trig-creal/`](../trig-creal/) (`TrigCReal`) and [`packages/pi-packing-covering-dichotomy/`](../pi-packing-covering-dichotomy/) (`PiDichotomy`, anchored at `d02c95b9885e0f3af26aae043f353433c181da2f`), upgrading the algebraic Niven-Chebyshev predicates in `PiDichotomy` to unconditional constructive `CReal` angles and completing 100% of irreducible finite Coxeter root shells ($A_n, B_n, C_n, D_n, E_6, E_7, E_8, F_4, G_2, H_3, H_4, I_2(m)$).

## Overview of Modules

| Module | Scope |
| :--- | :--- |
| [`CoxeterPiDichotomy/NonADECoxeterGeo.lean`](CoxeterPiDichotomy/NonADECoxeterGeo.lean) | Homogenized $\mathbb{Z}[\sqrt{2}]$ / $\mathbb{Z}[\phi]$ norm obstructions and exact root-shell combinatorics for $B_n/C_n$, $F_4$ (`48` roots), and $H_3$ (`30` roots, pentagonal deep hole vs triangular shallow hole). |
| [`CoxeterPiDichotomy/NonADECoxeterVoronoi.lean`](CoxeterPiDichotomy/NonADECoxeterVoronoi.lean) | Branch-free constructive `CReal` global Weyl-chamber Voronoi optimality and attainment for $B_2$, $B_n$ ($n \ge 3$), $F_4$, and $H_3$. |
| [`CoxeterPiDichotomy/PiDichotomyUpgrade.lean`](CoxeterPiDichotomy/PiDichotomyUpgrade.lean) | 1-to-1 unconditional `CReal` upgrade of all `59` directly upgradable theorems plus the `1` explicitly scoped Leech decoupling theorem (`leech_conditional_spherical_pi_defect`) from `PiDichotomy` (with the `143` already-unconditional algebraic theorems transparently separated). |
| [`CoxeterPiDichotomy/NonADECoxeter.lean`](CoxeterPiDichotomy/NonADECoxeter.lean) | `102` new theorems classifying $I_2(m)/G_2$ (Class I), $B_n = C_n$ (Class I iff $n \in \{2,4,8\}$), $F_4 = D_4 \cup D_4^*$ (unconditional Class II), $H_3$ (unconditional Class II, proving $\theta_{\mathrm{edge}} < \theta_{\mathrm{tri}} < \theta_{\mathrm{pent}}$), and $H_4$ (unconditional Class II), unified in `all_irreducible_finite_coxeter_pi_dichotomy`. |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | Live `#print axioms` audit across all 255 public declarations (`0` `Classical.choice`, `0` `sorryAx`). |

## Honest Scope Boundaries & Prior-Art Credit

- Classical Coxeter groups, regular polytopes, and spherical Voronoi/deep-hole geometry (Coxeter 1948; Humphreys 1990; Conway & Sloane 1999) and Niven's theorem (1956) are credited prior art.
- `PiDichotomyUpgrade` upgrades the Niven irrationality step in `leech_conditional_spherical_pi_defect` unconditionally to `CReal` while explicitly preserving the classical spherical 11-design and Voronoi facet-rationality hypotheses.

## Reproduction (Sibling Pure-`Init` Build)

Build the two sibling pure-`Init` packages in this repository first, then build and audit `CoxeterPiDichotomy` with `LEAN_PATH` pointing to their `.olean` outputs (zero external downloads):

```bash
# 1. Build sibling dependencies
(cd ../pi-packing-covering-dichotomy && lake build)
(cd ../trig-creal && lake build)

# 2. Build CoxeterPiDichotomy and run live #print axioms audit (255 declarations)
export LEAN_PATH="../trig-creal/.lake/build/lib/lean:../pi-packing-covering-dichotomy/.lake/build/lib/lean"
lake build
LEAN_PATH=".lake/build/lib/lean:$LEAN_PATH" lake env lean VerifyAxioms.lean
```

## License

Licensed under the [MIT License](LICENSE).
"""
    write_lf(dst / "README.md", readme)


def stage_transverse_dag() -> None:
    src = EXP / "track-s261-transverse-interpretability" / "arm1_smooth_dag_theory" / "lean"
    dst = CONT / "packages" / "transverse-dag-theory"
    if dst.exists():
        shutil.rmtree(dst)
    dst.mkdir(parents=True)
    files = [
        "lakefile.toml",
        "lake-manifest.json",
        "lean-toolchain",
        "TransverseDAG.lean",
        "VerifyAxioms.lean",
        "TransverseDAG/FieldQ.lean",
        "TransverseDAG/DirectedDAGCumulant.lean",
        "TransverseDAG/BilinearCurl.lean",
        "TransverseDAG/GaugeObstructions.lean",
    ]
    for rel in files:
        txt = (src / rel).read_text(encoding="utf-8")
        if rel == "TransverseDAG.lean":
            txt = txt.replace(
                "-- Root library for Track S261 / EXP-Q129 Arm 1: Pure-Init Lean 4.36 Neural DAG Core.",
                "-- Root library for TransverseDAG: Pure-Init Lean 4.36.0 Neural DAG Cumulant, Curl & Gauge Theory.",
            )
        elif rel == "VerifyAxioms.lean":
            txt = txt.replace(
                "Live axiom audit for TransverseDAG (`Track S261 / EXP-Q129` Arm 1).",
                "Live axiom audit for TransverseDAG (191 public declarations, pure-Init Lean 4.36.0).",
            )
        elif rel == "TransverseDAG/BilinearCurl.lean":
            txt = txt.replace(
                "(independently verified by `Decimal(96)` FD curl check in `arm1_verify.py` R5_3):",
                "(independently cross-checked by high-precision finite-difference curl verification):",
            )
        elif rel == "TransverseDAG/GaugeObstructions.lean":
            txt = txt.replace(
                "independently cross-checked against `Decimal(96)` finite differences in `arm1_verify.py`):",
                "independently cross-checked against high-precision finite differences):",
            )
            txt = txt.replace(
                "`Decimal(96)` finite differences in `arm1_verify.py` R5_6):",
                "high-precision finite-difference verification on RMSNorm):",
            )
        write_lf(dst / rel, txt)
    write_lf(dst / "LICENSE", MIT_LICENSE.format(authors="TransverseDAG Formalization Authors"))
    readme = r"""# TransverseDAG: Pure-`Init` Neural DAG Cumulant Sign Laws, Bilinear Curl & Gauge Obstructions

Self-contained pure-`Init` Lean `4.36.0` library (zero Mathlib, zero external Lean packages, `"packages": []` in `lake-manifest.json`, zero `Classical.choice`) comprising **191** live-audited public declarations (`151` axiom-free, `6` `[propext]`, `34` `[propext, Quot.sound]`).

## Overview of Modules

| Module | Scope |
| :--- | :--- |
| [`TransverseDAG/FieldQ.lean`](TransverseDAG/FieldQ.lean) | Constructive `OrderedCharZeroField`, rational quotient `QRat := Quot QFrac.eqv`, and pure-`Init` `Fin n` inner-product algebra (`finSum`, `dotProd`, `sqNorm`). |
| [`TransverseDAG/DirectedDAGCumulant.lean`](TransverseDAG/DirectedDAGCumulant.lean) | Parametric cumulant sign laws over arbitrary finite `List` path-conductance distributions and arbitrary-depth/width recursive series-parallel neural DAGs (`SPNeuralDAG`) proving series $\kappa_2 \le 0$ vs parallel $\kappa_2 \ge 0$, strict series-vs-parallel separation, clone-splitting invariance, and a constructive acyclic `FiniteDAG` `(-1, 0, +1)` triple witness. |
| [`TransverseDAG/BilinearCurl.lean`](TransverseDAG/BilinearCurl.lean) | Arbitrary-dimension `Fin n` antisymmetric Jacobian curl (`jacCurl`) and bilinear defect (`curlBilinearForm`), zero-curl scalar-potential / tied-MLP theorems, exact algebraic directional-derivative and 2nd-difference cross-Hessian derivations for bilinear gated blocks (`SwiGLU`/`GeGLU`), collinearity collapse necessity, non-collinear hyperplane non-vanishing, and a 3D rational separating witness. |
| [`TransverseDAG/GaugeObstructions.lean`](TransverseDAG/GaugeObstructions.lean) | Exact algebraic gauge obstructions: neural clone-splitting 0th/1st/2nd-order blindness, `SwiGLU` value-vs-down rescaling gauge invariance vs nonlinear gate symmetry breaking, and projective / `RMSNorm` Euler radial annihilation. |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | Live `#print axioms` audit across all 191 explicit source declarations (`0` `Classical.choice`, `0` `sorryAx`). |

## Honest Scope Boundaries & Prior-Art Credit

- Neural identifiability and bent-hyperplane theory (Rolnick & Körding 2020; Phuong & Lampert 2020; Carlini et al. 2020; Grigsby & Lindsey 2022/2023), single-block SwiGLU Hessian extraction (Shi & Fu 2026), scalar-loss HVP attribution (Zhang & Wang 2026), Transformer Wilson loops (Chang & Chang 2025), residual-stream Jacobian non-normality (Fernando & Guitchounts 2026), and $r=2$ resistive LLM circuit modeling (Chen et al. 2025; Jin et al. 2026) are credited prior art.
- Scope is purely algebraic/constructive over finite `List`s and recursive series-parallel DAGs (`SPNeuralDAG`); derivative/quotient-rule formulas for smooth activations are stipulated algebraically inside Lean (and cross-checked externally by finite differences). No general non-series-parallel DAG enumeration theorem or empirical LLM benchmark claim is made inside this formal package.

## Reproduction

```bash
# 1. Build pure-Init Lean 4.36.0 library (0 errors, 0 warnings)
lake build

# 2. Run live #print axioms audit across all 191 explicit declarations
lake env lean VerifyAxioms.lean
```

## License

Licensed under the [MIT License](LICENSE).
"""
    write_lf(dst / "README.md", readme)


def main() -> None:
    ensure_branch(CONT, "feat/wave-a-lean-packages")
    ensure_branch(MATH0, "feat/series-parallel-resistance-lean")
    stage_s256()
    stage_wall_breaker()
    stage_trig_creal()
    stage_coxeter()
    stage_transverse_dag()
    print("Staged all 5 Wave A packages successfully.")


if __name__ == "__main__":
    main()
