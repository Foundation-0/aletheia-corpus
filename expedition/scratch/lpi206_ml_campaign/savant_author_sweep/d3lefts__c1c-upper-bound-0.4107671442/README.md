# Lean proof of `C_1c <= 0.4107671442` for the Barnard–Steinerberger constant

`Solution.lean` proves `AutocorrelationC1c.autocorrelation_upper_bound`: for every nonnegative Lebesgue-integrable function $f : \mathbb{R} \to \mathbb{R}$ there is a shift $t \in [0, 1]$ such that $x \mapsto f(x)\,f(x+t)$ is integrable and

$$\int_{\mathbb{R}} f(x)\,f(x+t)\,dx \le \frac{2053835721}{5000000000}\left(\int_{\mathbb{R}} f(x)\,dx\right)^2 .$$

So $C_{1c} \le 2053835721/5000000000 = 0.4107671442$, where $C_{1c}$ is constant `1c` of [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/1c.html): the least $C$ with $\min_{0\le t\le 1}\int f(x)f(x+t)\,dx \le C(\int f)^2$ for all nonnegative $f \in L^1(\mathbb{R})$. The statement is in `Challenge.lean`, and `comparator.json` asks Comparator to check `Solution.lean` against it with only `propext`, `Quot.sound` and `Classical.choice`.

## Where this comes from

This is NIGHTFALL's formalization, maintained by Devin J. Wright. Its Lean development is **G. Du's**, adapted to the smaller constant and re-verified by NIGHTFALL. It is a modified copy of **G. Du's Lean development** proving $C_{1c} \le 8215343/20000000 = 0.41076715$ ([math-optimization-problems/c1c-barnard-steinerberger-constant @ `c0cc0c905a12`](https://github.com/math-optimization-problems/c1c-barnard-steinerberger-constant/tree/c0cc0c905a12749529ed35e0da5dc05f280e0a2d/upper-bound-lean), CC BY-NC-SA 4.0), which formalizes **Sonny's** periodized nonlinear rank-1 spike–background duality method ([doi:10.5281/zenodo.24730598](https://doi.org/10.5281/zenodo.24730598)), building on Barnard–Steinerberger (2020) and Madrid–Ramos (2021). The proof architecture, every lemma proof, and all modules not listed below are Du's.

### What changed from Du's source

- Target constant `targetM` and the Challenge/Solution bound: `2053835721/5000000000` (was `8215343/20000000`).
- Deficit bracket `deficitDelta` in `(837430, 837432)·10⁻¹²`, `sqrt(deficit) ≤ 915114·10⁻⁹`.
- Constants `jTauLower = 1761513754651·10⁻¹³`, `e1Upper = 206257009688·10⁻¹³`, `t2r1Upper = 1396029·10⁻¹³`, `num2Upper = 76197874994·10⁻¹³`, `t2SUpper = 5414·10⁻⁹`; each is proved by Du's unchanged lemma proofs.
- Pass 2 (`Pass2Table.lean`): fixed-point scale `10¹³`, 128 cells of width `22757/12800000` from `22/125` to `0.40357`, with a new witness table and the same verification logic. The spike mass is localized to `[0.40357, 0.44785]` (Du: `[0.40369, 0.44785]`).
- Dual regions: region 0 is `[0.40357, 0.40363]` and region 1 is `[0.40363, 0.40519]`, each with a re-optimized certificate `(w, q, u0, u1)`, regenerated curvature tables (`phiBound_0`, `phiBound_1`) and envelope rows (`n2BoundTable`, `wExtBoundTable`, rows 0 and 1). Regions 2–6 (endpoints `0.40519, 0.40769, 0.41369, 0.42369, 0.43569, 0.44800`) are Du's. The cover boundary in `dualRegions_cover_interval` moved from `0.40419` to `0.40363`.
- Moment budget `5414·10⁻⁹` in `RegionCheckCore` and `EnvelopeSoundness`; final gap constants rescaled.

`scripts/` holds the Python used to compute the new tables and edit Du's sources (`retarget_442.py`, with inputs `pass2_442.json`, `regions_final.json`, `r0w_*.json`) and an exact rational checker of the edited tables (`check_tree.py`). Correctness rests on the Lean kernel, not on these scripts.

## Proof outline

The proof follows Du's six steps (see Du's README for full detail): rational trigonometric tables and kernel-checked certificate inequalities (`TrigTables`, `Pass2Table`, `CurvatureTables*`, `TaylorTrig`, `GridTrigSoundness`, `Pass2Verification`, `RegionCheckCore`, `RegionShard0`–`6`, `RegionCheckAll`); continuous curvature and duality-gap soundness (`CurvatureSoundness`, `EnvelopeSoundness`); the periodization bridge onto the circle of length $L_0 = 2\pi/x_0$ (`PeriodizedDensity`, `PeriodizationBridge`); two-pass spike localization (`PeriodicWrapping`, `ConcentrationBounds`, `ConcentrationExclusion`); window quadrature and the nonlinear duality contradiction (`WindowQuadrature`, `DualityContradiction`); and the main theorem (`Solution`). Discrete checks use `decide`; there is no `sorry` outside `Challenge.lean` and no `native_decide`.

## Scope and differences from the table's definition

Nonnegativity is pointwise rather than almost everywhere (equivalent after changing $f$ on a null set). The theorem names a shift $t \in [0,1]$ and requires integrability of $x \mapsto f(x)f(x+t)$ there, because Mathlib's Bochner integral of a nonintegrable function is $0$; for nonnegative $f$ a nonintegrable shift has integral $+\infty$, so this is the table's minimum over $t$. $C_{1c}$ itself is not defined in Lean. Novelty beyond the `teorth/optimizationproblems` table has not been searched.

## Checks run before submission

- `lake build` on Lean 4.36.0 / Mathlib v4.36.0 from a clean extraction: see `BUILD_RECEIPT.txt`.
- `#print axioms AutocorrelationC1c.autocorrelation_upper_bound` (`AxiomAudit.lean`): `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` with the toolchain's bundled kernels (Lean kernel, con-ron, NanoDa), configured as Palomar does: see `BUILD_RECEIPT.txt`.

No human referee has read the proof.

## Build

```bash
lake exe cache get
lake build
lake build AxiomAudit
```

The default build includes `Challenge.lean`, whose single intentional `sorry` gives one expected warning.

## AI assistance

The changes to Du's development were computed and applied by an AI agent (Claude, Anthropic) at the direction of Devin J. Wright, who is responsible for this repository.

## Licence

Copyright (c) 2026 G. Du; modifications copyright (c) 2026 Devin J. Wright. Licensed under [CC BY-NC-SA 4.0](LICENSE), the licence of Du's original.
