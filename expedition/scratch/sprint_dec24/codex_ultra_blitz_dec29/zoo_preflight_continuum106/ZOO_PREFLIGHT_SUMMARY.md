# Zoo Pre-Flight Summary: Foundation-0/continuum#106

**To:** enuminous (Monolithic Zoo review) · **Date:** 2026-12-30 · **Type:** read-only desk audit, no execution

## What this is

A pre-flight audit package for [Foundation-0/continuum#106](https://github.com/Foundation-0/continuum/pull/106), "Add equilibrium resolution obstructions study," prepared for your Zoo review. Head commit `277882825fcd1e134c853247ef7ad8d30717d4ad`, base `681c2b2fd35661b6f62709000be18d32d069f6c0`, 7 commits, 53 files.

## What is proved (Lean 4.37.1, single `import Init`)

33 theorems, zero `sorry`/`axiom`/`native_decide`. Axiom ledger (`ProofDependencies.tsv`): 31 theorems use only `propext`, `Classical.choice`, `Quot.sound`; 2 are empty. Four result areas:

1. **Sharp charged area bound:** `(8πJ/A)² ≤ (1+λ−s)(1+λ/3+s)` with smooth equality data.

2. **Strengthened entropy budget:** `e_T²/2 + e_T⁴/36 ≤ D_0 + Σ(m_t − b_t)`, sharp constants on three atoms.

3. **Cutoff-dependent contraction:** 16 exact-rational certificates (12 Kuramoto-Sivashinsky, 3 Swift-Hohenberg, 1 vorticity).

4. **Nine counterexamples** to universal commutator identification (return≠leakage, gap≠curvature, symplecticity≠area-preservation, single-point inversion≠observability).

Plus a bounce-4 sub-study (Kerr-Newman interior). Registered benchmark (0.9, 0.1, 30) reproduces third-bounce checks T1–T7. Worst inter-grid diff: 0.0341%.

## Independent verification

- `verify_equilibrium_obstructions_exact.py`: exact rational arithmetic, 162 four-step trials + 16 scalar rows, **519/519 mutation rejections** (349 pinned + 170 controls).
- `verify_bounce4.py`: replays all recorded checks, **228/228 negative controls killed**.
- `run_r4.py`: 3/3 byte-identical stdout across three interpreter profiles.
- `SHA256SUMS` covers all tracked files.

## What is explicitly UNRESOLVED

1. **E_c=100 fourth-bounce crossing** for (Q,a)=(0.5,0.5) and (0.2,0.9). Angular-momentum drift at endpoints is unacceptable; reached only 2−10⁻³⁰ and 2−10⁻²⁶ (pre-crossing). No data interpolated across the gap.

2. **No all-spin emptying theorem.** Rotating equations have additional spatial fluxes; only the charged spherical sector admits the infinite-peaks proof.

3. **No fourth-peak proof** for the three registered data sets.

4. **Three prose-only theorems:** axial peak shear direction (1,1,−2)/√6; Kasner involution p_i↦2/3−p_i; spherical infinite peaks r_{k+1}~(128/27)^{1/3}E_c r_k³. Proven in REPORT.md but not Lean-formalized.

## Roster disposition (46 core + 6 extensions + HUMMINGBIRD)

PASS (5): TORTOISE, ELEPHANT, WEASEL, CHIMERA, WOODPECKER. AMBER (5): OWL, HEDGEHOG, DRAGON, CIRCUS, MONSTER. UNRESOLVED (7): TURTLE, MAGPIE, SALMON, MOLE, LYNX, PEGASUS, HUMMINGBIRD. NOT_APPLICABLE (35). Full per-animal accounting in `FULL_ROSTER_46.md`.

## One-command reproduction

```sh
gh pr checkout 106 --repo Foundation-0/continuum && cd studies/equilibrium-resolution-obstructions && sha256sum -c SHA256SUMS && python3 -I -B run_r4.py
```

## Package contents

`SOURCE_PINS.json` · `FREEZE.json` (53 file SHA-256) · `ELEPHANT_LINEAGE.md` · `CIRCUS_PROVENANCE.md` · `FULL_ROSTER_46.md` · this summary.

No pushes, comments, or PRs were made. `lake build` and `leanchecker` were not executed (compute worker active). This is source inspection only.
