# REF_MANIFEST — continuum PR #102 & #106 Reference Bundle

Read-only fetch. Zero GitHub writes, zero Lean, zero GPU.

## SHAs
- **PR #102** head: `e9f0baca5737ad463fc3696bdff483c7ff6bd970` (`bayan/amazing-sagan-la2z5w`)
  - "Entropic Madelung follow-up: curvature walls fail beyond spherical symmetry; a clock wall gives charged black holes a healthy, regular interior"
  - Local: `ref/pr102_repo/` at `e9f0bac`
- **PR #106** head: `184ea796ce2e6357e59b18e1955f0da2a70a4e85` (`feat/equilibrium-resolution-obstructions`)
  - "Add equilibrium resolution obstructions study (charged area bound, quartic entropy, Lean 4.37.1)"
  - Local: `ref/pr106_repo/` at `184ea79`

## Metadata
- `ref/pr102_meta.json`, `ref/pr106_meta.json` — full PR metadata + comments.

## PR #102 key files (`studies/entropic-madelung-equilibrium/`)
- `QUIET_STRETCH_SPIN.md` + `verify_quiet_stretch_spin.py`; `PREREGISTRATION_THIRD_BOUNCE_CHECK.md`; `PREREGISTRATION_QUIET_STRETCH_SPIN.md`
- Third-bounce commits: `edd114c`, `63b0e16`, `e9f0bac`

## PR #106 key files (`studies/equilibrium-resolution-obstructions/`)
- `kerr_newman_phase2_polar/`: `interior_solver.py`, `verify_phase2_polar.py`, `results.json`, `THIRD_BOUNCE_PREREGISTRATION.md`
- Also: `kerr_newman_kappa_spin/`, `amin_attack/`, `lean/`, `verify_equilibrium_obstructions_exact.py`, `REPORT.md`
- Recent: `184ea79` (polar solver past phase 1.99), `4fd5a2e` (third-bounce preregistration)

## orda-aska latest comment `8213339644` (2026-12-30T07:15:38Z, PR #102)
First T1–T7 third-bounce check results. Open questions:
1. **T5 grid convergence**: |Ric₃| differs 15% between finest grids; rule requires 5%. Second attempt running (points held still after phase 2.001).
2. **Unresolved params**: (0.2,0.9,100) and (0.5,0.5,100) — best 2−5·10⁻¹⁸ on 1120 pts; trying 1600/2240.
3. **Momentum error normalization**: divide by own terms (~100% near phase 2.5) or energy-constraint terms (as ahrazzle's code)?
